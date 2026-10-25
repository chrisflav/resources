import Resources.Store.Budgets

/-!
# From a budget in a realm of its own to a budget shown to a room

Sharing a budget used to *move* it. A new budget was opened in a realm the other
people could read, and every cost was entered twice: once in your books, where
what the money bought was sent to a mirror account (`Assets.Cash -50,
Assets.Shared.Trip +50`), and once in the shared realm, where your purse there
funded the new pot (`Purse.you -50, Budget.Trip +50`). The mirror and that purse
— its *bridge* — were tied together by `Account.mirrorOf`, and the pair was the
crossing between two realms that could not otherwise see each other.

A realm can now be shown an account instead, and an entry is written once
(`Core/View.lean`). So each pair collapses back into the one entry it stood for:
your cost, with its leg on the pot again, in your books; the shared realm's
half retired; the budget opened again in your books under the same id, its pot
shown to the room and the budget with it; and the room told its reading of each
cost the way every commit tells it (`Ctx.roomParts`).

`plan` says what that would be, entry by entry, and changes nothing. `apply`
writes it, in one event per budget so that a room is never left between the
two shapes. Only budgets whose room holds nothing but the halves of pairs are
written: a division, a claim, a cost already split between the people who took
it — those are decisions somebody made about the old pot, and rewriting them
onto the new one is not something to do without being asked. The plan names
them, and the budget is left as it is.

The mirror accounts are left where they are. Once the pairs are collapsed they
hold nothing, and `Account.mirrorOf` stays on them because the field is part of
the encoded state; it goes with the next format change, and nothing writes it
any more.
-/

open Lean

namespace Resources

namespace MigrateViews

/-- One cost entered twice, the old way, and what it becomes. -/
structure Pair where
  /-- The entry in your books, its pot leg on the mirror. -/
  mine : Transaction
  /-- Its copy in the shared realm: the bridge funding the old pot. -/
  theirs : Transaction
  /-- The entry it collapses into: `mine`, with the mirror leg back on the pot. -/
  after : Transaction
  deriving Inhabited

/-- One old-shape budget, and what the view model needs of it. -/
structure Plan where
  /-- The budget as the shared realm keeps it. -/
  old : BudgetState
  /-- The realm it lives in, which becomes the room it is shown to. -/
  room : Realm
  /-- The pot in your books it moves back into: adopted when one of the name is there. -/
  pot : Account
  /-- Whether `pot` has to be opened, rather than adopted. -/
  fresh : Bool
  /-- The pairs, each of which collapses into one entry. -/
  pairs : List Pair
  /-- Entries on the old pot that are not halves of a pair, and so block writing. -/
  blockers : List Transaction
  /-- Why the budget cannot be written as it stands, when it cannot. -/
  refusal : Option String
  deriving Inhabited

/-- An account as the plan prints it: its name and the realm it is written in. -/
private def accountLabel (st : State) (id : AccountId) : String :=
  match st.reads? id with
  | some a =>
    let realm := if a.realm == Realm.selfId then "your books"
      else ((st.realm? a.realm).map (·.name)).getD a.realm.val
    s!"{a.name} [{realm}]"
  | none => id.val

/-- One entry as the plan prints it: id, day, and every leg. -/
def entryLine (st : State) (t : Transaction) : String :=
  let legs := t.postings.map fun p => s!"{accountLabel st p.account} {p.amount.render}"
  s!"{t.id.val} {t.date.toIso} {Str.clamp t.narration 40}: {String.intercalate ", " legs}"

/--
The old-shape budgets this ledger holds, each with what it would become.

A budget is old-shape when it lives in a realm other than your own, you
administer that realm, and your books hold a mirror account of a bridge in it.
A pair is an entry in that realm of exactly two legs — the bridge out, the pot
in, both carrying the id of your entry as their origin — whose origin names an
entry of yours with a leg on the mirror. Everything else on the old pot is a
blocker.
-/
def plan (ctx : Ctx) : IO (List Plan) := do
  let st ← ctx.state.get
  let mut out : List Plan := []
  for bs in sortedValues st.budgets do
    if bs.realm == Realm.selfId then continue
    let some room := st.realm? bs.realm | continue
    if !st.canAdminister ctx.member room.id then continue
    let bridges := st.accountsSorted.filter fun a => a.realm == room.id && a.bridgeOf.isSome
    let mirrors := st.accountsSorted.filter fun a =>
      a.realm == Realm.selfId && (a.mirrorOf.map (fun b => bridges.any (·.id == b))).getD false
    if mirrors.isEmpty then continue
    let onPot := st.txnsSorted.filter fun t => t.postings.any (·.account == bs.account)
    let mut pairs : List Pair := []
    let mut blockers : List Transaction := []
    for t in onPot do
      let origin := (t.postings.head?).bind (·.origin)
      let shaped := t.state == .posted && t.postings.length == 2 &&
        t.postings.all (fun p => p.origin == origin) &&
        -- Either way round: a cost funds the pot from your purse, and money
        -- paid in for the budget leaves the pot for it. Both were re-entered
        -- the same way, and both collapse the same way.
        t.postings.any (fun p => p.account == bs.account && p.amount.minor != 0) &&
        t.postings.any (fun p => bridges.any (·.id == p.account) && p.amount.minor != 0)
      let mine := if shaped then origin.bind (fun o => st.txn? ⟨o⟩) else none
      match mine with
      | some m =>
        let onMirror (p : Posting) : Bool := mirrors.any (·.id == p.account)
        if m.postings.any onMirror then
          pairs := pairs ++ [{ mine := m, theirs := t, after := m }]
        else blockers := blockers ++ [t]
      | none => blockers := blockers ++ [t]
    let full := bs.budget.name
    let (pot, fresh) ← match st.accountByNameIn? Realm.selfId full with
      | some a => pure (a, false)
      | none => do
        let id : AccountId := ⟨← freshId⟩
        pure ({ id, name := full, kind := .equity, realm := Realm.selfId } , true)
    let back (pr : Pair) (p : Posting) : Posting :=
      if mirrors.any (fun m => m.id == p.account) then
        { p with account := pot.id
                 origin := if p.origin == some pr.theirs.id.val then none else p.origin }
      else p
    let collapsed := pairs.map fun pr =>
      { pr with after := { pr.mine with postings := pr.mine.postings.map (back pr) } }
    let others := bs.claims.filter (·.member != ctx.member)
    let refusal :=
      if !blockers.isEmpty then
        let one := blockers.length == 1
        some s!"{blockers.length} entr{if one then "y" else "ies"} on the old pot \
                {if one then "is" else "are"} not half of a pair (a division, a claim, a \
                split): move {if one then "it" else "them"} by hand first"
      else if bs.budget.closed then
        some "it is closed; reopen it first, so that nothing decided is decided again"
      else if !others.isEmpty then
        some s!"{others.length} cost(s) were taken by somebody else, and only they can take \
                them again"
      else if !fresh && pot.kind != .equity then
        some s!"{full} in your books is not an equity account, so it cannot be the pot"
      else none
    out := out ++ [{ old := bs, room, pot, fresh, pairs := collapsed, blockers, refusal }]
  return out

/--
The operations that carry one plan out, in the order they are applied.

The room's half of every pair is retired and the old budget with it; the budget
is opened again in your books, under the same id and divided among the same
people (keyed as `share` keys them); the room is shown the pot and the budget;
and each of your entries is written again with its pot leg back on the pot,
which is what tells the room its reading of it.
-/
def opsOf (st : State) (member : MemberId) (p : Plan) : Except String (List (RealmId × Op)) := do
  let room := p.room.id
  let opened : List (RealmId × Op) :=
    [(Realm.selfId, .openBudget { p.old.budget with closed := false } p.pot)] ++
    (if p.old.participants.isEmpty then []
     else [(Realm.selfId, .setParticipants p.old.budget.id p.old.participants)])
  let retire : List (RealmId × Op) :=
    p.pairs.map (fun pr => (room, .deleteTransaction pr.theirs.id)) ++
      [(room, .deleteBudget p.old.budget.id)]
  -- What the room is shown is the budget as it will stand in your books, so it
  -- is read off the state those operations leave behind.
  let mut sim := st
  for (realm, op) in retire ++ opened do
    sim := (← applyOp sim member realm op).1
  let some home := sim.budget? p.old.budget.id | throw "the budget did not open"
  let shown : BudgetState :=
    { home with participants :=
        home.participants.map fun q => { q with owner := st.personKey q.owner } }
  let pot ← match sim.account? home.account with
    | some a => pure a
    | none => throw "the pot did not open"
  return retire ++ opened ++ [(room, .showAccount room pot), (room, .showBudget room shown)] ++
    p.pairs.map (fun pr => (Realm.selfId, .putTransaction pr.after))

/-- What the plan says, as the lines the command prints. -/
def render (st : State) (plans : List Plan) (applied : List BudgetId) : List String := Id.run do
  if plans.isEmpty then
    return ["nothing to migrate: no budget lives in a realm of its own with a mirror in your books"]
  let mut out : List String := []
  for p in plans do
    out := out ++ [s!"budget {p.old.budget.name} ({p.old.budget.id.val}) lives in the realm \
                    {p.room.name} ({p.room.id.val})"]
    let how := if p.fresh then "opened" else "adopted"
    out := out ++ [s!"  pot: {accountLabel st p.old.account} -> {p.pot.name} ({p.pot.id.val}) \
                    [your books], {how}, shown to {p.room.name}"]
    for pr in p.pairs do
      out := out ++
        [s!"  entry {pr.mine.id.val}",
         s!"    before: {entryLine st pr.mine}",
         s!"            {entryLine st pr.theirs}",
         s!"    after:  {pr.after.id.val} {pr.after.date.toIso} \
             {Str.clamp pr.after.narration 40}: " ++
           String.intercalate ", " (pr.after.postings.map fun q =>
             let name := if q.account == p.pot.id then s!"{p.pot.name} [your books]"
               else accountLabel st q.account
             s!"{name} {q.amount.render}"),
         s!"            {pr.theirs.id.val} retired from {p.room.name}; the room reads \
             {pr.after.id.val} instead"]
    for t in p.blockers do
      out := out ++ [s!"  left in {p.room.name}: {entryLine st t}"]
    match p.refusal with
    | some why => out := out ++ [s!"  not written: {why}"]
    | none =>
      out := out ++ [if applied.contains p.old.budget.id then "  written"
                     else "  would be written; run again with --apply"]
  return out

/--
Plans every old-shape budget and, with `apply`, writes the ones that can be.

Each budget is one commit: the room's halves, the old budget, the new one, what
the room is shown and every collapsed entry, all or nothing. The claims you had
made on the old budget's copies are made again on the entries they collapse
into, after it, because a claim is about an entry the room has to have heard
of first.

Returns what it would print, and the budgets it wrote.
-/
def run (ctx : Ctx) (apply : Bool) (actor : String) : IO (List String × List BudgetId) := do
  let before ← ctx.state.get
  let plans ← plan ctx
  let mut applied : List BudgetId := []
  if apply then
    for p in plans do
      if p.refusal.isSome then continue
      let st ← ctx.state.get
      let parts ← IO.ofExcept (opsOf st ctx.member p)
      discard <| ctx.commitParts actor parts "migrate"
      let mine := p.old.claims.filter (·.member == ctx.member)
      let again := mine.filterMap fun c =>
        (p.pairs.find? (·.theirs.id == c.txn)).map fun pr =>
          Op.claimCost p.old.budget.id pr.after.id
      unless again.isEmpty do
        discard <| ctx.commit actor again (kind := "claim") (realm := p.room.id)
      applied := applied ++ [p.old.budget.id]
  return (render before plans applied, applied)

end MigrateViews

end Resources
