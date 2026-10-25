import Resources.Store.Load

/-!
# Committing a set of operations

`Ctx.commit` is the only way anything reaches the ledger. It applies the
operations to the state in memory, and — if every one of them succeeded —
appends them to the log and projects what came back into SQL, inside a single
database transaction.

*The log is written first, and it is what is kept.* The operations become one
event: this member's parts, in one realm, chained by hash to the event before
them. The tables are what that event implies, so the append and the projection go
into the same transaction — an event nobody projected is a table that can be
rebuilt, and a projection with no event behind it is a write nobody can account
for.

Two more properties are worth stating, because the store's callers rely on both.

*A commit is all or nothing.* The operations are applied to a copy of the state;
the first failure throws, with the sentence `applyOp` produced, and neither the
state nor the database has been touched. The store's callers already turn an
`IO.userError` into a 400, so a refused operation reads to the user exactly as
it did when the check lived in the store.

*The audit trail follows the transactions, not the operations.* One commit can
write several transactions and retire several others — a merge does both — so
the revision it records is per transaction, and the caller says which kind each
id was written under.
-/

open Lean SQLite

namespace Resources

namespace Revisions

/-- Appends an audit record for a transaction. -/
def record (db : SQLite) (id : TxId) (actor kind : String) (patch : Json) : IO Unit := do
  let seq ← Db.scalarInt db
    s!"SELECT IFNULL(MAX(seq), 0) + 1 FROM revision WHERE txn_id = {Db.lit id.val}"
  let stamp ← nowStamp
  Db.exec db s!"INSERT INTO revision (txn_id, seq, at, actor, kind, patch)
    VALUES ({Db.lit id.val}, {seq}, {Db.lit stamp}, {Db.lit actor}, {Db.lit kind},
            {Db.lit patch.compress})"

end Revisions

namespace Ctx

/-! ## What a room is told

A transaction is written once, in the realm that owns its accounts. When some of
its legs are on an account another realm was *shown*, that room is owed its
reading of the same entry, and the only node that can write it is this one: a
reading is what is left after the legs the room may not see have been replaced
by purses, and what a room may not see has to be gone before the bytes are
sealed to its key. So the room's part goes into the very event that carries the
full one, and nobody has to remember to send it.
-/

/--
A room's reading of an entry: `redact`, and the bank line left behind.

An imported entry carries the fingerprint of the bank line it came from, and
`putTxn` takes a fingerprint as the line having been imported. The room never
saw that line — it is the books the entry was imported into that did — so its
reading is not an import: carrying the fingerprint would leak which line it was,
and would make the reading a second import of it to anybody holding both.
-/
def roomReading (owner : AccountId → PartyId) (v : View) (t : Transaction) :
    Option Transaction :=
  (redact owner v t).map fun r =>
    match r.source with
    | .imported .. => { r with source := .manual "room" }
    | _ => r

/--
The rooms a commit has to tell, and what to tell each of them.

Read off the net effect, transaction by transaction: what the entry was before
the commit and what it is after, each as the room would read it (`redact`, with
the room's view and with every hidden leg standing on the purse of whoever owns
it). A reading the room has now is put; a reading it had and no longer has —
the entry was retired, or the leg it could see moved somewhere it cannot — is
deleted. Only entries a part of *another* realm touched count: a room writing
its own entries is already telling itself.

A claim is not sent. A room's reading is written with `putTransaction`, which
only ever writes something that happened, and a claim touching a shown account
is not a shape anything in the store writes.
-/
def roomParts (before after : State) (parts : List (RealmId × Op))
    (changes : List (RealmId × Change)) : List (RealmId × Op) := Id.run do
  let owner (a : AccountId) : PartyId :=
    after.personKey (((after.reads? a <|> before.reads? a).map (·.owner)).getD Party.selfId)
  let mut out : List (RealmId × Op) := []
  for room in after.realmsSorted do
    if room.accounts.isEmpty then continue
    let view := room.view
    let mut ids : List TxId := []
    for (realm, c) in changes do
      if realm == room.id then continue
      match c with
      | .txn t => if !ids.contains t.id then ids := ids ++ [t.id]
      | .txnDeleted id => if !ids.contains id then ids := ids ++ [id]
      | _ => pure ()
    -- A room told about an entry in a part of its own (a migration retiring an
    -- old copy, say) has been told already; a second reading would contradict it.
    let spoken := parts.filterMap fun (realm, op) =>
      if realm != room.id then none
      else match op with
        | .putTransaction t => some t.id
        | .deleteTransaction id => some id
        | _ => none
    for id in ids do
      if spoken.contains id then continue
      let was := (before.txn? id).bind fun t =>
        if t.state == .posted then roomReading owner view t else none
      match (after.txn? id).bind fun t =>
          if t.state == .posted then roomReading owner view t else none with
      | some r => out := out ++ [(room.id, .putTransaction r)]
      | none => if was.isSome then out := out ++ [(room.id, .deleteTransaction id)]
  return out

/--
Checks a room's part the way a reader who holds only the room will apply it.

The writer never applies it: on this node the full reading is already there,
and `supersedes` refuses a redaction over it exactly as it will on every replay,
so applying it would be a no-op at best. What has to be true is that it *would*
apply for the people it is for — and they hold the room's reading of the entry,
or nothing at all, rather than the full one. So it is applied to the state this
commit leaves with that one entry taken out (for a put) or replaced by the
room's reading of what it was (for a delete). A part that would be refused
there is a room silently missing an entry, and that refuses the commit.
-/
def checkRoomPart (before after : State) (member : MemberId) (room : RealmId) (op : Op) :
    Except String Unit := do
  let base : State := match op with
    | .putTransaction t => { after with txns := after.txns.erase t.id.val }
    | .deleteTransaction id =>
      match (after.realm? room), before.txn? id with
      | some r, some old =>
        let owner (a : AccountId) : PartyId :=
          before.personKey (((before.reads? a).map (·.owner)).getD Party.selfId)
        match roomReading owner r.view old with
        | some reading => { after with txns := after.txns.insert id.val reading }
        | none => after
      | _, _ => after
    | _ => after
  match applyOp base member room op with
  | .ok _ => pure ()
  | .error e => throw s!"the room {room.val} could not take its reading of this: {e}"

/--
Applies operations to the state and projects what they changed into the tables.

`kind` names what the transactions this commit writes were written for
("split", "import", "trip"); `kinds` overrides it per id, which is how a merge
records its sources as `merged-away` while the entry that absorbed them is a
`merge`. `actor` is the token the request arrived under, and it is what the
revision log records — the member the operations are applied on behalf of is
`ctx.member`.

Every room shown an account a written transaction touches is told, in the same
event (`roomParts`), and its part is checked rather than applied
(`checkRoomPart`). That is what makes sharing a budget something no caller has
to remember: lending a cost into a shown pot, dividing a payment, retiring one,
all reach the room because they reach the ledger.
-/
def commitParts (ctx : Ctx) (actor : String) (parts : List (RealmId × Op))
    (kind : String := "write") (kinds : TxId → Option String := fun _ => none) :
    IO (List Change) := do
  let before ← ctx.state.get
  let mut st := before
  let mut changes : List Change := []
  let mut tagged : List (RealmId × Change) := []
  for (realm, op) in parts do
    match applyOp st ctx.member realm op with
    | .error e => throw <| IO.userError e
    | .ok (st', cs) =>
      st := st'
      changes := changes ++ cs
      tagged := tagged ++ cs.map (realm, ·)
  let told := roomParts before st parts tagged
  for (room, op) in told do
    match checkRoomPart before st ctx.member room op with
    | .error e => throw <| IO.userError e
    | .ok () => pure ()
  let parts := parts ++ told
  let eventId ← freshId
  let composedAt ← nowStamp
  ctx.atomically do
    unless parts.isEmpty do
      let (seq, _) ← EventLog.head ctx.db
      discard <| EventLog.append ctx.db
        { id := eventId, author := ctx.member, composedAt, basedOn := seq
          parts := parts.map fun (realm, op) => { realm, op } }
    for c in changes do
      Project.apply ctx.db c
    for c in changes do
      match c with
      | .txn t => Revisions.record ctx.db t.id actor ((kinds t.id).getD kind) (toJson t)
      | .txnDeleted id =>
        -- The patch is what is being retired, so it is read from the state as
        -- it stood before this commit: afterwards there is nothing to record.
        let patch := (before.txn? id).map toJson
        Revisions.record ctx.db id actor ((kinds id).getD "delete") (patch.getD Json.null)
      | _ => pure ()
  ctx.state.set st
  return changes

/--
The same, for operations that all speak about one realm.

Which is nearly all of them: a part names one realm, and the parts a room is
owed are added by `commitParts` rather than by the caller.
-/
def commit (ctx : Ctx) (actor : String) (ops : List Op) (kind : String := "write")
    (kinds : TxId → Option String := fun _ => none)
    (realm : RealmId := Realm.selfId) : IO (List Change) :=
  ctx.commitParts actor (ops.map fun op => (realm, op)) kind kinds

end Ctx

namespace Change

/-- The transactions a set of changes wrote, in the order they were written. -/
def written (changes : List Change) : Array Transaction :=
  (changes.filterMap fun
    | .txn t => some t
    | _ => none).toArray

end Change

end Resources
