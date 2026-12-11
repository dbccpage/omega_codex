# OEGOV003: persisted fixture observations

AuthorityEffect: None.

Base: `1cdc114fe90b202571a177e71bbded361a051a13` (the merged fixture input-binding prerequisite).

An authenticated operator can POST `fixture-observations` on an existing durable
meeting, using the path or session-ID query alias. The strict request contains
`context_digest`, `expected_storage_revision`, `request_id` and `evidence_text`.
The exact UTF-8 evidence must hash to the frozen evidence digest, and the session
must retain its known exact motion. A host-provisioned fixture runner selects the
native executable and its SHA-256 pin, plus an existing owned output directory.
The request supplies no provider, model, live-mode switch, output path or snapshot.

The selected input retains session/context/motion identity, the exact evidence,
signed ballots, all supplied observation groups and their ordering boundaries,
reported attendance, and references plus novella text from earlier fixture
observations. It does not recursively copy their prior input snapshots. Supplied
attribution, reported attendance and scripted fixture output retain their existing
authority ceilings; inclusion does not authenticate a speaker or verify a claim.

The workflow captures a snapshot in a short unit of work, executes outside the
transaction, then reloads and compares both revision and selected input before
saving through the existing compare-and-swap store. The append changes the storage
revision and fixture history only. Votes, decision receipts, status and the other
histories remain unchanged. A competing write refuses attachment to the changed
session. An exact committed retry returns the retained result even after closure
or removal of runner configuration; conflicting reuse of its key refuses.

Each attempt has a fresh generated directory. The adapter uses the existing named
governing-councils specialization and an explicitly governing-councils spine. It
checks the resolved native executable against its host pin before and after the
run, and performs a native specialization check for each attempt despite the
composition cache. The fixture flag is fixed to true and no provider is supplied.
The script's output is advisory and is not a council vote or action authorization.

The existing session row retains a strict versioned history with command, input
and record hashes; serialized returned DTO metadata; native binary identity;
receipt, disposition and routing terminal; and all six raw artifact byte strings
with their hashes. The API represents raw bytes as base64. The adapter checks
expected owned paths, summary/input equality, receipt artifact hashes, identical
DDC copies, and native receipt recomputation before admission, then rereads the
same files. The separate `open_obligations.jsonl` supplement is bound by the
history record, not by the native receipt ID. Serialized return metadata is not a
claim of raw native-process stdout custody.

Historical reads verify retained hashes and scope without invoking the native
host. These are integrity checks within the trusted database, not signatures or
proof against a complete coordinated rewrite. Old rows with no history column
migrate to NULL/empty history; an entirely removed history is not distinguishable
from such a row. Prior snapshots remain bound to their captured revision and the
immutable session context/motion, not the latest ballots or attendance.
Each snapshot's prior fixture references and novella text must also match the
actual retained prefix, including an empty prefix for the first record.

Limits refuse rather than truncate: 65,536 UTF-8 evidence bytes, 262,144 bytes of
canonical selected input, four MiB of raw result/artifact bytes, and eight fixture
entries per session. There is no reservation or exactly-once execution claim for
uncommitted attempts. Concurrent requests or a failed commit can leave owned
artifacts without a history entry; committed retries do not rerun the fixture.
No browser entry form, live-provider mode or general action workflow is added.

## Targeted verification

The initial public-route control created a real configured SQLite session, then
received HTTP 404 for the authenticated fixture command, exit 1. The integration
file exercised 20 cases: its first run had 19 passes and one test setup failure
(the competing attendance correction omitted its predecessor). After fixing that
setup, the affected concurrency node passed. Thus each of the 20 final cases has
a passing execution; this is not a claim of a final combined 20-pass run.

Two adjacent public-flow/CAS nodes also passed: configured start/reopen/vote/
finalize, and refusal of a stale save over a terminal session. These runs used
Python 3.12.10 and pytest 8.3.5 with `-o addopts= -q` and owned external temporary
directories. Production execution used the existing local native host built for
the input-binding prerequisite, SHA-256
`fa456585069e3866824257b2fb5e332c4985371c576ed7f65793846879467505`.
There are no Rust changes in this slice.

An in-memory mutation removed Woland dissent from the production snapshot
builder. The real native/public execution still ran, but the independent exact
snapshot assertion failed (exit 1). The unmodified node then passed (exit 0).
The production source hash was unchanged across the mutation. Scoped Ruff
F/I/C901 checks passed; the unchanged UOW schema method's inherited complexity
was excluded from C901 and checked for F/I only.

Independent reviewers found that individually valid native records could be
spliced into a contradictory history: a second record still referenced original
first record A after A was replaced by alternative valid record A'. Three actual
native runs reproduced GET accepting the splice (the new regression failed,
exit 1). Prefix validation now compares the receipt/input/record hashes and
novella text against the actual preceding records using canonical bytes.
The new splice node and the directly affected valid two-record public flow both
passed after the repair (two passes, exit 0). GET and exact replay reject the
splice without changing sessions, events or outbox rows. The independent reviewer
rechecked the repair and regression and reported no remaining actionable finding.
No full canonical CI, hosted dispatch or live provider run was performed.
