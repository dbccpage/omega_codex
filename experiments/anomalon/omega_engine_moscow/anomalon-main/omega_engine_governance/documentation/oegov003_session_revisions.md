# Council session storage revisions

AuthorityEffect: None.

A detached session snapshot must not overwrite newer ballots, reports or a
terminal result. The council store now compares a snapshot's storage revision
when saving it. This is separate from `AggregateRoot.version`, which remains
the event sequence advanced by `record_event`.

## Persistence contract

`DeliberationSession.storage_revision` is an exact integer. Zero identifies an
unsaved session; persisted revisions begin at one. Existing rows gain revision
one through an additive schema migration, independently of their event version.

`ISessionStore.save(session) -> int` returns the proposed new revision without
mutating the caller's object. Revision zero permits insertion only. A positive
revision permits an update only when the stored session ID and revision match;
the update advances that revision by one. Insert collisions, missing rows for
positive revisions and stale revisions raise `SESSION_REVISION_CONFLICT`.
Invalid types, negative values and exhausted signed SQLite integer revisions
refuse rather than wrapping or coercing a token.

The workflow adopts the returned revision only after its unit of work commits.
Direct store callers must likewise retain the returned value until commit, then
adopt it or reload. Saving the same detached object repeatedly without adopting
its committed revision is a conflict. A return value from `save` alone is not a
commit receipt.

SQLite compares and updates in one statement. Failed comparisons register no
aggregate or outgoing events. A failed write or commit rolls back the row and
revision. Commit-error cleanup uses the existing rollback method to clear queued
unit-of-work buffers, so reusing that unit does not emit events from the failed
transaction. The aggregate retains its own uncommitted events for an explicit
retry; cleanup does not advance its event version or publish a storage revision.

The in-memory adapter compares and replaces its copied snapshot under a lock.
It shares revision/conflict semantics, while retaining its existing immediate
write behavior; it does not gain SQLite transaction rollback.

## Public behavior and scope

Decision responses expose `storage_revision`. Successful persisted commands
advance it once; reads and matching keyed retries retain the stored revision.
Existing HTTP request bodies remain unchanged. Public commands already perform
their read/write sequence inside `BEGIN IMMEDIATE`; the repaired counterexample
is a detached store-port writer attempting to replace a later public result.

The revision protects cooperating storage callers from lost updates. It is not
a signature, authority grant, whole-session seal, API `If-Match` precondition,
or protection against arbitrary SQL or a caller deliberately substituting a
newer revision onto old content. Ballot/grant verification, receipt digests,
attendance predecessor rules and terminal command identity remain independent.

## Targeted evidence

The new store-concurrency integration controls exercise the detached stale-save
counterexample, independent connections, insert/update conflicts, rollback,
event-version separation, migration and adapter parity. Existing attendance
comparisons now require a revision increment while continuing to assert that
the report changes no decision fields. Existing malformed-record fixtures that
seed a new in-memory store explicitly use the unsaved revision for that new
store; ordinary positive-revision writes cannot become inserts.

Executed on 2026-10-11 against base
`29b3070c694f6af3717834bae8d822600398986e`, using Python 3.12.10 and
`py -3.12 -m pytest -o addopts= -q` with external scratch `--basetemp`
directories. All 32 final cases in `test_council_session_store_concurrency.py`
have passing executions: the initial run passed 31; after correcting the legacy
migration fixture and strengthening the stale-write witness, those two cases
passed again. The fixture removes only the generated test-database triggers
that reference the deliberately removed column.

The adjacent run of `test_council_finalization_retries.py` and two named
attendance controls passed 40 cases initially. Its missing-context corruption
fixture still retained a context-bound attendance envelope, so that envelope
correctly refused loading before the intended finalization check. Clearing
`attendance_json` in that deliberate corruption fixture isolated the intended
check; the remaining case then passed. These are passing executions of 41
final cases, not a repeated full batch after the fixture correction.

The pre-fix detached-write counterexample used workflow/API modules loaded from
the exact base through `git show`, with current fixtures and then-unmodified
stores/domain. After real HTTP votes, observations, attendance and resolution,
a stale store save changed the public status from `RESOLVED` to `CONVENED`.
This was an exact-base module control, not an entire detached baseline checkout.
A separate actual SQLite outbox-insert trigger failure reproduced queued-event
leakage on an empty subsequent transaction before commit cleanup was repaired.

An in-memory mutation removed only the SQLite update revision predicate. The
final stale-write control then failed its public-read comparison: ballots,
attendance, observations and decree were overwritten, and the stored revision
regressed from five to two. The expected failing run exited 1 and confirmed
unchanged source bytes (SHA-256
`981ab85d928f657121a4c154030f917c2c26662a08cd805b3601b38f365c5555`).
A fresh normal process passed the same case, exit 0.

Changed Python passed Ruff 0.14.13 `F,I,C901`; the unit-of-work file passed `F,I`
with its unchanged `_apply_schema` complexity of 11 excluded from this slice's
complexity check. Independent Codex backend and full-slice reviews, including
the final test fixture changes, found no actionable issues. No full canonical
CI, hosted check dispatch, native build or provider was used.
