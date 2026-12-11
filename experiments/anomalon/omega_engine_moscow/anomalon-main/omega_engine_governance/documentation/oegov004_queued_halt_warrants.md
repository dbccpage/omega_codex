# OEGOV004: scoped queued halt with retained intent and readback

AuthorityEffect: None.

Base: `5db747e8d66c5e8c35759feb0086c0e6c3ff7e95`.

The callable `QueuedHaltWorkflow.execute` accepts a signed one-task request under
a host-configured delegation. The host supplies both the OEOS service and the
independent reader for its owning task database, plus the existing governance
database. There is no new HTTP route or deployed grant. An admitted human
delegation source must still be configured before enabling a live caller.

The immutable mandate binds a principal, task ID, queued version, envelope
digest, repository, submitted head, policy digest, human delegation reference,
validity interval and revocation generation. Its only action is
`CANCEL_QUEUED_TASK`. The request binds that complete mandate digest, its own
request and incident IDs, target, evidence digest, expiry and HMAC signature.
The retained request digest includes the signature. Keys stay in trusted host
configuration. HMAC establishes possession of that configured key; the host is
responsible for mapping the key to a human delegation and protecting the stores.

The workflow first authenticates a new request and reads the real queued task.
It commits an immutable intent in `queued_halt_incidents`, inside the existing
governance SQLite unit of work, before trying the OEOS guard added in PR #757.
Only the call that creates the intent may dispatch. The authorizer rechecks the
same mandate immediately before dispatch and holds its lock through the short
synchronous cancellation call. Revocation winning that lock prevents dispatch;
a cancellation already holding it may commit first. This is a single-process
ordering guarantee. Restart must restore the host's revocation state, and
multiple authorizer processes require a shared authority mechanism.

The returned cancellation value never determines the incident result. A new
connection to the configured OEOS store loads and validates the task history.
`OBSERVED_APPLIED` requires the same immutable target, original event-prefix tip,
and exact request-bound `QUEUED -> CANCELLED` event. Its canonical event digest
is recomputed at the governance boundary. Later same-state operator outcomes
can extend that history without invalidating the original cancellation.

`REQUESTED` means retained intent. A known authorization refusal before dispatch
is `REFUSED` while the incident is still requested. Dispatch exceptions establish
neither failure nor success; absent or mismatched readback remains `UNKNOWN`.
Matching readback can confirm an effect even when dispatch raised after commit.
An interrupted request is reconciled through readback only. Even an intent
committed just before a crash that prevented dispatch is never automatically
sent again. A fresh authorized request is necessary for a new attempt. Changed
request bytes under the same ID, or another request using an existing incident
ID, refuse. Final records are immutable; an unknown incident may later become
observed only through matching readback. Concurrent identical calls have one
creator and cannot overwrite a final observed result with a stale unknown one.

The table preserves canonical signed request, nonsecret mandate and original
before observation. It retains the latest readback and residual, rather than an
unbounded history of repeated polling. SQLite triggers prohibit intent changes,
deletion and modification of a final result. Loaded records validate canonical
bytes, target binding and the observed-effect predicate. This is local custody,
not a signature against a database owner able to replace the whole database.

The two stores do not share a transaction. The observed claim is a queued
scheduler transition, not running-process termination or validation of the
current live Git head. Existing broad OEOS cancellation remains a separate host
interface. There is no running-process containment, quarantine, four-lock action,
global stop or council-derived authorization. Cancelled tasks remain terminal;
human-controlled recovery requires a new task.

## Targeted verification

The initial public workflow import failed because the new use-case package was
absent (Python 3.12.10 / pytest 8.3.5, exit 1). The final targeted integration
file passed all 46 cases, exit 0:

```text
py -3.12 -m pytest omega_engine_governance/tests/integration/test_blackrod_queued_halt.py -q -o addopts= --basetemp C:/Users/a343o/AppData/Local/Temp/oegov-queued-halt-complete-20261011 --tb=short
```

Positive controls use two real temporary SQLite databases, an independently
computed HMAC and evidence digests, reopened task history, and unchanged rows
for a second queued task. Other controls cover malformed or unadmitted authority,
expiry/revocation/generation, task/repository/head/policy transplant, changed
request bytes, reuse of an incident ID, SQL reservation failure, startup races,
same-key concurrent creators, interruption before and after effect, unavailable
or wrong-task readback, later operator outcomes and corruption of retained bytes.
The normal SQL trigger refusal and a corruption injected after explicitly
dropping that trigger in an owned fixture are separate controls.

The first concurrent request run exposed an inherited schema-initialization
deadlock: the totality-fence SAVEPOINT read before upgrading to a write lock.
The existing UOW now acquires `BEGIN IMMEDIATE` before fence installation when
no transaction is active. The normal public concurrency case passed after that
repair; no test-only UOW bypass was used. Three named existing initialization,
legacy migration and rollback controls also passed, exit 0:

```text
py -3.12 -m pytest omega_engine_governance/tests/unit/test_sqlite_governance_unit_of_work.py::test_uow_initialization_and_schema_creation omega_engine_governance/tests/unit/test_sqlite_governance_unit_of_work.py::test_uow_migrates_the_legacy_governance_schema omega_engine_governance/tests/unit/test_sqlite_governance_unit_of_work.py::test_uow_rollback_on_exception -q -o addopts= --basetemp C:/Users/a343o/AppData/Local/Temp/oegov-halt-uow-adjacent-20261011
```

Review repairs bind a selected final event to its observed chain tip/state and
recheck a retained same-key request when another caller completes during
preparation. The latter covers the target already becoming cancelled, authority
being revoked and readback becoming unavailable. Those retries return retained
history without a second effect.

Two in-memory production mutations each failed their named control, exit 1:

```text
py -3.12 C:/Users/a343o/.codex/visualizations/2026/10/11/01a12870-b97e-7013-bcc7-bfc551d77299/queued-halt-mutations.py transition
py -3.12 C:/Users/a343o/.codex/visualizations/2026/10/11/01a12870-b97e-7013-bcc7-bfc551d77299/queued-halt-mutations.py signature
```

Skipping the actual OEOS queued transition left the public incident `UNKNOWN`,
defeating the positive observed-effect oracle. Bypassing the actual HMAC mismatch
branch reached the forbidden control-dispatch sentinel for a bad signature.
Fresh runs of both exact nodes then passed, exit 0, with `py -3.12 -m pytest`,
`-q -o addopts=` and basetemp `oegov-queued-halt-mutation-recovery-20261011` under
the same external temporary root. Production SHA-256 remained
`8369fc1a320b3e1d0b753a81d2898292d2e68158f2fb917d60c9118db84e22bc` for the
OEOS service and
`25f126632e39735ebac0222d4a9c2efb9f30dfe201bfafc8f64e292168eadd7f` for the
host authorizer.

Scoped Ruff `F,I,C901` checks (complexity maximum 10) passed for the new modules
and tests; the existing UOW passed `F,I` checks. Its preexisting schema method
is outside the complexity check. `git diff --check` passed. A Codex reviewer
independently inspected the entire slice; the warrant/authorizer author also
reviewed the other production and test changes. Their source findings were
addressed. No full canonical CI, hosted dispatch or paid provider run.
