# Ordered council observation history

AuthorityEffect: None.

The configured-session observation endpoint now preserves the order in which
supplied attributions were recorded. Posting a Woland interjection, a Yeshua
proclamation, then another Woland interjection returns that same sequence after
SQLite is reopened. The existing grouped fields remain available for clients.

This extends [observation retries](oegov003_observation_retries.md) and
[observation continuity](oegov003_observation_continuity.md). It records supplied
content and its persistence order. It does not verify who spoke, attendance,
the wall-clock order of real events, or complete institutional minutes.

## Public flow

`POST /api/councils/meetings/observations` retains its existing operator
authentication, frozen context and optional request ID. The response and
configured-session decision read expose `observation_history`:

- `entries`: contiguous sequence numbers, kind, exact text, normalized detail,
  optional request ID and the existing command digest.
- `unordered`: the historical prefixes of the four grouped attribution lists.

The existing `observations` response contains the complete grouped projection.
The web view renders the ordered entries once, preserving literal text with
`textContent`. Earlier grouped records are labelled as having unknown order.
It continues to state that participation and origin are unverified and that
these attributions are outside the decision receipt.

## Persistence and retries

The existing `observations_json` column stores an `oegov-observations-v3`
envelope. It binds the session and frozen context, grouped records, retry map,
ordered entries, legacy prefix counts and explicit legacy request IDs. There
is no new table or parallel event store.

Each configured-session append uses the existing `BEGIN IMMEDIATE` transaction.
The same write stores the content, order and optional retry binding. A rollback
consumes no durable sequence number. A matching keyed replay appends nothing,
including after a terminal result; a changed keyed command, wrong context or
fresh terminal mutation is refused under the existing rules.

Decoding requires contiguous exact-integer sequence numbers, canonical command
digests, exact grouped projection equality and disjoint coverage of request
IDs. Duplicate JSON keys, gaps, duplicate sequences, boolean counts/sequences,
foreign session/context bindings and inconsistent content refuse loading.
These are structural custody checks on trusted local storage; they are not an
external signature or protection from a coherent rewrite of the entire store.

Version 1 and 2 envelopes still load. Every prior grouped item remains in the
explicit unordered prefix, and prior retry IDs stay opaque legacy IDs. The
upgrade invents neither cross-kind order nor a request-to-item association.
New entries begin at sequence 1 after that legacy boundary. Context-free
historical aggregate writes remain unordered.

The public command path serializes writers through the existing unit of work.
The underlying store still has no general compare-and-swap guarantee for stale
detached writers. This slice does not claim aggregate version enforcement,
decision-receipt coverage, authenticated guest participation, action execution,
agenda amendment or appeal routing.

## Focused controls

`tests/integration/test_council_observation_order.py` exercises the public
mixed-kind sequence and restart against a literal independent command-digest
oracle, no-write retries and refusals, rollback, legacy upgrade and corruption,
and two preinitialized competing transactions. Existing observation continuity
and retry files supply adjacent regression coverage. The browser controls in
`tests/frontend/council_decisions.test.cjs` require exact mixed-kind ordering,
literal rendering, no duplicate grouped display, and explicit legacy uncertainty.

These are local SQLite and browser-renderer controls. No provider, native build,
canonical CI or hosted check dispatch is required for this slice.

Executed on 2026-10-11 against base
`ae2dcff4597796043ff14505205e89741fd404c9`: Python 3.12.10,
`py -3.12 -m pytest` with `-o addopts= -q` and separate external scratch
`--basetemp` directories. The three scoped files were
`test_council_observation_order.py` (27 cases),
`test_council_observation_retries.py` (26), and
`test_council_observation_continuity.py` (27), all under `tests/integration/`.
The initial batch passed 79 and exposed one historical-fixture incompatibility.
After constructing literal v1/v2 envelopes in that fixture file, its 26 cases
passed; unchanged passing files were not rerun. All 80 scoped cases are covered.

`node --test omega_engine_governance/tests/frontend/council_decisions.test.cjs`
passed 21 cases under Node 25.3.0. Changed Python files passed Ruff 0.14.13
`F,I,C901` checks. Independent Codex reviews closed the direct terminal-string
guard regression and the historical-fixture issue without weakening decoding.

Before implementation, the public interleaving control failed because the read
response lacked ordered history, and two browser controls failed on grouped
display. A later in-memory mutation sorted persisted entries by kind and
renumbered them, preserving a structurally valid grouped projection. The public
restart control rejected that changed A/C/B order, exit 1. A fresh unmodified
process passed the same A/B/C control, exit 0. The mutation changed no source
file bytes. No native build, provider or full canonical CI was invoked.
