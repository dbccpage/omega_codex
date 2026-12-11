# OEGOV003: keyed finalization retries

AuthorityEffect: None.

An operator can include `request_id` in the existing finalization body:
`{"motion_text": "the exact motion", "request_id": "finalize-1"}`.
The first successful terminal write binds that ID to a versioned digest of the
session ID, frozen context, exact motion digest, and request ID. A supported
proposal resolved by the existing audit, or vetoed by that audit, is saved with
its request metadata in the same transaction.

After an uncertain response or restart, the same ID and motion recover the
recorded outcome. A resolved replay returns the existing decision view. A vetoed
replay returns the existing `BLACKROD_VETO` refusal. Neither reruns ballot-grant
authentication or the audit, rewrites the row, nor adds an event or outbox entry.
Operator HTTP authentication still runs on every request.

An identical key with different text returns `FINALIZATION_REQUEST_CONFLICT`.
The incoming digest is computed from the supplied text, not copied from the
frozen context. A different key, an omitted key, or a historical terminal without
a saved key returns `SESSION_CLOSED`. Existing unkeyed behavior is unchanged.
An existing terminal cannot be assigned a key retroactively. Vote or motion
refusals before terminalization do not consume a key; this caches terminal
results, not every failed attempt.

Historical replay does not renew authorization. An expired or revoked seat grant
does not erase a previously recorded result; a new consumer must use
[proposal verification](oegov003_proposal_verification.md), which rechecks the
current grants. The first finalization still validates all ballots, derives
support, and runs the existing audit before committing its result.

## Storage and scope

The additive nullable `finalization_request_json` column has a strict
`oegov-finalization-request-v1` envelope. Absent historical metadata stays null.
Malformed fields, duplicate JSON keys, bad digests, nonterminal records,
unsupported outcomes, missing veto reasons, inconsistent decrees, and request
metadata transplanted to a different session/context refuse validation. Metadata
is checked on SQLite load/save and in the workflow, including in-memory stores.
The metadata does not change the existing decision receipt format.

The existing workflow write transaction serializes competing finalizations.
Its inherited SQLite schema-initialization contention can still return storage
unavailable before the command is processed. Retrying the same terminal command
recovers its result once storage is available. Direct stale repository writes,
mixed-version writers, storage-writer forgery, and lost metadata after external
deletion are outside this guarantee. Stop old writers before upgrading.

This advances terminal custody under OEGOV003 and the council lifecycle/parity
epic. It does not establish ordered meeting minutes, native admission, real
enforcement, distributed consensus, or complete either epic.

## Targeted local evidence

Python 3.12.10 ran `py -3.12 -m pytest -o addopts= -q` against
`tests/integration/test_council_finalization_retries.py`,
`tests/integration/test_council_decision_http.py`, and
`tests/integration/test_council_deliberation_blackrod_workflow.py` under this
subsystem, with a writable external `--basetemp`: 140 passed, exit 0.
The 39 retry cases include real audit vetoes, reopen, current-grant refusal,
atomic rollback after a SQL write, exact row/event/outbox preservation, strict
metadata decoding, scope transplants, additive migration, and two concurrent
commands after serialized schema initialization.

Independent reviews found and repaired legacy closed-session error precedence,
contradictory resolved/veto metadata, and raw string statuses accepted by an
in-memory terminal replay. Regression controls cover all three.

A temporary in-memory bypass of the incoming-command comparison caused both
selected conflict controls to fail (pytest exit 1). A fresh unmodified process
passed both (exit 0). No source bytes were changed by the mutation.
Changed-file F/I lint and C901 pass, excluding the independently established
pre-existing UOW schema-initialization C901 finding from the C901 selection.
Diff checks pass. Full canonical CI, hosted checks, and live providers were not run.
