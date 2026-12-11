# OEGOV003: persisted recorded observations

AuthorityEffect: None.

The existing session aggregate contains four observation lists, but SQLite used
to omit all of them. This slice preserves those fields across save/reopen and
exposes operator-authorized recording and retrieval through the existing decision
API. It is a bounded continuity repair, not the complete OEGOV003 event journal.

## Public recording boundary

Use the trusted `DecisionApiConfig` and operator credential described in
[the decision HTTP notes](oegov003_decision_http.md). POST to
`/api/councils/meetings/observations?session_id={encoded_id}` or the equivalent
`/api/councils/meetings/{id}/observations` path. The query form preserves domain
IDs that HTTP clients normalize in paths. GET the decision first to obtain its
frozen `context_digest`.

Every body requires `kind`, `context_digest` and an explicit `text` string:

| Kind | Additional accepted fields | Existing aggregate field |
| --- | --- | --- |
| `woland_interjection` | `satire_notes`, default empty string | `woland_interjections` |
| `yeshua_proclamation` | None | `yeshua_proclamations` |
| `divine_revelation` | None | `divine_revelations` |
| `anomalon_postcard` | `coordinates`, default `Compute Boundary` | `anomalon_postcards` |

For example:

```json
{
  "kind": "woland_interjection",
  "context_digest": "<64-character context digest from GET>",
  "text": "The minority objection supplied by the operator.",
  "satire_notes": "A recorded critique of the proposal."
}
```

Text must contain non-whitespace content and is limited to 65,536 characters;
optional notes/coordinates are limited to 8,192 characters. Unknown fields,
wrong-kind fields, caller-supplied speaker/emitter/authority labels and non-string
text are refused. Divine attribution requires explicit supplied text; this route
never invokes the aggregate's generated default message.

The operator token grants recording access, not authentication of the named
fictional speaker. These are **recorded attributions with unverified origin and
participation**. No provider is called, no attendance/quorum witness is created,
and the text does not become a vote or authority grant.

The workflow checks active session state and matching decision context within
the same SQLite transaction before invoking the existing aggregate method and
saving. Advisory sessions, changed context and terminal sessions refuse before
mutation. A storage failure rolls back the append. Success returns the updated
decision view. Requests without IDs append on each accepted call. The follow-up
[observation retry slice](oegov003_observation_retries.md) adds optional durable
request IDs for safe retries; prior unkeyed writes cannot be retrospectively
deduplicated.

## Storage, retrieval and evidence limits

The additive nullable `council_sessions.observations_json` column contains a
versioned envelope bound to session ID and decision-context digest. It preserves
the exact four existing list shapes and their individual order. Missing legacy
storage becomes four empty lists; text discarded by earlier versions cannot be
recovered. Malformed present envelopes, invalid attribution labels and wrong
session/context bindings raise `INVALID_STORED_OBSERVATIONS` rather than silently
clearing the data. Invalid in-memory shapes refuse saving.

The existing store remains trusted. `NULL` is the legacy sentinel, so erasing an
envelope cannot be distinguished from old absent storage. This is not a
tamper-evident journal, and direct store calls still have their existing stale
write limitations. The API's append operation reads and saves under the existing
write transaction; no new database or concurrency framework is introduced.
Concurrent requests can receive 503 during existing SQLite schema-initialization
lock contention; this also affects decision GET and is not repaired here.

Decision GET and `/decisions.html` display the observations grouped by kind using
literal text rendering. There is no invented ordering between kinds. Context,
ballots, vote outcome and the decision receipt remain unchanged by recorded
observations. **The existing decision receipt does not cover these records.**
Historical attributions may have been recorded through other aggregate callers;
the HTTP response does not invent their provenance.

Public configured-session creation, durable agenda/attendance, a unified ordered
event journal, action/appeal continuity, provider integration, observation signing
and native consumer authority remain outside this slice.

## Targeted validation

Base: `7868541fd901c68b1234fbc342ae8f8c54d55a06` (merged PR #719).
The baseline production round-trip test wrote all four observation fields, closed
SQLite and reopened it; the test failed because every restored list was empty.
The same test now verifies the exact supplied text and per-kind order.

Passed in targeted batches: 27 observation tests, 37 existing HTTP tests, 13
existing repository/aggregate tests, and 7 browser-script tests. The cases cover
the real API/store path, all four kinds, SQLite reopen, legacy migration,
malformed stored envelopes, authentication, context/terminal/advisory refusals,
injected rollback, unchanged decision receipts and literal browser rendering.
App reconstruction and connection reopening are tested; process restart and
deployment are not claimed. No full canonical CI, hosted CI or live provider
execution is part of this validation.

A temporary production serializer mutation omitted `divine_revelations` while
retaining the other three fields. The same reopen control failed on that exact
missing list; restoring the source bytes returned it to green. Python 3.12 was
used with separate writable test directories. Changed-file lint, JavaScript
syntax checks and diff checks are also scoped to this slice.
