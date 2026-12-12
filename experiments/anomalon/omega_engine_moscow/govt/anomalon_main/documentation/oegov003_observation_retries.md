# OEGOV003: durable observation request IDs

AuthorityEffect: None.

Observation POST now accepts an optional `request_id` so an operator can safely
retry the same logical write after an uncertain response. This uses the existing
session aggregate, SQLite transaction and observation envelope; it adds no
dispatch, retry service or database.

## Request behavior

Send the existing kind-specific body with an identifier, for example:

```json
{
  "kind": "woland_interjection",
  "context_digest": "<64-character context digest from GET>",
  "text": "The operator-supplied objection.",
  "request_id": "observation-0001"
}
```

Use the same ID and content for retries and a new ID for a new logical write.
The ID follows the existing strict domain identifier rules (1–256 characters),
and its uniqueness scope is one session. Both path and query-selector routes use
the same behavior and still require the operator credential before body parsing
or storage access.

Inside the existing write transaction, the workflow loads the session, verifies
its decision context and validates the complete command. It then checks the
stored request map:

- An unseen ID on an active configured session appends the observation and saves
  the ID/digest in the same session write.
- An existing ID with the same normalized command returns the **current** session
  view without saving or changing row timestamps, including after resolve/veto.
  It does not replay the original HTTP response or change a terminal decision.
- An existing ID with different kind, exact text or effective detail returns
  `OBSERVATION_REQUEST_CONFLICT` (409), without mutation. A mismatched context
  still returns `OBSERVATION_CONTEXT_MISMATCH` before the lookup.
- New writes to terminal sessions refuse. Missing or null `request_id` preserves
  the prior append-on-each-accepted-call behavior.

The command digest binds a version tag, session ID, context digest, kind, exact
text and effective detail. It preserves text whitespace. Omitted Woland notes
normalize to the empty string; omitted postcard coordinates normalize to
`Compute Boundary`. Explicit empty postcard coordinates remain different.
Kind-specific forbidden fields and malformed commands refuse even on a retry.
Authentication is checked again on every HTTP request.

## Persistence and limits

`oegov-observations-v2` stores the request digest map with the observation lists in
the existing `observations_json` column. Keys must be valid identifiers and values
must be lowercase SHA-256 digests. Missing/malformed v2 maps refuse with
`INVALID_STORED_OBSERVATIONS`. V1 envelopes and legacy NULL still load with an
empty map, preserving records without inventing historical request IDs. Saving a
session writes v2; older v1-only code cannot read upgraded envelopes.

The map is retained for the session lifetime. It is outside the decision receipt,
not exposed as a separate public history, and relies on trusted storage. It does
not detect deliberate ledger erasure or authenticate the attributed speaker. An
old unkeyed write cannot be retrospectively deduplicated by assigning it an ID.

This slice covers observation commands only. Vote/finalization request IDs,
outbox delivery, provider dispatch, a unified ordered journal, public configured
session creation and native authority remain separate work. Existing SQLite
schema-initialization contention may still yield 503; this change does not add
automatic retries. Direct store callers retain their existing stale-write limits.

## Targeted validation

Base: `c1964010689b0d396ec6392325bd2fe0b26d97d4` (merged PR #721).
The baseline HTTP regression failed with 422 because `request_id` was not yet
accepted. Focused controls exercise SQLite reopen, terminal replays, changed
content, default normalization, session scoping, no-ID compatibility, rollback,
v1 migration, malformed maps, authentication and two simultaneous transactions.
The concurrency controls serialize existing schema initialization before racing
workflow transactions; they do not claim contention-free concurrent HTTP setup.
Only targeted local checks are used; no full canonical CI or provider run.

Results: 26 retry tests, 27 observation-continuity tests, 37 HTTP tests and 7
SQLite repository tests passed in two-file batches, along with changed-file
lint/diff checks. Temporarily disabling the production replay lookup made the
reopen regression fail with a duplicated observation; exact-byte restoration
returned the same control to green. Two independent Codex reviewers found no
actionable issues. One independently checked terminal replay in a fresh Python
process and recomputed the stored command digest. These are scoped checks, not
deployment or complete institutional-memory evidence.
