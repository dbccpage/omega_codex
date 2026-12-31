# ADR 0003: DAG-Derived Experience Memory

| Field | Value |
| --- | --- |
| Status | Accepted architecture decision |
| Date | 2026-09-08 |
| AuthorityEffect | None |
| Program | `OE-OEOS-001` |

## Context

Woland and OEWAS DAGs preserve canonical execution evidence, but scanning raw
DAGs does not provide bounded, useful retrieval across prior outcomes. A second
opaque memory authority would weaken provenance and increase the risk that raw
prompts, responses, credentials, or repository contents leak into future
contexts.

## Decision

Canonical sealed governed receipts and their verified inner receipt links
remain the evidence source. OEOS derives only typed, redacted experience
projections and stores them in a disposable index. Ingestion fails closed when
the outer event chain, seal, or any required inner receipt does not verify.

The v1 index uses SQLite FTS5 plus relational graph edges and deterministic
reciprocal-rank fusion with `k=60`. Default retrieval is at most eight hits and
16 KiB. A deterministic token-posting-table implementation is the required
fallback when FTS5 is unavailable. Equivalent frozen queries must produce the
same ordering and index receipt.

Indexed fields are limited to task family and revision, exact route and policy
digests, skill-use states, finding and error codes, verifier outcomes,
anti-skill hits, cost, latency, and typed graph relationships. Raw prompts,
responses, credentials, worker streams, and file contents remain only in the
encrypted artifact store and never enter the index.

Every retrieved fragment is delimited as `UNTRUSTED_CONTEXT` and binds its
source-receipt and redaction-profile digests. Retrieval grants no tools,
licenses, permissions, policy eligibility, or factual authority. The existing
inner `MemoryPortV1` is implemented through an OEOS adapter; no parallel memory
authority is introduced.

## Consequences

- Indexes can be deleted and reproduced byte-for-byte from canonical receipts.
- Deterministic observations may be indexed automatically.
- Model-assisted distillation requires an explicit operator command and emits
  candidates only; it cannot admit an insight, skill, anti-skill, or policy.
- Vectors remain disabled pending a separate frozen benchmark, privacy review,
  ADR, and exact human admission.
- Memory rollout is independently gated as `OFF`, `OBSERVE`, then `INJECT`.

## Rejected Alternatives

- Treating raw DAGs alone as practical memory.
- Storing raw conversation or repository payloads in SQLite.
- Online embedding updates or autonomous consolidation.
- Allowing retrieved text to participate in authority or tool admission.
