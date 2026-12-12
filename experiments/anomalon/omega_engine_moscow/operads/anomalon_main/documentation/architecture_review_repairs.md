# Architecture review repair compatibility

Catalog compilation now compares the observed estate version within the SQLite
transaction even when the caller does not specify an expected version. A
concurrent update returns `CONCURRENCY_CONFLICT`; callers may retry by compiling
again against the new version. Catalog storage v2 retains source operands,
leaf nodes, residual spans, root operation and capability slices, and binds the
complete stored snapshot through a versioned storage digest
(`oewas.catalog-storage-snapshot.v2`) without changing the published
`catalog_digest` profile (`oewas.catalog_digest.v2`). If a stored v2 snapshot's
source fields are modified or its storage digest does not match, reloaded
documents report `source_content_complete=False` and `VerifyCatalogHandler`
reports `Catalog storage snapshot digest mismatch`. Older catalog
rows remain readable, and their documents have `source_content_complete=False`:
the omitted historical source content cannot be recovered from those rows.

New manifest signatures use the `HMAC-SHA256/v2` encoding. It binds all envelope
metadata using a versioned canonical JSON object. Existing `HMAC-SHA256`
signatures are accepted only when the verifier explicitly sets
`allow_legacy=True`; their original delimiter-based encoding does not bind all
metadata unambiguously. This compatibility option does not upgrade old signatures.

`RecordTraceUseCase` now requires an explicit diagnostic storage adapter. DDC
reports use a separate registered, journaled operation lifecycle with stable
locks and validated mirrors. See [the trace persistence contract](trace_persistence_contract.md)
for process-crash recovery, operation-ID lookup, explicit initialization/adoption,
repair boundaries and platform validation. Diagnostic arrays use
`diagnostic_trace.json` and reject the reserved report/sidecar namespace.
