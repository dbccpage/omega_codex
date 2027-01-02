# WDP shared reference code

This application-owned package preserves the finite algorithms consumed by the PFP abstention governor and the independent controls used by the WDP product tests. Import modules through `omega_engine_applications.wdp_products.reference`; no paper directory or `sys.path` modification is needed.

The operational kernel and P1 certificate checker retain their existing Rust owner. Reference implementations do not replace an unavailable native check. Products P2 through P5 retain their withdrawn status.

`source_provenance.json` binds every preserved source to its original Git commit, path, and SHA-256 hash and records the relocated bytes. `source_excerpts.md` retains the historical product identifiers, headings, and label definitions used by the contract tests. It is an excerpt, not the removed manuscript. Stored execution records are historical fixtures, not new execution receipts.

The two source packages used by the research workbench live under `omega_engine_research_papers/infrastructure/workbench/reference_sources`. The prime algorithm's obstruction analysis now delegates its functional valuations to Rust. Its provenance entry preserves the original `source_sha256`, binds the current bytes with `sha256`, and describes that adaptation. Original manifests and claim maps remain historical records. Native binaries are discovered through the existing explicit environment settings and Rust workspace paths; missing binaries still refuse.
