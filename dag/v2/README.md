# Sharded Derivation Graph Store (`dag/v2/`)

This directory holds the sharded, doubly-linked, fail-closed derivation graph store (`schema_version: "2.0.0"`), paired with [`dag/derivation_dag.json`](../derivation_dag.json) (`1.0.0`) and indexed into PostgreSQL under `codex_derivations` and `omega_memory`.

## Naming and Physical Path Custody

- **Conceptual & database name:** Sharded Derivation Graph Store (`codex_derivations` schema in PostgreSQL).
- **Retained filesystem path (`dag/v2/`):** The directory name `dag/v2/` is kept intact on disk because historical `omega_codex.gated_execution_receipt/2` files cryptographically bind `dag/v2/receipts/f2_replay_sources/v{edition}/{family}.json` paths inside `bound_sha256` (checked by [`gated_execution.rs`](../../code/rust/checks/checks_g07/gated_execution.rs), [`git_dag_projection.py`](../../omega_engine_applications/omega_codex_apps/codex_search/atlas/infrastructure/git_dag_projection.py), and [`test_f2_fundamental_calculus.rs`](../../code/rust/checks/checks_g09/tests/test_f2_fundamental_calculus.rs)), alongside 168 repository references.

## Layout

- `manifest.json`: Top-level v2 metadata (`migrated_from_v1_sha256`, `snapshot_seq`, `sharding_spec`, `buckets`, `claim_hygiene_scope`, `review_checkpoints`, `subject_systems_ref`, `counts`).
- `schemas/dag_v2.schema.json`: JSON Schema Draft 2020-12 for `DagNodeV2`, `EdgeTransitionV2`, `EdgeTermsDoc`, `ArtifactLocator` (all 9 variants), `SubjectRef`, `GateReceipt`, `ManifestV2`, and `ProposalV2`.
- `schemas/taxonomy_extension.schema.json`: Schema for multi-domain subject systems and custom domain vocabulary extensions under `dag/taxonomy/`.
- `indexes/`: Migrated `terms_catalog.json`, `lean_inventory.json`, and `source_graphs_tfqm.json`.
- `nodes/<hh>/<node_slug>.json`: One file per node, sharded by `sha256(id)[:2]`.
- `edges/<hh>/<edge_file>.json`: One file per edge transition, sharded by `sha256(edge_id)[:2]` with Windows-safe lowercase filenames (`:` sanitized to `__`).
- `terms_docs/<hh>/<doc_slug>.json`: Standalone `EdgeTermsDoc` evidence records referenced by `edge_terms_docs[]`.
- `proposals/pending/` and `proposals/rejected/`: Staged `QUARANTINED_UNVERIFIED` or rejected proposals.
- `receipts/gates/` and `receipts/migration_v1_to_v2_receipt.json`: Sovereign `GateReceipt` and migration audit receipts.
- Companion Python tooling & tests live under [`anomalon/omega_engine/operations/operations/dag/v2_tools/`](../../anomalon/omega_engine/operations/operations/dag/README.md) (`migrate_v1_to_v2.py`, `repair_evidence_paths.py`, `rebuild_f2_replay_sources.py`, and their test suites).

## Core Invariants

1. **Terms over unattested claims**: Every node declares `holds_on` terms; `OWED` and `IMAGINED` nodes may declare `defines_terms`, while `DERIVED` nodes keep `defines_terms: []`.
2. **Bidirectional edge integrity**: Every `EdgeTransitionV2` (`from_id -> to_id`) is doubly linked via `from_node.outgoing_edge_ids` and `to_node.incoming_edge_ids`. Any mismatch fails closed (`ASYMMETRIC_EDGE_LINK`).
3. **100% edge terms approval**: Deductive transitions (`is_deductive: true`) and transitions into `DERIVED` nodes require at least one `APPROVED` `EdgeTermsDoc` with canonical `doc_sha256` and witness locators. Migrated v1 edges are honestly tagged `LEGACY_UNATTESTED` until attested.
4. **Sovereign Rust fail-closed gate**: Run `cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g03 --bin dag_v2_gate -- verify --root dag/v2 --mode migrated-baseline --json` (or `--mode strict` for promotion checks).
