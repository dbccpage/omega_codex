# Omega Codex Derivation DAG v2 (`dag/v2/`)

This directory holds the sharded, doubly-linked, fail-closed Derivation DAG v2 store (`schema_version: "2.0.0"`), coexisting alongside the preserved v1 monograph file `dag/derivation_dag.json` (`1.0.0`).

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
- Companion Python tooling & tests live under [`operations/dag/v2_tools/`](../../operations/dag/README.md) (`migrate_v1_to_v2.py`, `repair_evidence_paths.py`, `rebuild_f2_replay_sources.py`, and their test suites).

## Core Invariants

1. **Terms over unattested claims**: Every node declares `holds_on` terms; `OWED` and `IMAGINED` nodes may declare `defines_terms`, while `DERIVED` nodes keep `defines_terms: []`.
2. **Bidirectional edge integrity**: Every `EdgeTransitionV2` (`from_id -> to_id`) is doubly linked via `from_node.outgoing_edge_ids` and `to_node.incoming_edge_ids`. Any mismatch fails closed (`ASYMMETRIC_EDGE_LINK`).
3. **100% edge terms approval**: Deductive transitions (`is_deductive: true`) and transitions into `DERIVED` nodes require at least one `APPROVED` `EdgeTermsDoc` with canonical `doc_sha256` and witness locators. Migrated v1 edges are honestly tagged `LEGACY_UNATTESTED` until attested.
4. **Sovereign Rust fail-closed gate**: Run `cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g03 --bin dag_v2_gate -- verify --root dag/v2 --mode migrated-baseline --json` (or `--mode strict` for promotion checks).
