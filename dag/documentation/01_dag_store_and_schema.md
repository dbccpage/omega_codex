# 01 — The `dag/` Store: v1 Monograph, v2 Sharded Graph, Spine & Terms

- **AuthorityEffect:** None.
- **Primary sources:** [`dag/README.md`](../../dag/README.md), [`dag/v2/README.md`](../../dag/v2/README.md), [`dag/v2/schemas/dag_v2.schema.json`](../../dag/v2/schemas/dag_v2.schema.json), [`dag/v2/manifest.json`](../../dag/v2/manifest.json), [`dag/codex_spine.json`](../../dag/codex_spine.json), [`dag/terms_ledger.md`](../../dag/terms_ledger.md), [`dag/next_owed.md`](../../dag/next_owed.md), [`code/rust/checks/checks_g03/dag_v2/gate.rs`](../../code/rust/checks/checks_g03/dag_v2/gate.rs).

---

## 1. Directory Layout of `dag/`

The [`dag/`](../README.md) tree co-locates the canonical v1 graph monograph, the sharded graph store (`dag/v2/`), the topic derivation dossiers, the subject taxonomy, and machine-generated audit ledgers:

| Path | Role |
|---|---|
| [`dag/derivation_dag.json`](../derivation_dag.json) | Preserved v1 monograph (`schema_version: "1.0.0"`, cleaned via `anomalon/omega_engine/operations/operations/dag/clean_derivation_dag.py`): single JSON holding `nodes`, `edges`, `terms_catalog`, `buckets`, `lean_inventory`, `review_checkpoints`, `claim_hygiene_scope`, and `source_graphs` (`tfqm`). |
| [`dag/v2/`](../v2/README.md) | Sharded Derivation Graph Store (`schema_version: "2.0.0"`, `snapshot_seq: 50`), deterministically derived from v1 + taxonomy via [`migrate_v1_to_v2.py`](../../anomalon/omega_engine/operations/operations/dag/v2_tools/migrate_v1_to_v2.py). Physical directory `dag/v2/` is retained because F2 `gated_execution_receipt/2` files cryptographically bind `dag/v2/receipts/f2_replay_sources/...` digests (`168` repository references). |
| [`dag/derivations/`](02_derivations_and_evidence_custody.md) | `11,416` files across `44` top-level folders, canonical five-field claim sections, Lean/Rust receipts, and `FILE_RECEIPTS.tsv` (indexed into `codex_derivations` in PostgreSQL). |
| [`dag/derivations_pg_catalog_summary.json`](../derivations_pg_catalog_summary.json) | Summary report of the category-theoretic `codex_derivations` PostgreSQL preparation and verification run. |
| [`dag/documentation/dag_clean_audit.json`](dag_clean_audit.json) | Audit record of relocated paths repaired in `dag/derivation_dag.json` (`2,660` path updates, `47` deduped lists, `66` historical/external paths left unchanged). |
| [`dag/taxonomy/`](03_taxonomy_and_subject_classification.md) | Controlled subject crosswalks (`MSC2020`, `PhySH`, `PhilPapers`, plus extension vocabularies), artifact/estate inventories, and statement review ledgers. |
| [`dag/codex_spine.json`](../codex_spine.json) | Main-line ordering across 7 rungs (`R1`–`R7`) and 7 research bands (`B-GEO`–`B-INTAKE`). |
| [`dag/terms_ledger.md`](../terms_ledger.md) | Rust-generated catalog of all `120` `terms_catalog` keys, their `supplies_terms` nodes, holder counts, and retirement fate (`terms_ledger --check`). |
| [`dag/next_owed.md`](../next_owed.md) | Rust-generated open-work readiness queue (`next_owed --check`). |
| [`dag/derivation_layout.tsv`](../derivation_layout.tsv), [`dag/evidence_relocation.md`](../evidence_relocation.md), [`dag/evidence_relocation_inventory.tsv`](../evidence_relocation_inventory.tsv) | Path relocation records binding retired `docs/`, `research/`, `audit/`, and legacy derivation paths to current Git blobs and destinations. |
| [`dag/tripartite_correspondence_audit.json`](../tripartite_correspondence_audit.json) / `.md` | Mechanization/prose/Rust correspondence audit ingested by `GitDagProjection` to resolve native audit `gate_env` requirements and Lean facets. |
| [`dag/test_gap_catalog.json`](../test_gap_catalog.json) / `.md`, [`dag/test_gap_catalog_static.json`](../test_gap_catalog_static.json) | Recorded test-gap census across derivation claims. |
| [`dag/wdp_adversarial_critiques.json`](../wdp_adversarial_critiques.json), [`dag/build_dag_inputs.json`](../build_dag_inputs.json), [`dag/derivations_ir.yaml`](../derivations_ir.yaml) | Adversarial WDP critique records, DAG build inputs, and intermediate YAML representation. |

---

## 2. Coexistence and Sharding Contract (`v1` ↔ `v2`)

Both `dag/derivation_dag.json` (v1) and `dag/v2/` (v2) coexist and must agree at every committed Git revision checked by `GitDagProjection` or `dag_v2_gate`:

- The v2 manifest records the source graph digest in `migrated_from_v1_sha256`, the edition in `snapshot_seq`, and the node, edge, term, and registered Lean inventory totals in `counts`. [Current manifest](../../dag/v2/manifest.json)
- **Sharding spec:** Records are sharded across `256` two-hex directories using `sha256(id)[:2]` (`algorithm: "sha256_prefix"`, `prefix_hex_chars: 2`, `max_stem_chars: 80`, `colon_replacement: "__"` for Windows-safe lowercase filenames):
  - `dag/v2/nodes/<hh>/<node_slug>.json` (e.g., `dag/v2/nodes/b2/der-52.json`)
  - `dag/v2/edges/<hh>/<edge_file>.json` (e.g., `dag/v2/edges/00/edge__der-102__derives__der-704.json`)
  - `dag/v2/terms_docs/<hh>/<doc_slug>.json` (standalone `EdgeTermsDoc` records; currently `0` attached files)
- **Indexes:** [`dag/v2/indexes/`](../../dag/v2/README.md) stores [`terms_catalog.json`](../../dag/v2/indexes/terms_catalog.json), [`lean_inventory.json`](../../dag/v2/indexes/lean_inventory.json), and [`source_graphs_tfqm.json`](../../dag/v2/indexes/source_graphs_tfqm.json).
- **Parity checks enforced on load:** `GitDagProjection` verifies that `manifest.migrated_from_v1_sha256` matches the committed v1 JSON SHA-256, node ID sets match identically between v1 and v2, every `statement`, `holds_on`, and `defines_terms` matches, `sha256(statement)` equals `statement_sha256`, and the `(from_id, kind, to_id)` multiset of v2 edges equals v1 edges.

---

## 3. Data Model (`dag/v2/schemas/dag_v2.schema.json`)

### 3.1 `DagNodeV2`

Every node belongs to one of three epistemic **buckets**:
- **`DERIVED` (`2,096` nodes):** Checked in constructive Lean 4.33.0 (`propext`, `Quot.sound`; zero `sorry`, zero `Classical.choice`, zero Mathlib in `S0_lean_core_host`) and/or Rust check programs. Must declare `defines_terms: []`.
- **`OWED` (`2,696` nodes):** Explicit host substrate terms (`S0`–`S5`), unfreezing mechanism choices (`M1`–`M3`), open or priced proof obligations, and discharged historical obligations retaining their IDs (`OWE-*`). May declare `defines_terms`.
- **`IMAGINED` (`10` nodes):** Planned downstream Cosmos targets (`IMG-01` through `IMG-10`). May declare `defines_terms`.

Current `status_detail` distribution across the `4,802` nodes (`schema` also allows `QUARANTINED_CANDIDATE` for staged proposals):

| `bucket` | `status_detail` | Count |
|---|---|---:|
| `DERIVED` | `LEAN4_VERIFIED` | `987` |
| `DERIVED` | `LEAN4_AND_RUST_VERIFIED` | `963` |
| `DERIVED` | `RUST_VERIFIED` | `118` |
| `DERIVED` | `DERIVED_CONDITIONALLY` | `24` |
| `DERIVED` | `LEAN4_VERIFIED_WITH_RUST_ARTIFACT_CHECKS` | `4` |
| `OWED` | `OPEN_PROOF_OBLIGATION` | `1,352` |
| `OWED` | `DISCHARGED_PROOF_OBLIGATION` | `1,279` |
| `OWED` | `PRICED_PROOF_OBLIGATION` | `21` |
| `OWED` | `ARCHIVED_UNREPLAYED_PAPER` | `19` |
| `OWED` | `SUPPLIED_HOST_TERMS` | `17` |
| `OWED` | `UNRECONSTRUCTED_EMPIRICAL_WORKFLOW` | `7` |
| `OWED` | `UNFREEZING_CHOICE` | `1` |
| `IMAGINED` | `PLANNED_STAGE` | `10` |

Additional node fields:
- **`gate_status`:** `APPROVED` (`998`), `LEGACY_UNATTESTED` (`2,377`), `OWED` (`1,427`), plus schema-allowed `NEEDS_RE_REVIEW`, `BLOCKED`, and `QUARANTINED_UNVERIFIED`.
- **`claim_alignment`:** Optional alignment record `{status: MATCHED | MISMATCH | STALE | UNREVIEWED, reviewed?, note?}`.
- **`discrepancy_record` / `evidence_class` / `price_evidence` / `related_results` / `legacy_source_record`:** Optional structured provenance fields.
- **`subjects` and `taxonomy_review`:** Array of `SubjectRef` entries and statement-hash-bound classification review metadata.
- **`outgoing_edge_ids` and `incoming_edge_ids`:** Required bidirectional edge-ID arrays that must match the edges stored under `dag/v2/edges/`.

### 3.2 `EdgeTransitionV2` and `EdgeTermsDoc`

Edges have canonical IDs of the form `EDGE::<from_id>::<kind>::<to_id>` and carry `is_deductive`, `premise_group_ids`, `terms_applied`, `edge_terms_docs`, `gate_status`, `gate_receipt_sha256`, `note`, and `note_sha256`.

| `kind` | `is_deductive` | Count | Semantics |
|---|---:|---:|---|
| `supplies_terms` | `true` | `4,982` | Supplies a required term listed in `to.holds_on` from a node defining it (`from.defines_terms` / `terms_catalog`). |
| `extends_to` | `true` | `1,971` | Extends an existing result or construction to a downstream claim. |
| `derives` | `true` | `1,441` | Direct derivational step from `from_id` to `to_id`. |
| `discharges` | `true` | `0` | Schema-supported explicit obligation discharge transition (note: node-level `discharged_by` links exist in v1/PostgreSQL even where v2 edge records use `derives`/`extends_to`). |
| `motivates_bridge` | `false` | `2,837` | Non-deductive motivation/context bridge; excluded from deductive acyclicity checks and stored in `omega_memory.motivation_links`. |

**Honest baseline note:** At `HEAD`, all `11,231` edges have `gate_status: "LEGACY_UNATTESTED"` and `terms_docs: 0`. In `strict` gate mode, every deductive edge (`is_deductive: true`) and every edge entering a `DERIVED` node requires at least one `APPROVED` `EdgeTermsDoc` with canonical `doc_sha256` and witness locators.

### 3.3 Federated `ArtifactLocator` Variants (All 9)

Each node's `artifacts[]` array (and each `EdgeTermsDoc.witness_locators[]`) uses a discriminated union over 9 locator types:

| `kind` | Required Fields | Role |
|---|---|---|
| `local_disk` | `role`, `path` (+ optional `line_start`, `line_end`, `content_sha256`, `symbol`, `note`) | Repository-relative files (derivation Markdown, docs, receipts). |
| `git_blob` | `role`, `repo`, `commit_sha`, `path` (+ optional `git_blob_sha`, line span, `symbol`) | Commit-pinned source pointers. |
| `lean_decl` | `role`, `module`, `file`, `theorems` (+ optional `receipt_path`, `allowed_axioms`, `source_sha256`) | Constructive Lean 4.33.0 modules and declaration lists. |
| `rust_check` | `role`, `crate`, `target` (+ optional `test_name`, `file`, `receipt_path`, `bound_sha256`) | Registered Cargo targets, test names, and gated execution receipts. |
| `vector_store` | `role`, `provider`, `store_id`, `file_id` (+ optional `chunk_id`, `embedding_text_sha256`) | External vector store (e.g., OpenAI vector store) chunk references. |
| `postgres_pgvector` | `role`, `dsn_alias`, `schema`, `table`, `primary_key` (+ optional `snapshot_revision`) | Row-level PostgreSQL + pgvector bindings. |
| `graph_db` | `role`, `engine`, `node_uri` (+ optional `query`) | Graph database node handles. |
| `object_storage` | `role`, `provider`, `bucket`, `storage_key`, `content_sha256` (+ optional `byte_size`) | Content-addressed object storage (S3/R2/CAS) blobs. |
| `external_uri` | `role`, `scheme` (`zenodo`\|`arxiv`\|`doi`\|`url`), `uri`, `identifier` (+ optional `cached_cas_sha256`, `triage_disposition`) | External citations and archives. |

### 3.4 `ProposalV2` and `GateReceipt`

- **`ProposalV2`:** Staged candidate updates live under `dag/v2/proposals/pending/` (currently [`caw-point-source-kernel-review.json`](../../dag/v2/proposals/pending/caw-point-source-kernel-review.json) with `gate_status: "QUARANTINED_UNVERIFIED"`) and `dag/v2/proposals/rejected/`. Every proposal carries `snapshot_revision`, which `verify_proposal` checks against `manifest.snapshot_seq` (`OPTIMISTIC_CONCURRENCY_MISMATCH` if stale).
- **`GateReceipt`:** Schema `omega_codex.dag_v2_gate_receipt/1` records `target_id`, `target_kind` (`node`, `edge`, `subgraph`, `proposal`), `status` (`PASS`, `BLOCKED`, `QUARANTINED`), `mode` (`strict`, `migrated-baseline`), `checks[]`, `receipt_sha256`, and `evaluated_at_utc`.

---

## 4. Spine, Terms Ledger & Open Queue

### 4.1 `dag/codex_spine.json`

Organizes claims into two complementary coordinates without altering dependency edges:
- **7 Main-Line Rungs (`R1`–`R7`):** `R1` Floor, `R2` Distinction, `R3` Succession, `R4` Information, `R5` Presentation, `R6` Identity of presentations, `R7` Own language (`476` main-line nodes reported in `terms_ledger.md`).
- **7 Side Bands (`B-GEO`–`B-INTAKE`):** `B-GEO` Obstruction geometry, `B-PHYS` Physics and quantum comparisons, `B-GOV` Authority and receipts, `B-AUDIT` Replay, ledgers and syntheses, `B-EXT` Outside models and analysis, `B-BRANCH` Roads tried and not needed, `B-INTAKE` Recovered claims awaiting registration.

### 4.2 `dag/terms_ledger.md` & `dag/next_owed.md`

Generated deterministically from `dag/derivation_dag.json` and `dag/codex_spine.json` by Rust binaries in `checks_g03`:
- **`terms_ledger.md`:** Catalogs all `120` keys in `terms_catalog` (`94 OPEN`, `26` retired). Notable high-fanout suppliers include `S0_lean_core_host` (`OWE-01`, `2,231` holding nodes) and `recovered_claim_intake_2026_11_16` (`2,401` holders). A supplier node can be `DISCHARGED_PROOF_OBLIGATION` while its term still has `Fate: OPEN` until a dedicated retirement receipt lands.
- **`next_owed.md`:** Lists the `1,352` open obligations (`1,069` ready now—every incoming `derives`, `extends_to`, and `motivates_bridge` parent is `DERIVED`—`0` second wave, `283` blocked).

---

## 5. Sovereign Rust Gate (`dag_v2_gate`) & Python Tooling

The compiled fail-closed gate lives in [`code/rust/checks/checks_g03/bin/dag_v2_gate.rs`](../../code/rust/checks/checks_g03/bin/dag_v2_gate.rs) and [`code/rust/checks/checks_g03/dag_v2/gate.rs`](../../code/rust/checks/checks_g03/dag_v2/gate.rs). It evaluates 9 checks on every store, node, edge, or proposal:

| # | `GateCheckId` | What It Enforces |
|---:|---|---|
| 1 | `SCHEMA_VALID` | Valid `DagNodeV2` / `EdgeTransitionV2` / `ManifestV2` schemas, hex64 hashes, allowed `status_detail` values. |
| 2 | `BIDIRECTIONAL_LINK_INTACT` | `from_node.outgoing_edge_ids` and `to_node.incoming_edge_ids` match `dag/v2/edges/` symmetrically (`ASYMMETRIC_EDGE_LINK` on mismatch). |
| 3 | `ACYCLIC_DEDUCTIVE` | No cycle among deductive edges (`is_deductive: true`). |
| 4 | `TERMS_SUPPLIED` | Route-aware supply check (`terms_supply.rs`): every term in `holds_on` has an active `supplies_terms` edge from a supplier defining that term. |
| 5 | `EDGE_DOCS_COMPLETE` | In `strict` mode, requires ≥ 1 `APPROVED` `EdgeTermsDoc` with matching `doc_sha256` on deductive / `DERIVED`-entering edges; permitted as `LEGACY_UNATTESTED` warnings in `migrated-baseline` mode. |
| 6 | `LOCATOR_HASH_VALID` | Verifies bound `local_disk` / `rust_check` / locator SHA-256 digests against disk. |
| 7 | `LEAN_AXIOM_AND_RECEIPT_VALID` | Verifies Lean receipts, declared theorem coverage, and allowed axioms (`propext`, `Quot.sound` only). |
| 8 | `RUST_RECEIPT_VALID` | Verifies registered Rust check paths and gated execution receipts (`--run-checks` / `--fail-on-skips` re-executes Cargo targets). |
| 9 | `TAXONOMY_REVIEW_CURRENT` | Verifies node `subjects` and `taxonomy_review.reviewed_statement_sha256` match current statement text and registered subject systems. |

Companion Python tooling in [`anomalon/omega_engine/operations/operations/dag/v2_tools/`](../../anomalon/omega_engine/operations/operations/dag/README.md):
- [`migrate_v1_to_v2.py`](../../anomalon/omega_engine/operations/operations/dag/v2_tools/migrate_v1_to_v2.py): Deterministic v1 + taxonomy → sharded v2 generator (emitting `migration_v1_to_v2_receipt.json`).
- [`repair_evidence_paths.py`](../../anomalon/omega_engine/operations/operations/dag/v2_tools/repair_evidence_paths.py): Reconciles relocated Rust/Lean artifact locators using a bounded recovery journal (`.dag-repair-local/evidence-path-repair`) and verifies recorded prior/new byte digests.
- [`rebuild_f2_replay_sources.py`](../../anomalon/omega_engine/operations/operations/dag/v2_tools/rebuild_f2_replay_sources.py): Generates versioned F2 replay source manifests (`dag/v2/receipts/f2_replay_sources/`) from preserved canonical source manifests.

---

## Representation Limits (RN-023, governing note, 2026-12-25)

The DAG is a theorem-and-obligation dependency graph. It is an adequate representation of *what is claimed, on what terms, and what remains owed* — it is **not**, by itself, an adequate representation of the research that produced those claims. The full audit is [07 — RN-023 / RN-024 Audit](07_rn023_rn024_audit_2026-12-25.md); the operative facts, recomputed at main `72cce7d4`:

- **Scope restrictions are represented completely:** `holds_on` is a non-empty term list on 4,802 / 4,802 nodes (v1 and v2).
- **Coarse evidence class is represented completely:** `status_detail` on all 4,802 nodes; `gate_status` additionally on all 4,802 v2 nodes (absent from the v1 JSON).
- **Counterexamples are represented partially:** canonical `countermodel:` / `obstructs:` prose in derivation dossiers, and v2 `claim_role` (`countermodel` 308, `impossibility` 75) — but **no edge kind expresses refutation** in either store (all 11,231 edges are `supplies_terms` / `motivates_bridge` / `extends_to` / `derives`), and v1 carries no countermodel label.
- **Failed arguments are not represented:** no bucket, status, role, or edge kind records an attempted-and-failed argument; 0 nodes. A failed argument that produced no theorem, countermodel, or obligation leaves no trace in the graph.
- **Fine provenance is capability without population:** `discrepancy_record` 1 node, `evidence_class` 8, `claim_alignment` 11, `related_results` 1, `price_evidence` 21, `legacy_source_record` 0 (v1) / 366 (v2), `claim_type` 173 of 4,802.

Registered open gaps (no schema change is made by this note): **DAG-GAP-RN023-01** no typed negative edge; **DAG-GAP-RN023-02** no failed-argument record; **DAG-GAP-RN023-03** optional provenance fields unpopulated; **DAG-GAP-RN023-04** v1/v2 representation skew. Readers and tooling must not treat absence from the graph as absence from the research: failed arguments, counterexamples, and scope restrictions may be essential future receipts, and where they survive today is `dag/derivations/` prose, outside the graph's query surface.
