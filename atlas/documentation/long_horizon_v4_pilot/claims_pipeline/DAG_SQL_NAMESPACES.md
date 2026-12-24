# DAG + SQL namespace audit — claims pipeline denominators

Date: 2026-12-24 (America/New_York). Read-only throughout; nothing pushed, no DB writes.

## Provenance / evidence classes

- **Live DB (recomputed):** tunnel already listening on `127.0.0.1:15432` (not restarted);
  `arlo_ro` / `omega_codex`, PostgreSQL 19.0 (x86_64-windows), session `readonly=True`,
  SELECT only via `/tmp/pgvenv` psycopg2. All counts below marked DB are exact `count(*)`
  unless labelled estimate/manifest.
- **Git (recomputed, sequential throttled):** GitHub connector `call-read-tool`, 2.5 s spacing,
  10 calls, no 429: `list_commits` main×1, `dag/`, `dag/v2/`, `dag/v2/schemas/`,
  `dag/v2/indexes/`, `dag/v2/manifest.json`, `dag/v2/schemas/dag_v2.schema.json`,
  `dag/documentation/01_dag_store_and_schema.md`, `dag/derivations_pg_catalog_summary.json`,
  `dag/taxonomy/summary.json`. Main head at fetch: `abd3e1832081ea790b022d5b080ca07a5a802384`
  ("housecleaning (#1589)", 2026-12-24T10:41:39Z). `dag/` blob SHAs identical to the earlier
  m0 snapshot in `~/workspace/long_horizon_v4/work_m0/raw/` (e.g. manifest
  `7c719d659660…`, v1 `71ffef8d54c4…`), so git-side denominators did not move between snapshots.
- **Supplied (task statement, then verified):** nodes 4802, edges 11231,
  `claim_versions` 29×4802, `gate_receipts` 0, edges `LEGACY_UNATTESTED` — all confirmed
  exactly below, with two refinements (node gate_status is *not* uniformly legacy; studio
  edge table holds 11233 rows of which 11231 current).

## 1. Denominators (the numbers every downstream claim must divide by)

| Quantity | Value | Source |
|---|---:|---|
| DAG nodes | **4,802** | manifest `counts.nodes`; DB all three schemas |
| DAG edges (current) | **11,231** | manifest `counts.edges`; DB all three schemas |
| Buckets | DERIVED 2,096 / OWED 2,696 / IMAGINED 10 | manifest `buckets`; DB `dag_claim_object.bucket_code` |
| Terms catalog | 120 | manifest; DB `term_versions` latest = 120 |
| Lean inventory (manifest claim) | 969 modules / 23,668 theorems | manifest `counts` — **not recomputed here** |
| `omega_memory.snapshots` | 29 rows, seq 1…40 with gaps, latest seq 40 | DB |
| Latest omega snapshot | `27fd981d06bc7ea03b2a2c638846dbaf33e18a87`, 2026-12-07 23:08 -05:00, `total_cards` 4802 | DB |
| `omega_memory.claim_versions` | **139,258 = 29 × 4,802**; 4,802 distinct `claim_id`, 29 distinct `claim_version`, every version exactly 4,802 rows | DB |
| `omega_memory.edge_transitions` | 314,468 = 28 × 11,231; 11,233 distinct `edge_id` over history, 28 snapshot revisions (first snapshot has claims, no edges) | DB |
| `omega_memory.gate_receipts` | **0** | DB exact; also 0 in every `git_dag_sync_manifests.counts` |
| `codex_studio.dag_node` / `dag_edge` | 4,802 nodes; 11,233 edge rows, **11,231 `is_current`**, 2 rev_seqs | DB |
| `codex_studio.snapshot_rev` | 9 rows, rev_seq ∈ {1,2,5,7,10,11,12,13,18}, max 18 | DB |
| `codex_studio.receipt` (partitioned) | **0** rows | DB exact |
| `codex_derivations.dag_claim_object` / `dag_morphism` | 4,802 / 11,231 | DB; matches `derivations_pg_catalog_summary.json` |
| `codex_derivations.derivation_object` | 11,416 objects (11,296 text bodies + 120 binary meta; 63,123 sections) | DB exact for objects; summary file agrees |
| `derivation_claim_morphism` | 10,854 | DB |

Cross-schema identity (exact joins, latest omega snapshot vs studio current vs derivations):

- Node ID sets are **identical**: |omega ∩ studio| = |omega ∩ deriv| = |studio ∩ deriv| =
  4,802; symmetric differences 0.
- Edge triples `(from, to, kind)` are **identical**: all pairwise joins = 11,231,
  `omega EXCEPT studio` = 0.
- Latest-snapshot satellite counts match the sync manifest `counts` exactly:
  claim_subjects 11,102; evidence_links 4,930; verification_runs 2,191;
  inference_steps 6,680; claim_sections 4,930; dag_receipt_refs 1,191.
  (`git_dag_sync_manifests`: 28 rows, projection `omega_codex.direct_git_dag/1`,
  latest `studio_rev_seq` 18 — consistent with studio max rev_seq 18.)

**Temporal fence:** DB latest snapshot is 2026-12-07; git manifest `snapshot_seq` is **51**
(doc01 says 50 — stale by one). DB therefore lags git by ~17 days / several snapshot
editions. Node/edge totals agree anyway; finer distributions drift (see §5). Any claim
joining DB rows to current git files must state which side's edition it uses.

## 2. Node ID namespaces

Prefix = `split_part(id,'-',1)`. There are exactly **four** node namespaces; **`ANA-*` does
not occur** in the DAG at all (0 rows in studio `dag_node`, 0 in omega `claim_id`/`code`) —
ANA is the atlas-paper namespace, not a DAG node namespace. Do not use ANA as a DAG
denominator or join key.

| Prefix | Count | Bucket (perfectly correlated) | Numeric suffix range | Distinct suffixes |
|---|---:|---|---|---:|
| `OWE-` | 2,696 | OWED (all) | 1…11,005 | 2,696 |
| `DER-` | 1,923 | DERIVED (all) | 1…44,992 | 1,923 |
| `TFQ-` | 173 | DERIVED (all) | 3…1,027 | 173 |
| `IMG-` | 10 | IMAGINED (all) | 1…10 | 10 |

- All 4,802 IDs match both the v2 schema `NodeId` pattern `^[A-Z][A-Z0-9_]*-[A-Za-z0-9_-]+$`
  and the stricter observed form `^(DER|OWE|TFQ|IMG)-[0-9]+$`. Suffixes are sparse
  (DER reaches 44992 with only 1,923 nodes) — suffix magnitude is **not** a count or order.
- Prefix ⇒ bucket is a function (OWE→OWED, DER/TFQ→DERIVED, IMG→IMAGINED), so bucket and
  prefix denominators are interchangeable only via this table, not 1:1 (DERIVED = DER+TFQ).
- DB check constraint is looser than the schema: studio `dag_node_dag_id_check` allows
  `^[A-Za-z0-9][A-Za-z0-9._:-]{1,127}$` (no `..`); derivations
  `dag_claim_object_claim_id_check` allows `^[A-Z]+-[A-Za-z0-9._-]+$`. Neither enforces the
  four-prefix set — that invariant is empirical, not DB-enforced.

### The second namespace: `code`

Every node also carries a `code` (omega `claim_versions.code`, studio `node_code.node_code`,
v2 `DagNodeV2.code`): 4,802 distinct codes, **never equal to the node ID** (0/4,802), with
**283 distinct code prefixes**. This is a topic/intake namespace, not an epistemic one.
Top code prefixes (latest snapshot = studio current, identical distribution):

`INTAKE` 2,845 · `CW` 154 · `PGW` 142 · `LGGR` 124 · `FINITE` 120 · `WDP` 115 · `A4` 99 ·
`SNF` 91 · `QUEUE` 89 · `H3` 80 · `READY` 75 · `RECOVERED` 49 · `COMP` 45 · `SHORTLIST` 42 ·
`L57` 38 · `GRADE` 30 · `GRADE1` 26 · `A1` 25 · `PHASE` 23 · `SOURCE` 20 · `BOOKED` 19 ·
`G2` 19 · `HYPOTHESIS` 19, then a long tail (≥100 prefixes with ≤2 nodes; full census in
session output, not reproduced). Note `OWE` as a *code* prefix is only 4 nodes — code-prefix
and ID-prefix must never be conflated. `INTAKE` 2,845 ≈ the recovered-intake band; it is
not the OWED denominator (2,696).

### Status / gate distributions (DB, latest omega snapshot)

`bucket × effective_status × gate_status`: OWED/OPEN/OWED 1,352;
OWED/DISCHARGED/LEGACY_UNATTESTED 1,279; DERIVED/ESTABLISHED/LEGACY_UNATTESTED 1,062;
DERIVED/ESTABLISHED/APPROVED 981; DERIVED/ESTABLISHED/NEEDS_RE_REVIEW 29;
OWED/QUARANTINED_UNVERIFIED/OWED 26; DERIVED/DERIVED_CONDITIONALLY/LEGACY_UNATTESTED 24;
OWED/PRICED_OPEN/OWED 21; OWED/SUPPLIED_TERMS/OWED 18; IMAGINED/IMAGINED/OWED 10.

By prefix × gate: DER = APPROVED 981 / LEGACY 913 / NEEDS_RE_REVIEW 29;
TFQ = LEGACY 173 (all); OWE = OWED 1,417 / LEGACY 1,279; IMG = OWED 10.
So **nodes are not uniformly `LEGACY_UNATTESTED`** (2,365/4,802 legacy; 981 approved) —
that uniformity holds only for edges. With `gate_receipts` = 0, the 981 APPROVED node
gate_statuses have no gate-receipt rows behind them in omega_memory; approval provenance
must come from elsewhere (v2 node files / receipts dir — not enumerated here).

`status_detail` (derivations, current): OPEN_PROOF_OBLIGATION 1,352;
DISCHARGED_PROOF_OBLIGATION 1,279; LEAN4_VERIFIED 988; LEAN4_AND_RUST_VERIFIED 962;
RUST_VERIFIED 118; DERIVED_CONDITIONALLY 24; PRICED_PROOF_OBLIGATION 21;
ARCHIVED_UNREPLAYED_PAPER 19; SUPPLIED_HOST_TERMS 17; PLANNED_STAGE 10;
UNRECONSTRUCTED_EMPIRICAL_WORKFLOW 7; LEAN4_VERIFIED_WITH_RUST_ARTIFACT_CHECKS 4;
UNFREEZING_CHOICE 1. (Schema also allows QUARANTINED_CANDIDATE; 0 present.)

### Edges

Kinds (all three schemas agree): `supplies_terms` 4,982 (deductive), `motivates_bridge`
2,837 (non-deductive), `extends_to` 1,971 (deductive), `derives` 1,441 (deductive);
schema-allowed `discharges` = **0**. Deductive total 8,394; non-deductive 2,837.
All 11,231 latest omega edges: `gate_status = LEGACY_UNATTESTED`, `edge_id` of form
`EDGE::<from>::<kind>::<to>` (11,231/11,231). Largest prefix flows: OWE→OWE
supplies_terms 2,613; DER→OWE motivates_bridge 2,306; OWE→DER supplies_terms 2,192;
DER→OWE extends_to 1,451; DER→DER derives 1,190; OWE→TFQ supplies_terms 173 (= every TFQ
node has exactly one such incoming edge in aggregate count). Full 24-cell prefix×kind
matrix was computed; only cells ≥1,000 listed here.

## 3. JSON DAG structure in `dag/` (git, main `abd3e183`)

`dag/` top level: 24 entries (19 files, 5 dirs: `derivations/`, `documentation/`,
`taxonomy/`, `v2/`, + files). Load-bearing JSON:

| Path | Size | Role |
|---|---:|---|
| `dag/derivation_dag.json` | 16,933,634 B, blob `71ffef8d54c4` | v1 monograph, `schema_version "1.0.0"` |
| `dag/v2/manifest.json` | 28,979 B, blob `7c719d659660` | v2 manifest, `schema_version "2.0.0"`, `snapshot_seq` 51 |
| `dag/v2/schemas/dag_v2.schema.json` | 20,674 B, blob `ac04a5c380eb` | JSON Schema draft 2020-12 |
| `dag/v2/schemas/taxonomy_extension.schema.json` | 2,907 B | subject-vocabulary extensions |
| `dag/v2/indexes/terms_catalog.json` | 5,546 B | 120 terms |
| `dag/v2/indexes/lean_inventory.json` | 330,994 B | Lean modules/theorems |
| `dag/v2/indexes/source_graphs_tfqm.json` | 5,676,834 B | TFQM source graphs |
| `dag/codex_spine.json` | 111,256 B | rungs R1–R7 / bands |
| `dag/build_dag_inputs.json` | 176,399 B | build inputs |
| `dag/derivations_pg_catalog_summary.json` | 14,512 B | PG catalog run summary (rev `00edc34c…`) |
| `dag/taxonomy/summary.json` | 1,352 B | canonical_nodes 4802, canonical_edges 11231 |
| also | | `derivations_ir.yaml` 2.0 MB, `test_gap_catalog.json` 10.1 MB, `tripartite_correspondence_audit.json` 12.2 MB, `wdp_adversarial_critiques.json` 1.8 MB, layout/relocation TSVs |

`dag/v2/` has exactly 8 entries: `README.md`, `manifest.json`, and dirs `edges/`,
`indexes/`, `nodes/`, `proposals/`, `receipts/`, `schemas/`. **Fence:** v2 README also
describes `terms_docs/<hh>/…`, which is **absent** from the directory listing (consistent
with `counts.terms_docs = 0` and `edge_terms_docs = 0` in sync manifests). Contents of
`nodes/`, `edges/`, `proposals/`, `receipts/` were not enumerated (sharded; 4,802 + 11,231
files by construction, not counted file-by-file here).

### v1 (`derivation_dag.json`)

Not parsed directly (16.9 MB single file; no ranged fetch via connector). Per
`dag/documentation/01_dag_store_and_schema.md` §1 (supplied-by-repo, not recomputed):
single JSON with top keys `nodes`, `edges`, `terms_catalog`, `buckets`, `lean_inventory`,
`review_checkpoints`, `claim_hygiene_scope`, `source_graphs` (tfqm). Manifest
`migrated_from_v1_sha256 = df37b5010f45…` equals taxonomy summary `dag_sha256_lf` — the
v1↔v2 binding hash. Parity contract (doc01 §2, repo-asserted): node ID sets identical
v1↔v2; `statement`/`holds_on`/`defines_terms` match; `sha256(statement) =
statement_sha256`; `(from_id, kind, to_id)` multiset equal. These were **not** re-verified
against the v1 bytes in this audit.

### v2 manifest keys

`buckets` {DERIVED/OWED/IMAGINED: count+definition}, `claim_hygiene_scope`
{does_not_support, narrowest_defensible_claim, next_test_needed, supports}, `counts`
{edges 11231, lean_modules 969, lean_theorems 23668, nodes 4802, terms_catalog 120,
terms_docs 0}, `description`, `lean_inventory_ref`, `migrated_from_v1_sha256`,
`review_checkpoints` (4), `schema_version "2.0.0"`, `sharding_spec`
{algorithm sha256_prefix, prefix_hex_chars 2, max_stem_chars 80, colon_replacement "__"},
`snapshot_seq` 51, `source_graphs_ref`, `subject_systems_ref`, `terms_catalog_ref`,
`title`, `vocabulary_extensions_dir`. Sharding: `nodes/<hh>/<slug>.json`,
`edges/<hh>/<file>.json` by `sha256(id)[:2]`, `:`→`__`, lowercase filenames.

### v2 schema (`dag_v2.schema.json`, `$defs`, all `additionalProperties: false`)

Top-level `oneOf`: DagNodeV2, EdgeTransitionV2, EdgeTermsDoc, GateReceipt, ManifestV2,
ProposalV2. Plus SubjectRef, TaxonomyReview, ArtifactLocator (9 variants: local_disk,
git_blob, lean_decl, rust_check, vector_store, postgres_pgvector, graph_db,
object_storage, external_uri), GateCheck, Hex64, Identifier, NodeId.

- **DagNodeV2** required (17): `schema_version` (const 2.0.0), `id`, `code`, `title`,
  `statement`, `statement_sha256`, `bucket` ∈ {DERIVED, OWED, IMAGINED}, `status_detail`
  (14-value enum incl. QUARANTINED_CANDIDATE), `layer`, `holds_on`, `defines_terms`,
  `subjects`, `outgoing_edge_ids`, `incoming_edge_ids`, `artifacts`, `revision`,
  `gate_status` ∈ {APPROVED, LEGACY_UNATTESTED, OWED, BLOCKED, QUARANTINED_UNVERIFIED,
  NEEDS_RE_REVIEW}. Optional (10): `research_map_refs`, `claim_role`, `price_evidence`,
  `claim_alignment`, `evidence_class`, `discrepancy_record`, `related_results`,
  `legacy_source_record`, `taxonomy_review`, `gate_receipt_sha256`.
- **EdgeTransitionV2** required (10): `schema_version`, `edge_id`
  (pattern `^EDGE::.+::(derives|supplies_terms|extends_to|discharges|motivates_bridge)::.+$`),
  `from_id`, `to_id`, `kind` (5-value enum), `is_deductive`, `terms_applied`,
  `edge_terms_docs`, `gate_status` ∈ {APPROVED, LEGACY_UNATTESTED, BLOCKED,
  QUARANTINED_UNVERIFIED}, `note`. Optional: `premise_group_ids`, `gate_receipt_sha256`,
  `note_sha256`.
- **EdgeTermsDoc** required: `doc_id`, `title`, `rule_ids`, `terms_applied`, `rationale`,
  `countermodels_and_excluded_scope`, `witness_locators`, `approval_status` ∈ {APPROVED,
  PENDING, REJECTED, LEGACY_UNATTESTED}, `doc_sha256`. Count in store: 0.
- **GateReceipt** required: `schema_version` (const `omega_codex.dag_v2_gate_receipt/1`),
  `target_id`, `target_kind` ∈ {node, edge, subgraph, proposal}, `status` ∈ {PASS,
  BLOCKED, QUARANTINED}, `checks`, `receipt_sha256`, `evaluated_at_utc`. DB counterpart
  rows: 0.
- **ProposalV2** required: `schema_version`, `proposal_id`, `snapshot_revision`,
  `target_kind`, `gate_status`, `nodes`, `edges`.
- **SubjectRef** required: `system`, `code`; optional `key`, `label`, `role`
  ∈ {primary, secondary}, `statement_sha256`, `review_slug`.

## 4. SQL mapping (live DB)

Schemas present: `codex_derivations` (15 base tables), `codex_studio` (42 relations =
36 base incl. partitioned `receipt` + 5 partitions, 6 views), `omega_memory` (23 base
tables), plus `codex_search`, `eschaton_lean` (9), `omega_library` (10), `public`
(out of scope here). **Exactly one cross-schema FK exists** among the three in-scope
schemas: `omega_memory.git_dag_sync_manifests.studio_rev_seq →
codex_studio.snapshot_rev(rev_seq)`. Every other cross-schema join is by ID-value
convention (`claim_id` = `dag_id`), verified exact in §1 but not FK-enforced.

### omega_memory — snapshot-versioned claim store (PK always includes the version)

- `snapshots(snapshot_revision PK, declared_input_scope, total_cards, total_sections,
  total_chunks, is_published, created_at, snapshot_seq)` — 29 rows; `claim_version` and
  `snapshot_revision` are the same domain (git commit SHAs).
- `claim_versions(claim_id, claim_version) PK`, FK `claim_version → snapshots`;
  41 columns: `code, title, layer, bucket, status_detail, effective_status,
  tripartite_classification, human_reviewed, human_review_record, verification_types[],
  evidence_state jsonb, statement, holds_on[], defines_terms[], discharged_by[],
  lean_module, lean_file, lean_theorems[], lean_receipt, rust_checks[], doc_refs[],
  receipt_binding_scope, counterexamples[], primary_subject_key/code, claim_role,
  descriptive_slug, subject_taxonomy jsonb, content_sha256, fts_doc, embedding_model,
  embedding halfvec, outgoing_edge_ids[], incoming_edge_ids[],
  gate_status DEFAULT 'LEGACY_UNATTESTED', statement_sha256, node_revision,
  packet_context jsonb, card_json jsonb`. This is the DagNodeV2 projection plus
  retrieval/embedding fields; `card_json` presumably carries the verbatim card (not
  inspected row-wise).
- `edge_transitions(edge_id, snapshot_revision) PK`, FKs `(from_id, snapshot_revision)` and
  `(to_id, snapshot_revision)` → `claim_versions(claim_id, claim_version)`;
  columns `kind, is_deductive, premise_group_ids[], terms_applied[],
  gate_status DEFAULT 'LEGACY_UNATTESTED', gate_receipt_sha256, note, note_sha256`.
  EdgeTermsDoc linkage is *not* a column here — separate `edge_terms_docs(doc_id, edge_id,
  snapshot_revision) PK` (0 rows by sync-manifest counts).
- `gate_receipts(snapshot_revision, target_kind, target_id) PK`, FK → snapshots;
  `schema_version, status, mode, checks jsonb, receipt_sha256, evaluated_at_utc`. **0 rows.**
- Satellites, all version-keyed: `claim_subjects(claim_id, claim_version, subject_role,
  subject_key) PK` (11,102/latest; subject systems: ACM_CCS, ATLA, IEEE, MeSH, MSC2020,
  PhilPapers, PhySH), `claim_version_terms(…, term_id, term_version, term_role) PK`,
  `term_versions(term_id, term_version) PK` (120/latest), `evidence_links(evidence_id,
  claim_version) PK` (4,930/latest), `verification_runs(run_id, claim_version) PK`
  (2,191/latest), `inference_steps(step_id, conclusion_version) PK` (6,680/latest) +
  `step_premises(step_id, conclusion_version, premise_claim_id, premise_version, edge_kind)
  PK`, `motivation_links(from…, to…, link_kind) PK`, `claim_sections(snapshot_revision,
  section_id) PK` (4,930/latest), `dag_receipt_refs(snapshot_revision, source_path) PK`
  (1,191/latest) → `dag_receipt_blobs(content_sha256) PK`,
  `artifact_locators(snapshot_revision, target_kind, target_id, locator_ordinal) PK`,
  `retrieval_chunks(snapshot_revision, chunk_id) PK`,
  `git_dag_sync_manifests(snapshot_revision) PK` (28 rows; the git↔DB binding record:
  `projection_version, input_sha256, projection_sha256, database_sha256, studio_rev_seq,
  studio_sha256, counts jsonb, recorded_at`).
- Constraint census: 23 PK, 25 FK, 2 unique, 10 check. No check constraint restricts
  `claim_id` prefix, `bucket`, or `gate_status` values in omega_memory (defaults only) —
  enums live in the JSON schema / writer, not the DB.

### codex_studio — temporal (valid_during) node store

- `dag_node(dag_id PK, created_at)` — identity table only; all attributes are temporal
  satellites keyed by surrogate `id PK` + `dag_id FK → dag_node` + `rev_seq FK →
  snapshot_rev` + `valid_during tstzrange` + `is_current`: `node_code, node_title,
  node_statement, node_bucket, node_stage, node_status_detail, node_presence,
  node_readiness, node_source_bucket, node_source_layer, node_embedding, node_term_link,
  node_obligation, artifact, proof_anchor, term_definer`. Uniqueness of the current row is
  enforced by 18 GiST **exclusion constraints** (`EXCLUDE USING gist (dag_id WITH =,
  valid_during WITH &&)`, edge variant on `(parent, child, edge_kind)`), not by partial
  unique indexes. Empirically: current `node_code` 4,802 rows / 4,802 distinct dag_id;
  current `dag_edge` triples 11,231/11,231 distinct.
- `dag_edge(id PK, parent_dag_id FK, child_dag_id FK, edge_kind FK → edge_kind_catalog,
  rev_seq FK, valid_during, is_current)`, check `parent <> child`. Note direction naming:
  parent/child here = from/to in omega/v2 (triple join in §1 confirms orientation).
- `snapshot_rev(rev_seq PK, rev_sha256, parent_rev_seq, recorded_at)` — 9 rows, parent
  chain 18←13←12←11←10←7←5←2←1←0; rev_seq values are editions, not a dense sequence.
- `receipt(receipt_id, verified_at) PK` partitioned by month (2026_10…2027_01 + default),
  FKs to `dag_node`, `tool_kind_catalog`, `receipt_status_catalog`; columns
  `artifact_id, dag_id, tool_kind, status_code, verified_closure_sha256, toolchain_sha256,
  command_line, exit_code, verified_at`. **0 rows** — studio receipts are as empty as
  omega gate_receipts.
- Current-row satellite denominators: presence/stage/bucket/code/statement each 4,802;
  `node_obligation` current 1,409; `artifact` 15,133; `proof_anchor` current 32,285.
  Stage distribution (current): x02_open_obligations 2,857; s05_information 869;
  s06_geometry_metric 228; s09_finite_physics_quantum 188; s08_gauge_symmetry 182;
  s07_dynamics_action 170; s04_stabilization 152; x03_counters 71; s02_distinction 39;
  s01_floor 22; s11_cosmos_horizon 10; s03_operations 8; s10_relativity_causal 6.
  Studio `bucket_code` is a *different* namespace from epistemic bucket:
  C1 1,954 / D1 1,373 / B1 1,279 / C2 118 / D2 36 / B2 24 / A3 17 / A2 1 — do not join it
  to DERIVED/OWED/IMAGINED by name.
- `layer` (omega/derivations, 17 values, identical distributions): 6_OWED_BRIDGES 2,857
  (= studio x02 count), 5_INTERNAL_METATHEORY 801, 4_LOCAL_GLOBAL_AND_L1_GEOMETRY 228,
  6_WDP_CANONICAL_CHAPTER 188, 3_FINITE_OBSTRUCTION_AND_GAUGE 182,
  6_WDP_CANONICAL_REPLAY_AND_BRIDGE 170, 3_POST_SEAL_SEPARATION_AND_RETENTION 152,
  9_INFORMATION_EVALUATOR_DEFECTS 71, 9_COMPUTATION_AND_COMPLEXITY 68,
  1_PRE_SEAL_MARK_AND_TORSOR 38, 1_MINIMAL_CHAIN_CORE 16, 7_IMAGINED_COSMOS_EXTENSION 10,
  2_SEAL_AND_ZERO_EQUIVALENCE 7, 0_HOST_AND_ADMISSIONS 6, 8_ONE_WAY_OF_SEEING_SEAM 6,
  2_SYMMETRY_QUOTIENT_AND_LOGIC 1, 2_MINIMAL_CHAIN_CORE 1.

### codex_derivations — current-state claim + file catalog (no versioning)

- `dag_claim_object(claim_id PK, bucket_code CHECK ∈ {DERIVED,OWED,IMAGINED},
  status_detail, layer_code, title, statement, statement_sha256 CHECK hex64, fts_doc)` —
  the only table of the three that CHECK-enforces the bucket enum.
- `dag_morphism(morphism_id PK, source_claim_id FK, target_claim_id FK, morphism_kind FK →
  morphism_kind_catalog, is_deductive, edge_note)`, UNIQUE `(source, kind, target)`,
  check source ≠ target.
- `derivation_object(object_id uuid PK, canonical_code UNIQUE, rel_path UNIQUE,
  normalized_slug, file_extension, category_code FK, artifact_type_code FK,
  naming_status_code FK, content_sha256, byte_size, ingested_revision, ingested_at)`
  11,416 rows; `derivation_text_body(object_id PK/FK)`, `derivation_section(section_id PK,
  UNIQUE(object_id, section_ordinal))` 63,123, `derivation_binary_meta(object_id PK)`,
  `derivation_claim_morphism(object_id, claim_id, morphism_kind) PK` 10,854 — the
  file↔claim bridge; `object_relocation_morphism(old_rel_path PK)` 1,308.
- No snapshot/revision column on claim tables: this schema is a current-state projection;
  history lives only in omega_memory (snapshot versions) and codex_studio (valid_during).

## 5. Fences / discrepancies found

1. **DB lags git.** Latest omega snapshot 2026-12-07 (seq 40, studio rev 18) vs git
   manifest `snapshot_seq` 51 at main `abd3e183` (2026-12-24). Totals (4802/11231) agree;
   distributions drift: doc01 gate_status APPROVED 998 / LEGACY 2,377 / OWED 1,427 (sums
   4,802, no NEEDS_RE_REVIEW) vs DB 981 / 2,365 / 1,427 / NEEDS_RE_REVIEW 29;
   doc01 LEAN4_VERIFIED 987 + LEAN4_AND_RUST 963 vs DB 988 + 962 (net same 1,950).
   Neither side is "wrong" — they are different editions; cite edition with every count.
2. **`dag/README.md` counts are stale** vs manifest/DB (DERIVED 2,095 = 1,922 DER + 173 TFQ,
   OWED 2,691, 1,348 open) — superseded by manifest 2,096/2,696/1,352. Doc01
   `snapshot_seq: 50` vs manifest 51. Manifest `supports` text says 23,661 Lean theorems
   vs `counts.lean_theorems` 23,668 — internal inconsistency, unresolved here.
3. **Approval without receipts:** 981 nodes APPROVED (DB) / 998 (doc01) while
   `omega_memory.gate_receipts` = 0, `codex_studio.receipt` = 0, `edge_terms_docs` = 0,
   `terms_docs` = 0, and all 11,231 edges LEGACY_UNATTESTED. Node approval provenance is
   not in either DB receipt table; do not cite DB as its authority.
4. **Enums mostly unenforced in DB:** only derivations CHECKs bucket + ID/hex patterns;
   omega/studio rely on writer + JSON schema. Prefix set {DER,OWE,TFQ,IMG}, gate_status
   and status_detail domains are empirical in DB.
5. **Not verified here:** v1 monograph bytes/parity (doc-asserted only); per-file census of
   `dag/v2/nodes|edges|proposals|receipts`; Lean inventory 969/23,668; `card_json` /
   `packet_context` contents; acyclicity; statement-hash recomputation. Denominators
   above do not establish any node's mathematical status — bucket/gate are recorded
   classifications, and `LEGACY_UNATTESTED` edges carry no EdgeTermsDoc attestation.
6. **Name collisions to avoid:** studio `bucket_code` (A2…D2) ≠ epistemic bucket;
   `code` prefix ≠ ID prefix; `claim_version` = `snapshot_revision` (git SHA), while
   `node_revision` (int) and studio `rev_seq` and manifest `snapshot_seq` are three other
   edition counters — never join on bare integers across them. The one sanctioned
   cross-schema FK is `git_dag_sync_manifests.studio_rev_seq → snapshot_rev.rev_seq`.
