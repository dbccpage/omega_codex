# 04 — Top-Level `atlas/` Artifacts, Provenance & Static Reader Integration

- **AuthorityEffect:** None.
- **Primary sources:** [`atlas/README.md`](../../atlas/README.md), [`atlas/PROVENANCE.json`](../../atlas/PROVENANCE.json), [`atlas/external_lean_sources.md`](../../atlas/external_lean_sources.md), [`apps/codex_search/atlas/domain/services/dag_v2_reader.py`](../../apps/codex_search/atlas/domain/services/dag_v2_reader.py), [`apps/codex_search/atlas/build_reader_site.py`](../../apps/codex_search/atlas/build_reader_site.py), [`apps/codex_search/atlas/pilot_manifests/pilot_current_manifest.json`](../../apps/codex_search/atlas/pilot_manifests/pilot_current_manifest.json).

---

## 1. Scope Boundary: The 25 Top-Level `atlas/` Files vs. `atlas/archive/`

`atlas/` divides cleanly into two zones:
1. **The 25 immediate regular files directly under `atlas/`** (`2 HTML`, `4 SVG`, `3 PDF`, `8 TSV`, `6 Markdown`, `1 JSON`, `1 YAML`): These are active preservation and indexing inputs enforced by `ATLAS_25_MANIFEST` and `VerifyAtlas25CustodyUseCase`, protected by `-text -whitespace` in `.gitattributes`, and ingested into `codex_studio.atlas_document` on every DAG sync.
2. **`atlas/archive/` (explicitly excluded from this guide and active DAG sync):** Historical copied monographs, source papers, LGGR volumes, and older TFQM/Genesis study folders (`archive/000_genesis/`, `archive/004_...`, `archive/005_...`, `archive/006_...`, `archive/007_...`, `archive/finite_quantum_mechanics/`, etc.). Files inside `atlas/archive/` carry only their source wording and confer no DAG status.

Historical editions of the top-level wall/map artifacts (such as the earlier 4,769-node / 11,088-edge wall snapshot) retain their original counts and bytes; regenerated views are published as distinct editions rather than silently overwriting historical originals.

---

## 2. Complete Inventory of the 25 Top-Level `atlas/` Files

### 2.1 Overview Walls, Printable Posters & Interactive Maps (`2 HTML`, `4 SVG`, `3 PDF`)

| File | Format | Purpose |
|---|---|---|
| [`reconstruction_wall.svg`](../../atlas/reconstruction_wall.svg) & [`reconstruction_wall.pdf`](../../atlas/reconstruction_wall.pdf) | SVG, PDF | Seven-rung overview, the 6 inputs to the open Lean host question, and full square-per-node status register (`36 × 24` in. printable PDF; SVG squares link to node records). |
| [`reconstruction_map.html`](../../atlas/reconstruction_map.html) & [`reconstruction_map.svg`](../../atlas/reconstruction_map.svg) | HTML, SVG | Interactive seven-rung reading map (rung terms, exit tests, native/TFQM indexes, zoom/fit, SVG/TSV downloads) and full vector card map marking recorded direct edges vs. double-slash (`//`) non-edge neighbors. |
| [`reconstruction_succession_wall.svg`](../../atlas/reconstruction_succession_wall.svg) & [`reconstruction_succession_wall.pdf`](../../atlas/reconstruction_succession_wall.pdf) | SVG, PDF | R3 Succession companion (`36 × 24` in. PDF): origin + supplied step, the 3 clauses for counting, counterexamples for dropping each clause, and fresh-event acquisition cost. |
| [`reconstruction_information_wall.svg`](../../atlas/reconstruction_information_wall.svg) & [`reconstruction_information_wall.pdf`](../../atlas/reconstruction_information_wall.pdf) | SVG, PDF | R4 Information companion (`36 × 24` in. PDF): shared-report example (`2` and `6`, best worst-case error `2`, extra bit for exact recovery) and partition-question examples. |
| [`derivation_files.html`](../../atlas/derivation_files.html) | HTML | Searchable browser UI for locating any file by name, path, DAG owner, folder, kind, earlier name, or identical Git blob. |

### 2.2 Machine-Readable Tables (`8 TSV`)

| File | Key Columns & Semantics |
|---|---|
| [`derivation_files.tsv`](../../atlas/derivation_files.tsv) | `path`, `git_mode`, `git_blob`, `bytes`, `topic`, `kind`, `preferred_path`, `same_blob_paths`, `native_artifact_owners`, `previous_paths`. Full file table backing `derivation_files.html`. |
| [`reconstruction_steps.tsv`](../../atlas/reconstruction_steps.tsv) | `rung`, `step_in_rung`, `dag_id`, `caption`, `price_or_result_on_terms`, `dag_status`, `direct_terms_and_suppliers`, `inherited_terms_and_suppliers`, `open_obligations_in_input_closure`, `previous_pictured_step`, `shortest_proof_or_terms_path_from_previous`, `evidence`, `ledger_gap`, `remaining_obligation`, `dag_revision`, `claim_map_revision`, `claim_source_revision`. |
| [`reconstruction_floor.tsv`](../../atlas/reconstruction_floor.tsv) | R1 Floor priced steps (`section`, `dag_id`, `record_primary_claim_ids`, `record_claim_specific_ids`, `step_in_record`, `step`, `price`, `direct_terms`, `dag_status`). |
| [`reconstruction_distinction.tsv`](../../atlas/reconstruction_distinction.tsv) | R2 Distinction priced steps (same 9-column schema). |
| [`reconstruction_succession.tsv`](../../atlas/reconstruction_succession.tsv) | R3 Succession priced steps (same 9-column schema). |
| [`reconstruction_information.tsv`](../../atlas/reconstruction_information.tsv) | R4 Information priced steps (same 9-column schema). |
| [`reconstruction_open.tsv`](../../atlas/reconstruction_open.tsv) | Historical open-obligation register (`revision`, `dag_id`, `place`, `dag_status`, `title`, `statement`, `direct_terms_and_suppliers`, `incoming_edges`, `source_documents`, `local_followup`). |
| [`reconstruction_tfqm.tsv`](../../atlas/reconstruction_tfqm.tsv) | Imported TFQM source graph (`source_revision`, `type`, `id`, `stage`, `status`, `joint_inputs`, `output`, `full_source_record`). Preserves AND-OR semantics: all inputs of one route are jointly required; multiple routes to the same output are alternatives. |

### 2.3 Consolidated Triad, Logs, External Sources & Provenance (`6 MD`, `1 JSON`, `1 YAML`)

| File | Format | Purpose |
|---|---|---|
| [`atlas.md`](../../atlas/atlas.md) | Markdown | Consolidated 14-chapter monograph and `#dag-index` (`#tfqm-edition`). |
| [`atlas_claim_ledger.md`](../../atlas/atlas_claim_ledger.md) | Markdown | Complete Part I DAG claim ledger and Part II FQM reconciliation preserving primary, claim-specific, and context-only link distinctions. |
| [`atlas_claim_map.yaml`](../../atlas/atlas_claim_map.yaml) | YAML | Reverse lookup mapping canonical DAG node IDs to ledger claim IDs, exposing prose gaps honestly. |
| [`atlas_change_log.md`](../../atlas/atlas_change_log.md) & [`tfqm_migration.md`](../../atlas/tfqm_migration.md) | Markdown | Edition inventory, corpus boundaries, TFQM migration history (`be848a5c3858ec1babe9201464bfc3cb66a2413a`), and Zenodo/PDF provenance logs. |
| [`external_lean_sources.md`](../../atlas/external_lean_sources.md) | Markdown | Living external Lean 4 & Rust radar defining **Track A** (blueprint-to-core reconstruction in zero-Mathlib `S0_lean_core_host`), **Track B** (quarantined Mathlib bridges under `lean4/ExternalHosts/`), and the **Green/Amber/Red** license fence (`Apache-2.0`/`MIT`/`BSD-3-Clause` vs. `LGPL-3.0` vs. proprietary/unlicensed). |
| [`PROVENANCE.json`](../../atlas/PROVENANCE.json) | JSON | Byte-custody register recording source commits, `destination_renames`, `edited_after_copy` hashes, `restored_sources`, and exclusion rules (`5,613` original import records). |
| [`README.md`](../../atlas/README.md) | Markdown | Top-level Atlas navigation, wall-atlas regeneration commands, and offline ZIP packaging guide. |

---

## 3. Integration with PostgreSQL (`codex_studio.atlas_document`)

Every time [`PostgresGitDagSync`](../../apps/codex_search/atlas/infrastructure/postgres_git_dag_sync.py) (or the standalone `ingest_cli.py`) ingests a committed revision:
1. `_studio_snapshot()` scans all immediate regular files matching `path.startswith("atlas/") and path.count("/") == 1` directly from the Git tree (explicitly skipping `atlas/archive/**` and any subdirectories).
2. Each file becomes an `AtlasFileDescriptor(rel_path, media_kind, byte_size, content_sha256)`.
3. `PostgresCorpusIngestRepository` performs an SCD Type 2 diff into `codex_studio.atlas_document` (`valid_during TSTZRANGE` with `btree_gist` exclusion on `(rel_path, valid_during)`), closing old intervals only when `media_kind`, `byte_size`, or `content_sha256` changes.
4. `codex_studio.v_corpus_parity_summary` exposes the live `atlas_file_count` alongside `node_count`, `edge_count`, and `term_count` (`25` top-level `atlas/` files).

Note that `omega_memory` direct DAG sync indexes the DAG catalog, five-field derivation sections, taxonomy, and referenced receipts—it does not dump bulk historical `atlas/` monograph prose or `atlas/archive/` into `retrieval_chunks` (preserving bounded sync and letting `codex_studio.atlas_document` track exact byte custody of the 25 top-level `atlas/` files).

---

## 4. Integration with the Static Reader & Three-Page Pilot

[`apps/codex_search/atlas/build_reader_site.py`](../../apps/codex_search/atlas/build_reader_site.py) (invoked by [`vercel.json`](../../vercel.json) on `HEAD` and by [`serve_reader_site.py`](../../apps/codex_search/atlas/serve_reader_site.py) locally) assembles an immutable, edition-bound static site directly from a committed Git revision using `git archive`:

1. **Horizontal Heat-Map Entry & Six Media Tabs:** [`BuildDagV2ThinReaderUseCase`](../../apps/codex_search/atlas/use_cases/build_dag_v2_reader.py) reads `dag/v2/nodes/` and `dag/v2/edges/` into a thin horizontal heat map over stages/rungs/bands and unplaced nodes. Clicking a node opens six tabs: **Prose, Math, Lean, Rust** (separating Rust implementation from Rust checks), **Connections** (labeled incoming/outgoing peer links), and **Receipts**, with links to the preserved `atlas/` files under `./atlas/`.
2. **Byte-Pinned Reading Guides:** `_load_reading_guides()` loads [`apps/codex_search/atlas/reading_guides/`](../../apps/codex_search/atlas/reading_guides/der-52.json) (`der-49.json`, `der-52.json`, `owe-3665.json`). A guide is displayed only if `sha256(node.statement) == guide.statement_sha256` and every cited source file's blob SHA-256 and integer line span validate at both the build commit and the guide's immutable 40-hex `source_revision`.
3. **Three-Page Algebrica-Inspired Pilot (`DER-52`, `DER-49`, `OWE-3665`):**
   - [`RenderPilotPagesUseCase`](../../apps/codex_search/atlas/use_cases/render_pilot_pages.py) reads [`apps/codex_search/atlas/pilot_manifests/pilot_current_manifest.json`](../../apps/codex_search/atlas/pilot_manifests/pilot_current_manifest.json) (falling back to `pilot_source_manifest.json` or historical `plans/dag_v2/` paths when building older Git commits).
   - `validate_pilot_source_manifest()` enforces `authority_effect == "None"`, `copied_algebrica_content == False` (original Omega prose/figures citing Algebrica only as editorial inspiration), strictly the 3 pilot claim IDs, and `DER-49` locked to `page_mode: "discrepancy_audit"` / `correspondence_status: "UNRESOLVED"` while its scope mismatch remains.
   - Generates per-page HTML, Markdown, `.export.json`, and BibTeX exports.
   - **`T7-COR` vs. `T7-CMP`:** Dependency-bound staleness propagation (`evaluate_pilot_staleness`, blocking positive verification labels on any stale page/output without triggering unrelated proof replays on credit-only edits) is implemented and unit-tested (`T7-COR`). The human-reader comprehension evaluation (`T7-CMP`) remains **`NOT_RUN`**.
