# 02 — Derivations, Canonical Five-Field Claims & Evidence Custody

- **AuthorityEffect:** None.
- **Primary sources:** [`dag/derivations/claim_ledger.md`](../derivations/claim_ledger.md), [`dag/derivations/FILE_RECEIPTS.tsv`](../../dag/derivations/FILE_RECEIPTS.tsv), [`dag/evidence_relocation.md`](../../dag/evidence_relocation.md), [`dag/derivations/06_wdp/der_52_wdp_local_compatibility_and_overlap_frustration.md`](../../dag/derivations/06_wdp/der_52_wdp_local_compatibility_and_overlap_frustration.md), [`omega_engine_applications/omega_codex_apps/codex_search/atlas/infrastructure/git_dag_projection.py`](../../omega_engine_applications/omega_codex_apps/codex_search/atlas/infrastructure/git_dag_projection.py).

---

## 1. Layout of `dag/derivations/`

[`dag/derivations/`](../../dag/derivations/README.md) holds `11,416` tracked files across `44` top-level folders (including canonical prose dossiers, evidence manifests, and verification receipts) grouped by stage, research programme, and obligation:

- **Numbered derivation stages (`01_`–`36_`):**
  - `01_pregenesis`, `02_genesis`, `02_genesis_original_open`, `03_finite_obstruction`, `04_authorization`, `05_mssn_sn`, `06_wdp`, `07_l1_emergence`
  - `08_finite_to_continuum`, `08_l1_to_l2`, `08_spine`, `08_succession`
  - `09_finite_hilbert`, `09_information`, `10_finite_qm_core`, `10_snf_retirement`
  - `11_finite_qm_dynamics`, `11_registered_modules`, `12_black_holes`, `12_reasoning`
  - `13_finite_qm_information`, `14_finite_gauge`, `16_finite_qm_structure`
  - `24_dressing_field`, `26_fsp`, `27_tensor_composition`, `28_majorana`, `29_computation`, `36_foc035_observer_presheaf`
- **Programme & integration directories:** `integration/` (grade 1–3 packets, F2 replays, recovered sources, shared verification receipts), `lggr/`, `tfqm/`, `cw_migration/`, `test_civ/`, `witnessed_difference/`, `architecture_review/`, `archive_review/`, `independent/`, and `evidence/`.
- **Obligation-specific directories:** `owe_05_occurrence_license/`, `owe_10_carriers_and_completion/`, `owe_350_r7_presentation_paths/`, `owe_10601_scalar_walk_terms/`, `owe_10702_spin_ladder_and_area/`.
- **Top-level ledgers and relocation maps:**
  - [`CLAIM_LEDGER.md`](../derivations/claim_ledger.md): Unified ledger of derivation claims.
  - [`FILE_RECEIPTS.tsv`](../derivations/FILE_RECEIPTS.tsv): Tracked paths and LF-normalized SHA-256 digests (`derivation_files.tsv` in `atlas/documentation/` additionally records raw Git blob OIDs, modes, and aliases).
  - [`lean_receipt_relocations.json`](../derivations/lean_receipt_relocations.json): Maps pre-migration Lean and receipt paths to their current locations (`6,593` total mappings including updated relocations).
  - [`qm_problem_and_proof_atlas.md`](../derivations/qm_problem_and_proof_atlas.md): Quantum mechanics problem/proof directory.

Canonical derivation prose owns the human exposition; the DAG (`derivation_dag.json` + `dag/v2/`) owns claim IDs, statement versions, terms, and typed edges. For database storage and fast retrieval, [`anomalon/omega_engine/operations/operations/dag/derivations_pg_prep.py`](../../anomalon/omega_engine/operations/operations/dag/derivations_pg_prep.py) assigns every file under `dag/derivations/` a deterministic UUIDv5 `object_id`, a unique `DRV-...` canonical code, a `category_code`, a closed `artifact_type_code`, and a `naming_status_code`, and COPY-loads them into the `codex_derivations` schema in PostgreSQL (`2,083` `canonical_claim_md`, `3,366` `canonical_snake_case`, `383` `canonical_special`, `5,584` `legacy_nonconforming` tracked for DB normalization without breaking disk filenames).

---

## 2. Canonical Five-Field Claim Prose & Section Indexing

Active derivation dossiers use a standardized section layout so `GitDagProjection._scan_claim_sections()` can extract structured cards, exact line spans, and countermodels directly from committed Git blobs into PostgreSQL.

Every edited or active claim section uses a single heading containing the claim ID (for example `# DER-52: ...`), followed immediately by **five populated bold fields in exact order** (`CARD_FIELDS`):

1. **Statement** — Precise scope-bounded proposition.
2. **Holds On (Terms)** — Explicit `terms_catalog` keys required for the claim to count.
3. **Discharges / Extends** — Upstream inputs and downstream claims fed or extended.
4. **Counterexamples / Excluded Scope** — Negative witnesses and boundaries, formatted with explicit `countermodel:` and `obstructs:` lines naming the defeated inference.
5. **Lean / Rust / Receipt Pointers** — Links to Lean modules, Rust implementations/checks, and verification receipts.

Example from [`der_52_wdp_local_compatibility_and_overlap_frustration.md`](../../dag/derivations/06_wdp/der_52_wdp_local_compatibility_and_overlap_frustration.md#L52-L58):

- Heading: `# DER-52: Constructive Section-Backed and Quotient-Level Decoder Equivalence, Cleared-Denominator Readout Bounds, and 3-Window Overlap Frustration`
- `countermodel:` In the three-window Boolean fixture, every pair admits an assignment and the triple admits none.
- `obstructs:` Pairwise satisfiability alone cannot supply a global assignment.

During `sync-dag`, `GitDagProjection`:
1. Classifies every Markdown file under `dag/derivations/` via `classify_source_file()`, indexing only `active_codex` + `derivation_text` files.
2. Splits Markdown into sections, verifies the heading resolves to a canonical node ID and its leading fields match `CARD_FIELDS` in exact order.
3. Records a `canonical_card` source pointer (`source_path`, `source_blob_sha256`, `line_span`) ahead of the fallback `dag_statement` pointer in `dag/derivation_dag.json`.
4. Extracts every `countermodel:` and `obstructs:` line with its exact file line number and blob digest into `card["negative_witnesses"]` (stored in PostgreSQL `claim_versions.packet_context` and `claim_sections`).

Check any touched file before or after committing with:

```sh
python omega_engine_applications/omega_codex_apps/codex_search/atlas/omega_memory.py check-card DER-52 dag/derivations/06_wdp/der_52_wdp_local_compatibility_and_overlap_frustration.md
```

---

## 3. Cross-Medium Evidence & Relocation Chain

### 3.1 Lean 4.33.0 Core (`S0_lean_core_host`)

- **Locations:** `lean4/` (historical path prefix retained in older receipts for core/derivation Lean files) and [`fm/lean/`](../../fm/lean/) (active Lean 4 workspace).
- **Axiom & dependency discipline:** `S0_lean_core_host` modules are verified under Lean `4.33.0` (`lean-toolchain`), zero `sorry`, zero `Classical.choice`, zero Mathlib, and allowed kernel axioms restricted to `propext` and `Quot.sound`.
- The v2 inventory records `969` modules and `23,661` theorem checks (`516` direct path/digest matches, `101` relocated path/digest matches, `343` path mismatches, `9` digest mismatches in the regenerated catalogue summary). [Lean inventory](../../dag/v2/indexes/lean_inventory.json) · [Receipt comparisons](../../dag/taxonomy/lean_source_bindings.tsv)
- **Relocation integrity:** Modules moved during the PascalCase path migration (PR #557) retain historical digest resolution via [`dag/derivations/lean_receipt_relocations.json`](../../dag/derivations/lean_receipt_relocations.json) (the historical migration binding audit table is preserved in Git history).

### 3.2 Rust Implementations, Checks, and `gated_execution_receipt/2`

Rust evidence separates **implementations** (e.g., `code/rust/src/spine/...`, `wdp_engine/...`) from **checks** (`code/rust/checks/<crate>/...` or `code/rust/checks/<crate>/tests/*.rs`, `code/rust/tests/...`). Rust receipts that relied on the retired relocation and flattening ledgers need a current binding before their evidence can verify.

When `GitDagProjection.rust_receipt_matches()` evaluates a `rust_check` artifact, it enforces fail-closed verification of `schema: "omega_codex.gated_execution_receipt/2"`:
1. Receipt file exists in the committed tree and its SHA-256 matches `artifact.bound_sha256` (if specified).
2. `result == "PASS"`, target `identifier` is listed in `receipt.nodes`, `tests_run > 0`, and `exit_code == errors == failures == skipped == 0`.
3. `worktree_clean_for_bound_files is True` and `commit` is a 40-hex Git SHA.
4. `command` matches the canonical `cargo test --offline --manifest-path ... --test <stem> -- --nocapture` shape (with `--include-ignored` for F2 live-gated targets `test_f2_fundamental_calculus`, `test_f2_interval_domain`, `test_f2_registration`).
5. `lean_version` matches the committed `lean-toolchain` pin (`4.33.0`) and `rustc_version` matches a valid semver.
6. `environment` matches the native audit's declared `gate_env` (`OMEGA_TEST_*` from `dag/tripartite_correspondence_audit.json`)—never trusting the receipt's own unverified environment names.
7. For current F2 suites (`_CURRENT_F2_CHECKS`), `_complete_f2_bindings()` reads `fn current_f2_manifest` and `bound_files` directly from `code/rust/checks/checks_g07/gated_execution.rs`, confirming the manifest, canonical source manifest, recorder, Lean sources, and Rust checks are all sealed inside `bound_sha256`.
8. Every entry in `bound_sha256` resolves through the relocation chain and matches **both** the target commit's tree digest and the receipt's historical `commit` blob digest via `git cat-file blob`.

---

## 4. Custody Repair Ledgers (`dag/v2/receipts/`)

Original proof and execution receipts are never rewritten in place when paths move or newer runs occur. Instead, [`dag/v2/receipts/`](../../dag/v2/README.md) keeps append-only transition ledgers that preserve prior digests and bind successor evidence:

| Receipt / Directory | Purpose |
|---|---|
| [`migration_v1_to_v2_receipt.json`](../../dag/v2/receipts/migration_v1_to_v2_receipt.json) | Deterministic audit of the v1 → v2 store migration. |
| [`evidence_path_repair.json`](../../dag/v2/receipts/evidence_path_repair.json) | Maps relocated paths across the Rust flattening/move inventories, recording identical-byte bindings separately from changed files (`NEEDS_RE_REVIEW`). |
| `raw_source_binding_updates*.json` (`v1`–`v3`) | Records moved Rust module wrapper paths while retaining `LEGACY_UNATTESTED` until re-executed. |
| `receipt_binding_updates*.json` (`v1`–`v11`) | Successor execution receipt ledgers binding updated F2 / gated Rust test runs while retaining prior receipt SHA-256 hashes. |
| [`claim_alignment_source_review_2026_11_29.json`](../../dag/v2/receipts/claim_alignment_source_review_2026_11_29.json), [`eight_node_statement_review_2026_12_01.json`](../../dag/v2/receipts/eight_node_statement_review_2026_12_01.json) | Automated source-span and declaration correspondence audits (`claim_alignment` status, distinct from fresh Lean replays or human review). |
| [`pr709_review_repair_controls_2026_11_30.json`](../../dag/v2/receipts/pr709_review_repair_controls_2026_11_30.json) | Regression controls for canonical oracle custody (raw CRLF preservation, no historical fallback), repair recovery journal, and dual-commit cited-revision checks. |
| `f2_replay_sources/` (`v2`–`v13` + root manifests) | Versioned input manifests for `f2_fundamental_calculus`, `f2_dyadic_schedules`, and `f2_score_bounds`. |

### Custody vs. Correspondence (`DER-52`, `DER-49`, `OWE-3665`)

Byte custody and correspondence are independent judgments:
- **`DER-52`** (*Constructive decoder & 3-window frustration*): Lean establishes individual window satisfiability, `three_window_frustrated_parity_obstruction`, and global-section overlap necessity; Rust checks pairwise window satisfiability (`three_window_frustration`). Both media pass, yet neither implies a general all-length cycle gluing theorem.
- **`DER-49`** (*Trotter characteristic polynomial*): All file locators and hashes validate, yet `claim_alignment` remains `MISMATCH` / `UNRESOLVED` because the node prose asserts general 3×3 integer/ring matrix word laws while `TrotterCharPoly.lean` checks finite rational identities for `M = 1, 2, 3` with no matrix construction.
- **`OWE-3665`** (*Criterion-sensitive score shift*): An order-preserving shift (`(0,1) -> (100,101)`) changes the threshold verdict under bound `2`, supplying a valid refutation witness (`CRITERION_SENSITIVE_CLOSURE`) while leaving the positive bridge obligation open.

---

## 5. Dissolution Preservation Rule (RN-024, adopted 2026-12-25)

**Rule.** A paper — or any source corpus — may be dissolved into the DAG only relative to **explicit reconstruction demands**. The original is preserved until those demands are verified.

**Operative test.** A dissolution is permitted only when all of the following hold, recorded in the dissolving change's own ledger or change log *before* the original is removed:

1. **Named demand set.** The dissolution names what must be reconstructible from the DAG-side representation: at minimum the statements, the verification receipts, the counterexamples and excluded scope, and the provenance of the original — each as an explicit, checkable demand, not a summary.
2. **Verification by a checker.** Each demand is verified by a checker run over the exact DAG-side representation (the committed tree or store at a named revision). A ledger assertion that the material was moved, or a human's statement that it was, is not verification.
3. **Preservation until verified.** The original remains in place, unmodified, until (1) and (2) are complete. If any demand fails, the original stays and the failure is recorded.
4. **No unnamed dissolution.** Dissolving a source with no named demand set is prohibited, however complete the condensation appears. A specification or summary of a source is not the source, and does not satisfy a demand for the source's executable or evidentiary content unless the demand set says so explicitly.

**Tooling status (honest).** No tool or checklist under `dag/` currently implements this test: there is no reconstruction-demand gate among the v2 gates in [01](01_dag_store_and_schema.md), and no dissolution tooling under `dag/`. Until one exists, the rule binds manually, and every dissolution must carry its demand set and verification receipt in its change log. Registered as **DAG-GAP-RN024-01** in [07 — RN-023 / RN-024 Audit](07_rn023_rn024_audit_2026-12-25.md), which also names two pre-rule dissolutions (the ANA-320 FSP merger and the BAOL-15 execution condensation) as findings under this test — recorded there, not repaired there.
