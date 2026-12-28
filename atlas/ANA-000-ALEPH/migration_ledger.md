# Source-to-Destination Migration & Retention Ledger

**AuthorityEffect:** None.
**Branch:** `consolidate/foundational-mathematics` (base `268bd07f6a`).
**Canonical destination:** `atlas/ANA-000-ALEPH/` (shared library ownership retained in `fm/lean/`).
**Disposition codes:**

- `TRANSFERRED_LEAN` — substantive theorem/definition migrated and compiled in canonical Lean (`v4.35.0`).
- `TRANSFERRED_PAPER` — substantive prose/results integrated into `atlas/ANA-000-ALEPH/paper.md` and `paper_claim_ledger.md`.
- `TRANSFERRED_OPERAD_ANTIBODY` — mapped into `atlas/ANA-000-ALEPH/operads_and_antibodies.md`.
- `PROVABLY_REDUNDANT` — exact/verified duplicate of an existing canonical owner; retired after verification.
- `REFUTED_RECORDED` — refuted hypothesis/claim recorded with countermodel and retired.
- `HISTORICAL_GIT` — superseded draft or concatenated blob recoverable from Git history; retired.
- `RETAINED_UNRESOLVED` — active open research frontier or unverified unique declarations; explicitly retained on disk.
- `RETAINED_MATHLIB_DOWNSTREAM` — requires Mathlib or contains specialized downstream analytic/physical proofs outside zero-Mathlib core; retained in `atlas/ANA-004-WDP/`.
- `CUSTODY_BREACH_REMOVED` — tombstoned sealed oracle file previously marked removed; deleted.

---

## 1. `fm/lean/AlephIR/` (2 files retired)

| Source Path | Disposition | Destination / Canonical Owner | Reason |
| --- | --- | --- | --- |
| `fm/lean/AlephIR/FiniteLiftObstruction.lean` | `PROVABLY_REDUNDANT` | `fm/lean/Aleph/0.8.1.0.10.FiniteLiftObstruction.lean` | Verbatim 9-decl duplicate; zero Lean importers; root removed from `fm/lean/lakefile.toml` per `B1_B3_HYGIENE_CENSUS.md`. |
| `fm/lean/AlephIR/MarkedPartition.lean` | `PROVABLY_REDUNDANT` | `fm/lean/Aleph/0.8.1.0.9.MarkedPartition.lean` | Verbatim 26-decl duplicate; zero Lean importers; root removed from `fm/lean/lakefile.toml` per `B1_B3_HYGIENE_CENSUS.md`. |

---

## 2. `atlas/ANA-000-ALEPH/` — Earlier 2026-12-25 Consolidations & 2026-12-27 Directory Elimination

> **2026-12-27 Milestone 3–4 Consolidation:** All viable artifacts from `atlas/ANA-000-ALEPH/lean4/` and `atlas/ANA-000-ALEPH/code/` were migrated into `fm/lean/Aleph/Core/`, `src/aleph/`, `src/alephir/`, and `src/normal_forms/src/cochain/hodge_zfnf.rs`, connected via `paper_rust_reference_map.yaml` and `paper_lean_reference_map.yaml`, and both superseded directories were deleted from disk after Gate 1 passed.

| Source Path (historical, retired unless noted) | Disposition | Destination / Canonical Owner | Reason |
| --- | --- | --- | --- |
| `code/muse_ir_005_oracle.py` (historical path, retired 2026-12-25) | `CUSTODY_BREACH_REMOVED` | Tombstoned in `paper_change_log.md` | Sealed answer key previously logged removed; still present on disk (SHA-256 `c39da5e6...0907f8`). Deleted 2026-12-25. |
| `lean4/AlephCore/5.6.PacketTowerProfiles.lean` (historical path, retired 2026-12-25) | `PROVABLY_REDUNDANT` | `fm/lean/Aleph/0.8.3.1.0.PacketProfiles.lean` | Decl-name diff: `0` unique declarations (97/97 in owner). Zero internal importers. |
| `lean4/AlephCore/7.5.GenesisSupplyErasure.lean` (historical path, retired 2026-12-25) | `PROVABLY_REDUNDANT` | `fm/lean/Aleph/0.4.4.0.129.SupplyErasure.lean` | Decl-name diff: `0` unique declarations (25/25 in owner; 6 exact FQN collisions eliminated). |
| `lean4/AlephCore/5.0.Counting.lean` (historical path, retired 2026-12-25) | `PROVABLY_REDUNDANT` | `fm/lean/Aleph/0.1.5.1.0.GeneratedTallyLaws.lean` + `0.1.1.0.0.GeneratedCounting.lean` | All 11 `Tally` declarations confirmed in `0.1.1.0.0.GeneratedCounting.lean`; remainder in `0.1.5.1.0`. |
| `lean4/AlephCore/5.1.Integers.lean` (historical path, retired 2026-12-25) | `PROVABLY_REDUNDANT` | `fm/lean/Aleph/0.1.5.2.0.BalanceCompletion.lean` | Decl-name diff: `0` unique declarations (141/141 in owner). |
| `lean4/AlephCore/5.2.GaussianIntegers.lean` (historical path, retired 2026-12-25) | `PROVABLY_REDUNDANT` | `fm/lean/Aleph/0.1.5.3.0.GaussianIntegers.lean` | Decl-name diff: `0` unique declarations (86/86 in owner). |
| `lean4/AlephCore/5.3.GaussianRationals.lean` (historical path, retired 2026-12-25) | `PROVABLY_REDUNDANT` | `fm/lean/Aleph/0.1.5.4.0.GaussianLocalization.lean` | Decl-name diff: `0` unique declarations (121/121 in owner). |
| `lean4/AlephCore/1.10.TowerPolicies.lean` (historical path, retired 2026-12-25) | `PROVABLY_REDUNDANT` | `fm/lean/Aleph/0.1.5.5.0.LiftSchedules.lean` | Decl-name diff: `0` unique declarations (79/79 in owner). Only caller `7.1.GenesisCapacityAndHorizon.lean` rewired directly (no shim). |
| `lean4/AlephCore/5.4.SnSyntaxDescent.lean` (historical path, retired 2026-12-27) | `TRANSFERRED_LEAN` | `fm/lean/Aleph/Core/5.4.SnSyntaxDescent.lean` | Ported and compiled cleanly in `fm/lean` (`AlephCore` lib, Lean `v4.35.0`). |
| `lean4/AlephCore/4.0.ConstructiveSynthesis.lean` (historical path, retired 2026-12-27) | `TRANSFERRED_LEAN` | `fm/lean/Aleph/Core/4.0.ConstructiveSynthesis.lean` | Repaired open (`CA-07` in retired `lean4/CLAIMS_AUDIT.md`) and compiled cleanly in `fm/lean` (`AlephCore` lib, Lean `v4.35.0`). |
| `lean4/AlephCore/000_FoundationalEquivalences.lean` .. `030_HostCommitmentsAndBoundary.lean` (historical paths, retired 2026-12-26/27) | `TRANSFERRED_LEAN` | `fm/lean/Aleph/Core/0.2.FoundationalEquivalences.lean` .. `0.10.AlignmentObstruction.lean` | Renamed/split (`209` decls in, `209` out per retired `lean4/RENAME_LEDGER.md`), then migrated to `fm/lean/Aleph/Core/`. |
| `lean4/AlephCore/{0.1,1.0..1.9,2.0..2.3,3.0..3.2,5.5,6.0,6.1,7.0..7.4,8.1,AlephCheckMain}.lean` + `AlephCore.lean` (historical paths, retired 2026-12-27) | `TRANSFERRED_LEAN` | `fm/lean/Aleph/Core/*.lean` + `fm/lean/Aleph/Core.lean` + `aleph-lean-check` exe | Migrated with zero `sorry`/custom axioms (`122` jobs exit `0` on `v4.35.0`). |
| `lean4/AlephCore/{3.3.IrLedgerCore,3.4.IrLedgerCounterexamples,9.0.PhysicsAscent}.lean` (historical paths, retired 2026-12-27) | `PROVABLY_REDUNDANT` | `fm/lean/Aleph/{IrLedgerCore,IrLedgerCounterexamples,PhysicsAscent}.lean` | 3 single-line forwarding shims retired outright; importers rewired directly to canonical owners. |
| `lean4/Historical/MinusOneToToe.lean` lines `1–2233` (historical path, retired 2026-12-27) | `TRANSFERRED_LEAN` | `fm/lean/Aleph/Core/HistoricalMinusOne.lean` | Viable non-duplicate axiom-free declarations extracted (`HIST-M1-VIABLE`). |
| `lean4/Historical/MinusOneToToe.lean` lines `2234–5544` (historical path, retired 2026-12-27) | `HISTORICAL_UNCOMPILABLE` | Recorded in `paper_claim_ledger.md` & `paper_lean_reference_map.yaml` (`HIST-M1-UNCOMPILABLE`) | Fails on Lean `v4.35.0`: L2234 unknown namespace `_root_.Historical.MinusOneToTOE.One` (repeated L2758, L3277, L3699), L2466 Unknown identifier `FiberConstant` (repeated L3704), plus cascading `KernelO`/`Factors`/`Idx3`/`Diff` errors. |
| `lean4/{CLAIMS_AUDIT.md,RENAME_LEDGER.md,check_shims.py,build_aleph_tree.py,_aleph_tree.*,lakefile.toml,lake-manifest.json,lean-toolchain,Historical/audit_axioms.py}` (historical paths, retired 2026-12-27) | `HISTORICAL_GIT` | `paper_claim_ledger.md`, `paper_change_log.md`, `fm/lean/Aleph/{_aleph_tree.*,check_import_boundary.py}` | Audit facts (`CA-01`..`CA-15` and `000`–`030` rename census) preserved in `ANA-000-ALEPH` ledgers; package tooling retired after `fm/lean` migration. |
| `code/rust/src/{lib,obstruction_detector,finite_algebra,quantum_state_transfer,simplicial_gauge_gravity,exact_linear_algebra/**,main}.rs` (historical paths, retired 2026-12-27) | `TRANSFERRED_PAPER` / Rust | `src/aleph/src/{exact_rational,stage024,cochain_obstruction,finite_algebra,quantum_state_transfer,simplicial_gauge_gravity,exact_linear_algebra/**}.rs` | Ported over pure-Rust `ExactRational` + `AlephError` (`50` Rust tests consolidated into `src/aleph`). |
| `code/rust/src/smith_normal_form.rs` (historical path, retired 2026-12-27) | `PROVABLY_REDUNDANT` | `src/normal_forms/src/cochain/hodge_zfnf.rs` | Canonical SNF / integral cochain owner in `src/normal_forms` (no duplicate SNF in `src/aleph`). |
| `code/{aleph_finite_models,chunk1..4_controls,mssn_codec,mssn_extended_codec,check_mssn,check_pre_genesis,check_grammars,observation_construction,sn_single}.py` + `code/gen/*.py` (24 viable modules + tests) (historical paths, retired 2026-12-27) | `TRANSFERRED_PAPER` / Rust | `src/aleph/src/{finite_models,chapter_controls,grammar_codec,observation_construction,sn_kernel,genesis_controls,sheaf_hott_regge_controls}.rs` | Consolidated into `src/aleph` (`108/108` passing tests). |
| `code/aleph_ir_distinctions_check.py` (historical path, retired 2026-12-27) | `TRANSFERRED_PAPER` / Rust | `src/alephir/tests/distinctions_parity.rs` | Exhaustive `|X|<=3` (`113,540` systems) parity test exercising `domain::compress` (`58/58` `src/alephir` tests). |
| `code/gen/demos__demo_01..04.py`, `code/gen/omega_codex_eschaton__{audit_coverage,generate_handout}.py`, `code/gen/tests/test_audit_coverage.py` (historical paths, retired 2026-12-27) | `HISTORICAL_GIT` | Recoverable from Git history | Pedagogical demo scripts and handout/coverage scripts retired cleanly after viable `code/gen/` controls moved to `src/aleph`. |
| `code/{verify_atlas_bindings,verify_chunk0_custody,verify_lean4_atlas}.py`, `code/tests/test_atlas_bindings.py` (historical paths, retired 2026-12-27) | `HISTORICAL_GIT` | `paper_rust_reference_map.yaml`, `paper_lean_reference_map.yaml`, `fm/lean/Aleph/check_import_boundary.py` | Package-local verification scripts for the old `ANA-000-ALEPH/{lean4,code}` layout retired after cutover. |

---

## 3. `experiments/006_below_above_outside_lean/` (35 tracked + 3 added = 38 files accounted for; 34 retired, 4 retained + pointer `README.md`)

| Historical Source Path(s) (`experiments/006_below_above_outside_lean/`, retired 2026-12-25) | Count | Disposition | Destination | Reason |
| --- | ---: | --- | --- | --- |
| `lean4/ReportDecoderFiberLaw.lean` (historical path) | 1 | `TRANSFERRED_LEAN` | `fm/lean/Aleph/Core/0.2.FoundationalEquivalences.lean` | `decoder_preserves_fibers`, `finite_collapsed_no_decoder` derived from `AlephCore.Kernel` owners. |
| `lean4/DeterministicLocalPRBox.lean` (historical path) | 1 | `TRANSFERRED_LEAN` | `fm/lean/Aleph/Core/0.7.OperadAndLocalBounds.lean` | `no_local_pr_box` (strictly scoped to deterministic local `Bool → Bool`). |
| `lean4/SpkUawdSnippet.lean` (historical path) | 1 | `TRANSFERRED_LEAN` | `fm/lean/Aleph/Core/0.5.LiftForgetUnderdetermination.lean` | `mSep_not_iso_mCol`, `mSep_not_iso_mSwap`, `mCol_not_iso_mSwap`, `no_upper_safe_eq`. |
| `lean4/UAWD003.lean` (historical path) | 1 | `TRANSFERRED_LEAN` | `fm/lean/Aleph/Core/0.5.LiftForgetUnderdetermination.lean` | `finite_underdetermination`, `minimal_residual_repair`, `RawTerm` executable IR. |
| `000_deepseek_full_review.md` .. `008_gamma38_residual_wire_v005.md` | 9 | `TRANSFERRED_PAPER` + `HISTORICAL_GIT` | `paper.md` (§15, §16), `paper_claim_ledger.md`, `operads_and_antibodies.md` | Core findings (`NO BOTTOM IN LEAN`, `A01`–`A25`, v5 unpopulated operad contract) integrated; drafts recoverable from Git history. |
| `paper.md`, `paper_change_log.md`, `paper_claim_ledger.md` | 3 | `TRANSFERRED_PAPER` + `HISTORICAL_GIT` | `atlas/ANA-000-ALEPH/{paper.md,paper_claim_ledger.md}` | `BAOL-01`..`15` unified into canonical ledger and paper. |
| `the_universal_algebra_of_witnessed_distinction/*` | 11 | `TRANSFERRED_LEAN` + `TRANSFERRED_PAPER` + `TRANSFERRED_OPERAD_ANTIBODY` | `AlephCore.«010»`, `AlephCore.«020»`, `paper.md`, `operads_and_antibodies.md` | `RR-5`, `RR-6`, `RR-8`, `RR-10`, `A29`, `A30` compiled; `006` "indeficiency" recorded `REDUNDANT`/`REFUTED`; buggy Suite A prompts noted; drafts recoverable from Git. |
| `delusional_idea/001_*`, `002_*`, `archive/*` | 7 | `TRANSFERRED_OPERAD_ANTIBODY` + `HISTORICAL_GIT` | `operads_and_antibodies.md`, `paper.md` | `AB001`–`AB060` & `OP018`–`OP037` crosswalked; `cosmos_without_container_research_note_v3.html` resolved `UNSEEN_REPORT` status. |
| `anhypostatic_calculus/v000.md` | 1 | `RETAINED_UNRESOLVED` | Retained in place (+ key controls compiled in `AlephCore.«010»`, `AlephCore.«030»`) | Round 1 preliminary transcript: foundational boundary; no uniquely determined calculus from an unspecified beginning. |
| `anhypostatic_calculus/v001.md` | 1 | `RETAINED_UNRESOLVED` | Retained in place (+ §07 compiled in `AlephCore.«010»`, `AlephCore.«030»`) | Round 2 preliminary transcript: first term, obstruction removal, warrant vs authority, incomparable repairs. |
| `anhypostatic_calculus/v002.md` | 1 | `RETAINED_UNRESOLVED` | Retained in place (motivation referenced in `paper.md` §17) | Round 3 preliminary transcript: representation, recognition, participation, co-arising, and the two-world cosmology problem. |
| `anhypostatic_calculus/v003.md` | 1 | `RETAINED_UNRESOLVED` | Retained in place (audit & $B_{\min}=\lceil\log_2(n!)\rceil$ in `paper.md` §17; `AC-AB01`..`10` crosswalked in `operads_and_antibodies.md`) | Round 4 preliminary transcript: contrastive transfer without bearer identity, `<AB><CD>` alignment obstruction, and joint establishment. |
| *New* `README.md` | (1) | Pointer added | `experiments/006_below_above_outside_lean/README.md` | Documents completed migration to `atlas/ANA-000-ALEPH/` and retained frontier. |

---

## 4. `atlas/ANA-004-WDP/` (431 tracked files accounted for; historical external paths marked below)

Exact counts reconciled against `git ls-files atlas/ANA-004-WDP` (on branch `consolidate/foundational-mathematics`): `code/` (7), `levels/` (62), `docs/01_substantiated/` (71), `docs/02_requiring_derivation/` (4), `docs/03_deletion_and_archive/` (73), `docs/04_roadmap_and_gaps/` (1), `docs/source_archive/` (5), `docs/` top-level (10), `scripts/` (16), `lean4/` (178 total: 123 `.lean` + 55 `axioms/*.txt`), top-level (`README.md`, `paper.md`, `paper_change_log.md`, `paper_claim_ledger.md` = 4). Total = 431.

### 4a. Migrated to `fm/lean/Math/WitnessedDifference/` (`TRANSFERRED_LEAN` — 7 files)

1. `ANA-004-WDP/lean4/WitnessedDifference/FiniteStateEffectReadout.lean` (historical path) → `fm/lean/Math/WitnessedDifference/FiniteStateEffectReadout.lean` (repaired for Lean `v4.35.0`, fixed live broken import in `FiniteProcessComposition.lean`; axioms `[propext, Quot.sound]`).
2. `ANA-004-WDP/lean4/WitnessedDifference/DistinctImageCompletion.lean` (historical path) → `fm/lean/Math/WitnessedDifference/DistinctImageCompletion.lean`.
3. `ANA-004-WDP/lean4/WitnessedDifference/QuantumImports.lean` (historical path) → `fm/lean/Math/WitnessedDifference/QuantumImports.lean`.
4. `ANA-004-WDP/lean4/WitnessedDifference/CARResponseWitness.lean` (historical path) → `fm/lean/Math/WitnessedDifference/CARResponseWitness.lean`.
5. `ANA-004-WDP/lean4/WitnessedDifference/TrotterCharPoly.lean` (historical path) → `fm/lean/Math/WitnessedDifference/TrotterCharPoly.lean`.
6. `ANA-004-WDP/lean4/WdpSyntax.lean` (historical path) → `fm/lean/Math/WitnessedDifference/WdpSyntax.lean`.
7. `ANA-004-WDP/lean4/WdpParser.lean` (historical path) → `fm/lean/Math/WitnessedDifference/WdpParser.lean` (import updated to `WitnessedDifference.WdpSyntax`).

### 4b. Retired Redundant Material (`PROVABLY_REDUNDANT` / `HISTORICAL_GIT`)

- `ANA-004-WDP/lean4/` non-Mathlib duplicates (11 exact SHA-256 matches + 69 migrated non-Mathlib + 24 barrels/CLI/axiom wrappers) + 7 newly migrated above = **111 `.lean` files** retired from `ANA-004-WDP/lean4/` (historical paths).
- `ANA-004-WDP/lean4/axioms/*.txt` (55 stale axiom log dumps, historical paths) — superseded by live `fm/lean/` & `Aleph.Core` `#print axioms`.
- `ANA-004-WDP/code/merged*` (7 non-executable concatenated blobs, ~8.4 MB, historical paths) — `HISTORICAL_GIT`.
- `ANA-004-WDP/levels/` (62 pedagogical expansions) — `HISTORICAL_GIT`.
- `docs/03_deletion_and_archive/` (73) and `docs/source_archive/` (5) — `HISTORICAL_GIT`.
- `scripts/` (16 reference scripts) — **RETAINED** (`RETAINED_MATHLIB_DOWNSTREAM`) alongside `docs/01_substantiated/` because they include the stdlib checkers (`verify_guarded_schedule_topology.py`, `verify_sparse_chain_transport.py`, `check_guarded_coherence.py`, `verify_finite_derivations.py`, `verify_reasoning_refinement.py`) and `export_reading_sections.py` referenced by `ANA-004-WDP/README.md`.
- Total retired in `atlas/ANA-004-WDP/`: **313 files** (`code/` 7 + `levels/` 62 + `docs/03_deletion_and_archive/` 73 + `docs/source_archive/` 5 + `lean4/axioms/` 55 + 111 non-Mathlib `.lean` files). Total retained: **118 files**.

### 4c. Explicitly Retained Independent Downstream Material (`RETAINED_MATHLIB_DOWNSTREAM`)

- `README.md`, `paper.md`, `paper_change_log.md`, `paper_claim_ledger.md` — annotated with canonical consolidation pointer to `atlas/ANA-000-ALEPH/` and scoped as the downstream analytic/physical WDP monograph.
- `docs/01_substantiated/` (71), `docs/02_requiring_derivation/` (4), `docs/04_roadmap_and_gaps/` (1), and top-level `docs/` indexes (10) — contain unique written proofs (paired count-guard topology, sparse integral transport, preserver derivation, Meron/Trotter limits, `wd2_finite_distinction_carriers.tex`, `genesis_bridge_register.md`).
- **12 Mathlib-backed Lean files in `ANA-004-WDP/lean4/WitnessedDifference/`** (external Mathlib-backed companion outside zero-Mathlib `fm/lean/Aleph/`):
  `EmpiricalModel.lean`, `PresentationCompletion.lean`, `DyadicCompactOpen.lean`, `ProtectedCharacterQuotient.lean`, `PresentationDuality.lean`, `AmplitudeBridge.lean`, `ClassicalCorner.lean`, `ClassicalPackage.lean`, `Composition.lean`, `InstrumentAdapter.lean`, `ToleranceAdapter.lean`, `PacketAdapter.lean`.

## Claim Hygiene Summary

1. **What it supports:** Every retired file in `atlas/ANA-000-ALEPH/{lean4,code}/` and earlier `ANA-004-WDP`/`006` consolidations has either a verified canonical owner in `fm/lean/` or `src/` or a recorded disposition recoverable from Git history; `Historical/MinusOneToToe.lean` lines `2234–5544` are explicitly recorded as `HISTORICAL_UNCOMPILABLE` rather than silently dropped.
2. **What it does not support:** Compilation of `Historical/MinusOneToToe.lean` lines `2234–5544`, which fail on Lean `v4.35.0` due to missing `_root_.Historical.MinusOneToTOE.One` and `FiberConstant`.
3. **Narrowest defensible claim:** After Gate 1 verification (`lake --dir fm/lean build AlephCore aleph-lean-check AlephIR`, `src/aleph` 108/108, `src/alephir` 58/58, `src/normal_forms` 5/5), all viable assets from `atlas/ANA-000-ALEPH/{lean4,code}/` build in canonical roots and both reference maps resolve their live targets.
4. **Next test needed:** Run the R4 adversarial counterclaim audit over `paper_claim_ledger.md`, `src/aleph`, `src/alephir`, `fm/lean/Aleph`, and `fm/lean/AlephIR`.

---

## 5. `atlas/ANA-004-WDP/` final consolidation (2026-12-27; 128 files, byte-identical)

Continues §4. The files retained at the §4 head (`RETAINED_MATHLIB_DOWNSTREAM`)
were first joined by the standalone WD2 package (Phase 1, PR #1749 merged:
11 files moved byte-identical from `experiments/wd2_standalone/` — whose tree
at the pinned commit `7b4c95f8` is blob-identical to `main` at the move base —
into the Quadrant 3 home ANA-004's own structure specifies,
`docs/03_deletion_and_archive/source_archive/wd2_standalone/`, plus one new
evidence-edition `README.md` there). Jeremy's own commit `8faf768637`
("consol-atlas-10", 2026-12-27) then flattened the ANA-004 tree on `main`
(86 byte-identical renames collapsing the `docs/` quadrant folders into
`docs/` and `lean4/WitnessedDifference/` into `lean4/`; two README/index
files deleted deliberately in that commit — they are not Phase 2 moves and
are not resurrected). The resulting 128-file flattened tree was moved
byte-identical, its flattened internal structure preserved, to
`atlas/ANA-000-ALEPH/archive_historical/ANA-004-WDP/`. `atlas/ANA-004-WDP/`
is retired as a folder; canonical Lean ownership in `fm/lean/` is unchanged
(Part X, PR #1584), and no claim ID was renumbered (`GEN-WDP-01`…`GEN-WDP-75`,
`WD2-L1`, `WD2-T1`…`WD2-T6`, and the moved ledger's own register).
Disposition for all 128 files: `TRANSFERRED_ARCHIVE`. Full per-file
accounting, checks, and fences (dated Mathlib `lean4/` edition not built in
this pass; reference scripts' base state recorded, not repaired; 340
depth-escaping relative links in 61 files not repaired, prefix mapping
recorded) are in
`docs/ana004_wdp_consolidation_2026_12_27.md`.
