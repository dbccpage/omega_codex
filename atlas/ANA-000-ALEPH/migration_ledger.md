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

## 2. `atlas/ANA-000-ALEPH/` (8 files retired; 3 retained conservatively)

| Source Path | Disposition | Destination / Canonical Owner | Reason |
| --- | --- | --- | --- |
| `code/muse_ir_005_oracle.py` | `CUSTODY_BREACH_REMOVED` | Tombstoned in `paper_change_log.md` | Sealed answer key previously logged removed; still present on disk (SHA-256 `c39da5e6...0907f8`). Deleted. |
| `lean4/AlephCore/5.6.PacketTowerProfiles.lean` | `PROVABLY_REDUNDANT` | `fm/lean/Aleph/0.8.3.1.0.PacketProfiles.lean` | Decl-name diff: `0` unique declarations (97/97 in owner). Zero internal importers. |
| `lean4/AlephCore/7.5.GenesisSupplyErasure.lean` | `PROVABLY_REDUNDANT` | `fm/lean/Aleph/0.4.4.0.129.SupplyErasure.lean` | Decl-name diff: `0` unique declarations (25/25 in owner; 6 exact FQN collisions eliminated). |
| `lean4/AlephCore/5.0.Counting.lean` | `PROVABLY_REDUNDANT` | `fm/lean/Aleph/0.1.5.1.0.GeneratedTallyLaws.lean` + `0.1.1.0.0.GeneratedCounting.lean` | All 11 `Tally` declarations confirmed in `0.1.1.0.0.GeneratedCounting.lean`; remainder in `0.1.5.1.0`. |
| `lean4/AlephCore/5.1.Integers.lean` | `PROVABLY_REDUNDANT` | `fm/lean/Aleph/0.1.5.2.0.BalanceCompletion.lean` | Decl-name diff: `0` unique declarations (141/141 in owner). |
| `lean4/AlephCore/5.2.GaussianIntegers.lean` | `PROVABLY_REDUNDANT` | `fm/lean/Aleph/0.1.5.3.0.GaussianIntegers.lean` | Decl-name diff: `0` unique declarations (86/86 in owner). |
| `lean4/AlephCore/5.3.GaussianRationals.lean` | `PROVABLY_REDUNDANT` | `fm/lean/Aleph/0.1.5.4.0.GaussianLocalization.lean` | Decl-name diff: `0` unique declarations (121/121 in owner). |
| `lean4/AlephCore/1.10.TowerPolicies.lean` | `PROVABLY_REDUNDANT` | `fm/lean/Aleph/0.1.5.5.0.LiftSchedules.lean` | Decl-name diff: `0` unique declarations (79/79 in owner). Only caller `7.1.GenesisCapacityAndHorizon.lean` rewired directly (no shim). |
| `lean4/AlephCore/5.4.SnSyntaxDescent.lean` | `RETAINED_UNRESOLVED` | Retained in place | Decl-name diff found `12` unique declarations (`liftStage_sectionLift`, `retraction_stage_strict`, etc.) not identically named in `0.4.4.0.{123..125}`. |
| `lean4/AlephCore/4.0.ConstructiveSynthesis.lean` | `RETAINED_UNRESOLVED` | Retained in place | Decl-name diff found `146` declarations not identically named in other `AlephCore/` or `Aleph` root files. Pending line-by-line parity check. |
| `lean4/Historical/MinusOneToToe.lean` | `RETAINED_UNRESOLVED` | Retained in place | Decl-name diff found `177` declarations not identically named in `AlephCore/` or `Aleph` root files (not a `lakefile.toml` target). |

---

## 3. `experiments/006_below_above_outside_lean/` (35 tracked + 3 added = 38 files accounted for; 34 retired, 4 retained + pointer `README.md`)

| Source Path(s) | Count | Disposition | Destination | Reason |
| --- | ---: | --- | --- | --- |
| `lean4/ReportDecoderFiberLaw.lean` | 1 | `TRANSFERRED_LEAN` | `AlephCore.«000_FoundationalEquivalences»` | `decoder_preserves_fibers`, `finite_collapsed_no_decoder` derived from `AlephCore.Kernel` owners. |
| `lean4/DeterministicLocalPRBox.lean` | 1 | `TRANSFERRED_LEAN` | `AlephCore.«020_LiftForgetAndOperadBoundaries»` | `no_local_pr_box` (strictly scoped to deterministic local `Bool → Bool`). |
| `lean4/SpkUawdSnippet.lean` | 1 | `TRANSFERRED_LEAN` | `AlephCore.«020_LiftForgetAndOperadBoundaries»` | `mSep_not_iso_mCol`, `mSep_not_iso_mSwap`, `mCol_not_iso_mSwap`, `no_upper_safe_eq`. |
| `lean4/UAWD003.lean` | 1 | `TRANSFERRED_LEAN` | `AlephCore.«020_LiftForgetAndOperadBoundaries»` | `finite_underdetermination`, `minimal_residual_repair`, `RawTerm` executable IR. |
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

## 4. `atlas/ANA-004-WDP/` (431 tracked files accounted for)

Exact counts reconciled against `git ls-files atlas/ANA-004-WDP`: `code/` (7), `levels/` (62), `docs/01_substantiated/` (71), `docs/02_requiring_derivation/` (4), `docs/03_deletion_and_archive/` (73), `docs/04_roadmap_and_gaps/` (1), `docs/source_archive/` (5), `docs/` top-level (10), `scripts/` (16), `lean4/` (178 total: 123 `.lean` + 55 `axioms/*.txt`), top-level (`README.md`, `paper.md`, `paper_change_log.md`, `paper_claim_ledger.md` = 4). Total = 431.

### 4a. Migrated to `fm/lean/Math/WitnessedDifference/` (`TRANSFERRED_LEAN` — 7 files)

1. `lean4/WitnessedDifference/FiniteStateEffectReadout.lean` → `fm/lean/Math/WitnessedDifference/FiniteStateEffectReadout.lean` (repaired for Lean `v4.35.0`, fixed live broken import in `FiniteProcessComposition.lean`; axioms `[propext, Quot.sound]`).
2. `lean4/WitnessedDifference/DistinctImageCompletion.lean` → `fm/lean/Math/WitnessedDifference/DistinctImageCompletion.lean`.
3. `lean4/WitnessedDifference/QuantumImports.lean` → `fm/lean/Math/WitnessedDifference/QuantumImports.lean`.
4. `lean4/WitnessedDifference/CARResponseWitness.lean` → `fm/lean/Math/WitnessedDifference/CARResponseWitness.lean`.
5. `lean4/WitnessedDifference/TrotterCharPoly.lean` → `fm/lean/Math/WitnessedDifference/TrotterCharPoly.lean`.
6. `lean4/WdpSyntax.lean` → `fm/lean/Math/WitnessedDifference/WdpSyntax.lean`.
7. `lean4/WdpParser.lean` → `fm/lean/Math/WitnessedDifference/WdpParser.lean` (import updated to `WitnessedDifference.WdpSyntax`).

### 4b. Retired Redundant Material (`PROVABLY_REDUNDANT` / `HISTORICAL_GIT`)

- `lean4/` non-Mathlib duplicates (11 exact SHA-256 matches + 69 migrated non-Mathlib + 24 barrels/CLI/axiom wrappers) + 7 newly migrated above = **111 `.lean` files** retired from `ANA-004-WDP/lean4/`.
- `lean4/axioms/*.txt` (55 stale axiom log dumps) — superseded by live `fm/lean/` & `AlephCore.lean` `#print axioms`.
- `code/merged*` (7 non-executable concatenated blobs, ~8.4 MB) — `HISTORICAL_GIT`.
- `levels/` (62 pedagogical expansions) — `HISTORICAL_GIT`.
- `docs/03_deletion_and_archive/` (73) and `docs/source_archive/` (5) — `HISTORICAL_GIT`.
- `scripts/` (16 reference scripts) — **RETAINED** (`RETAINED_MATHLIB_DOWNSTREAM`) alongside `docs/01_substantiated/` because they include the stdlib checkers (`verify_guarded_schedule_topology.py`, `verify_sparse_chain_transport.py`, `check_guarded_coherence.py`, `verify_finite_derivations.py`, `verify_reasoning_refinement.py`) and `export_reading_sections.py` referenced by `ANA-004-WDP/README.md`.
- Total retired in `atlas/ANA-004-WDP/`: **313 files** (`code/` 7 + `levels/` 62 + `docs/03_deletion_and_archive/` 73 + `docs/source_archive/` 5 + `lean4/axioms/` 55 + 111 non-Mathlib `.lean` files). Total retained: **118 files**.

### 4c. Explicitly Retained Independent Downstream Material (`RETAINED_MATHLIB_DOWNSTREAM`)

- `README.md`, `paper.md`, `paper_change_log.md`, `paper_claim_ledger.md` — annotated with canonical consolidation pointer to `atlas/ANA-000-ALEPH/` and scoped as the downstream analytic/physical WDP monograph.
- `docs/01_substantiated/` (71), `docs/02_requiring_derivation/` (4), `docs/04_roadmap_and_gaps/` (1), and top-level `docs/` indexes (10) — contain unique written proofs (paired count-guard topology, sparse integral transport, preserver derivation, Meron/Trotter limits, `wd2_finite_distinction_carriers.tex`, `genesis_bridge_register.md`).
- **12 Mathlib-backed Lean files in `lean4/WitnessedDifference/`** (zero-Mathlib `fm/lean/Aleph/` cannot host them, and no `AlephExternal` equivalents exist):
  `EmpiricalModel.lean`, `PresentationCompletion.lean`, `DyadicCompactOpen.lean`, `ProtectedCharacterQuotient.lean`, `PresentationDuality.lean`, `AmplitudeBridge.lean`, `ClassicalCorner.lean`, `ClassicalPackage.lean`, `Composition.lean`, `InstrumentAdapter.lean`, `ToleranceAdapter.lean`, `PacketAdapter.lean`.

## Claim Hygiene Summary

1. **What it supports:** Every retired file has either a verified canonical owner or a recorded disposition recoverable from Git history; zero unverified unique Lean declarations or active frontier drafts are deleted.
2. **What it does not support:** Complete declaration-level parity for the 3 conservatively retained `ANA-000` files (`4.0`, `5.4`, `Historical/MinusOneToToe.lean`).
3. **Narrowest defensible claim:** On branch `consolidate/foundational-mathematics`, all retirements follow verified migration or exact duplication checks.
4. **Next test needed:** Perform line-by-line parity diff of `5.4.SnSyntaxDescent.lean` (12 decls) and `4.0.ConstructiveSynthesis.lean` (146 decls) against `fm/lean/Aleph/` in a follow-up PR.
