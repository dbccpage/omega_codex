# Verification Scripts & Read-Only Git Audit (`origin/main` and `N1`–`N4`)

**Auditor:** Lean 4 & Rust Developer (`lean_rust_dev_r1`)  
**Date (UTC):** 2026-11-19  
**Working Tree Observed:** `c:\Users\a343o\source\repos\omega_codex` on branch `owe-201-internal-former-grammar` (`591be97e7832fdd69ca10eff9d95fe0559487361`), dirty outside `experiments/gerunds_reunion_astra/`. All `origin/main` and `N1`–`N4` inspections below used read-only `git show` / `git cat-file` / `git ls-tree` / `git merge-base` without switching branches or modifying tracked files.

---

## 1. PowerShell Script Inspection & Read-Only Re-Run

### 1.1 Write-Behavior Inspection of the Four `.ps1` Scripts

All four scripts in `experiments/gerunds_reunion_astra/` were inspected before execution (`source_inspection`):

| Script | Output Target Behavior | Safe to Run Directly? |
|---|---|---|
| `verify_finite_checks.ps1` | Line 3 sets `$OutDir = Split-Path -Parent $MyInvocation.MyCommand.Path`; line 111 overwrites `(Join-Path $OutDir "finite_verification_receipt.json")`. | **No** — must run from an isolated temp directory. |
| `verify_g04_g07_and_neon.ps1` | Line 3 sets `$OutDir = Split-Path -Parent $MyInvocation.MyCommand.Path`; line 232 overwrites `(Join-Path $OutDir "g04_g07_and_neon_receipt.json")`. | **No** — must run from an isolated temp directory. |
| `verify_independent_claims.ps1` | Line 3 sets `$OutDir = Split-Path -Parent $MyInvocation.MyCommand.Path`; lines 488–503 hash `verify_independent_claims.ps1`, `finite_verification_receipt.json`, `verify_finite_checks.ps1`, `g04_g07_and_neon_receipt.json`, and `verify_g04_g07_and_neon.ps1` in `$OutDir`; line 656 overwrites `(Join-Path $OutDir "independent_verification_receipt.json")`. | **No** — must run from an isolated temp directory containing copies of the three `.ps1` scripts. |
| `export_n2_n4_bundle.ps1` | Line 293–294 overwrites `(Join-Path $ExpDir "N2_N4_EVIDENCE_BUNDLE.md")`. | **Not re-run** — inspected only (`source_inspection`). |

### 1.2 Isolated Temp-Directory Execution & Preserved Receipt Integrity

The three verification scripts (`verify_finite_checks.ps1`, `verify_g04_g07_and_neon.ps1`, `verify_independent_claims.ps1`) were copied to an isolated temporary directory (`$env:TEMP\teamwork_probe_46d197d431084509babb9418c5e207c3`), executed via `pwsh -NoProfile -File`, compared against the preserved JSON receipts in `experiments/gerunds_reunion_astra/`, and the temporary directory was deleted in a `finally` block.

**Preserved artifact SHA-256 verification (before and after re-run):**

| Preserved File | SHA-256 Before & After | Status |
|---|---|---|
| `independent_verification_receipt.json` | `5f2639f5b00f986b845d5679f13b4df811aba780ca4789c2840283c4b446d4f6` | Unchanged (`exact match`) |
| `finite_verification_receipt.json` | `438427c8f0d1b1e6c8c4995e124c184fe40c02f06bd866c68757d253d2d6a80f` | Unchanged (`exact match`) |
| `g04_g07_and_neon_receipt.json` | `cf6b3d728aea89265136201b3d9065b28a38a50a9cbbfbf8230191d3b8a86000` | Unchanged (`exact match`) |
| `N2_N4_EVIDENCE_BUNDLE.md` | `c9b0bf79e471aa9b66088b0254cce5d325e6b815268d9d5c642ae680cfa6f17b` | Unchanged (`exact match`) |

**Execution results (`exact_finite_check`):**

1. **`verify_finite_checks.ps1`**: Exit code `0`. Semantic field-by-field comparison against preserved `finite_verification_receipt.json` matches on every field (`checked_utc` excluded; note that PowerShell `@{ ... }` unordered hashtables serialize keys in varying hash order across runs, so raw compressed JSON strings differ only in key order while every key/value pair matches).
   - `composition_32_cases`: `32/32` (`all_passed = true`).
   - `reindexing_32_cases`: `32/32` (`all_passed = true`).
   - `counterexample_non_bijective`: `chi_f = 1`, `chi_g = 1`, `chi_gf = 1`, `breaks_xor_law = true`.
   - `counterexample_changed_middle`: `chi_uv = 1`, `chi_vprime_w = 1`, `chi_uw = 1`, `breaks_xor_law = true` (uses `u=0, v=1, v'=0, w=1`).
   - `g04_three_row_collision`: `distinct_inputs = 1`, `distinct_targets = 3`, `exact_decoder_exists = false`.
   - `enriched_report_concordance_8_cases`: `8/8` (`all_passed = true`).

2. **`verify_g04_g07_and_neon.ps1`**: Exit code `0`. Semantic field-by-field comparison against preserved `g04_g07_and_neon_receipt.json` matches on every field (`checked_utc` and unordered hashtable key serialization order excluded).
   - `two_look_card_check`: `25` pairs (`4` licensed, `21` unlicensed), `lr_word_fibre_count = 4`, `lr_word_fibre_targets = ["Some(1)", "None"]`, `exact_word_pair_decoder_exists = false`, `enriched_word_and_foil_bit_decodes = true`.
   - `g06_tonal_bridge_outcomes`: `NoWarrantedJudgement` has `predicted_sign = null` even though `entry_premises = "centre_fig,left_foil,left_darker"` (discrepancy documented in `REVIEW_SYNTHESIS_AND_RECEIPTS.md` §3.2 and corrected in `verify_independent_claims.ps1`).
   - `g04_truthful_tag_control`: `one_bit_repairs_two_source_present_cases = true`, `three_valued_tag_repairs_all_three_cases = true`.
   - `g05_chsh_exact_checks`: `16` rows (`8` `+2`, `8` `-2`), `certificate_2_minus_S_eq_4_m_minus_holds = true`, `postselection_selected_S = 4`, `postselection_all_trials_S = "3/2"`, `flat_margin_exact_rational = "9281867878 / 2997924580000000"`, `gt_3_09_us = true`, `lt_3_10_us = true`. Note (`source_inspection`): lines 121–124 hardcode `$selE = @(1, 1, 1, -1)` and `$allE_num = @(1, 1, 1, 0)` instead of simulating the 8 `(u, v, r)` tuples.
   - `neon_g07_passage_map_checks`: `moduli_1_to_80_colliding_40_and_2 = [1, 2, 19, 38]`, `m4_direct = 0`, `m4_twoStep = 2`, `m4_winded_44 = 0`, `engine_gate_g04_lex_first_min_residue = [0, 1]`.

3. **`verify_independent_claims.ps1`**: Exit code `0`. Exact compressed JSON match (`True`) against preserved `independent_verification_receipt.json` (normalizing `checked_utc` and the hashes of the two re-generated sibling receipts inside `$tmp`).
   - Uses `[ordered]@{ ... }` and `System.Numerics.BigInteger` exact rationals (`Add-Rat`, `Sub-Rat`, `Mul-Rat`, `Eq-Rat`, `Gt-Rat`, `Lt-Rat`).
   - Enumerates all 8 `(u, v, r)` tuples directly in Group 9 (`postselection_counterexample`, producing `S_post = 4`, `S_all = 3/2`, uniform `1/4` double-click rate, uniform `1/2` marginals) rather than hardcoding `E`.
   - Uses `u=0, v=0, v'=1, w=0` (`chi_uv=0, chi_vprime_w=1, chi_uw=0`, `breaks_xor=true`) for Group 4 `changed_middle`.
   - Corrects `NoWarrantedJudgement.predicted_sign` to `"+"` under `entry_premises_status = "assumed_for_this_case"`, leaving `experienced_manner_judgement = null` and `tonal_bridge = null`, and sets `experiential_manner_bridge_status = "open_non_derivable"` separately from `exact_arithmetic_passed = true`.
   - Adds `32`-case arbitrary anchoring (`F o b_u = b_v o f`) in Group 3 (`32/32`), `in_domain_reunion_walk_116_vs_44` (7-step walk `0->2` tally `116`, `gi^116 = gi^40`, vs `44` out-of-domain), non-faithful carrier `{+1, -1}, z=-1, m=4, d=2` in Group 12, and Section 7 rational Bell fixtures (`isoT 3 2` equivalent `P00=P01=P10=(5/12,1/12,1/12,5/12)`, `P11=(1/12,5/12,5/12,1/12)` giving `S = 8/3`, `2 - S = -2/3 < 0`; uniform control `w_t = 1/16` giving `S = 0`, `2 - S = 2 = 4 * 1/2`).
   - **Important script-vs-`G09` hash discrepancy (`source_inspection`):** `G09_bell_marginal_integration_output.md` (line 79, timestamp `14:34:06`) records `checker SHA-256 70f1950430918001d1a2da15444950324ce63ad013ed6a8d5a1720dd76292518`, whereas the current `verify_independent_claims.ps1` (timestamp `14:38:13`) has SHA-256 `284b761d0c2ff96ccf8decbb04ae7cc939ea700ed4f344ba4d8bef43b84578be`, matching `independent_verification_receipt.json` (timestamp `14:38:18`). Thus `verify_independent_claims.ps1` was updated 4 minutes after `G09` completed.

---

## 2. Read-Only `git show` Audit of `origin/main` and `N1`–`N4`

### 2.1 Commit Resolution, Ancestry & Branch Placement

| Tag | Full 40-Char SHA | Commit Date | Containing Branches | Ancestor of `origin/main` (`c2459e87`)? | Merge-Base w/ `origin/main` | Actual Commit Subject |
|---|---|---|---|---|---|---|
| `origin/main` | `c2459e8700cea40e0d9287dcf48fd0f267dbc50c` | `2026-11-19T10:46:58-05:00` | `remotes/origin/main`, `stage-10-self-improvement` | `true` (HEAD) | `c2459e87...` | `Stage 10: Self-improvement adoption gate and ReachCheckerAsReach (DER-14900..DER-14901) (#344)` |
| `N1` | `40baab7b09c37182eba90b447afddadae48c2daa` | `2026-11-18T21:39:06-05:00` | `origin/main`, `origin/HEAD`, `owe-201-*`, `stage-8..10` | `true` | `40baab7b...` | `Re-export CheckedGaussInt from relativity_stage7 for TwoCompSpinorState::new_checked (#339)` |
| `N2` | `57939fb502e184eef8c064774130b3e9aa3b4ac9` | `2026-11-18T22:01:02-05:00` | `w1/gate0-correspondence` (local only) | `false` | `17dab78bac882bfba8a4562b76df6bfb1da43496` | `Gate 0 (H_correspondence, DER-15009): finite translation maps, nonabelian shadow collisions, and Regge-to-cut correspondence limits` |
| `N3` | `c3704b8b25726fa76f0a38dc76125383991a94d9` | `2026-11-18T23:20:10-05:00` | `w2/t1c-reasoning-refinement` (local only) | `false` | `17dab78bac882bfba8a4562b76df6bfb1da43496` | `Test 1c (DER-15020..15022): Residue refinement, sample vs drift, and continuation recovery` |
| `N4` | `41ef3500ac107382b4c7d69f6a09a178f726033d` | `2026-11-19T00:03:38-05:00` | `w2/t4-engine-adapter` (local only) | `false` | `17dab78bac882bfba8a4562b76df6bfb1da43496` | `Test 4 (DER-15050): Engine obstruction gate Lean adapter and anomalon#1715 provenance link` |

**Key Git Structure Findings (`source_inspection`):**
1. **`N1` commit SHA (`40baab7b09c37182eba90b447afddadae48c2daa`)** is PR #339 (touching only 3 lines in `code/rust/src/spine/information/relativity_stage7.rs`), NOT a commit introducing `DER-14602`. Rather, `40baab7b` was the `origin/main` baseline commit at the start of the `gerunds_reunion_astra` experiment, and `DER-14602` (`QuadraticPathHolonomy.lean`, `dag/derivations/08_spine/der_14600_quantum_stage6.md`) was already merged prior to `40baab7b`.
2. **`N2`, `N3`, `N4` fork from `17dab78bac882bfba8a4562b76df6bfb1da43496`** (the first parent of `40baab7b`), sit on three unpushed local branches, and are **not** ancestors of `origin/main` (`c2459e87`).
3. **Why `N2_N4_EVIDENCE_BUNDLE.md` blob SHA-256s differ from raw `git cat-file blob` SHA-256s (`source_inspection`):** `export_n2_n4_bundle.ps1` calls `git show` into PowerShell line arrays and joins with ``"`n"`` without a trailing newline, then hashes that UTF-8 string (`Get-TextSha256`). Actual raw git blob bytes include trailing newlines (and/or CRLF where committed), so raw blob SHA-256 differs from the bundle-printed string SHA-256 (e.g., `FiniteCorrespondenceGate.lean` raw `60,288` bytes SHA-256 `44c5f1002333dbb269c3a08e7f944f4455a9438258727ef3588ce7c54d1c6ad7` vs bundle `59,251` chars SHA-256 `bac95ee7b396e35d6cc67943085895f973cc130178f7fc7721d5977f44dd0fbb`).

### 2.2 Referenced Lean Modules: `N1` (`40baab7b`) vs `origin/main` (`c2459e87`)

All 13 Lean modules referenced across `G01`–`G09` are **byte-identical** between `40baab7b` (`N1`) and `c2459e87` (`origin/main`), pin `leanprover/lean4:v4.33.0` (`lean-toolchain`), appear in `lakefile.toml` roots at `origin/main`, and contain **zero** `sorry`, `admit`, or `axiom` declarations (`source_inspection`). Committed repository Lean receipts at `origin/main` match raw git blob SHA-256s (`source_inspection` of receipt files; no fresh `lake build` run in this review):

| Module Path | Blob SHA-256 (`origin/main` & `N1` identical) | Lines | `sorry`/`admit`/`axiom` | Committed Repo Receipt SHA Match (`c2459e87`) |
|---|---|---:|---:|---|
| `lean4/WitnessedDifference/ChshRepairFloor.lean` | `816813f7490a95c85784e10108d60109b4b756d8d5b8650edc3b53de9c3370dc` | 734 | 0 | Match (`wdp_chsh_repair_floor_verification.json`, Lean `4.33.0`, `["Quot.sound","propext"]`) |
| `lean4/WitnessedDifference/NoSignallingCore.lean` | `e9c5714fdd436b13a4a6df472b99a1af4c51ff151669f77e9b8a01f61a6b0e91` | 239 | 0 | Match (`no_signalling_core/lean.json`, Lean `4.33.0`, `["Quot.sound","propext"]`) |
| `lean4/WitnessedDifference/SignedBellReconstruction.lean` | `6b1d61521d653d9dfcb20a8f662a2215456c498b2a8c7596459645a58dd8d826` | 213 | 0 | Match (`signed_bell_reconstruction/lean.json`, Lean `4.33.0`, `["Quot.sound","propext"]`) |
| `lean4/WitnessedDifference/LocalGlobalObstructionSchema.lean` | `5b0ffcaf838a83b15ad4710adb3b641767a2bc4bfb92f894f6c1fb418ef06427` | 600 | 0 | Match (`wdp_local_global_obstruction_schema_verification.json`, Lean `4.33.0`, `["Quot.sound","propext"]`) |
| `lean4/Reasoning/WalkHolonomy.lean` | `a6ed1cf1a45a94dd16e7a9f0f51348a61d8c42bb130d550f78cbe5d3a30d2cc9` | 183 | 0 | Match (`reasoning_walk_holonomy_verification.json`, Lean `4.33.0`, `["Quot.sound","propext"]`) |
| `lean4/Reasoning/ReportDescent.lean` | `caf5f2220bade7199aa8260745efb5639c73d6f76f689ae83a75e89aeecc3d2e` | 204 | 0 | Match (`reasoning_report_descent_verification.json`, Lean `4.33.0`, `["Quot.sound","propext"]`) |
| `lean4/WitnessedDifference/QuadraticPathHolonomy.lean` | `fc0d2ce2eff159ba42a8601f4b24a3abcefa46e60abee6f4e3285c605c27a1a1` | 323 | 0 | Match (`wdp_quadratic_path_holonomy_verification.json`, Lean `4.33.0`, `["Quot.sound","propext"]`) |

*(Also inspected and verified unchanged between `40baab7b` and `c2459e87` with 0 `sorry`/`admit`/`axiom`: `ReportClosure.lean` [208 lines], `PathAction.lean` [275 lines], `QuadraticPathSum.lean` [326 lines], `SideRecordMinimum.lean` [501 lines], `OccurrenceLadder.lean` [564 lines], `SequentialRetention.lean` [260 lines].)*

### 2.3 Inspection of `N2`, `N3`, `N4` Lean & Rust Artifacts

| Commit | Files Added/Modified | Lean Lines & `sorry`/`admit`/`axiom` Check | Rust Mirror & Test Targets | Verification Evidence in Commit |
|---|---|---|---|---|
| **N2** (`57939fb5...`) | 8 files (`lakefile.toml`, `FiniteCorrespondenceGate.lean`, `finite_correspondence_gate.rs`, `information.rs`, `checks_g07/Cargo.toml`, `test_finite_correspondence_gate.rs`, `test_finite_correspondence_gate_mutations.rs`, `der_15009_finite_correspondence_gate.md`) | `1,191` lines (`1,056` non-blank); **0** `sorry`/`admit`/`axiom`; 40 `#print axioms` checks present in Lean source. | `1,083` lines in Rust mirror; 4 unit/integration tests in `test_finite_correspondence_gate.rs` + mutation suite `test_finite_correspondence_gate_mutations.rs`. | `reported_result` inside `der_15009`: claims 40 theorems `{propext, Quot.sound}`, 4/4 Rust tests, 6/6 Lean mutations rejected. No committed `lean_receipts/*.json` inside `N2`. |
| **N3** (`c3704b8b...`) | 10 files (`lakefile.toml`, `ResidueRefinement.lean`, `residue_refinement.rs`, `information.rs`, `checks_g07/Cargo.toml`, `test_residue_refinement.rs`, `test_residue_refinement_mutations.rs`, `der_15020`, `der_15021`, `der_15022`) | `3,372` lines (`3,168` non-blank); **0** `sorry`/`admit`/`axiom`; 46 `#print axioms` checks present in Lean source. | `890` lines in Rust mirror; 4 tests in `test_residue_refinement.rs` + mutation suite `test_residue_refinement_mutations.rs`. | `reported_result` inside `der_15020..15022`: claims `{propext, Quot.sound}` on all theorems, Rust tests, and `M06` Lean mutation rejection. No committed `lean_receipts/*.json` inside `N3`. |
| **N4** (`41ef3500...`) | 8 files (`lakefile.toml`, `EngineObstructionGate.lean`, `engine_obstruction_gate.rs`, `information.rs`, `checks_g07/Cargo.toml`, `test_engine_obstruction_gate.rs`, `test_engine_obstruction_gate_mutations.rs`, `der_15050_engine_obstruction_gate.md`) | `927` lines (`848` non-blank); **0** `sorry`/`admit`/`axiom` declarations (`1` regex hit is the doc comment `zero sorry, zero admit`); 25 `#print axioms` checks present in Lean source. | `580` lines in Rust mirror; 4 tests in `test_engine_obstruction_gate.rs` (including SHA-256 check against `17dab78b:dag/derivation_dag.json` and `anomalon#1715` provenance record) + mutation suite. | `reported_result` inside `der_15050`: claims 25 theorems `{propext, Quot.sound}`, 4/4 Rust tests, 6/6 Lean mutations rejected, `anomalon#1715` (`da87c7b3dea`) unmerged draft PR. No committed `lean_receipts/*.json` inside `N4`. |

*(Scope note: No `lake build` or `cargo test` was executed on `origin/main` or `N2`–`N4` in this review; committed receipt hashes in `origin/main` and `reported_result` claims in `N2`–`N4` are classified strictly separately from fresh `kernel_build`.)*
