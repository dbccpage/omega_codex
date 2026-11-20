# Lean 4, Rust & Verification Receipt Review (R1 Initial Specialist Report)

**Role:** Lean 4 & Rust Developer (`lean_rust_dev_r1`)  
**Date (UTC):** 2026-11-19  
**Companion Audit:** [`00_verification_and_git_audit.md`](00_verification_and_git_audit.md)

---

## 1. Primary Sources, Scripts & Git Objects Independently Inspected

### 1.1 Experiment Corpus & Verification Scripts (`experiments/gerunds_reunion_astra/`)

- **Primary source notes & prompts:**
  - `gerunds_reunion_master_notes_and_astra_prompts.md` (`v0.3`, 338,768 bytes, SHA-256 `27f8117a0bdceb750281027a72612cb81a2e5cc5376662063a9c0efd928cdd6d`)
  - `calculus_of_gerunds_gemini_prompt_pack.md` (`v0.2` header, 61,002 bytes)
  - `reunion_problem_working_note_v01.md` (48,464 bytes)
- **All 11 Codex Astra (`gpt-6.2-astra`) public outputs & manifest:**
  - `G01_output.md`, `G02_output.md`, `G03_output.md`, `G03_addendum_output.md`, `G04_output.md`, `G05_output.md`, `G06_output.md`, `G06_followup_output.md`, `G07_output.md`, `G07_pinned_neon_output.md`, `G09_bell_marginal_integration_output.md`, `run_manifest.json`
- **Verification & export scripts and preserved receipts:**
  - `verify_finite_checks.ps1` -> `finite_verification_receipt.json` (SHA-256 `438427c8f0d1b1e6c8c4995e124c184fe40c02f06bd866c68757d253d2d6a80f`)
  - `verify_g04_g07_and_neon.ps1` -> `g04_g07_and_neon_receipt.json` (SHA-256 `cf6b3d728aea89265136201b3d9065b28a38a50a9cbbfbf8230191d3b8a86000`)
  - `verify_independent_claims.ps1` -> `independent_verification_receipt.json` (SHA-256 `5f2639f5b00f986b845d5679f13b4df811aba780ca4789c2840283c4b446d4f6`)
  - `export_n2_n4_bundle.ps1` -> `N2_N4_EVIDENCE_BUNDLE.md` (SHA-256 `c9b0bf79e471aa9b66088b0254cce5d325e6b815268d9d5c642ae680cfa6f17b`)
- **Prior syntheses & reviews (inspected critically, not copied):**
  - `REVIEW_G01_G03.md`, `REVIEW_G04_G07.md`, `REVIEW_SYNTHESIS_AND_RECEIPTS.md`, `REVIEW_G05_G07_FOLLOWUP_REREVIEW.md`, `CONSOLIDATED_DISCUSSION_AND_ASTRA_SYNTHESIS_v2.md`, `REVIEW_PACKET_v2.md`
- **Governance:** `AGENTS.md`, `CONTRIBUTING.md`.

### 1.2 Git Commits & Objects Inspected Read-Only via `git show` / `git cat-file`

- **`origin/main` (`c2459e8700cea40e0d9287dcf48fd0f267dbc50c`):**
  - `lean-toolchain` (`leanprover/lean4:v4.33.0`), `lakefile.toml`
  - `lean4/WitnessedDifference/ChshRepairFloor.lean` (blob SHA-256 `816813f7490a95c85784e10108d60109b4b756d8d5b8650edc3b53de9c3370dc`)
  - `lean4/WitnessedDifference/NoSignallingCore.lean` (blob SHA-256 `e9c5714fdd436b13a4a6df472b99a1af4c51ff151669f77e9b8a01f61a6b0e91`)
  - `lean4/WitnessedDifference/SignedBellReconstruction.lean` (blob SHA-256 `6b1d61521d653d9dfcb20a8f662a2215456c498b2a8c7596459645a58dd8d826`)
  - `lean4/WitnessedDifference/LocalGlobalObstructionSchema.lean` (blob SHA-256 `5b0ffcaf838a83b15ad4710adb3b641767a2bc4bfb92f894f6c1fb418ef06427`)
  - `lean4/Reasoning/WalkHolonomy.lean` (blob SHA-256 `a6ed1cf1a45a94dd16e7a9f0f51348a61d8c42bb130d550f78cbe5d3a30d2cc9`)
  - `lean4/Reasoning/ReportDescent.lean` (blob SHA-256 `caf5f2220bade7199aa8260745efb5639c73d6f76f689ae83a75e89aeecc3d2e`)
  - `lean4/WitnessedDifference/QuadraticPathHolonomy.lean` (blob SHA-256 `fc0d2ce2eff159ba42a8601f4b24a3abcefa46e60abee6f4e3285c605c27a1a1`)
  - `lean4/WitnessedDifference/PathAction.lean`, `lean4/WitnessedDifference/QuadraticPathSum.lean`, `lean4/Reasoning/ReportClosure.lean`, `lean4/SideRecordMinimum.lean`, `lean4/OccurrenceLadder.lean`, `lean4/WitnessedDifference/SequentialRetention.lean`, `lean4/CognitiveWarfare/ProbabilisticGluing.lean`
  - Repository Lean receipts at `origin/main`: `wdp_chsh_repair_floor_verification.json`, `no_signalling_core/lean.json`, `signed_bell_reconstruction/lean.json`, `wdp_local_global_obstruction_schema_verification.json`, `wdp_quadratic_path_holonomy_verification.json`, `reasoning_walk_holonomy_verification.json`, `reasoning_report_descent_verification.json`.
- **`N1` (`40baab7b09c37182eba90b447afddadae48c2daa`):** Ancestor of `origin/main`; PR #339 touching `code/rust/src/spine/information/relativity_stage7.rs`; `DER-14602` (`dag/derivations/08_spine/der_14600_quantum_stage6.md`, `QuadraticPathHolonomy.lean`) already merged prior to `40baab7b`.
- **`N2` (`57939fb502e184eef8c064774130b3e9aa3b4ac9`, local `w1/gate0-correspondence`, not in `origin/main`):** `FiniteCorrespondenceGate.lean` (raw blob SHA-256 `44c5f1002333dbb269c3a08e7f944f4455a9438258727ef3588ce7c54d1c6ad7`), `finite_correspondence_gate.rs`, `test_finite_correspondence_gate.rs`, `test_finite_correspondence_gate_mutations.rs`, `der_15009_finite_correspondence_gate.md`, `lakefile.toml`, `checks_g07/Cargo.toml`.
- **`N3` (`c3704b8b25726fa76f0a38dc76125383991a94d9`, local `w2/t1c-reasoning-refinement`, not in `origin/main`):** `ResidueRefinement.lean` (raw blob SHA-256 `793465a45c6e664cfe6abc83775ead47b8b6d29c0d0b6bf91785ca0b428f52a2`), `residue_refinement.rs`, `test_residue_refinement.rs`, `test_residue_refinement_mutations.rs`, `der_15020_residue_refinement.md`, `der_15021_sample_vs_drift.md`, `der_15022_continuation_recovery.md`, `lakefile.toml`, `checks_g07/Cargo.toml`.
- **`N4` (`41ef3500ac107382b4c7d69f6a09a178f726033d`, local `w2/t4-engine-adapter`, not in `origin/main`):** `EngineObstructionGate.lean` (raw blob SHA-256 `7032713bd3980e6807be1e647fdcb04fe5453d5e722c39a0d7a8334fd33b4d8d`), `engine_obstruction_gate.rs`, `test_engine_obstruction_gate.rs`, `test_engine_obstruction_gate_mutations.rs`, `der_15050_engine_obstruction_gate.md`, `lakefile.toml`, `checks_g07/Cargo.toml`.

---

## 2. Best Claim of What Has Been Established (Partitioned by Evidence Kind)

| Evidence Kind | Established Claims (Strictly Scoped) |
|---|---|
| **`source_inspection`** | 1. At `origin/main` (`c2459e87`) and `N1` (`40baab7b`), all 13 referenced Lean 4.33 modules are byte-identical, contain zero `sorry`/`admit`/`axiom` declarations, and reside in `lakefile.toml` roots. 2. All 7 inspected repository Lean receipts at `origin/main` match exact raw git blob SHA-256s with `lean_version: 4.33.0` and `allowed_axioms: ["Quot.sound", "propext"]`. 3. `ChshRepairFloor.IsLocal D l`, `isoT 3 2` (scale `12`, score `32`), `iso_not_local`, `scaleT`, `score_scale`, `local_score_bound`, and `uniformT` (`uniform_extension_not_matched.1 : IsLocal 16 uniformT`) exist verbatim at `origin/main` and express the finite rational Bell marginal problem proposed in `G05`/`G09`. 4. `WalkHolonomy.reunion` (`twoStep = 2`, `direct = 40`, `reunion_scream : 40 - 2 = 38`), `QuadraticPathHolonomy.walkPhase`, `QuadraticPathSum.iph`, and `ReportDescent.Descends` / `descends_iff_fibre_constant` exist verbatim at `origin/main` with exact signatures matching `G07_pinned_neon`'s proposed adapter (requiring `A : Type` rather than `Type g` and `[DecidableEq A]`). 5. `N2`–`N4` exist on local unpushed branches forked from `17dab78b`, are absent from `origin/main`, contain zero `sorry`/`admit`/`axiom` declarations, and include Rust mirrors and test/mutation suites. |
| **`exact_finite_check`** | Isolated read-only re-run of `verify_finite_checks.ps1`, `verify_g04_g07_and_neon.ps1`, and `verify_independent_claims.ps1` exited `0` with all preserved receipts unchanged and every check passing: `32/32` composition and `32/32` reindexing cases; `8/8` canonical and `32/32` arbitrary-anchor concordance cases; non-bijective and changed-middle XOR failures; `G04` 1-input/3-target non-decoding and 1-bit/3-value tag repairs; 25-pair two-look table (`4` licensed, `21` unlicensed, `LR` fibre mixing `Some(1)` and `None`); 16 CHSH deterministic rows (`8` `+2`, `8` `-2`); 8-tuple `(u,v,r)` postselection control (`S_post = 4`, `S_all = 3/2`); exact flat causal margin (`4640933939/1498962290000000 s` in `(3.09 us, 3.10 us)`); canonical mod-`m` (`1..80`) collision divisors `{1,2,19,38}`, `116 = 2 + 38*3` valid `reunion` walk vs `44` out-of-domain, and `{+1,-1}, z=-1, m=4, d=2` counterexample; `(0,1)` lex-first collision on `G04`'s 3-row table; and exact rational Bell fixtures (`P00=P01=P10=(5/12,1/12,1/12,5/12), P11=(1/12,5/12,5/12,1/12)` yielding `S = 8/3`, `2 - S = -2/3`; uniform `1/16` yielding `S = 0`, `2 - S = 2`). |
| **`paper_proof`** | 1. Marked two-element selective comparison `chi(f; u, v)` obeys reindexing invariance and XOR composition on bijections sharing the identical middle `(A_v, s_v)`, and enriched anchored reports (`F o b_u = b_v o f`) with source links `H_u, H_v` recover `chi` (`G03_addendum`). 2. On `WalkHolonomy.reunion`, `iph C z m 40 = iph C z m 2 <-> iph C z m 38 = C.one` (multiplying by `iph C z m (-2)` without ambient carrier cancellation) characterizes two-route integer descent via `ReportDescent.descends_iff_fibre_constant` (`G07_pinned_neon`). 3. `2 - S(marg w) = 4 * m_- >= 0` for normalized nonnegative weights on the 16 response rows (`G05`), and `scaleT k (isoT 3 2)` excludes rational common denominators `12k` (`k > 0`) via `score_scale` and `local_score_bound` (`G09`). |
| **`kernel_build`** | **NOT RUN in this review.** Neither `lake build`, `lake env lean`, nor `cargo test --offline --workspace` was executed against `origin/main`, `N1`–`N4`, `G09`'s `/tmp/G09Review.lean`, or `G07_pinned_neon`'s proposed `ReunionPhaseReadout.lean`. (Working tree is checked out on `owe-201-internal-former-grammar` with uncommitted edits outside `experiments/gerunds_reunion_astra/`.) |
| **`stipulated_case`** | The 3-row `G04` comparison table (`HisLeftStoodOut`, `HisRightStoodOut`, `NoOriginatingReadingOccurred`), 5-state 25-pair two-look fixture, and 3-case `G06` tonal card (`ConspicuousByPaleness`, `ConspicuousOnlyByOutline`, `NoWarrantedJudgement`) are stipulated finite test models, not empirical observations of travellers or experienced manner (`experiential_manner_bridge_status = "open_non_derivable"`). |
| **`reported_result`** | 1. All 11 `gpt-6.2-astra` outputs (`G01`–`G09`) were generated by tools-disabled API calls (verified in `run_manifest.json`). 2. All Lean theorem counts, `#print axioms` checks, `4/4` Rust tests, `6/6` Lean mutation rejections, and `anomalon#1715` (`da87c7b3dea`, `60` frozen cases `TP=21, TN=39, FP=0, FN=0`, `261` Rust / `66` Python tests) recorded inside `N2`–`N4` (`der_15009`, `der_15020..15022`, `der_15050`) are `reported_result`s recorded in those local commits; `N2`–`N4` contain no committed `lean_receipts/*.json` files. |

---

## 3. Lean 4, Rust & Verification Receipt Assessment

### 3.1 Verification of `origin/main` Lean Signatures vs `G09` and `G07_pinned_neon`

1. **`G09_bell_marginal_integration_output.md` vs `origin/main` (`c2459e87`) — confirmed accurate on types, with one timing/hash caveat:**
   - `ChshRepairFloor.IsLocal (D : Nat) (l : Nat → Int) : Prop` (`ChshRepairFloor.lean` line 264) matches `G09`'s characterization.
   - `isoT (n : Nat) (i : Int) (j : Nat) : Int`, `iso_score : score (isoT n i) = 16 * i`, `iso_not_local : (n : Int) < 2 * i → ∀ D, ¬ IsLocal D (isoT n i)`, `scaleT k p`, `score_scale`, `local_score_bound`, `uniformT : Nat → Int := fun _ => 4`, and `uniform_extension_not_matched : IsLocal 16 uniformT ∧ l1 p34 uniformT = 48` all exist verbatim in `ChshRepairFloor.lean`.
   - `NoSignallingCore.aliceMarg` / `bobMarg`, `SignedBellReconstruction.deterministic_chsh`, `ProbabilisticGluing.deterministic_scores`, and `LocalGlobalObstructionSchema.LocalGlobalSystem` all exist verbatim at `origin/main` with the cited roles.
   - **Discrepancy caught:** `G09_bell_marginal_integration_output.md` (line 79, `14:34:06`) records `checker SHA-256 70f1950430918001d1a2da15444950324ce63ad013ed6a8d5a1720dd76292518`, whereas the preserved `verify_independent_claims.ps1` (`14:38:13`) and `independent_verification_receipt.json` (`14:38:18`) have SHA-256 `284b761d0c2ff96ccf8decbb04ae7cc939ea700ed4f344ba4d8bef43b84578be`. Thus `verify_independent_claims.ps1` was modified 4 minutes after `G09` ran.
   - **Type-check note on `G09`'s `/tmp/G09Review.lean` snippet:** By inspection, `negativeCells`, `controls`, and `scaledExclusion` match the exact parameter order and types in `ChshRepairFloor.lean` and `NoSignallingCore.lean` (including `iso_not_local 3 2 (by decide)` where `by decide` discharges `(3 : Int) < 2 * 2`), remaining uncompiled until executed in an isolated `origin/main` worktree.

2. **`G07_pinned_neon_output.md` vs `N1` (`40baab7b`) / `origin/main` (`c2459e87`) — exact universe & signature audit:**
   - `PhaseCarrier (G : Type g)` (`PathAction.lean` line 183) provides `one`, `mul`, `mul_assoc`, `one_mul`, `mul_one` (no ambient cancellation required).
   - `iph (C : PhaseCarrier A) (z : A) (n : Nat) (k : Int) : A` and `iph_add` (`QuadraticPathSum.lean` lines 34–42) plus `walkPhase {A : Type g} {V E : Nat} (C : PhaseCarrier A) (z : A) (turnLen : Nat) (G : WalkHolonomy.Graph V E) {u v : Fin V} (γ : WalkHolonomy.Walk G u v) : A` (`QuadraticPathHolonomy.lean` line 50) match `G07_pinned_neon`'s paper proof.
   - **Universe-level catch for `ReunionPhaseReadout.lean`:** `ReportDescent.Descends` and `descends_iff_fibre_constant` (`ReportDescent.lean` lines 75–119) fix `K : Type` (`Type 0`, NOT `Type u`), with `[DecidableEq K]`. Hence `ReunionPhaseReadout.lean` must fix `A : Type` (not `Type g`) alongside `[DecidableEq A]` to apply `descends_iff_fibre_constant` directly.

### 3.2 Discrepancies Across Receipts, Scripts, and `N1`–`N4` Bundles

1. **`N1` SHA mislabeling risk:** `N2_N4_EVIDENCE_BUNDLE.md` and `G07_pinned_neon_output.md` label `40baab7b09c37182eba90b447afddadae48c2daa` as `N1 · DER-14602`. In git, `40baab7b` is PR #339 (`relativity_stage7.rs`), while `DER-14602` (`QuadraticPathHolonomy.lean`) was already merged prior to `40baab7b`; `40baab7b` is the pinned baseline commit at which `DER-14602` was inspected.
2. **LF-text vs raw-blob SHA-256 mismatch in `N2_N4_EVIDENCE_BUNDLE.md`:** Because `export_n2_n4_bundle.ps1` hashes LF-joined line arrays stripped of trailing newlines rather than raw `git cat-file blob` streams, every SHA-256 printed in `N2_N4_EVIDENCE_BUNDLE.md` Sections 3–5 differs from the true raw git blob SHA-256 (e.g., `FiniteCorrespondenceGate.lean`: bundle `bac95ee7...` vs raw blob `44c5f100...`).
3. **Hardcoded vs enumerated checks in `verify_g04_g07_and_neon.ps1`:** Lines 121–124 hardcode `$selE = @(1,1,1,-1)` and `$allE_num = @(1,1,1,0)`, and line 62 sets `NoWarrantedJudgement.predicted_sign = $null`. Both defects are corrected in `verify_independent_claims.ps1` (which enumerates the 8 `(u,v,r)` tuples and restores `predicted_sign = "+"`).
4. **Absence of committed Lean receipts in `N2`–`N4`:** Unlike `origin/main`'s 7 inspected modules (which each have matching committed `lean.json`/`*_verification.json` receipts), `N2`–`N4` contain `#print axioms` commands inside `.lean` sources and prose `reported_result` summaries in `der_150xx`, without committed machine-readable `lean_receipts/*.json` artifacts. Also `N4`'s `anomalon#1715` (`da87c7b3dea`) remains an unmerged draft PR (`OWE-11000` still open).

---

## 4. Unresolved Questions & Contestable Points (For Adversarial Falsification)

1. **Missing fresh `kernel_build` and Rust test execution:** No Lean file (`ChshRepairFloor`, `/tmp/G09Review.lean`, `ReunionPhaseReadout.lean`, or `N2`–`N4`) and no Rust crate (`checks_g07`, `finite_correspondence_gate`, `residue_refinement`, `engine_obstruction_gate`) has been freshly compiled or tested in an isolated worktree of `origin/main` (`c2459e87`) or `N2`–`N4`. Could `G09`'s `lake env lean /tmp/G09Review.lean` or `ReunionPhaseReadout.lean` hit a subtle Lean 4.33 elaboration or namespace/import issue (e.g. `ab`/`xb`/`yb`/`bb` visibility or `ReportDescent.Descends` universe `Type 0` restriction)?
2. **Real vs rational quantifier gap in Bell (`ChshRepairFloor`):** `ChshRepairFloor.IsLocal D p` only models integer-numerator/common-denominator `Nat` weights (`Q`-valued completions). Does `isoT 3 2` remain excluded over **real** weights `w : Assign → ℝ` (`Real`), and is any `Real`-valued bridge required for physical CHSH claims (`G05`) or strictly out of `S0_lean_core_host` scope?
3. **Hash-reproducibility defect in `export_n2_n4_bundle.ps1` and stale `G09` checker hash:** Should `N2_N4_EVIDENCE_BUNDLE.md` or our team report flag the raw-blob vs LF-stripped SHA-256 mismatch and the 4-minute post-`G09` edit to `verify_independent_claims.ps1` as audit findings?
4. **Structural algebra vs phenomenal content (`G02`/`G03_addendum`/`G06_followup`):** Even if `chi(f; u, v)` is formalized in Lean as pointed 2-element set comparison and `G04` is passed through `EngineObstructionGate.decideTable`, does ANY formal artifact in `origin/main` or `N1`–`N4` distinguish an experienced figure/foil relation from an arbitrary 1-bit tag? (On `source_inspection`, the answer is no: `S4_retention_state_bit` and `OWE-11004` remain open.)
5. **Unpushed `N2`–`N4` branches and dirty working tree:** Since `N2`–`N4` sit on local branches forked from `17dab78b` and the active worktree is dirty on `owe-201-internal-former-grammar`, any claim treating `N2`–`N4` as part of `origin/main` is false.

---

## 5. Candidate Next Targets (Prioritized from Lean 4 / Rust Perspective)

1. **Execute isolated `origin/main@c2459e87` Lean kernel check for `G09` Bell integration (Priority 1):** Using a clean temporary `git worktree` at `c2459e87` (leaving the main worktree untouched), run `lake build WitnessedDifference.ChshRepairFloor WitnessedDifference.NoSignallingCore` and compile/run `G09Review.lean` (verifying `negativeCells`, `controls`, `scaledExclusion`, and `#print axioms`) to convert `G09` from `source_inspection` + `paper_proof` to a genuine `kernel_build` receipt.
2. **If a second Lean slice is separately authorized, implement `lean4/WitnessedDifference/ReunionPhaseReadout.lean` on `origin/main@c2459e87` (Priority 2, mutually exclusive with running both unapproved):** Fix `A : Type` (`Type 0`) and `[DecidableEq A]` to satisfy `ReportDescent.descends_iff_fibre_constant`, formalize `Descends q a ↔ iph C z m 38 ≠ C.one` on `Fin 2` (`direct`, `twoStep`), include `m = 19` failure and conditional `m = 4` (`C.pow z 2 ≠ C.one`) controls, generate a source-bound Lean receipt, and add a Rust mutation/check test.
3. **Commit machine-readable Lean receipts and run isolated worktree checks for `N2`–`N4` before any merge (Priority 3):** In clean worktrees of `57939fb5`, `c3704b8b`, `41ef3500`, run `lake build` on each module, `cargo test --offline -p checks_g07` for the three `grp_c` suites, and `OMEGA_TEST_LEAN_MUTATIONS=1` mutation suites, recording `lean_receipts/*.json` and resolving `N4`'s `anomalon#1715` draft status.
4. **Fix raw-blob SHA-256 reporting in `export_n2_n4_bundle.ps1` (Priority 4, low-cost hygiene):** Optionally replace LF-joined text hashing with raw `git cat-file blob` byte hashing in future bundle exports so blob hashes match standard Git/SHA-256 tools.
5. **Formalize the real-vs-rational `IsLocal` bridge boundary or `G03_addendum` 2-element pointed-set algebra in Lean only if needed (Priority 5, low priority):** The 2-element XOR algebra is elementary; formalizing it in Lean adds value only if paired with an explicit `OWE-11004` operational interface, not as a substitute for solving `OWE-11004`.

---

## 6. 4-Part Artifact Summary

1. **What it supports:** All three PowerShell verification scripts pass (`exit 0`) in an isolated read-only re-run and match the preserved JSON receipts on all checked fields (with `verify_independent_claims.ps1` resolving `verify_g04_g07_and_neon.ps1`'s hardcoded postselection table and `NoWarrantedJudgement` `null`-sign bug); read-only `git show` confirms that `ChshRepairFloor`, `NoSignallingCore`, `SignedBellReconstruction`, `LocalGlobalObstructionSchema`, `WalkHolonomy`, `ReportDescent`, and `QuadraticPathHolonomy` exist verbatim at `origin/main@c2459e87` (identical to `N1@40baab7b`) with zero `sorry`/`admit`/`axiom` and matching repo receipt blob SHA-256s; and `N2`–`N4` exist on local unpushed branches with zero `sorry`/`admit`/`axiom` in their Lean sources and matching Rust mirror/test files.
2. **What it does not support:** Fresh `kernel_build` execution of any Lean module or Rust test suite (`lake build` and `cargo test` were not run on `origin/main` or `N2`–`N4`); live execution of `EngineObstructionGate.decideTable`; exclusion of real-valued (`Real`) CHSH weights beyond rational cleared-denominator `Nat` weights (`IsLocal`); inclusion of `N2`–`N4` in `origin/main`; or any derivation of `OWE-11003` physical calibration or `OWE-11004` experiential presence.
3. **The narrowest defensible claim:** Across `experiments/gerunds_reunion_astra/` and `origin/main@c2459e87`, the 14-group exact rational checks pass reproducibly without mutating preserved receipts, `ChshRepairFloor` + `NoSignallingCore` + `LocalGlobalObstructionSchema` already formalize the rational Bell marginal fixture (`isoT 3 2` / `uniformT`) proposed in `G05`/`G09`, and `WalkHolonomy` + `QuadraticPathHolonomy` + `ReportDescent` contain the exact declarations needed for `G07_pinned_neon`'s `ReunionPhaseReadout` adapter (requiring `A : Type` and `[DecidableEq A]`), while fresh Lean/Rust execution on `origin/main` and `N2`–`N4` and all `OWE-11003`/`OWE-11004` bridge obligations remain open.
4. **The next test needed:** In an isolated read-only `git worktree` of `origin/main@c2459e87`, execute `lake build WitnessedDifference.ChshRepairFloor WitnessedDifference.NoSignallingCore` and compile/run `G09Review.lean` via `lake env lean` (capturing exact exit code and `#print axioms` output) to convert `G09`'s source-inspection reuse mapping into a verified `kernel_build` receipt.
