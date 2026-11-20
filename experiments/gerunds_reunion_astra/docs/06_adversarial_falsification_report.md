# Adversarial Falsification Report (Stage 2 / R2)

**Role:** Adversarial Falsifier (`falsifier_r2`)  
**Date (UTC):** 2026-11-19  
**Deliverable:** `experiments/gerunds_reunion_astra/team_review/06_adversarial_falsification_report.md`  
**Repository Baseline:** `c:\Users\a343o\source\repos\omega_codex` (read-only `git show` / `git cat-file` / `git archive` into isolated `$env:TEMP`; zero working-tree edits outside this file, zero preserved experiment files modified).  
**Terms & Evidence Discipline:** Every claim below holds only on declared **terms** (`Terms`, `supplies_terms`, `holds_on`, `receipt`), obeys `AGENTS.md` § Terms and Claim Hygiene, and separates all six evidence kinds (`source_inspection`, `exact_finite_check`, `paper_proof`, `kernel_build`, `stipulated_case`, `reported_result`).

---

## 1. Summary of Empirical Challenges Executed in R2

Rather than accepting Stage 1 claims (`00`–`05`) or prior syntheses (`CONSOLIDATED_DISCUSSION_AND_ASTRA_SYNTHESIS_v2.md`, `REVIEW_PACKET_v2.md`) on trust, R2 executed direct read-only tests against primary sources, PowerShell verifiers, and git commit objects:

| Empirical Check | Method (Read-Only / Isolated `$env:TEMP`) | Outcome & Evidence Kind |
|---|---|---|
| **Lean 4.33 `G09Review.lean` vs `origin/main` (`c2459e87`)** | Extracted `lean-toolchain`, `lakefile.toml`, `EmpiricalModel.lean`, `EmpiricalRepair.lean`, `ChshRepairFloor.lean`, `NoSignallingCore.lean` via `git show`; ran `lake build` and `lake env lean G09Review.lean`. | **PASS (`BUILD_EXIT=0`, `G09_EXIT=0`)** (`kernel_build`): `negativeCells` (no axioms), `controls` (`[propext, Quot.sound]`), `scaledExclusion` (`[propext, Quot.sound]`). |
| **Lean 4.33 `N1` `ReunionPhaseReadout` probe (`40baab7b`)** | Extracted `lean4/` via `git archive`; tested literal `G07_pinned_neon` proof draft (`ProbeN1.lean`), repaired draft (`ProbeN1_ok.lean`), and `Type g` universe probe (`ProbeN1_uni.lean`). | **Draft FAIL (`EXIT=1`), Repaired PASS (`EXIT=0`), `Type g` FAIL (`EXIT=1`)** (`kernel_build`): confirms both elaboration sensitivity of uncompiled `paper_proof` snippets and `05`'s `Type 0` requirement on `ReportDescent.Descends`. |
| **Lean 4.33 `N4` `EngineObstructionGate.lean` (`41ef3500`)** | Extracted `41ef3500` `lean4/` via `git archive`; ran `lake build WitnessedDifference.EngineObstructionGate`. | **PASS (`N4_BUILD_EXIT=0`, 17 jobs)** (`kernel_build`): all 25 `#print axioms` strictly within `{propext, Quot.sound}`. (`N2`/`N3` builds did not finish within bounded window and remain `reported_result`.) |
| **1-orientation CHSH blind-spot counterexample** | Evaluated `P00=P10=P11=(5,1,1,5)/12`, `P01=(1,5,5,1)/12` (`E = (2/3, -2/3, 2/3, 2/3)`). | **FALSIFIES `01` line 168 adequacy** (`exact_finite_check`): `|S_std| = 0 <= 2` passes `|score p| > 2*D`, while `S_alt = E00 - E01 + E10 + E11 = 8/3 > 2` violates CHSH orientation 2. |
| **Isolated `.ps1` re-runs & `Group 7` inspection** | Copied `verify_finite_checks.ps1`, `verify_g04_g07_and_neon.ps1`, `verify_independent_claims.ps1` to `$env:TEMP`; executed `pwsh -NoProfile`; inspected `Group 4`, `Group 7`, `Group 9`. | **Exit `0` on all 3 scripts** (`exact_finite_check`), **AND uncovers tautological `Group 7` check** (`source_inspection`): `g06FoilBitDecodes` groups 2 distinct keys in a 2-row hardcoded table without checking 0-bit collision or `order -> sign`. |
| **`export_n2_n4_bundle.ps1` raw-blob SHA-256 test** | Compared `git cat-file blob` bytes vs `git show ... -join "\`n"` UTF-8 SHA-256 on `N2:FiniteCorrespondenceGate.lean`. | **Mismatch reproduced** (`exact_finite_check`): raw `60,288` B (`44c5f100...`) vs bundle `59,251` chars (`bac95ee7...`). |
| **7 committed repo Lean receipts at `c2459e87` + `lakefile.toml`** | Compared raw `git cat-file blob` SHA-256 against receipt `source_sha256`; verified `lakefile.toml` roots and file paths. | **7/7 SHA-256 match, 13/13 in `lakefile.toml`** (`source_inspection`), **AND path/triple discrepancies found**: receipts span 4 different `dag/derivations/` subdirs; 2 use Linux triples and 5 use Windows triples. |
| **Lexical Claim Hygiene & Terms scan of `00`–`05`** | Regex scan across `experiments/gerunds_reunion_astra/team_review/00..05*.md` for all banned Terms and Claim Hygiene words. | **0 hits across all 6 Stage 1 reports** (`source_inspection`); corpus-wide legacy A-word and hype-lexeme hits remain in 5+ Astra/v1 files. |

---

## 2. Numbered Objection Ledger (`F-01` – `F-10`)

**Overall Risk Assessment:** **HIGH** (due to 2 `CRITICAL` conceptual/mathematical soundness gaps and 6 `MAJOR` verification, script, and scope-boundary gaps).

---

### `[CRITICAL]` `F-01` — Premature `"ACCEPTED"` Promotion of `G02 + G03_addendum` & Ungrounded `H_i` / `foil_given` Oracle

- **Target:** `CONSOLIDATED_DISCUSSION_AND_ASTRA_SYNTHESIS_v2.md` (§0 item 1, §4 item 1: *"ACCEPTED as repaired structural core"*), `REVIEW_SYNTHESIS_AND_RECEIPTS.md` (line 4), `02_philosopher_2_initial.md` (§2 `paper_proof`, §3.1), `05_lean_rust_dev_initial.md` (§2 `exact_finite_check`).
- **Counter-evidence:**
  1. `G03_addendum_output.md` line 146 explicitly returns **`Candidate — REVISE`**, NOT `ACCEPTED`, and line 150 poses an unexecuted prerequisite test to Jeremy (*"review one unchanged two-mark card... Ask whether the other mark was still given as foil in that look articulates something he can distinguish without inferring it from the two answer words"*). As `01_philosopher_1_initial.md` (§3.5 item 6) flagged, `v2` promoted the structural core to `"ACCEPTED"` even though the non-vacuity of its starting term has never been tested.
  2. In `G03_addendum_output.md` lines 57–83, the `Linked` branch of comparing rule $\Gamma_c \vdash_c$ relies on $H_i$ (*"linked to an actual licensed `i`, its articulation is accurate in these anchored slots, and that articulation was delivered unchanged"*). Yet $\Gamma_c$ only contains `(u^*, a_u, B_u)` — $H_i$ is **not** on the shared sheet between parties (`AGENTS.md` § Terms: *"Terms obtain only between the parties. There is no outside viewer"*).
  3. Similarly, in `verify_independent_claims.ps1` lines 123–158 (`two_look_5_state_fixture`), `SelL_FoilR` (`foil_given = 1`) vs `ChoseL_NoFoil` (`foil_given = 0`) is stipulated as an oracle column. Because no finite decoder or two-party protocol can tell `SelL_FoilR` apart from `ChoseL_NoFoil` without an external witness, calling the 25-pair check a confirmation of the Route P distinction conflates `stipulated_case` with operational testability.
- **Concrete Falsification Challenge:** Stage 3 (`02`, `05`, and `FINAL_TEAM_REPORT.md`) must withdraw `"ACCEPTED"` for `G02 + G03_addendum`, classify it as **`REVISE / conditional on unexecuted co-givenness test`**, and explicitly record $H_i$ and `foil_given` as unauthenticated `stipulated_case` premises rather than shared two-party `Terms`.

---

### `[CRITICAL]` `F-02` — `01` Line 168's Proposed `|score p| > 2*D` Repair Fails to Characterize `IsLocal D p`

- **Target:** `01_philosopher_1_initial.md` line 168 (*"repairing the one-sided ObstructionWitness to `|score p| > 2*D` if wrapped in LocalGlobalSystem"*), `G09_bell_marginal_integration_output.md` lines 60–71, `CONSOLIDATED_DISCUSSION_AND_ASTRA_SYNTHESIS_v2.md` §3 item 3.
- **Counter-evidence:**
  1. `ChshRepairFloor.score` evaluates **only one** CHSH orientation ($E_{00} + E_{01} + E_{10} - E_{11}$). Replacing `2 * D < score p` with `|score p| > 2 * D` covers only 2 of the 8 CHSH facets of the $(2,2,2)$ local polytope (`Fine 1982`).
  2. **Explicit falsifying counterexample (`exact_finite_check`):** Set $P_{00} = P_{10} = P_{11} = (5,1,1,5)/12$ and $P_{01} = (1,5,5,1)/12$ in outcome order `(++, +-, -+, --)` at $D = 12$. This table is normalized, strictly positive ($\ge 1/12$), and has uniform $1/2$ marginals (`NoSignalling`), with $(E_{00}, E_{01}, E_{10}, E_{11}) = (2/3, -2/3, 2/3, 2/3)$. Its standard `ChshRepairFloor.score` is $12 \cdot (2/3 - 2/3 + 2/3 - 2/3) = 0$, so `|score p| = 0 <= 24` **passes** the two-sided `|score p| > 2*D` check! Yet $S_{\text{alt}} = E_{00} - E_{01} + E_{10} + E_{11} = 8/3 > 2$, so `¬ IsLocal D p` holds at every $D > 0$.
  3. Furthermore, `LocalGlobalObstructionSchema.LocalGlobalSystem` (`c2459e87:lean4/WitnessedDifference/LocalGlobalObstructionSchema.lean:87-94`) has **no overlap-compatibility field**, so even adding all 8 CHSH orientations without `NoSignallingCore.NoSignalling` cannot enforce single-wing consistency or yield a `CompleteLocalGlobalSystem`.
- **Concrete Falsification Challenge:** `01` must retract the claim that changing `ObstructionWitness` to `|score p| > 2*D` repairs `LocalGlobalSystem` beyond a single-orientation sound check; Stage 3 must explicitly record (`03` §4.2, `04` §4.2) that full $(2,2,2)$ polytope completeness requires all 8 CHSH facets plus `NoSignallingCore.NoSignalling`.

---

### `[MAJOR]` `F-03` — `G09` `scaledExclusion` Denominator Gap, Rational-vs-Real Boundary, and Unexecuted Kernel Build Claims

- **Target:** `G09_bell_marginal_integration_output.md` lines 56 & 114–120, `02_philosopher_2_initial.md` §2 (`paper_proof`), `03_physicist_1_initial.md` §2.3, `05_lean_rust_dev_initial.md` §3.1, and all `00`–`05` claims that `G09` / `N4` kernels remain untested.
- **Counter-evidence:**
  1. **Isolated `kernel_build` refutes non-compilability / closes deferral (`kernel_build`):** In `$env:TEMP` against `origin/main@c2459e87`, `lake build WitnessedDifference.ChshRepairFloor WitnessedDifference.NoSignallingCore` and `lake env lean G09Review.lean` both succeeded (`BUILD_EXIT=0`, `G09_EXIT=0`; `negativeCells` depends on no axioms, `controls` and `scaledExclusion` depend on `[propext, Quot.sound]`). Thus the absence of a `kernel_build` receipt in `experiments/gerunds_reunion_astra/` was purely procedural, not an uncompiled-code hazard in `G09Review.lean`.
  2. **Syntactic denominator gap in `scaledExclusion`:** `G09Review.scaledExclusion` establishes `¬ IsLocal (12 * k) (scaleT k (isoT 3 2))` only for tables syntactically typed at denominator `12 * k`, NOT the general cross-multiplied exclusion `∀ D > 0, (∀ j < 16, 12 * l j = D * isoT 3 2 j) → ¬ IsLocal D l` (`04` §4.1 noticed this; `02`, `03`, `05` did not). (Note: if `k = 0`, `IsLocal 0 (scaleT 0 _)` holds vacuously via `[]`, which `hk : 0 < k` excludes.)
  3. **Zero `Real` LP/Farkas transfer:** Neither `ChshRepairFloor.lean` nor `SignedBellReconstruction.lean` derives that excluding all rational `IsLocal D l` excludes `Real`-valued convex mixtures `w : Assign -> ℝ` (which is needed to bind `G05`'s irrational singlet $S = 2\sqrt{2}$ in Lean).
- **Concrete Falsification Challenge:** Stage 3 must upgrade `G09Review.lean` and `N4` `EngineObstructionGate.lean` to **isolated `kernel_build` PASS** (while noting no repo-committed receipt was generated inside `omega_codex`), narrow `scaledExclusion` strictly to denominators written as `12 * k`, and adopt `04`'s cross-multiplied theorem + rational-vs-`Real` boundary as an explicit open gap.

---

### `[MAJOR]` `F-04` — Tautological `Group 7` Check & Script Flaws in `verify_independent_claims.ps1` and `verify_g04_g07_and_neon.ps1`

- **Target:** `verify_independent_claims.ps1` (lines 96–109, 199–203), `verify_g04_g07_and_neon.ps1` (lines 62, 121–124), `00_verification_and_git_audit.md` §1.2, `05_lean_rust_dev_initial.md` §2 & §3.2, and `independent_verification_receipt.json` (`exact_arithmetic_passed: true`).
- **Counter-evidence (`source_inspection` + `exact_finite_check`):**
  1. **Tautological check missed by ALL Stage 1 reviewers (`verify_independent_claims.ps1` lines 199–203):**
     ```powershell
     $g06FoilSignFlipControl = @(
       @{ byte = "card_centre_selected"; foil_side = "left_dark";  order = "left < centre";  predicted_sign = "+" },
       @{ byte = "card_centre_selected"; foil_side = "right_light"; order = "centre < right"; predicted_sign = "-" }
     )
     $g06FoilBitDecodes = (@($g06FoilSignFlipControl | Group-Object { "$($_.byte)|$($_.foil_side)" } | Where-Object { @($_.Group.predicted_sign | Select-Object -Unique).Count -gt 1 }).Count -eq 0)
     ```
     Grouping a 2-row array by a key (`byte|foil_side`) that takes 2 distinct values produces two singleton groups regardless of `predicted_sign` or `order`. The script **never checks** the 0-bit collision on `byte` alone (`G06_output.md` §4) and **never computes** `predicted_sign` from `order` (`order` is dead metadata!). Even setting both `predicted_sign` fields to `"+"` or `"WRONG"` makes `$g06FoilBitDecodes` return `$true`. (`verify_g04_g07_and_neon.ps1` lines 64–68 has the identical tautology.)
  2. **Hardcoded vs. simulated postselection & `null` sign defect in `verify_g04_g07_and_neon.ps1`:** Lines 121–124 hardcode `$selE = @(1,1,1,-1)` and `$allE_num = @(1,1,1,0)` instead of simulating the 8 `(u, v, r)` tuples (`00` & `05` caught this), and line 62 sets `NoWarrantedJudgement.predicted_sign = $null` while granting `entry_premises`.
  3. **Inconsistent counterexample inputs across scripts (`Group 4`):** `G03_addendum_output.md` lines 48–49 specifies non-bijective `(f=swap, g=const(1), u=v=w=0)` and changed-middle `(s_u=0, s_v=1, s_v'=0, s_w=1)`. `verify_finite_checks.ps1` lines 55–68 tests those exact inputs, whereas `verify_independent_claims.ps1` lines 96–109 substitutes different examples (`f=id, g=const(1), 0,1,0` and `0,0,1,0`) without noting the substitution.
  4. **Mutating default behavior & non-deterministic serialization:** All three `.ps1` scripts overwrite preserved `.json` receipts in `$OutDir` (zero `--dry-run` / `--out` support), and `verify_finite_checks.ps1` / `verify_g04_g07_and_neon.ps1` use unordered `@{}` hashtables yielding different key orders on every run.
- **Concrete Falsification Challenge:** Stage 3 must explicitly qualify `independent_verification_receipt.json` Group 7 (`foil_side_bit_repairs_sign_prediction`) as a **tautological hardcoded check** that omits verifying the `byte`-only 0-bit collision and `order -> sign` derivation, and document the `Group 4` fixture substitution and in-place script mutation hazard.

---

### `[MAJOR]` `F-05` — Unmerged `N2`–`N4` Branch Isolation, Unverified `N2`/`N3`/Rust/External Claims, and `N1` Commit Mislabeling

- **Target:** `REVIEW_PACKET_v2.md` (line 6), `N2_N4_EVIDENCE_BUNDLE.md` (§2 table), `G07_pinned_neon_output.md` (line 17), `der_15009`, `der_15020..15022`, `der_15050`, and `00`–`05`.
- **Counter-evidence (`source_inspection` + `kernel_build`):**
  1. `git merge-base --is-ancestor` confirms `N2` (`57939fb5`), `N3` (`c3704b8b`), and `N4` (`41ef3500`) sit on local unpushed branches (`w1/gate0-correspondence`, `w2/t1c-reasoning-refinement`, `w2/t4-engine-adapter`) forked from `17dab78b` and are **not** in `origin/main` (`c2459e87`).
  2. None of `N2`–`N4` contains committed machine-readable `lean_receipts/*.json` files. While R2 empirically built `N4` (`EngineObstructionGate.lean`, `N4_BUILD_EXIT=0`, 25 `#print axioms` within `{propext, Quot.sound}`), `N2` (`FiniteCorrespondenceGate.lean`) and `N3` (`ResidueRefinement.lean`) did not finish compiling within R2's bounded check window, and **zero** `cargo test --offline` or `OMEGA_TEST_LEAN_MUTATIONS=1` runs were executed on `N2`–`N4`. Thus all Rust (`4/4`), mutation (`6/6`), and external `anomalon#1715` (`60` cases, `261` Rust / `66` pytest) / `TFQM@8938928218` figures remain `reported_result` only (`anomalon#1715` is explicitly an unmerged draft PR leaving `OWE-11000` open).
  3. `N2_N4_EVIDENCE_BUNDLE.md` and `G07_pinned_neon_output.md` label `40baab7b` as `N1 · DER-14602`, whereas `git show --stat 40baab7b` shows `40baab7b` is PR #339 touching only 3 lines in `code/rust/src/spine/information/relativity_stage7.rs`; `DER-14602` (`QuadraticPathHolonomy.lean`) was already merged prior to `40baab7b`.
- **Concrete Falsification Challenge:** Stage 3 must keep `N2`–`N4` strictly separated from `origin/main`, label `40baab7b` accurately as the baseline snapshot (PR #339) rather than the commit introducing `DER-14602`, record `N4` Lean build as isolated `kernel_build` PASS while keeping `N2`/`N3` Lean builds and all `N2`–`N4` Rust/mutation/external metrics strictly as `reported_result`.

---

### `[MAJOR]` `F-06` — `export_n2_n4_bundle.ps1` Hash Defect, `G09` Stale Hash, Timezone Drift, and Phantom Python Script

- **Target:** `N2_N4_EVIDENCE_BUNDLE.md` (§§3–5), `export_n2_n4_bundle.ps1` (lines 16–20), `G09_bell_marginal_integration_output.md` (line 79), `REVIEW_SYNTHESIS_AND_RECEIPTS.md` (lines 133, 147), `00_verification_and_git_audit.md` (line 58), `05_lean_rust_dev_initial.md` (line 69).
- **Counter-evidence (`source_inspection` + `exact_finite_check`):**
  1. `export_n2_n4_bundle.ps1` joins `git show` line arrays with ``"`n"`` without a trailing newline and hashes that string (`Get-TextSha256`). Empirically verified on `N2:FiniteCorrespondenceGate.lean`: bundle prints `bac95ee7...` (`59,251` chars), whereas raw `git cat-file blob` is `60,288` bytes with SHA-256 `44c5f100...`. Every blob hash in `N2_N4_EVIDENCE_BUNDLE.md` §§3–5 fails raw git/file hash verification.
  2. `G09_bell_marginal_integration_output.md:79` (written `19:34:06Z` / `14:34:06` local) records `verify_independent_claims.ps1` SHA-256 `70f19504...`, whereas the preserved script (`19:38:13Z` / `14:38:13` local) and `independent_verification_receipt.json` (`19:38:18Z`) carry `284b761d...` — an unflagged 4-minute post-`G09` edit omitted by `v2` syntheses.
  3. **Timezone inconsistency in `00` and `05`:** `00` line 58 and `05` line 69 report `14:34:06` and `14:38:13` without `-05:00`/EST labels, clashing with `19:34:06Z` in `run_manifest.json` and `19:30Z`/`19:38:18Z` in `01` line 141.
  4. `REVIEW_SYNTHESIS_AND_RECEIPTS.md` lines 133 & 147 cite `python verify_finite_claims.py --output independent_verification.json`, which does not exist in `experiments/gerunds_reunion_astra/` and violates `AGENTS.md` (*"holds no Python"*).
- **Concrete Falsification Challenge:** Stage 3 must normalize all timestamps to UTC (`19:30Z` / `19:34:06Z` / `19:38:13Z` / `19:38:18Z`), document the `70f19504...` -> `284b761d...` drift, flag `N2_N4_EVIDENCE_BUNDLE.md` hashes as LF-stripped non-blob hashes, and record the phantom Python reference in `REVIEW_SYNTHESIS_AND_RECEIPTS.md`.

---

### `[MAJOR]` `F-07` — Route P Scope Drift (Visual Card vs. "Naming as Occurring"), `G06_followup` Introspection Hazard, and `Route U` Collapse

- **Target:** `G02_output.md`, `G03_addendum_output.md`, `G06_output.md`, `G06_followup_output.md`, `CONSOLIDATED_DISCUSSION_AND_ASTRA_SYNTHESIS_v2.md` §4 & §6, and `03`/`04`/`05` where `G06` is treated as probing `OWE-11004` directly.
- **Counter-evidence (`source_inspection`):**
  1. `gerunds_reunion_master_notes_and_astra_prompts.md` §1 and `calculus_of_gerunds_gemini_prompt_pack.md` §12 (`lines 29–37`) anchor the programme on *naming as the occurring act of distinction itself* (eating breakfast, remembering, reading, *sitting and being Jeremy*) without a pre-existing object/subject split. Route P (`G02`–`G06_followup`) instead imports a pre-registered 2-mark / 3-patch visual-salience card with spatial slots (`l, m, r`) and strict apparent darkness order (`<_u`), leaving naming, temporal retention, reading, and personal continuity unaddressed (`01` §3.1, `02` §3.2).
  2. `G06_followup_output.md` line 21 concedes a methodological perturbation hazard: *"If asking about paleness makes it newly salient, that answer concerns a new exercise."* Moreover, the corpus provides no operational criterion distinguishing `ConspicuousByPaleness` from `ConspicuousOnlyByOutline` + `NoWarrantedJudgement` without risking circularity (`G06_followup_output.md` line 17).
  3. On `Route U`, `G06_output.md` line 76 proposes $g(s) = [s_\ell < s_c]$ to identify the operative flank by replacement sensitivity, which hardcodes the left flank in $g$ and leaves why functional sensitivity equals *felt foil* `OWED`, collapsing `U` toward `D` (`04` §4.7).
- **Concrete Falsification Challenge:** Stage 3 must explicitly classify `G06_followup` as a narrow visual-salience control rather than a general solution or sole sub-question of `OWE-11004`, keep `Route U` uncertified against `Route D`, and elevate a non-perceptual worked case (`01` Target 3) or `H_i` boundary (`02` Priority 1) in `FINAL_TEAM_REPORT.md`.

---

### `[MAJOR]` `F-08` — Physics & Formal-Adapter Gaps: Unchecked `G01` GR Numerics, `G05` `+1`-Latch Efficiency Threshold, Lapse Amplification, and `N1` Lean Elaboration Sensitivity

- **Target:** `G01_output.md`, `G05_output.md`, `G07_pinned_neon_output.md`, `03_physicist_1_initial.md`, `04_physicist_2_initial.md`, `05_lean_rust_dev_initial.md`.
- **Counter-evidence (`paper_proof` + `exact_finite_check` + `kernel_build`):**
  1. **Zero `exact_finite_check` on `G01` GR benchmarks:** None of the three `.ps1` scripts verifies `G01`'s `11.70 ly` (`11.6966 ly`), `2.90 ly` (`2.9020 ly`), `1.75e-16 s` (`1.7481e-16 s`), `57.0 μm`, `0.526 m`, `1.61e20 g`, `1.74e16 g`, or $\sqrt{2}$ ISCO ratio. All `G01` GR claims rest solely on `paper_proof` floating estimates, and `G01`'s 10 m near-horizon approximations implicitly require $N_M \ll 1$ ($r_s \gg 2 R \ell_P \approx 20\text{ m}$).
  2. **`G05` `+1`-latch destroys singlet violation below $\eta_{\text{crit}} \approx 82.84\%$ (`exact_finite_check`):** `G05_output.md` line 50 latches $+1$ on every no-click/double-click/ambiguous event. Under symmetric detection efficiency $\eta$ on the ideal singlet ($S_0 = 2\sqrt{2}$, zero local marginals), $E_{xy}(\eta) = \eta^2 E_{xy}^{\text{singlet}} + (1-\eta)^2$, yielding $S(\eta) = 2\sqrt{2}\eta^2 + 2(1-\eta)^2$. Solving $S(\eta) > 2$ gives $\eta > 2(\sqrt{2}-1) \approx 0.828427$. Neither `03` nor `04` quantifies this threshold.
  3. **Curved-spacetime lapse amplification (`03` §3.2 item 4):** Under Case V ($R = 175{,}320$), any local planet timing jitter $\Delta\tau_P$ inflates to $R(\Delta\tau_P / N_M)$ in global coordinate time, leaving curved-spacetime Bell spacelike separation (`OWE-11003`) unestablished.
  4. **`N1` `ReunionPhaseReadout` elaboration sensitivity (`kernel_build`):** Testing `G07_pinned_neon`'s paper proof in Lean 4.33 (`ProbeN1.lean`) initially failed elaboration on `Fin 2` `match` reduction and `C.pow z 0 = C.one` (requiring explicit `change` and `PhaseCarrier.pow` unfolding in `ProbeN1_ok.lean`), and `ProbeN1_uni.lean` failed (`PROBE_UNI_EXIT=1`) when `A : Type g` was passed to `ReportDescent.Descends` (`K : Type`). Moreover, `03` (§4.3) and `05` (Priority 2) directly conflict on whether `ReunionPhaseReadout.lean` adds value over `G09` Bell/Tsirelson/Fine work.
- **Concrete Falsification Challenge:** Stage 3 must mark all `G01` GR numerics as `paper_proof` without `.ps1` `exact_finite_check`, record the $\eta_{\text{crit}} = 2(\sqrt{2}-1)$ efficiency bound for `G05`'s `+1` latch alongside the Case V lapse-amplification hazard, and resolve the `03`-vs-`05` priority conflict over `ReunionPhaseReadout.lean`.

---

### `[MINOR]` `F-09` — Cross-Specialist Discrepancies on Line Counts, Module Counts, Receipt Paths, and Priorities

- **Target:** `00_verification_and_git_audit.md`, `01_philosopher_1_initial.md`, `02_philosopher_2_initial.md`, `03_physicist_1_initial.md`, `04_physicist_2_initial.md`, `05_lean_rust_dev_initial.md`.
- **Counter-evidence (`source_inspection`):**
  1. **Line counts (`00` vs `01`/`04`):** `00` §2.2 prints non-blank line counts (`734`, `239`, `213`, `600`, `183`, `204`, `323`) under header `Lines`, whereas `01` and `04` report total line counts (`861`, `274`, `244`, `671`, `225`, `233`, `358`).
  2. **Module inventory counts (`7` vs `13` vs `14` vs `18`):** `00` lists 7 primary + 6 secondary = 13 modules; `04` lists 14 identical + 4 additional = 18; `03` inspects 18 `origin/main` modules (including `TsirelsonOperatorSOS`, `ContextualFractionCertificates`, `CechContextCohomology`, `Paper003Bell`, `SheafContextuality`).
  3. **Receipt path & triple precision (`00`, `05`):** `00` lines 86–88 and `05` line 40 cite `no_signalling_core/lean.json`, `signed_bell_reconstruction/lean.json`, and `wdp_local_global_obstruction_schema_verification.json` without their 4 distinct `dag/derivations/` parent directories (`09_information`, `03_finite_obstruction`, `08_spine`, `integration`), and omit noting that 2 receipts carry `x86_64-unknown-linux-gnu` while 5 carry `x86_64-w64-windows-gnu`.
  4. **Conflicting Stage 1 priorities:** `01` & `02` rank foundational `Terms`/`H_i` and `G06` non-circularity #1–2; `03`, `04`, & `05` rank a scoped `G09` Bell `kernel_build` #1; `05` ranks `ReunionPhaseReadout.lean` #2 while `03` questions its priority.
- **Concrete Falsification Challenge:** Stage 3 must standardize on total line counts (or explicitly label non-blank counts), list exact repo-relative paths for all 7 receipts, and reconcile a single ranked Top-10 target list across philosophy, physics, and Lean/Rust.

---

### `[MINOR]` `F-10` — Corpus-Wide Legacy `Terms` & Claim Hygiene Violations Omitted by `00`, `03`, `04`, `05`, and `v2`

- **Target:** `CONSOLIDATED_DISCUSSION_AND_ASTRA_SYNTHESIS_v2.md`, `REVIEW_PACKET_v2.md`, `00_verification_and_git_audit.md`, `03_physicist_1_initial.md`, `04_physicist_2_initial.md`, `05_lean_rust_dev_initial.md`.
- **Counter-evidence (`source_inspection`):**
  - While our regex scan confirms `00`–`05` themselves contain **0** banned Terms or Claim Hygiene words, `02` §3.4 (and `01` §3.2 item 3 for the legacy A-word) show that preserved Astra outputs (`G03`, `G03_addendum`, `G04`, `G06`, `G07_pinned_neon`) retain the deprecated A-word column header and several Astra/v1 files (`G03_addendum`, `G05`, `G09`, `CONSOLIDATED_DISCUSSION_AND_ASTRA_SYNTHESIS.md`, `REVIEW_*`) contain forbidden Claim Hygiene tokens (often inside negated statements). `00`, `03`, `04`, `05`, and `v2` omit auditing this corpus-wide lexical drift.
- **Concrete Falsification Challenge:** Stage 3 (`FINAL_TEAM_REPORT.md`) must document the corpus-wide lexical drift in preserved historical files (without modifying those preserved files) while keeping all newly authored deliverables strictly at 0 hits.

---

## 3. Unchallenged Areas (Explicit Scope Exclusions)

- **Rust workspace execution (`cargo test --offline`) & Lean mutation suites (`OMEGA_TEST_LEAN_MUTATIONS=1`):** Not run on `origin/main` or `N1`–`N4`; all Rust/mutation pass counts remain `reported_result`.
- **Isolated Lean builds for `N2` (`FiniteCorrespondenceGate.lean`) and `N3` (`ResidueRefinement.lean`):** Cancelled after exceeding R2's bounded check window; remain `source_inspection` + `reported_result` only.
- **External repositories (`anomalon#1715` at `da87c7b3dea`, `TFQM@8938928218` `AdsReggeAreaRtGap.lean`) & `G09` Bell `CechContextCohomology` / `TsirelsonOperatorSOS` builds:** Not locally checked out or executed.
- **First-person / empirical resolution of `OWE-11003` and `OWE-11004`:** Outside computational falsification; requires Jeremy's explicit decision on Route P / `G06_followup` vs non-perceptual naming cases and physical calibration terms.
