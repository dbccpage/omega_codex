# Physicist #1 Initial Evaluation: Quantum Foundations, No-Signalling, Bell/CHSH, and Contextuality

**Reviewer role:** Physicist #1 (`physicist_1_r1`)  
**Date (UTC):** 2026-11-19  
**Scope:** Independent inspection of `experiments/gerunds_reunion_astra/` primary notes, all 11 `gpt-6.2-astra` outputs, verification scripts and receipts, prior syntheses/reviews, and read-only `git show` inspection of `origin/main` and `N1`–`N4`.  
**Governance compliance:** Claims obey `AGENTS.md` (`Terms`, `supplies_terms`, `holds_on`, `receipt`) and Claim Hygiene rules.

---

## 1. Primary Sources & Git Objects Independently Inspected

### 1.1 Experiment Files (`experiments/gerunds_reunion_astra/`)
- **Primary notes:**
  - `experiments/gerunds_reunion_astra/gerunds_reunion_master_notes_and_astra_prompts.md` (v0.3, lines 1–1270 inspected directly)
  - `experiments/gerunds_reunion_astra/calculus_of_gerunds_gemini_prompt_pack.md` (v0.2 header, lines 1–569 inspected directly)
  - `experiments/gerunds_reunion_astra/reunion_problem_working_note_v01.md` (lines 1–695 inspected directly)
- **All 11 Astra outputs & manifest:**
  - `G01_output.md`, `G02_output.md`, `G03_output.md`, `G03_addendum_output.md`, `G04_output.md`, `G05_output.md`, `G06_output.md`, `G06_followup_output.md`, `G07_output.md`, `G07_pinned_neon_output.md`, `G09_bell_marginal_integration_output.md`, `run_manifest.json`
- **Verification scripts, receipts & evidence export:**
  - `verify_finite_checks.ps1`, `finite_verification_receipt.json`
  - `verify_g04_g07_and_neon.ps1`, `g04_g07_and_neon_receipt.json`
  - `verify_independent_claims.ps1`, `independent_verification_receipt.json`
  - `N2_N4_EVIDENCE_BUNDLE.md`
- **Prior syntheses and reviews (inspected critically, not treated as settled):**
  - `CONSOLIDATED_DISCUSSION_AND_ASTRA_SYNTHESIS_v2.md`, `REVIEW_PACKET_v2.md`, `CONSOLIDATED_DISCUSSION_AND_ASTRA_SYNTHESIS.md`, `REVIEW_PACKET.md`, `REVIEW_G01_G03.md`, `REVIEW_G04_G07.md`, `REVIEW_SYNTHESIS_AND_RECEIPTS.md`, `REVIEW_G05_G07_FOLLOWUP_REREVIEW.md`
- **Repository governance:** `AGENTS.md`, `CONTRIBUTING.md`

### 1.2 Git Objects Inspected Read-Only (`git show <sha>:<path>`)
- **`origin/main`** (`c2459e8700cea40e0d9287dcf48fd0f267dbc50c`):
  - `lean4/WitnessedDifference/ChshRepairFloor.lean`
  - `lean4/WitnessedDifference/NoSignallingCore.lean`
  - `lean4/WitnessedDifference/SignedBellReconstruction.lean`
  - `lean4/WitnessedDifference/LocalGlobalObstructionSchema.lean`
  - `lean4/WitnessedDifference/EmpiricalModel.lean`
  - `lean4/WitnessedDifference/NoisyTriangleMarginals.lean`
  - `lean4/WitnessedDifference/BellFragmentBoundary.lean`
  - `lean4/WitnessedDifference/BellFragmentGluing.lean`
  - `lean4/WitnessedDifference/TsirelsonOperatorSOS.lean`
  - `lean4/WitnessedDifference/ContextualFractionCertificates.lean`
  - `lean4/WitnessedDifference/CechContextCohomology.lean`
  - `lean4/WitnessedDifference/MixingClassification.lean`
  - `lean4/WitnessedDifference/PathAction.lean`
  - `lean4/WitnessedDifference/QuadraticPathSum.lean`
  - `lean4/Reasoning/WalkHolonomy.lean`
  - `lean4/Reasoning/ReportDescent.lean`
  - `lean4/CognitiveWarfare/Paper003Bell.lean`
  - `lean4/ProjectionObstruction/Presheaf/SheafContextuality.lean`
- **`N1`** (`40baab7b09c37182eba90b447afddadae48c2daa`):
  - Verified via `git diff` that all referenced Bell, holonomy, descent, and obstruction modules above are identical between `40baab7b09c37182eba90b447afddadae48c2daa` and `c2459e8700cea40e0d9287dcf48fd0f267dbc50c`.
  - `40baab7b09c37182eba90b447afddadae48c2daa:lean4/WitnessedDifference/QuadraticPathHolonomy.lean`
- **`N2`** (`57939fb502e184eef8c064774130b3e9aa3b4ac9`, local branch `w1/gate0-correspondence`):
  - `57939fb502e184eef8c064774130b3e9aa3b4ac9:dag/derivations/08_spine/der_15009_finite_correspondence_gate.md`
  - `57939fb502e184eef8c064774130b3e9aa3b4ac9:lean4/WitnessedDifference/FiniteCorrespondenceGate.lean` (excerpted in `N2_N4_EVIDENCE_BUNDLE.md`, cross-checked against `git show`)
- **`N3`** (`c3704b8b25726fa76f0a38dc76125383991a94d9`, local branch `w2/t1c-reasoning-refinement`):
  - `c3704b8b25726fa76f0a38dc76125383991a94d9:dag/derivations/08_spine/der_15022_continuation_recovery.md`
  - `c3704b8b25726fa76f0a38dc76125383991a94d9:lean4/WitnessedDifference/ResidueRefinement.lean` (lines 1–120 inspected directly)
- **`N4`** (`41ef3500ac107382b4c7d69f6a09a178f726033d`, local branch `w2/t4-engine-adapter`):
  - `41ef3500ac107382b4c7d69f6a09a178f726033d:dag/derivations/08_spine/der_15050_engine_obstruction_gate.md`
  - `41ef3500ac107382b4c7d69f6a09a178f726033d:lean4/WitnessedDifference/EngineObstructionGate.lean` (lines 1–120 inspected directly)

### 1.3 Read-Only Re-Run of PowerShell Verification Scripts
All three scripts were copied with the three preserved receipts to an isolated scratch shadow directory outside the repository (`physicist_1_r1\verify_shadow\`), leaving all files in `experiments/gerunds_reunion_astra/` untouched:
- `verify_independent_claims.ps1`: exit code `0`; output JSON identical to preserved `independent_verification_receipt.json` modulo `checked_utc`.
- `verify_finite_checks.ps1`: exit code `0`; all field values match preserved `finite_verification_receipt.json` modulo `checked_utc` and non-ordered PowerShell hashtable serialization order.
- `verify_g04_g07_and_neon.ps1`: exit code `0`; all field values match preserved `g04_g07_and_neon_receipt.json` modulo `checked_utc` and non-ordered PowerShell hashtable serialization order.
- SHA-256 hashes of `finite_verification_receipt.json`, `g04_g07_and_neon_receipt.json`, `verify_finite_checks.ps1`, `verify_g04_g07_and_neon.ps1`, and `verify_independent_claims.ps1` in `experiments/gerunds_reunion_astra/` all match the hashes recorded in `independent_verification_receipt.json`.

---

## 2. Best Claim of What Has Been Established (Partitioned by Evidence Kind)

### 2.1 `source_inspection`
- **`origin/main` (`c2459e87`) and `N1` (`40baab7b`) already contain a substantial Lean 4.33 core library on Bell/CHSH, no-signalling, signed quasi-probability reconstructions, Tsirelson algebraic SOS bounds, and cohomological contextuality obstructions**, all reconstructed from cited legacy repositories (`CW`, `PFP`, `TFQM`) under `S0_lean_core_host`:
  - `ChshRepairFloor.lean` defines `IsLocal D l` (Nat-weighted lists over the 16 `Assign` tables summing to `D`), `local_score_bound`, `repair_floor`, `uncertainty_excludes`, `signed_negativity_floor`, `fine_forward`, `local_iff_stochastic`, `stochastic_chsh_bound`, `isoT`, `iso_not_local`, `iso_local_below_half`, `iso_matched`, and `uniform_extension_not_matched.1 : IsLocal 16 uniformT`.
  - `NoSignallingCore.lean` defines `aliceMarg`, `bobMarg`, `NoSignalling`, `checkNoSignalling`, and shows `local_bob_kernel_preserves_alice_ns`, `coinTable_noSignalling_not_product`, and `prTable_exceeds_all_deterministic`.
  - `SignedBellReconstruction.lean` defines `reconstruct` (the 9-moment degree-$\le 2$ Fourier-Walsh signed reconstruction at scale `16*d`), `bound` ($\text{moment}(\text{chsh}, ws) \le 2\,\text{total}(ws) + 4\,\text{cost}(ws)$), `isotropic_minimum`, `isotropic_positive_iff` ($2p \le d$, under `0 <= d + 2*p`), and `section_negativity_need_not_be_minimal`.
  - `BellFragmentBoundary.lean` and `BellFragmentGluing.lean` show exact compatibility equivalence for gluing $(A_0, B_0, B_1)$ and $(A_1, B_0, B_1)$ over shared $(B_0, B_1)$ correlations.
  - `TsirelsonOperatorSOS.lean` establishes the noncommutative `StarRingLaws` Landau identity, $\sqrt{2}$-free SOS (`S^2 + (1+p)^2 + (1-q)^2 = 8`), `IntState` Cauchy-Schwarz bound ($\varphi(S)^2 \le 8\varphi(1)^2$), and $\ell_2$ vs $\ell_1$/$\ell_\infty$ parallelogram separation.
  - `LocalGlobalObstructionSchema.lean` unifies `ReportClosure`, `CechContextCohomology` (Mermin-Peres, GHZ, Specker $H^1(\mathbb{Z}_2)$), and `ComponentHolonomy` (`WLEM` price for `OWE-28`), without an overlap field in `LocalGlobalSystem`.
- **`G09` (`G09_bell_marginal_integration_output.md`) accurately identifies** that `ChshRepairFloor.isoT 3 2` at `D = 12` matches the rational negative fixture `((5,1,1,5)/12)^3, (1,5,5,1)/12` in outcome order `(++,+-, -+,--)`, and `ChshRepairFloor.uniformT` at `D = 16` matches the `1/16` uniform control.
- **`N2` (`57939fb5`), `N3` (`c3704b8b`), and `N4` (`41ef3500`)** exist on local unpushed branches (`w1/gate0-correspondence`, `w2/t1c-reasoning-refinement`, `w2/t4-engine-adapter`) with the exact Lean modules and derivation notes cited in `N2_N4_EVIDENCE_BUNDLE.md`.

### 2.2 `exact_finite_check`
Verified via our read-only shadow execution of `verify_independent_claims.ps1`, `verify_finite_checks.ps1`, and `verify_g04_g07_and_neon.ps1`:
- **CHSH 16-row basis identity (`g05_16_row_chsh_sign_certificate`):** Across all 16 tables in `{-1, +1}^4`, 8 evaluate to `g = +2` and 8 to `g = -2`, satisfying $2 - g(t) = 4 \cdot \mathbf{1}[g(t) = -2]$ on every basis vector.
- **Detection postselection counterexample (`g05_postselection_counterexample`):** Over all 8 `(u, v, r)` triples, equal double-click rate `1/4` with uniform `1/2` postselected marginals yields `S_post = 4`, whereas including all trials with `+1` defaults yields `E = (1/2, 1/2, 1/2, 0)` and `S_all = 3/2`.
- **Flat causal margin (`g05_exact_flat_causal_margin`):** For $d = 1198\text{ m}$, $c = 299{,}792{,}458\text{ m/s}$, $\Delta t_{\max} = 9/10^7\text{ s}$, the margin is $9281867878 / 2997924580000000\text{ s} = 4640933939 / 1498962290000000\text{ s} \in (3.09\,\mu\text{s}, 3.10\,\mu\text{s})$.
- **Rational Bell fixtures (`section7_bell_rational_fixtures`):**
  - Negative full-support fixture: normalized, strictly positive ($\ge 1/12 > 0$), uniform `1/2` marginals, $E = (2/3, 2/3, 2/3, -2/3)$, $S = 8/3$, $2 - S = -2/3 < 0$.
  - Positive uniform control: $w_t = 1/16$ sums to 1, yields $(1/4, 1/4, 1/4, 1/4)$ per context, $E = (0,0,0,0)$, $S = 0$, $2 - S = 2 = 4(1/2)$.
- **G03/G04/G06/N1/N4 finite checks:** All remaining 10 groups in `independent_verification_receipt.json` (32 composition, 32 reindexing, 8+32 enriched concordance, 2 weakening counterexamples, G04 3-row collision and tag repairs, 25 two-look pairs, G06 3-case sign consistency, N1 1..80 canonical residue sweep + 116 vs 44 walk check + `{+1,-1}` period-vs-order counterexample, N4 `(0,1)` lex-first table check) pass exact integer/rational arithmetic.

### 2.3 `paper_proof`
- **`G05` local CHSH bound & sign certificate:** Under common-measure setting independence $P(\lambda \mid x,y) = P(\lambda)$ and local factorization $P(a,b \mid x,y,\lambda) = P(a \mid x,\lambda) P(b \mid y,\lambda)$, stochastic response averages $u_x, v_y \in [-1,1]$ satisfy $|S| \le 2$ and induce a normalized coupling $w(t)$ on `{-1,+1}^4` obeying $2 - S = 4 m_- \ge 0$. Under trial memory $h = H_{i-1}$ with conditional setting independence and uniform setting draws $1/4$, the win probability per trial is at most $3/4$, yielding the $\mathrm{Binomial}(N, 3/4)$ upper-tail bound.
- **`G05` imported singlet calculation:** On $|\psi^-\rangle = (|01\rangle - |10\rangle)/\sqrt{2}$ with the specified Bloch axes, Born readout gives $E = (1, 1, 1, -1)/\sqrt{2}$, $S = 2\sqrt{2}$, uniform $1/2$ marginals, and strictly positive cell weights.
- **`G09` rational common-denominator exclusion:** `scaledExclusion` (not yet kernel-executed) excludes all rational completions at denominator `12k` (`k > 0`) for `scaleT k (isoT 3 2)` via `local_score_bound`, `score_scale`, and `iso_score` ($32k \le 24k \implies \bot$).
- **`G01`/`G05` stationary GR and signal mapping:** Stationary lapse $\tau_i = N_i t + \beta_i$ and fixed null delay $\mathcal{T}$ yield $\tau_M^{\text{emit}} = R \tau_P^{\text{receive}} + \beta_M - R\beta_P - N_M\mathcal{T}$ ($R = N_M/N_P$), static Schwarzschild hover tradeoff $a_P D_1 \simeq (R-1)c^2$ and $D_1 \ge c^2 \ln R / a_{\max}$, ISCO circular-geodesic ratio $\sqrt{2}$ vs infinity, and weak-field ballistic jump advance $gHT/(3c^2) \simeq 1.75 \times 10^{-16}\text{ s}$.
- **`G03_addendum` & `G07_pinned_neon` finite algebra:** $\chi(g \circ f; u, w) = \chi(f; u, v) \oplus \chi(g; v, w)$ and reindexing invariance on two-element sets; `Descends q a <-> iph C z m 38 != C.one` on `Fin 2` (`direct`, `twoStep`).

### 2.4 `kernel_build`
- **NOT RUN in this evaluation or in `experiments/gerunds_reunion_astra/` receipts.** Neither `lake build` nor `G09Review.lean` nor `cargo test` was executed in the experiment's verification scripts (`independent_verification_receipt.json` explicitly lists `"No Lean kernel build executed by this checker"` and `"No runtime execution of EngineObstructionGate.decideTable"`).

### 2.5 `stipulated_case`
- Reunion four-object story (`Ship 1`, `Ship 2`, `Planet P`, `Black Hole B`), Case V ($40\text{ yr}$ vs $2\text{ h}$), Case H ($40\text{ h}$ vs $2\text{ h}$), imaging grant, G04 3-row table, two-look 5-state 25-pair card fixture, G06 3-outcome card cases (`ConspicuousByPaleness`, `ConspicuousOnlyByOutline`, `NoWarrantedJudgement`), and flat 1198 m / $0.90\,\mu\text{s}$ apparatus envelopes.

### 2.6 `reported_result`
- All build, Rust test, and Lean mutation counts reported inside `der_15009_finite_correspondence_gate.md` (`40` theorems, `4/4` Rust, `6/6` killed mutations), `der_15022_continuation_recovery.md` (`5` theorems, `der15022` Rust check, `M06` killed), `der_15050_engine_obstruction_gate.md` (`60` held-out cases in `anomalon#1715`), and `run_manifest.json` token/timing metadata are `reported_result` until independently built/executed.

---

## 3. Quantum Foundations, No-Signalling & Bell/Contextuality Physics Assessment

### 3.1 Genuine Derivations vs. Re-Encodings of Standard Results
From a theoretical quantum-foundations standpoint, the physics content in `experiments/gerunds_reunion_astra/` and the inspected Lean modules divides cleanly into **standard reconstructions** and **genuine structural separation results**:

1. **Standard Bell (1964) / CHSH (1969) / Clauser-Horne (1974) / Fine (1982) / PR-box (1994) results (re-encoded):**
   - `G05`'s local bound $|S| \le 2$, stochastic-to-deterministic coupling $w(t)$, and postselection counterexample are clean, textbook-accurate expositions of CH (1974), Fine (1982), and the Pearle/detection-loophole model ($25\%$ symmetric efficiency yielding $S_{\text{post}} = 4$ with uniform no-signalling marginals).
   - `ChshRepairFloor.lean` is explicitly documented as a Lean 4.33 core reconstruction of legacy `CW` (`papers/003_bell_positive_extensions_and_projection_residuals`). Its `fine_forward` and `local_iff_stochastic` theorems re-encode Fine's (1982) equivalence between stochastic local hidden-variable models (`Hidden`, `Normalized`) and mixtures over the 16 deterministic assignments (`IsLocal`) specifically for the $(2,2,2)$ scenario (explicitly noting that general finite-scenario Fine's theorem is not carried). Its `repair_floor` ($|S(p)| - 2 \le 8\,\text{TV}(p,l)$) and `iso_matched` quantify $L^1$/TV distance to the local polytope.
   - `NoSignallingCore.lean` re-encodes the $(2,2,2)$ no-signalling polytope boundary: local wing post-processing invariance, shared-coin non-productness (`coinTable`), and the PR-box separation ($8$ wins vs $\le 6$ deterministic).
   - `BellFragmentBoundary.lean` and `BellFragmentGluing.lean` re-encode the standard 3-variable marginal-triangle gluing conditions (Fine 1982 / Vorob'ev theorem on glued 3-cycles $(A_0, B_0, B_1)$ and $(A_1, B_0, B_1)$).

2. **Standard Abramsky-Brandenburger (2011) signed/quasi-probability & Landau/Tsirelson (1987) results (re-encoded):**
   - `SignedBellReconstruction.lean` implements the exact 4-bit Fourier-Walsh expansion (`reconstruct`) on `Assignment = {±1}^4` using only degree-$\le 2$ moments (`Report`: total, 4 single-party means, 4 pair correlators, setting 3- and 4-body moments to zero). By `binary_cell_from_moments`, those 9 integer moments determine all 16 context cells. Its `bound` ($\text{moment}(\text{chsh}, ws) \le 2\,\text{total}(ws) + 4\,\text{cost}(ws)$) and `isotropic_minimum` / `isotropic_positive_iff` reconstruct the Abramsky-Brandenburger signed-measure / negative-mass lower bound $\min \text{negMass} = \max(0, |S|-2)/4$ on the isotropic family (note `dp : 0 <= d + 2*p` restricts to $p/d \ge -1/2$, testing the upper face $S > 2$).
   - Crucially, `section_negativity_need_not_be_minimal` exhibits a clean mathematical fact: for the classical point $(1,1,1,1)$ ($S=2$), the zero-higher-moment Fourier-Walsh section `reconstruct` has negative mass (`cost = 6`), whereas `perfectPositive` has `cost = 0`. Thus the canonical degree-$\le 2$ quasi-probability section is not minimal in $L^1$ negativity in general, even when a positive completion exists.
   - `TsirelsonOperatorSOS.lean` reconstructs Landau's algebraic identity ($S^2 + [a_0, a_1][b_0, b_1] = 4$), the $\sqrt{2}$-free SOS ($8 - S^2 = (1+p)^2 + (1-q)^2$, plus `chsh_sqrt2_sos` over $\mathbb{Z}[\sqrt{2}]$), and Cauchy-Schwarz (`tsirelson_state_value`), together with the vector-parallelogram separation between $\ell_2$ ($S \le 2\sqrt{2}$) and $\ell_1/\ell_\infty$ ($S = 4$).

3. **What is NOT derived in `omega_codex` or `G01`–`G09`:**
   - **Quantum kinematics and dynamics:** Neither Hilbert space, tensor-product composition, projective/POVM measurement rules, the Born rule, nor the singlet state $|\psi^-\rangle$ is derived from `WalkHolonomy`, `ReportDescent`, `MixingClassification`, or gerunds. `G05` honestly imports the singlet and Born rule as a benchmark (`ASSUMED inputs; B`); `TsirelsonOperatorSOS.lean` explicitly states the star ring, commuting legs, and positive functional are admitted data.
   - **Spacetime and causal structure:** `G01` and `G05` import Schwarzschild/Minkowski metrics, proper time, and null rays. `G05` correctly writes the Schwarzschild coordinate light time $\mathcal{T}_{PM} = \int_{r_P}^{r_M} dr / (c N(r)^2)$ (with the Shapiro $N^{-2}$ factor, not the spatial ruler $N^{-1}$), and verifies the flat causal margin ($> 3.09\,\mu\text{s}$), while leaving the curved ship/planet causal audit open.
   - **Phenomenal presence (`OWE-11004`):** Neither Bell violations nor no-signalling obstructions derive or constrain phenomenal manner or participation.

4. **What IS a genuine structural contribution of the `omega_codex` + `G05`/`G09` framing:**
   - **Separation of probabilistic weight-gluing from possibilistic/support gluing and report-descent collisions:** By exhibiting `isoT 3 2` ($S = 8/3$ with strictly positive cells $\ge 1/12$ and uniform $1/2$ marginals), `G05`/`G09` cleanly separate weight-level Bell nonlocality from support-level contextuality (`CechContextCohomology` $H^1(\mathbb{Z}_2)$ for Mermin-Peres, GHZ, Specker, and PR box) and from deterministic report-fibre collisions (`ReportDescent`).
   - **Cross-domain limit results (`N2`):** `FiniteCorrespondenceGate.lean` confirms that while reasoning (`ReportClosure`), $\mathbb{Z}/2$ contextuality, and abelian gauge holonomy share the coarse binary `LocalGlobalSystem` schema (`SystemTranslation`), finer algebraic structure fails `ReportDescent` via explicit collisions (nonabelian `Fin 5` / `V4` commutators vanish in all abelian shadows; `W_6` and `K_5` Regge squared-link geometries collide under pure combinatorial graph cuts; HaPPY boundary cuts cannot factor through a single background curvature scalar).

### 3.2 Specific Technical Checks & Discrepancies Found Against Prior Syntheses
1. **Stale `checker_sha256` in `G09_bell_marginal_integration_output.md` (unflagged by v2 syntheses):**
   - `G09_bell_marginal_integration_output.md` line 79 cites `verify_independent_claims.ps1` SHA-256 as `70f1950430918001d1a2da15444950324ce63ad013ed6a8d5a1720dd76292518`.
   - The preserved `verify_independent_claims.ps1` and `independent_verification_receipt.json` (generated ~4 minutes after `G09` completed) have `checker_sha256 = 284b761d0c2ff96ccf8decbb04ae7cc939ea700ed4f344ba4d8bef43b84578be`.
   - `CONSOLIDATED_DISCUSSION_AND_ASTRA_SYNTHESIS_v2.md` and `REVIEW_PACKET_v2.md` did not flag that `G09` records an outdated pre-final checker hash.
2. **Terminological/mathematical ambiguity between two distinct "negative mass" quantities (unflagged by v2 syntheses):**
   - `G05` and `G09` use $m_- = \sum_{g(t) = -2} w(t)$ for a **nonnegative** normalized distribution $w \ge 0$, giving $2 - S = 4 m_- \ge 0$. Here $m_-$ is the **positive** probability mass placed on the anti-CHSH ($g=-2$) deterministic assignments.
   - `ChshRepairFloor.signed_negativity_floor` and `SignedBellReconstruction.isotropic_minimum` use `negMass` / `cost` $= \sum_{w(t) < 0} |w(t)|$ for a **signed** quasi-probability distribution $w \in \mathbb{Z}^{16}$ (or $\mathbb{Q}^{16}$), giving $|S| - 2 \le 4 \cdot \text{negMass}$.
   - Prior syntheses cite `G05`'s $2 - S = 4 m_-$ and `G09`'s `ChshRepairFloor` reuse without noting that `ChshRepairFloor` and `SignedBellReconstruction` *already* formalize the genuine signed quasi-probability `negMass` bound (which is the Abramsky-Brandenburger negativity), nor noting that `ChshRepairFloor` *already* contains Fine's stochastic-to-deterministic equivalence (`fine_forward`, `local_iff_stochastic`).
3. **`NoSignalling` gap in `ChshRepairFloor.lean` and `G09Review.lean`:**
   - `G09` notes correctly that `LocalGlobalSystem` in `LocalGlobalObstructionSchema.lean` has **no overlap field** and that `PLift (2 * D < score p)` is only a one-sided obstruction (missing $S < -2$).
   - However, `ChshRepairFloor.lean` does **not** import `NoSignallingCore.lean` and does **not** prove `NoSignalling` for `isoT 3 2` or `uniformT`. `G09`'s proposed unrun scratch script `G09Review.lean` checks `aliceMarg 2 q ... = 6` and `bobMarg 2 q ... = 6`, which is equivalent to no-signalling on `isoT 3 2`, but does not bridge to `NoSignallingCore.NoSignalling 2 2 2 2` as a typed theorem, and remains `kernel_build: NOT RUN`.
4. **Physical hazard in `G05`'s curved ship-planet Bell extension (underdeveloped in `G05` and prior syntheses):**
   - While `G05` rightly notes that curved ship/planet causal envelopes remain open, it does not flag the **lapse-amplification hazard** in Case V ($R = 175{,}320$): for a static planet clock with $N_P \approx N_M / R$, a local planet gate/jitter window $\Delta \tau_P$ maps to $\Delta t = \Delta \tau_P / N_P = R (\Delta \tau_P / N_M)$ in global coordinate time—amplified by $175{,}320\times$ relative to Ship 1's clock. Unless the coordinate light time $\mathcal{T}_{PM} = \int_{r_P}^{r_M} dr / (c N(r)^2)$ exceeds *both* $\Delta \tau_M / N_M$ and $R \Delta \tau_P / N_M$, spacelike separation fails even if both local gates are microsecond-fast on their own wristwatches.
5. **`N1` commit role (`40baab7b`) and `G09` baseline (`c2459e87`):**
   - `40baab7b` itself is a 1-file Rust spinor re-export (`relativity_stage7.rs`), serving as the baseline snapshot containing `WalkHolonomy.lean` and `QuadraticPathHolonomy.lean` (added in earlier PRs). All inspected Bell/obstruction/holonomy Lean modules are identical between `40baab7b` and `origin/main` (`c2459e87`).

---

## 4. Unresolved Questions & Contestable Points (For Adversarial Falsification)

1. **Rational vs. real-valued Bell completeness:** `ChshRepairFloor.lean` (`scaledExclusion`) and `SignedBellReconstruction.lean` work over cleared integers ($\mathbb{Q}$). Does any existing module in `omega_codex` close the rational-to-real gap (e.g., showing that an irrational quantum table like the singlet $E_{xy} = \pm 1/\sqrt{2}$ has no *real* nonnegative completion, rather than passing to rational approximations or rational fixtures like `isoT 3 2`), or does that require an explicit LP dual / Farkas theorem over `Real` or interval enclosures (`uncertain_floor`)?
2. **Completeness vs. single-facet soundness in `LocalGlobalObstructionSchema`:** Mapping CHSH onto `LocalGlobalSystem` with `ObstructionWitness := PLift (2 * D < score p)` is sound for one facet ($S > 2$), missing the other 7 Fine/CHSH facets (starting with $S < -2$). Can a `CompleteLocalGlobalSystem` instance be constructed in Lean 4.33 core for the $(2,2,2)$ Bell polytope using all 8 CHSH inequalities plus no-signalling, or is Fine's $(2,2,2)$ completeness theorem still unformalized in `omega_codex`?
3. **Is `ReunionPhaseReadout.lean` (`G07_pinned_neon`) worth prioritizing over a Bell/no-signalling integration check (`G09Review.lean`)?** `ReunionPhaseReadout.lean` specializes `ReportDescent` to a 2-element domain `{direct, twoStep}` (`iph C z m 38 != C.one`) and contributes zero new physics (the integer phase carrier has no calibration or quantum observable content). Meanwhile, `G09Review.lean` was never actually run through `lake env lean`, and `ChshRepairFloor` has not been linked to `NoSignallingCore` or `LocalGlobalObstructionSchema` in a verified Lean build.
4. **Curved-spacetime Bell feasibility under `G01`/`G05` static Schwarzschild terms:** In the 10 m near-horizon static benchmark ($a_P \sim 1.58 \times 10^{21}\text{ m/s}^2$, $N_P \sim 1/175{,}320$), can spacelike separation of a Bell test even be satisfied for realistic nanosecond/microsecond electronics without violating the hover-acceleration or black-hole-size constraints?
5. **Can `TsirelsonOperatorSOS.lean` and `ChshRepairFloor.lean` be connected?** Currently `ChshRepairFloor.lean` checks local polytope bounds ($|S| \le 2$) and `TsirelsonOperatorSOS.lean` checks quantum SOS bounds ($S^2 \le 8$), in separate namespaces with no formal bridge between `IntState` functionals on `Mat2 (Mat2 Int)` / `Rt2` and 16-cell tables `Nat -> Int` (e.g., verifying that `rational_instance` with $S = 14/5$ in `TsirelsonOperatorSOS` triggers `ChshRepairFloor.iso_not_local` / `repair_floor`).

---

## 5. Candidate Next Targets (Prioritized from Quantum Foundations)

1. **Execute & tighten `G09` Bell-NoSignalling-Schema integration in Lean (`kernel_build`):** Run `lake build` on `WitnessedDifference.ChshRepairFloor`, `WitnessedDifference.NoSignallingCore`, `WitnessedDifference.SignedBellReconstruction`, and `WitnessedDifference.LocalGlobalObstructionSchema`, verify `scaledExclusion` (`∀ k > 0, ¬ IsLocal (12 * k) (scaleT k (isoT 3 2))`), and prove `NoSignalling 2 2 2 2` explicitly for `isoT n i` and `uniformT`.
2. **Bridge `TsirelsonOperatorSOS.rational_instance` ($S = 14/5 > 2$) to `ChshRepairFloor`:** Connect a quantum-realizable exact rational table (e.g., $Z, X, (3Z \pm 4X)/5$ on $\Phi^+$ giving $S = 14/5$, already in `TsirelsonOperatorSOS.lean`) to `ChshRepairFloor.repair_floor` / `signed_negativity_floor` to obtain an end-to-end Lean-verified rational quantum Bell witness (quantum state $\to$ no-signalling rational table $\to$ local-polytope repair floor & negative quasi-probability mass).
3. **Complete 8-facet $(2,2,2)$ Bell-CHSH `CompleteLocalGlobalSystem` check (Fine's theorem for $(2,2,2)$):** Determine whether an explicit constructive LP/Fourier-Motzkin witness in Lean 4.33 core gives necessary and sufficient conditions (all 8 CHSH inequalities + no-signalling + cell nonnegativity) for `IsLocal D p`, upgrading `LocalGlobalSystem` from one-facet soundness to polytope completeness.
4. **Explicit curved-spacetime Bell timing envelope calculation (`OWE-11003`):** Compute $\mathcal{T}_{PM} = \int_{r_P}^{r_M} dr / (c N(r)^2)$ vs. $R \Delta \tau_P / N_M$ in the Schwarzschild benchmark to establish exact parameter regimes where spacelike Bell separation holds for Case H ($R=20$) and Case V ($R=175{,}320$).
5. **Distinguish `m_-` vs `negMass` in documentation & `SignedBellReconstruction` lower face:** Document explicitly the distinction between nonnegative mass on $g=-2$ rows (`G05`'s $m_-$) and signed quasi-probability negative mass (`ChshRepairFloor.negMass` / `SignedBellReconstruction.cost`), and check the symmetric $|p|$ range in `SignedBellReconstruction.isotropic_minimum` (extending beyond $0 \le d + 2p$ to cover $S < -2$).

---

## 6. 4-Part Artifact Summary

1. **What it supports:** Independent inspection of `experiments/gerunds_reunion_astra/` and `git show` inspection of `origin/main` (`c2459e87`) and `N1`–`N4` (`40baab7b`, `57939fb5`, `c3704b8b`, `41ef3500`) supports that: (a) all 14 exact integer/rational verification groups in `verify_independent_claims.ps1` and the two prior PowerShell verifiers pass with exit code `0` and matching SHA-256 receipts; (b) `G05`'s CHSH local bound ($|S| \le 2$), $2 - S = 4 m_-$ identity, $25\%$-efficiency postselection counterexample ($S_{\text{post}} = 4$ vs $S_{\text{all}} = 3/2$), flat causal margin ($> 3.09\,\mu\text{s}$), and singlet benchmark ($S = 2\sqrt{2}$) are algebraically sound under their stated terms; (c) `G09` accurately maps the Section 7 rational Bell fixtures onto existing `WitnessedDifference.ChshRepairFloor` declarations (`isoT 3 2` at `D = 12` and `uniformT` at `D = 16`) without needing a duplicate module; and (d) `origin/main` already houses core-Lean reconstructions of Fine's $(2,2,2)$ stochastic/deterministic equivalence (`ChshRepairFloor`), signed quasi-probability reconstructions (`SignedBellReconstruction`), no-signalling polytope separation (`NoSignallingCore`), and Tsirelson SOS bounds (`TsirelsonOperatorSOS`).
2. **What it does not support:** Fresh Lean kernel execution (`kernel_build: NOT RUN` across all `G01`–`G09` outputs and verification scripts); any derivation of Hilbert space, tensor products, Born probabilities, entanglement, spacetime curvature, or phenomenal presence (`OWE-11004`) from primitive difference, walk tallies, report descent, or gerunds; completeness of `LocalGlobalSystem` for the $(2,2,2)$ local polytope from a single CHSH facet; real-valued (irrational) Bell exclusion without rational approximation/enclosure; or curved-spacetime Bell spacelike separation (`OWE-11003` remains open). Also, `G09_bell_marginal_integration_output.md` cites a stale `verify_independent_claims.ps1` SHA-256 (`70f19504...` instead of `284b761d...`).
3. **The narrowest defensible claim:** Within the reviewed corpus and inspected git revisions, the quantum-foundations mathematics is a sound, exact-rational and core-Lean **reconstruction** of standard Bell/CHSH/Fine/Abramsky-Brandenburger/Tsirelson results—establishing in exact rational arithmetic and inspected Lean source that full-support no-signalling tables (`isoT 3 2`, $S = 8/3$) obstruct common nonnegative local completions while admitting signed quasi-probability extensions—with no derivation of quantum mechanics, relativity, or phenomenal presence from the underlying programme terms, and with `lake build` execution of the `G09` checks still unperformed.
4. **The next test needed:** Run `lake build +WitnessedDifference.ChshRepairFloor +WitnessedDifference.NoSignallingCore +WitnessedDifference.SignedBellReconstruction +WitnessedDifference.LocalGlobalObstructionSchema +WitnessedDifference.TsirelsonOperatorSOS` and execute `G09Review.lean` (including `scaledExclusion` and explicit `NoSignalling 2 2 2 2` checks for `isoT 3 2` and `uniformT`) in an isolated scratch check with `#print axioms` output recorded.
