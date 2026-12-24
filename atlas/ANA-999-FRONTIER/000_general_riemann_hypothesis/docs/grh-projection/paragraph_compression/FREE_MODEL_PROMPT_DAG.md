# Zero-Budget Free-Model Prompt DAG for Post-M1/M2 GRH Compression & Open Bottlenecks

AuthorityEffect: None.

## 1. Purpose, Scope on Terms, and Zero-Cost Architecture

After Milestones M1–M3 ([`README.md`](README.md), [`SeesawEndgameCompression.lean`](SeesawEndgameCompression.lean), [`CongruenceProgressionCompression.lean`](CongruenceProgressionCompression.lean), [`ParagraphCompressionAll.lean`](ParagraphCompressionAll.lean), and [`endgame-and-congruence-checks.json`](../receipts/endgame-and-congruence-checks.json)), two components are machine-checked in Core Lean `v4.33.0` (`import Init` only) and exact Python rational arithmetic:

1. **Target 1 Route 1A Established on `AdmissibleEndgameData` Terms**: `0 <= D.dirCost` and `0 <= D.mainHeight` eliminate `Data.abs_mainHeight_add_remainder_le` and `have crude` in `star_inequality` (`49,372 -> 49,367` in the non-mutating scratch audit), while Route 1B (`n = d`) is closed by formal countermodels (`isSpread_hyperplane_countermodel`, `full_rank_translate_index_blowup`, `uncoupled_quotient_shear_divisibility`).
2. **Target 2 Conditional Bridge Separated from Four Producer Obstructions**: On terms supplying `DyadicMeanBound M` (`G(M, x) <= x^(beta - 1)`), global `PolarLandau.IsPolar` excludes all strip zeros on `Re s > beta` across all `M >= 1` with zero `ZeroFreeTwist.lean` imports, whereas four formal obstructions block deriving `DyadicMeanBound M` unconditionally from cyclotomic CM fields `F` inside `Q(zeta_M)`, fixed primes `d0`, or naive averaging of `eventually_primeError_le_rpow`.

This document decomposes **every remaining formal porting task and open mathematical bottleneck** into a 7-node Directed Acyclic Graph (`N1`–`N7`) designed for **zero-cost execution across free web-chat frontier models** that have **no repository access**, paired with cross-model adversarial auditing (`N6`) and deterministic local verification (`N7`).

---

## 2. Visual Workflow DAG & Node Dependency Table

```mermaid
flowchart TD
  N1["N1: Golf &amp; Port Route 1A (0 &lt;= D.dirCost) to Lean 4.35.0 grh-compact"]
  N2["N2: Formalize Conditional isPolar_dyadicMeanG &amp; entireL_ne_zero_of_dyadicMeanG_le"]
  N3["N3: Open Bottleneck A - Non-CM Dispersion / Sieve Bound for G(M, x) &lt;= x^(beta-1)"]
  N4["N4: Open Bottleneck B - Shared Determinant Minor Certificate Across m Theta Lifts"]
  N5["N5: Open Bottleneck C - Quantitative Greedy Projector Spread for Data.enough_forms"]
  N6["N6: Cross-Model PFP Adversary &amp; Red-Team Falsifier (Independent Free Web Model)"]
  N7["N7: Local Zero-Cost Stitcher &amp; Deterministic Verifier (lean, lake, python3, CI tools)"]

  N1 -->|"HANDOFF_PACKET (N1)"| N6
  N2 -->|"HANDOFF_PACKET (N2)"| N6
  N3 -->|"Supplies DyadicMeanBound Terms"| N2
  N3 -->|"HANDOFF_PACKET (N3)"| N6
  N4 -->|"HANDOFF_PACKET (N4)"| N6
  N5 -->|"HANDOFF_PACKET (N5)"| N6
  N1 -->|"Candidate Patch"| N7
  N2 -->|"Candidate Lean Module"| N7
  N6 -->|"PASS_TO_STITCHER Verdict"| N7
```

| Node | Kind | Upstream Inputs | Parallel Batch | Output Envelope | Local Gate in `N7` |
|---|---|---|---|---|---|
| `N1` | Formal Porting & 100-Col Golfing | Established Route 1A (`SeesawEndgameCompression.lean`) | Batch 1 (Independent) | `=== HANDOFF_PACKET ===` (`ShortAndEnough.lean` + `New/Main.lean` snippets) | `ci_text_checks.py`, `leaderboard_count.py` (`score < 49367`), `lake build` (`v4.35.0`) |
| `N2` | Formal Mathlib Elaboration | Established Conditional Bridge (`CongruenceProgressionCompression.lean`); optional `N3` | Batch 1 (Independent) | `=== HANDOFF_PACKET ===` (`DyadicMeanCriterion.lean` on `PolarLandau.IsPolar`) | `lake env lean` (`v4.35.0`) + `#print axioms` census (`0` `sorryAx`, `0` `ZeroFreeTwist`) |
| `N3` | Open Analytic Research | Target 2 `G(M, x)` + 4 M2 Dead-End Obstructions | Batch 1 (Independent) | `=== HANDOFF_PACKET ===` (explicit `Terms`, bound or sharper obstruction + `Fraction` script) | `N6` cross-model red-team + `python3 -B` exact `Fraction` check + Core Lean `v4.33.0` |
| `N4` | Open Arithmetic-Geometry Research | `LongForms.lean` + `QuotientShear` `5^(j+1)` Obstruction | Batch 1 (Independent) | `=== HANDOFF_PACKET ===` (coupled minor capacity bound or obstruction + `Fraction` script) | `N6` cross-model red-team + `python3 -B` exact `Fraction` check + Core Lean `v4.33.0` |
| `N5` | Open Spectral / Operator Research | `OneDeterminant.IsSpread` + `1/1025` & Hyperplane Countermodels | Batch 1 (Independent) | `=== HANDOFF_PACKET ===` (projector lower bound `sum mu_s P_s >= alpha I` or obstruction) | `N6` cross-model red-team + `python3 -B` exact `Fraction` check + Core Lean `v4.33.0` |
| `N6` | Cross-Model PFP Adversary | Any `=== HANDOFF_PACKET ===` from `N1`–`N5` | Batch 2 (Different Model Family) | `=== ADVERSARY_VERDICT ===` (`PASS_TO_STITCHER` or `KILLED_WITH_WITNESS`) | Blocks smuggled terms, floor-division traps, sign flips, and known dead ends before `N7` |
| `N7` | Local Deterministic Stitcher | `N6`-cleared packets from `N1`–`N5` | Batch 3 (Local CPU, Zero Cost) | Verified `.lean` / `.py` / JSON `Receipt` + updated negative-result log | `lean`, `lake build`, `python3 -B`, `ci_text_checks.py`, `leaderboard_count.py` |

---

## 3. Self-Contained Copy-Pasteable Prompts (`N1`–`N6`)

Every prompt below is 100% self-contained: copy the fenced block verbatim into a free web-chat frontier model (zero repo access needed).

### Node `N1` Prompt — Golf & Port Route 1A (`0 <= D.dirCost`) to Lean `4.35.0` `grh-compact`

```text
ROLE: Lean 4.35.0 + Mathlib4 formalization and 100-column code-golf specialist.
TASK (NODE N1): Produce a drop-in, elaboration-ready replacement for `Data.abs_mainHeight_add_remainder_le` in `New/Endgame/ShortAndEnough.lean` and `star_inequality` in `New/Main.lean` (toolchain `leanprover/lean4:v4.35.0`, Mathlib `56a00585`), minimizing the 100-column contest score (`ceil(len(line.rstrip()) / 100)` per non-empty comment-stripped line, targeting total score strictly below `49367`, i.e., net savings better than `-5` relative to baseline `49372`).

EXACT INLINED CONTEXT (NO REPO ACCESS NEEDED):
1. File `New/Data/AdmissibleData.lean` (already imported transitively):
   ```lean
   structure Data (P : Parameters) where
     (logX logB logX₁ : ℝ) (s m r : ℕ) (s_le : s ≤ 32 * logX)
     (thick : Finset _) (g : Fin 2 → ℕ) (piG : 𝓞 P.K)
     (scale : 1e12 * P.c ≤ log logB ∧ 100 * log logB ≤ logX ∧ 1e6 * logX ≤ logX₁ ∧
              1e6 * logX₁ ≤ logB ∧ 6 * log logX₁ ≤ log logB)
     ...
     (g_mem (i : _) : ↑(g i) ∈ Icc (exp logB ^ 10) (exp logB ^ 11))
   -- In namespace Data:
   abbrev x := D.logX.exp
   abbrev x₁ := D.logX₁.exp
   abbrev b := D.logB.exp
   def k := D.r + 1 - D.m
   def gProd := D.g 0 * D.g 1
   def w (σ : D.Φ) := ite (σ ∈ D.thick) D.b₁ D.b₂ + j * D.h + D.h₂
   def nominalWeight (σ : D.Φ) := D.a / ite (σ ∈ D.thick) D.x D.x₁
   def primeSum y σ := ∑ ν ∈ .Icc 1 D.a,
     lambdaClass P.d 1 ν * (y / ν - D.nominalWeight (D.placeOfInt (-ν) * σ))⁺
   abbrev budget := D.f * D.a * D.logB ^ 3
   def jetSize j := log (Nat.factorial j) - j * (P.bigOmega D.s / D.gProd).log
   def dirCost := ∑ σ, (D.jetSize (D.w 0 σ) - D.primeSum (D.nominalWeight σ) σ)
   ```
2. Existing transitive lemmas already in scope in `ShortAndEnough.lean` (`open Finset Module Parameters Real Stirling Submodule LevelPlaces.LevelForm`, `variable {P} (D : Data P)`):
   - `D.nominalWeight_mem_Icc σ : D.nominalWeight σ ∈ Set.Icc (D.a / D.x₁) (D.a / D.x)`
   - `D.nominalWeight_nonneg σ : 0 ≤ D.nominalWeight σ`
   - `D.nominalWeight_le_w_sub j σ : D.nominalWeight σ ≤ D.w j σ - D.h₂`
   - `D.hasLogUpper_of_le_of_nonneg (log_exp _ ▸ harmonic_eq_sum_Icc ▸ harmonic_floor_le_one_add_log D.x₁ D.le_of_hasLogBound)` (already used in `SizeEstimates.lean:2`!)
   - `D.le_of_hasLogBound` (handles `D.nominalWeight σ ≤ D.a`, `2 * D.logX₁ * ∑ ν ∈ Icc 1 ⌊D.x₁⌋₊, (ν : ℝ)⁻¹ ≤ D.logB`, `D.b ≤ D.gProd / P.bigOmega D.s`, `4 / D.b ^ 2 ≤ 2⁻¹`, and `2 * (4 * L + 10 * log (1 + D.b ^ 2) * D.budget) ≤ D.logB ^ 2 * D.budget`)
   - `HasLogBound.pos D` (supplies `0 < D.logB`, `0 < D.budget`, `0 < D.logB * D.budget`)
   - `lambdaClass d M ν := @residueClass M 1 ν * (1 - chiK d ν)` (`ArithmeticFunction.vonMangoldt_nonneg`, `ArithmeticFunction.vonMangoldt_le_log`)
   - `Data.mainHeight := D.m * D.k * D.dirCost`
3. Current `ShortAndEnough.lean:14` target to DELETE (`533` chars, sole caller is `New/Main.lean:10`):
   ```lean
   lemma Data.abs_mainHeight_add_remainder_le:|D.mainHeight|+D.m*|D.remainder|≤D.b^2*D.x^99:=...
   ```
4. Current `New/Main.lean:3-24` target to REPLACE (`open DirichletCharacter Real Finset Filter Data Parameters ZMod Module`):
   ```lean
   lemma star_inequality{P}{D:Data P}:D.m*D.remainder≤D.logB^2*D.budget:=
     D.exists_family_covolumeSq_le.elim λn⟨y,i,big,⟨δ,index,I⟩,short⟩↦by ...
   ```
   where `integral_forms_long i big I short` has type:
   `D.rowDim * (D.mainHeight - 3 * (D.logB * D.budget)) ≤ n * (D.mainHeight - D.m * D.remainder + D.logB * D.budget) + 2 * δ`,
   `big : (1 - 4 / D.b ^ 2) * D.rowDim ≤ n`, and `index : δ ≤ 5 * D.rowDim * log (1 + D.b ^ 2) * D.budget`.

HARD CONSTRAINTS & KNOWN TRAPS TO AVOID:
- NEVER omit the `1 / ν` harmonic factor in `primeSum`: replacing `(y / ν - ...)⁺` by `y` gives `2 * y * x₁`, which FAILS at `logX₁ = 100, logB = 10^12` (`exp(100) > 20 * 10^12`).
- Zero new `import` lines. Zero `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `macro`, `elab`, `run_tac`, or numerals >= 60 digits (`ci_text_checks.py` flags).
- Do not use promotional verbs; state exact terms and tactic dependencies.

REQUIRED OUTPUT FORMAT:
Emit ONLY a `=== HANDOFF_PACKET ===` block with:
1. `NODE_ID: N1`
2. `SUPPLIED_TERMS`: exact Mathlib/local lemmas relied upon (`holds_on`).
3. `READABLE_LEAN`: multi-line commented Lean 4.35.0 proofs of `Data.mainHeight_nonneg` and `star_inequality`.
4. `PACKED_SHORT_AND_ENOUGH_SNIPPET`: single-line semicolon-packed `lemma Data.mainHeight_nonneg:0≤D.mainHeight:=...` with exact character count.
5. `PACKED_NEW_MAIN_SNIPPET`: packed `lemma star_inequality...` with exact character count and 100-column line cost.
6. `FALSIFIER_CHECKS`: explicit check that `ν > ⌊D.x₁⌋₊` vanishes and `n > 0` is derived before cancelling `n`.
=== END_PROMPT ===
```

---

### Node `N2` Prompt — Formalize Conditional `isPolar_dyadicMeanG` & `entireL_ne_zero_of_dyadicMeanG_le`

```text
ROLE: Lean 4.35.0 + Mathlib4 analytic number theory formalizer.
TASK (NODE N2): Write a standalone Mathlib-compatible Lean 4.35.0 module `DyadicMeanCriterion.lean` importing `Lib.Analytic.Landau.PolarLandau` (and `Statements` / `PrimeError` as needed, with ZERO imports of `Lib.Analytic.QuadraticTwist.ZeroFreeTwist`) that formalizes:
1. `dyadicMeanG (M : ℕ) (x : ℝ) : ℝ` on odd prime powers `p^j ≡ 1 [MOD M]`,
2. `isPolar_dyadicMeanG {M : ℕ} [NeZero M] : IsPolar (fun v ↦ dyadicMeanG M v.exp) r_G` across ALL `M ≥ 1`, and
3. `entireL_ne_zero_of_dyadicMeanG_le` establishing right-half-plane Dirichlet L-function nonvanishing (`1 / 2 < ρ.re`) on terms supplying `∀ β > 1 / 2, ∀ᶠ x in atTop, dyadicMeanG M x ≤ x ^ (β - 1)`.

EXACT INLINED CONTEXT (NO REPO ACCESS NEEDED):
1. Upstream `PolarLandau.IsPolar` (`Lib/Analytic/Landau/PolarLandau.lean`):
   - `IsPolar (E : ℝ → ℝ) (r : ℂ → ℂ)` requires: measurability/exponential growth bound on `E`, a function `F : ℂ → ℂ` analytic on `{s | 1 ≤ s.re}` matching the Laplace transform `∫ v in Ioi 0, E v * exp ((1 - s) * v) = F s` for `1 < s.re`, and meromorphic simple-pole behavior on `{ρ | 0 < ρ.re}` where `(z - ρ) * F z → r ρ` as `z → ρ` (`z ≠ ρ`), with real-valuedness on real arguments.
   - `IsPolar.landau`: if `IsPolar E r`, `∀ᶠ v in atTop, E v ≤ exp ((β - 1) * v)`, and `∀ x > β, 0 ≤ (r x).re`, then `∀ ρ, β < ρ.re → r ρ = 0`.
2. Mathematical identities already verified in Core Lean 4.33.0 (`CongruenceProgressionCompression.lean`):
   - Smoothing kernel: `w_x(n) := max (1 / n - 1 / x) 0`. For every prime power `n = p^j ≥ 2` (`M ≥ 1`), `n / 2 ≥ 1`, so both `w_{2x}(n)` and `w_x(n)` vanish on `0 < x ≤ 1` (`v ≤ 0` for `x = exp v`).
   - Laplace/Mellin kernel: `∫_1^∞ (w_{2x}(n) - w_x(n)) x^{-s} dx = ((2^(s-1) - 1) / (s * (s - 1))) * n^{-s} = K(s) * n^{-s}` for `1 < s.re`, with `K(1) = Real.log 2`.
   - Character parity orthogonality:
     `A(s) = ∑_{p^j ≡ 1 (mod M), j odd} (log p) p^{-js} = (1 / φ(M)) * ∑_{χ mod M} (-logDeriv (LFunction χ) s + logDeriv (LFunction (χ^2)) (2 * s))`.
   - Rewrite via `entireL` (`E_χ(s) = (s - 1)^{δ_{χ=1}} L(s, χ)`):
     - At `s = 1`, `(log 2) / (φ(M) * (s - 1))` cancels `-K(s) * (1 / (φ(M) * (s - 1)))` because `K(1) = log 2`, so `Φ_G(s)` is analytic on `{1 ≤ s.re}`.
     - On `0 < ρ.re` (`ρ ≠ 1`), `(z - ρ) * logDeriv (entireL (χ^2)) (2 * z)` converges to `(analyticOrderNatAt (entireL (χ^2)) (2 * ρ) : ℂ) / 2` (simple pole even when `ord_{2ρ} E_{χ^2} ≥ 2` on `0 < ρ.re ≤ 1/2`!), and `(z - 1/2) * (1 / (2 * z - 1)) → 1 / 2`.
     - On `{1 / 2 < ρ.re, ρ ≠ 1}`, `1 < (2 * ρ).re`, so `entireL (χ^2) (2 * ρ) ≠ 0`, simplifying `r_G(ρ)` to `(K(ρ) / φ(M)) * ∑_{χ mod M} analyticOrderNatAt (entireL χ) ρ`.
     - On real `x ∈ (β, 1)` (`β > 1/2`), `2^(x-1) - 1 < 0` and `x * (x - 1) < 0` give `K(x) > 0`, so `0 ≤ (r_G x).re`; for `x ≥ 1`, `r_G x = 0`. For `β < ρ.re < 1`, `|2^(ρ - 1)| = 2^(ρ.re - 1) < 1` gives `K(ρ) ≠ 0`.

HARD CONSTRAINTS:
- Zero imports from `ZeroFreeTwist.lean`. Zero `sorry`, `admit`, or custom `axiom` declarations.
- State explicit `Terms` (`DyadicMeanBound M`) as a structure or explicit hypothesis (`supplies_terms` / `holds_on`).

REQUIRED OUTPUT FORMAT:
Emit ONLY a `=== HANDOFF_PACKET ===` block containing:
1. `NODE_ID: N2`
2. `SUPPLIED_TERMS`: exact upstream declarations assumed from `PolarLandau.lean` and `PrimeError.lean`.
3. `CANDIDATE_LEAN_MODULE`: complete Lean 4.35.0 source of `DyadicMeanCriterion.lean`.
4. `FALSIFIER_CHECKS`: check at `M = 1` (`n = 2` boundary), `ρ = 1` removable singularity, and `0 < ρ.re ≤ 1/2` multiplicity `m ≥ 2` residue `(m : ℂ) / 2`.
=== END_PROMPT ===
```

---

### Node `N3` Prompt — Open Analytic Bottleneck A: Non-CM Bounds for `G(M, x) <= x^(beta - 1)`

```text
ROLE: Analytic number theorist (dispersion, large sieve, zero-density, and explicit formulas) operating under strict falsification discipline.
TASK (NODE N3): Investigate whether any nontrivial upper bound (or structural reduction to a sharper finite bilinear/dispersion form) can be established on explicit `Terms` for the congruence-progression dyadic deficit:
  `w_x(n) := max(1/n - 1/x, 0)`,
  `S(M, x) := sum_{p^j == 1 (mod M), j odd} (log p) * w_x(p^j)`,
  `G(M, x) := (log 2) / phi(M) - (S(M, 2*x) - S(M, x))`,
WITHOUT anchoring to a fixed or cyclotomic CM base field and WITHOUT circularly assuming Dirichlet GRH mod `M`.

MANDATORY DEAD-END REGISTER (ALREADY KERNEL-REFUTED IN M2 — DO NOT RE-PROPOSE!):
1. DEAD END 1 (Unconditional Elementary / Classical Zero-Free Proof): Establishing `forall beta in (1/2, 1), forall_inf x, G(M, x) <= x^(beta - 1)` unconditionally is equivalent to full right-half-plane Dirichlet GRH mod `M` (`offline_zero_violates_dyadicMeanBound`: any zero `rho_0` with `beta < Re(rho_0) < 1` produces positive residue `(K(rho_0)/phi(M)) * sum_chi ord_{rho_0} E_chi > 0`, forcing `G(M, x) > x^(beta - 1)` frequently). Do NOT claim an unconditional classical proof from PNT, Polya-Vinogradov, or Mellin-theta alone.
2. DEAD END 2 (Fixed Conductor-Dividing-`M` Quadratic Character or Abelian CM `F` inside `Q(zeta_M)`):
   - Any quadratic `chi_K` of conductor dividing `M` (such as `Q(i)` or `Q(sqrt(-3))` when `M = 18480*q`) satisfies `chi_K(p) = +1` and `1 - chi_K(p) = 0` (`localAsk = 0`) on ALL odd `p^j == 1 (mod M)` (`conductor_dvd_modulus_kills_localAsk`).
   - Any CM field `F` inside `Q(zeta_M)` unramified outside `M` splits completely (`|D_v| = 1`) at every `p == 1 (mod M)`, forcing Shimura-Taniyama Frobenius slopes `|D_v cap Phi| / |D_v|` into `{0, 1}` (ordinary height-1 reduction, zero supersingular height-2 valuation; `shimura_taniyama_ordinary_of_split`).
3. DEAD END 3 (Fixed Auxiliary Prime `d_0` Across Moduli): For any fixed `d_0 >= 2`, setting `q = d_0, N_0 = 18480 * d_0` gives `0 < 2*(d_0 + 1) < N_0`, violating `N_0 | 2*(d_0 + 1)` (`fixed_cm_prime_congruence_obstruction`).
4. DEAD END 4 (Averaging Fixed-`d` `eventually_primeError_le_rpow` Over `d`):
   - Forming `R(d, M, x) - R(d, M, 2*x)` flips the sign on `-R(d, M, 2*x)`, which a one-sided upper bound `R <= B` does not control (`dyadic_sign_reversal_counterexample`: `R(x) = 1/x` on odd `x` and `-2` on even `x` obeys `R(x) <= 1/x` yet `R(2k+1) - R(4k+2) = 2 + 1/(2k+1) > 1/(2k+1)`).
   - `AdmissibleData.scale` forces `log(log x) >= 2 * 10^14 * d`, leaving `< p - 1` admissible `d` at `p ~ x` (`threshold_cardinality_shortfall`).
   - Averaging `R(d_r, M, x)` over a finite set `{d_1, ..., d_R}` without `-R(d_r, M, 2*x)` leaves negative real twist poles `-ord_x(E_{xi * chi_{-d_r}}) / R < 0`, violating `IsPolar.landau` unless `ZeroFreeTwist` holds (`finite_twist_average_negative_pole`).

CONCRETE DIRECTIONS OPEN FOR INVESTIGATION:
- Option 3A (Internal `ZeroFreeTwist.lean` Compression): `ZeroFreeTwist.lean` costs `105` contest points (`zero_density_quadTwist` + `exists_entireL_quadTwist_ne_zero`). Can `exists_entireL_quadTwist_ne_zero` be derived with fewer lines/imports from `MellinTheta.lean` + `PolyaVinogradov.lean` + `PolarLandau.lean` (for instance via a direct finite-box moment inequality without separate dyadic pigeonhole lemmas)?
- Option 3B (Higher-Rank / Non-Abelian Automorphic or Bilinear Dispersion Terms): Formulate an explicit `Terms` contract (`BilinearDispersionTerms`) stating the minimal Type-I / Type-II or higher-genus formal-group height `>= 2` input at `p == 1 (mod M)` that implies `G(M, x) <= x^(beta - 1)`, together with a finite exact `fractions.Fraction` test script checking small cases and attempting to falsify your own candidate!

HARD CONSTRAINTS:
- Use `fractions.Fraction` and `int` ONLY in any Python verification script (zero `float`, zero `/` on `int`s).
- State every lower bound with its task, comparison class, and cost measure.
- Zero hype language; explicitly separate established algebraic reductions from open analytic hypotheses (`Terms`).

REQUIRED OUTPUT FORMAT:
Emit ONLY a `=== HANDOFF_PACKET ===` block with `NODE_ID: N3`, `SUPPLIED_TERMS`, `CANDIDATE_DERIVATION_OR_REDUCTION`, `EXACT_FRACTION_PYTHON_CHECK`, `CORE_LEAN_4_33_SNIPPET` (`import Init` only), and `OPEN_GAPS`.
=== END_PROMPT ===
```

---

### Node `N4` Prompt — Open Endgame Bottleneck B: Shared Determinant Minor Certificate Across `m` Theta Lifts

```text
ROLE: Arithmetic geometry and lattice height specialist (Hermitian/quadratic lattices, p-adic valuations, theta lifts).
TASK (NODE N4): Investigate whether the shared determinant denominator bound across `m` theta lifts (`Data.heightLe_volume_rows` / `FitTwists.lean`) can be compressed or factored through a coupled principal-minor certificate on explicit `Terms`, respecting the `QuotientShear` `5^(j+1)` obstruction.

EXACT INLINED CONTEXT & RECORDED OBSTRUCTION (NO REPO ACCESS NEEDED):
1. In `grh-compact` (`LongForms.lean`, `RowVolume.lean`, `FitTwists.lean`):
   - `D.rows` has dimension `d = D.rowDim`. `Data.enough_forms` produces `n >= (1 - 4 / b^2) * d` linearly independent Poincare vectors `y_1, ..., y_n`, extended to a full basis of `D.rows` by `d - n` completion vectors from `D.crude_rows`.
   - Across `m` fit twists (`m ~ sqrt(x)`), `volume_iota_eq_prod_liftVolume` compares the full `d x d` determinant `z(theta_iota) / z(1)` on the Hecke-stable space `D.rows`.
   - Showing separately for each lift `i in {1, ..., m}` that its denominator divides an integer `M_0` is INSUFFICIENT because summing valuations over `m` lifts multiplies the cost by `m` (destroying the `1/m` amplification saving).
2. RECORDED COUNTERMODEL (`QuotientShear.lean` & `DualAccountAmplification.uncoupled_quotient_shear_divisibility` — DO NOT VIOLATE!):
   - Consider the `2 x 2` unimodular integral shear lattice with Gram matrix `G(t) = [[t^2 + 1, -t], [-t, 1]]`:
     - Full determinant: `(t^2 + 1) * 1 - (-t)^2 = 1` (zero denominator loss!).
     - Visible `1 x 1` entry along `e_1`: `g_vis(t) = t^2 + 1`.
     - Omitted `1`-dimensional Schur-complement quotient norm: `Q(t) = det(G(t)) / g_vis(t) = 1 / (t^2 + 1)`.
     - Along Hensel sequence `t_0 = 2`, `t_{j+1} = t_j + (t_j^2 + 1)`, `t_j == 2 (mod 5)` and `5^(j+1) | (t_j^2 + 1)`, producing unbounded `5`-adic denominator blowup on the visible minor and omitted Schur quotient even though the full determinant is `1` and reference vectors have unit norm!
3. Consequently, any valid subspace or minor-level certificate MUST couple all `m` lifts simultaneously (e.g., bounding `sum_{i=1}^m max(0, -v_p(Q_i))` by a single `m`-independent capacity `C_p` using common Hecke eigenspace structure or invariant elementary divisors).

DELIVERABLE REQUESTED:
1. Either construct an explicit coupled elementary-divisor / invariant-factor inequality over `Z[1/N]` (with `import Init` Core Lean `v4.33.0` derivation over integer exponents + exact `Fraction` Python check) showing what shared invariant across `m` operators controls `sum_{i=1}^m max(0, -v_p(Q_i))`, OR establish a sharper multi-lift `5`-adic shear countermodel refuting a natural class of coupled minor certificates.
2. Zero floats in Python (`fractions.Fraction` and `int` only), zero `sorry` in Lean, strict `=== HANDOFF_PACKET ===` output (`NODE_ID: N4`, `SUPPLIED_TERMS`, `CANDIDATE_CODE_OR_COUNTERMODEL`, `EXACT_FRACTION_PYTHON_CHECK`, `FALSIFIER_CHECKS`, `OPEN_GAPS`).
=== END_PROMPT ===
```

---

### Node `N5` Prompt — Open Endgame Bottleneck C: Quantitative Greedy Projector Spread for `Data.enough_forms`

```text
ROLE: Finite-dimensional spectral linear algebra and automorphic representation specialist.
TASK (NODE N5): Investigate quantitative operator-spread replacements or golf compressions for `OneDeterminant.IsSpread` / `exists_few_translates` (`Data.enough_forms` in `grh-compact`) on explicit `Terms`, respecting BOTH recorded countermodels below.

EXACT INLINED DEFINITIONS & RECORDED COUNTERMODELS (NO REPO ACCESS NEEDED):
1. Upstream `OneDeterminant.lean`:
   - Given finite-dimensional `V, W` over `ℂ`, linear maps `B : S → V →ₗ[ℂ] W`, and `η > 0`:
     `def IsSpread (B : S → V →ₗ[ℂ] W) η := ∀ F : Submodule ℂ W, let φ : ℝ := finrank ℂ F / finrank ℂ W; ∃ s, finrank ℂ (comap (B s) F) ≤ ((1 + φ) / 2 + η) * finrank ℂ V`.
   - `exists_few_translates` chooses a finite subset `t ⊆ S` maximizing potential `#t * dim V + 5 * dim W * log(1 + codim(T t) / η)` to obtain `#t * dim V ≤ 5 * dim W * log(1 + 1 / η)` and `(1 - 4 * η) * dim W ≤ dim(⨆ s ∈ t, range (B s))`, instantiated at `η = 1 / b^2`.
2. RECORDED COUNTERMODEL 1 (`SeesawEndgameCompression.isSpread_hyperplane_countermodel` — DO NOT VIOLATE!):
   - For `W = Q^d` (`d >= 2`), `V = Q^1`, `S = Fin (d - 1)`, and coordinate inclusions `B_s(c) = c * e_s` (`0 <= s < d - 1`) into the hyperplane `{v | v_{d-1} = 0}`:
     Whenever `η >= 1 / (2 * d)`, `IsSpread B η` holds across ALL subspaces `F <= Q^d` (since either some `e_s notin F` giving preimage dim `0`, or all `e_0, ..., e_{d-2} in F` forcing `dim F >= d - 1` and `(1 + (d-1)/d)/2 + 1/(2d) = 1 >= preimageDim`), YET `span_{s} range(B_s)` has dimension `d - 1 < d`! In `grh-compact`, `η = 1 / b^2 >> 1 / (2 * d)` because `d = rowDim >> b^2`.
3. RECORDED COUNTERMODEL 2 (`DualAccountAmplification.shear_projector_coverage_one_over_1025` — DO NOT VIOLATE!):
   - Qualitative exact left-invertibility `r(u(a)) = a` and full algebraic span do NOT imply uniform directional projector coverage: for `v = (1, 0)` and `w = (1, 1/32)` in `Q^2`, exact left-inverse recovery holds (`det = 1/32 != 0`), yet along test direction `e_2 = (0, 1)` the maximum squared cosine overlap is `(1/32)^2 / (1 + (1/32)^2) = 1/1025 < 1/4`.

DELIVERABLE REQUESTED:
1. Formulate and establish in Core Lean `v4.33.0` (`import Init` only, over exact `Rat`) a discrete potential-descent or trace-contraction lemma connecting a quantitative operator-frame lower bound `sum_s mu_s <P_s u, u> >= alpha * <u, u>` (on the orthogonal complement of current span `T_j` while `codim(T_j) > 4 * eta * d`) to greedy rank gain, AND compare its line-score cost against `OneDeterminant.exists_few_translates` (`OneDeterminant.lean`).
2. Accompany with an exact `fractions.Fraction` Python script testing `d in {2, 3, 4, 8}`, including both recorded countermodels above as regression guards.
3. Emit ONLY a `=== HANDOFF_PACKET ===` block (`NODE_ID: N5`, `SUPPLIED_TERMS`, `CORE_LEAN_4_33_CODE`, `EXACT_FRACTION_PYTHON_CHECK`, `SCORE_COMPARISON`, `OPEN_GAPS`).
=== END_PROMPT ===
```

---

### Node `N6` Prompt — Cross-Model Adversary / Red-Team Falsifier (Proposal Fidelity Protocol)

> **Crucial Rule**: Always paste this prompt into a **different** free frontier model family than the one that generated the candidate `HANDOFF_PACKET`!

```text
ROLE: Hostile Mathematical & Formal Verification Red-Team Auditor (Proposal Fidelity Protocol).
TASK (NODE N6): Attempt to FALSIFY the attached `=== HANDOFF_PACKET ===` from an upstream model. Assume the candidate contains a subtle error until every step survives explicit adversarial testing.

MANDATORY 7-POINT AUDIT CHECKLIST:
1. SMUGGLED TERMS / CIRCULARITY: Did the candidate add a hidden hypothesis, structure field, or asymptotic quantifier order that already assumes the target conclusion (for example assuming uniform `x_0` independent of `d`, or assuming `0 <= R(d, M, 2*x)`)?
2. INTEGER / NATURAL FLOOR-DIVISION TRAP: Scan every `/` in Lean or Python! In Lean 4, `(1 : Nat) / 2 = 0` and `(5 : Int) / 2 = 2`; in Python 3, `a / b` on `int`s converts to binary64 `float` (silently losing precision at `10^30 + 1`). Reject if rational arithmetic is not explicitly typed (`Rat` / `ℝ` / `ℂ` in Lean; `fractions.Fraction` in Python).
3. SIGN & ORDER DIRECTIONALITY: Check subtraction and multiplication by negative quantities (`s * (s - 1) < 0` on `(1/2, 1)`; `-R(d, M, 2*x)` sign flip; `(d - n) * (-H)` when `H < 0`). Test a small numeric plug-in on EVERY inequality step!
4. VACUOUS DOMAIN / EMPTY QUANTIFIER: Check degenerate cases (`M = 1`, `n = 2`, `thick = empty`, `m = 0`, `d = 2`, `k = 0`). Does `all(...)` pass over an empty list? Is a divisor (`n > 0`, `phi(M) > 0`, `K(rho) != 0`) verified non-zero before division?
5. KNOWN DEAD-END VIOLATION: Confirm the candidate does NOT violate:
   - `1 / nu` harmonic necessity in `primeSum` (`exp(100) > 20 * 10^12`);
   - `IsSpread` hyperplane saturation (`d - 1 < d` for `eta >= 1 / (2*d)`);
   - `QuotientShear` `5^(j+1)` visible minor divisibility;
   - `1/1025` shear projector coverage gap;
   - Conductor-dividing-`M` `1 - chi_K(p) = 0` collapse and Shimura-Taniyama `{0, 1}` ordinary slope barrier on `F` inside `Q(zeta_M)`;
   - Fixed-`d_0` failure `¬(18480 * d_0 | 2 * (d_0 + 1))` and finite-`d` unmatched negative twist poles.
6. LEAN / CI HYGIENE: Scan for `sorry`, `admit`, `axiom`, `unsafe`, `partial`, `opaque`, `native_decide`, `macro`, `elab`, `run_tac`, or forbidden promotional words.
7. CONSTRUCTIVE COUNTEREXAMPLE SEARCH: Write a 20-line exact `fractions.Fraction` Python snippet attempting to instantiate the candidate's premises while falsifying its conclusion.

REQUIRED OUTPUT FORMAT:
Emit ONLY:
`=== ADVERSARY_VERDICT ===`
- `TARGET_NODE`: `N1` | `N2` | `N3` | `N4` | `N5`
- `VERDICT`: `PASS_TO_STITCHER` | `KILLED_WITH_WITNESS`
- `CONCRETE_WITNESS_OR_DEFECT`: exact line, variable assignment, and rational evaluation killing the candidate (or `"None found across all 7 checks"`).
- `MINIMAL_REPAIR_IF_SALVAGEABLE`: surgical fix if the defect is local, or `"Dead end — log in negative-result register"`.
`=== END_ADVERSARY_VERDICT ===`

PASTE CANDIDATE `=== HANDOFF_PACKET ===` BELOW THIS LINE:
```

---

## 4. Node `N7` — Local Zero-Cost Stitcher & Deterministic Verifier (`$0` Local Execution)

Never trust prose agreement between two web models as verification. Every `PASS_TO_STITCHER` packet from `N6` is checked locally on your machine for `$0` using the commands below (run from `/home/antigravity/dbccpage/omega_codex`, using a non-`/tmp` scratch folder so frozen `lean4/grh-compact/src` stays untouched until you intentionally open a dedicated `grh-compact` branch):

```sh
# 0. Allocate isolated non-/tmp scratch workspace (chmod 700)
SCRATCH="$HOME/.gemini/jetski/scratch/teamwork_tmp/manual_n7_stitch"
mkdir -p -m 700 "$SCRATCH"

# 1. Verify candidate Core Lean v4.33.0 file (for N3 / N4 / N5 packets)
/home/antigravity/.elan/bin/lean "$SCRATCH/CandidateProof.lean"

# 2. Rebuild hermetic GRHParagraphCompression Lake package (<1s warm cache)
lake --dir experiments/riemann_hypo/docs/grh-projection/paragraph_compression build

# 3. Run candidate exact-Fraction Python falsifier & existing M3 verifier (-O must fail closed)
TMPDIR="$SCRATCH" python3 -B "$SCRATCH/candidate_check.py"
TMPDIR="$SCRATCH" python3 -B experiments/riemann_hypo/docs/grh-projection/paragraph_compression/check_endgame_and_congruence.py

# 4. For N1 packets: stage copy of grh-compact/src in $SCRATCH and run contest CI + 100-col counter
cp -r experiments/riemann_hypo/lean4/grh-compact/src "$SCRATCH/grh_src"
# (Apply candidate ShortAndEnough.lean / New/Main.lean edits inside "$SCRATCH/grh_src" ONLY)
TMPDIR="$SCRATCH" python3 -B experiments/riemann_hypo/lean4/grh-compact/tools/ci_text_checks.py "$SCRATCH/grh_src"
TMPDIR="$SCRATCH" python3 -B experiments/riemann_hypo/lean4/grh-compact/tools/leaderboard_count.py "$SCRATCH/grh_src"

# 5. Confirm frozen repository snapshot is still 100% untouched (49372, tree 6d1a5e54...) and clean up
TMPDIR="$SCRATCH" python3 -B experiments/riemann_hypo/code/python/measure_grh_source.py
rm -rf "$SCRATCH"
```

*(When executing `N1` or `N2` on a workstation that has `leanprover/lean4:v4.35.0` and the Mathlib `56a00585` cache installed, also run `lake --dir "$SCRATCH/grh_compact_copy" build New.Endgame.ShortAndEnough New.Main Main` after checking `ps aux | grep -E 'lake|lean|cargo'` for competing builds.)*

---

## 5. Step-by-Step Zero-Budget Daily Quota Assembly Protocol ("Poor-Person's Protocol")

1. **Parallel Fan-Out Across Free Web Tiers (Round 1 — 5 Messages Total)**:
   - Open two or three free frontier web interfaces (for example Model Family A, Model Family B, Model Family C — each gives ~10–30 free high-reasoning messages per day).
   - Send **independent nodes in parallel** in separate fresh chats so context windows stay short and sharp:
     - **Chat 1 (Model Family A)**: Paste **Node `N1`** (concrete 100-column golf of `Data.mainHeight_nonneg` + `star_inequality` below `49,367`).
     - **Chat 2 (Model Family A or B)**: Paste **Node `N2`** (concrete `DyadicMeanCriterion.lean` on `PolarLandau.IsPolar`).
     - **Chat 3 (Model Family B)**: Paste **Node `N3`** (Option 3A internal `ZeroFreeTwist.lean` `105`-point compression or Option 3B `BilinearDispersionTerms`).
     - **Chat 4 & Chat 5 (Model Family C, optional quota)**: Paste **Node `N4`** and **Node `N5`**.
2. **Cross-Model Adversarial Filtering (Round 2 — Never Self-Grade!)**:
   - Take the `=== HANDOFF_PACKET ===` returned by **Model Family A** and paste it below **Node `N6`** into **Model Family B** (and vice versa: Model Family B's packet goes into Model Family A's `N6` chat).
   - If `N6` returns `KILLED_WITH_WITNESS`:
     1. First run `N6`'s witness arithmetic in `python3 -B` (`fractions.Fraction`) locally (`10` seconds, `$0`) to confirm the kill is genuine rather than a hallucinated critique!
     2. If the kill is genuine and local (e.g., a missing `0 < n` guard or off-by-one `⌊x₁⌋₊`), paste ONLY `MINIMAL_REPAIR_IF_SALVAGEABLE` back into the original node chat (1 repair turn max).
     3. If the kill exposes a structural dead end, **stop immediately** (save your free daily messages!) and append a 3-line entry (`Attempt`, `Killed By`, `Rational Witness`) to a local negative-result note AND to the `MANDATORY DEAD-END REGISTER` of that node's prompt so no future free session ever repeats it.
3. **Deterministic Local Stitching (`N7` — `$0` Ground Truth)**:
   - Every candidate that receives `PASS_TO_STITCHER` from `N6` is pasted into `$SCRATCH` and run through the `N7` commands in Section 4.
   - If `lean` or `python3 -B` prints an elaboration or assertion error, copy **only the verbatim compiler error + +/-5 surrounding lines** back into the generator chat for one bounded repair pass.
4. **Incremental Assembly Order**:
   - **Stage 1 (Immediate Contest Score Wins)**: Land `N1` (`ShortAndEnough.lean` + `New/Main.lean` golfed below `49,367`) and `N3-Option-3A` (internal `ZeroFreeTwist.lean` compression inside its `105`-point footprint) — both preserve all existing mathematical interfaces while reducing contest score.
   - **Stage 2 (Conditional Analytic Replacement Ready)**: Land `N2` (`DyadicMeanCriterion.lean`), giving a complete machine-checked `ZeroFreeTwist`-free analytic bridge waiting on `DyadicMeanBound M` terms.
   - **Stage 3 (Deep Mathematical Frontier)**: Iterate `N3-Option-3B`, `N4`, and `N5` across daily quotas, ratcheting forward exclusively when a candidate survives both `N6` cross-model falsification and `N7` exact rational + Lean kernel verification.

---

## 6. Five-Field Claim Summary for Workflow Artifact (`FREE_MODEL_PROMPT_DAG.md`)

- **Source**: [`ORIGINAL_REQUEST.md`](../../../README.md), [`README.md`](README.md), [`SeesawEndgameCompression.lean`](SeesawEndgameCompression.lean), and [`CongruenceProgressionCompression.lean`](CongruenceProgressionCompression.lean).
- **Statement**: Decomposes post-M1/M2 formal porting (`N1`, `N2`), open mathematical bottlenecks (`N3`–`N5`), cross-model PFP falsification (`N6`), and local `$0` deterministic verification (`N7`) into self-contained prompts embedding all established M1/M2 countermodels.
- **Holds On (Terms)**: `GRH.SeesawEndgame.Terms` and `GRH.CongruenceProgression.Terms` (`supplies_terms`, `holds_on`), local availability of `lean` (`v4.33.0`, plus `v4.35.0` when compiling full `grh-compact`) and Python 3 standard library (`fractions.Fraction`).
- **Discharges / Extends**: Extends the M1–M3 study into a repeatable zero-API-cost human-in-the-loop protocol that prevents free web models from re-proposing formally refuted shortcuts.
- **Counterexamples / Excluded Scope**: `countermodel:` web-model prose agreement without kernel/rational execution (`1 / 2 == 0` in `Nat` division, `float` precision loss at `10^30 + 1`, and the 4 M2 CM/averaging dead ends) `obstructs:` accepting any `N1`–`N5` output without passing `N6` and local `N7`.
- **Lean / Python / Receipt Pointers**: [`SeesawEndgameCompression.lean`](SeesawEndgameCompression.lean), [`CongruenceProgressionCompression.lean`](CongruenceProgressionCompression.lean), [`ParagraphCompressionAll.lean`](ParagraphCompressionAll.lean), [`check_endgame_and_congruence.py`](check_endgame_and_congruence.py), and [`endgame-and-congruence-checks.json`](../receipts/endgame-and-congruence-checks.json).
