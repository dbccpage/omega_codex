# ANA-301 Corrective Review — PR #2046 Post-Merge Pass

Scope: `ConeExhaustion.lean`, `DepthSeparation.lean`, `ParametricExhaustion.lean`,
`PolarizationAndGoursat.lean`, `lakefile.toml`, as merged to `main` by PR #2046
(final head `e5d6a298`), reviewed at corrective base `1cc2ff91b`.
Toolchain: `leanprover/lean4:v4.35.0` (the package's pinned `lean-toolchain`).
AuthorityEffect: None. This review makes no merge recommendation.

## Compilation and axiom status (measured, this pass)

| File | `lean <file>` (v4.35.0) | Axiom audit |
|---|---|---|
| `ConeExhaustion.lean` | exit 0, no errors (14 s) | 24 theorems probed with `#print axioms`: all depend only on `propext`, `Classical.choice`, `Quot.sound` (core axioms); no `sorryAx`, no custom axioms |
| `DepthSeparation.lean` | exit 0, no errors (2 s) | 8 theorems probed: subsets of `propext`, `Quot.sound`; no `sorryAx` |
| `PolarizationAndGoursat.lean` | exit 0, one linter warning (unused `hs_lo`, see §4) | 14 theorems probed: all only `propext`, `Classical.choice`, `Quot.sound`; no `sorryAx` |
| `MultidimObstruction.lean` (dependency) | exit 0, no errors | not probed this pass |
| `MultidimRigidity.lean` (dependency) | **not compiled this pass** — see fence below | not probed |
| `ParametricExhaustion.lean` | **not compiled this pass** — depends on `MultidimRigidity` | not probed |

Fence: a heavy `lake build` from another chat (Obstruction.P4, running since
10:16 UTC) held the machine for the duration of this pass; the repository rule
is one heavy build at a time, and `MultidimRigidity.lean` (2,749 lines, many
`decide +kernel` proofs) is a heavy build. Its compilation, and therefore
`ParametricExhaustion`'s, is **UNASSESSED** here — not claimed. No `sorry`,
`admit`, or `axiom` occurs in any of the four reviewed files or their two
dependencies (text census; the word appears only in header comments).

`lakefile.toml`: package `ANA301`, one `lean_lib` rooted at all six modules,
`defaultTargets` lists all six. No Mathlib/Batteries dependency — consistent
with the files' core-only claim.

## 1. ParametricExhaustion.lean

Model: `Poly2` is a list of monomials `(i, j, c : Rat)` in two variables;
`lap` is the formal Laplacian `∂x² + ∂y²` on coefficient lists; `Phi` is the
same operator on coefficient functions. `Tlist r p`, `Ulist r p`,
`Wlist r p = Ulist r (lap p)` are built from sums over words in two
operators (in `MultidimRigidity`), i.e. a discrete convolution model of
`T_r = ⟨D^r V, D^r Q⟩`, `U_r = ‖D^r V‖²`, `W_r = ‖D^r Q‖²` with `Q = ΔV`.
This is a two-variable polynomial model over `ℚ`; it is **not** a theorem
about analytic functions on `ℝ^d`.

Differential identities — **proved in the model**, in `MultidimRigidity`:
`Phi_Tlist : ΔT_r = W_r + 2 T_{r+1}` (under `Δ²p = 0`),
`Phi_Ulist : ΔU_r = 2 T_r + 2 U_{r+1}`,
`Phi_Wlist : ΔW_r = 2 W_{r+1}` (under `Δ²p = 0`).
These are exactly the reference identities with `Δ` in place of the
formal `Phi`.

Reference recurrence — **verified exactly** (sympy, exact rational/symbolic,
this pass): with `L = Δ/2`, `R = aT_2 + bU_3 + cW_1`, the induction step
`(a + bk) T_{k+2} + b U_{k+3} + (c + ak/2 + (b/2)·C(k,2)) W_{k+1}` maps
under `L` to the `k+1` instance (checked as a polynomial identity in `k`
at 12 consecutive points, overdetermined for degree ≤ 2), and the
specialization `(a,b,c) = (24,6,17)` gives
`(24 + 6k) T_{k+2} + 6 U_{k+3} + (17 + 12k + 3·C(k,2)) W_{k+1}`.
The Lean `gamma` recursion (`gamma(k+1) = gamma(k) + (a + bk)/2`,
`gamma 0 = c`) was additionally checked against the closed form on 200
random rational cases (python `fractions`): exact agreement.

Lean correspondence — **yes, coefficient-wise**: `PsiCParam a b c k p i j`
is `alpha · coeff(T_{k+2}) + b · coeff(U_{k+3}) + gamma · coeff(W_{k+1})`
with `alpha a b k = a + bk`, and `gamma_closed_form` proves
`gamma a b c k = c + a·k/2 + b·(k(k−1)/2)/2`, i.e. the `W` coefficient
above. `iter_PsiCParam` proves
`coeff (Δ^k R) i j = 2^k · PsiCParam k p i j`, which is the reference
formula after clearing `L = Δ/2`. So the Lean proves the abstract
recurrence **and** its differential realization in the polynomial model
(the realization is `Phi_Tlist`/`Phi_Ulist`/`Phi_Wlist`, not an
assumption).

Rigidity theorems (`polynomial_rigidity_param`,
`laplacian_polynomial_rigidity_param`): given `b > 0`, `∀k, 0 ≤ gamma a b c k`,
`Δ²p = 0` (coefficient-wise), `R_param p = 0`, and a degree bound on
`Δp` (resp. on `p`), conclude `coeff p i j = 0` for `i + j ≥ 3`.
Hypothesis audit:

- `hGamma : ∀ k, 0 ≤ gamma a b c k` is **assumed** in the parametric
  theorems — positivity is not derived there. It is **discharged** for
  the concrete triple by `gamma_24_6_17_ge_17 : ∀ k, 17 ≤ gamma 24 6 17 k`
  (proved by induction), giving `laplacian_polynomial_rigidity_24_6_17`
  with no remaining gamma hypothesis.
- `hBih` and `hR` are the problem data (biharmonicity; vanishing of the
  obstruction combination), not smuggled conclusions.
- Sharpness is witnessed inside the file: `V_harm3_counterexample`
  (`b = 0` fails), `V_cub_counterexample` (cancellation `U3 − (3/4)W1 = 0`
  with `b = 1` but failing gamma sign pattern), `V_q1`/`V_q2`
  counterexamples at `(−2, 1, 0)` / `(−2, 1, −1/4)`, and
  `neg5half_exhaustion_fails_on_V_q1` shows at `(−5/2, 1, 1/8)` the
  first Laplacian of `R` has `(0,0)` coefficient `−288 < 0`, i.e.
  exhaustion genuinely fails there while `quartic_rigidity_at_neg5half`
  still forces the quartic coefficients to vanish — exhaustion failure
  and rigidity are separated, as intended.
- `E2`/`kappa2` are defined and `E2_neg5half_values` evaluates six exact
  values; `E2` is not used by the rigidity theorems in this file (it is
  an evaluated invariant, not a load-bearing hypothesis).

## 2. ConeExhaustion.lean

Abstract part: `abstract_cone_exhaustion` is an abstract implication over
a minimal `RatModule` / `PointedConvexCone` / `LinearOp` API. Its
hypotheses **include** the three things a casual reading might think it
proves:

- `hTrans` — the shift-transition law is assumed, not derived;
- `hExh` — every non-`isPos` observable vanishes at `kStar` (mixed-term
  exhaustion) is assumed; `kStar` is an arbitrary given index, so
  termination is object-dependent by hypothesis, not proved;
- `hDom` — terminal cone domination (`C.mem` of the difference of the
  transported and dominating sums) is assumed;
- `hPosMem` — cone membership of positive observables is assumed.

Conclusion: observables at `kStar` with `cTilde i0 > 0` vanish. This is
honest abstract algebra (the file's own scope fence says the analytic
content is out of scope), but it must not be cited as deriving cone
membership, domination, or termination for any concrete system.

Concrete part (4×4 rational matrices, `L(X) = Sᵀ X S` for the nilpotent
shift `S`): the recurrences `L4_U4_rec`, `L4_T4_rec`, `L4_W4_rec` are
proved **only for `r ∈ Fin 3`** by `decide +kernel` — a finite check of
`r = 0, 1, 2`, not a general-`r` theorem. Exhaustion at `k = 2`
(`T4 2 = 0`, `W4 2 = 0`) and the terminal certificate
`L²(R0) = U4 2 ≠ 0` are exact finite computations; `U4 2 = M₂ᵀ M₂` is a
Gram matrix, hence PSD, and `R0` is shown indefinite by explicit
witnesses (`vᵀ R0 v = −22` and `= 11`). Note the concrete recurrence
coefficients (`L(U) = U' + T' + W'`) differ from the parametric module's
(`ΔU = 2U' + 2T`): different operator (congruence by `S` vs Laplacian)
and normalization — the two models must not be conflated. What is
established: one explicit finite-dimensional instance of
indefinite → positive-terminal exhaustion. What is not: a general
mechanism converting indefinite obstructions into positive certificates
for arbitrary systems.

## 3. DepthSeparation.lean

Establishes **definitional independence** of closure depth `ν` and
extraction depth `τ`: six regimes witnessed by explicit toy systems
(ν = 2 with arbitrarily large finite τ; ν = 2 with object-dependent τ
and no uniform bound; uniform τ = 1 with unbounded step cost `2^d`;
ν = ∞ with exact intersection; ν = ∞ with proper intersection;
arbitrarily large ν with τ = 0), plus proof-language dependence of τ
(`extraction_depth_language_dependent`: same target, τ = N − 3 vs τ = 1
for two step functions). The witnesses are deliberately degenerate
models (`target := isQuad`; regime 6's `IsDecisive` is constantly
`True` and `O_avail = target`, so τ = 0 there is by construction).
These theorems separate the **definitions**; they establish nothing
about the closure or extraction depth of the analytic ANA-301
obstruction system, and no minimality claim for any real system is
made or supported.

## 4. PolarizationAndGoursat.lean

Part 1 (M5): `M5_congruence : P5 · D5 · P5ᵀ = M5` over `ℚ` with explicit
`P5`, `P5⁻¹` (both inverse identities proved), and
`M5_signature : 3 positive, 2 negative` diagonal entries
`(172, −60/43, 6, 12, −6)`. Exact finite computation, fully established.

Part 2 (Goursat): for **one explicit representative** — `VRepR` built
from explicit `f, g` over `ℚ[i]`, with derivative representatives
`f2, f3, g2, g3` supplied as data — the file proves by `decide +kernel`:
`VRepR` is biharmonic and `R[VRepR] = re(2 uᴴ M5 u)`,
`im(2 uᴴ M5 u) = 0`, where `u` is assembled from the supplied
representatives. Two fences: (a) this is a single-instance identity,
**not** a classification of local biharmonic `V` — no theorem in the
file quantifies over all `V`; (b) that the supplied `f2/f3/g2/g3`
equal the actual derivatives of `f/g` is **not proved in the file** —
`u` is correct-by-construction provenance, and the identity is verified
for the `u` as defined.

Part 3 (AB-POL): the mandated counterexample is preserved in full and
proved for all rationals `s, t`: with `M = diag(1, 1, −1)` and
`u(t) = (1 − t², 2t, 1 + t²)`, `u(t)ᵀ M u(t) = 0` identically
(`ab_pol_diag_zero`) while `u(s)ᵀ M u(t) = −2(s − t)²`
(`ab_pol_cross_formula`), with the numeric witness `−2 ≠ 0` at
`(0, 1)`. Diagonal vanishing does **not** imply a totally isotropic
span, and the file claims no such implication. No general holomorphic
polarization theorem is stated; the Hermitian form in Part 2 is over
`ℚ[i]` with conjugation, for the explicit representative only — the
setting in which polarization is valid, at instance level.

Part 4 (V_G1): in `ℚ[s]/(s² − 6)`, the explicit `V_G1` numerator is
biharmonic and has `R = 0` (both by `decide +kernel`), while
`U3` evaluated at the stated slice is `⟨594432, −69120⟩ ≠ 0` — an exact
witness that `R = 0` does not come from all constituents vanishing
(an exceptional-branch datum). Minor: in
`VG1_signs_from_sqrt6_bracket` the hypothesis `2 < s` is unused (the
Lean linter flags it); both signs already follow from `s < 3`. The
statement is true as stands; the unused hypothesis is recorded here,
not edited (statement changes are outside this pass).

## 5. Summary of what is and is not established

Established (in the stated models): the parametric recurrence and its
closed form, with differential realization in the polynomial model;
rigidity for `(24, 6, 17)` with gamma-positivity discharged; sharpness
counterexamples delimiting the hypotheses; one explicit 4×4
indefinite-to-positive exhaustion instance; definitional ν/τ
separation; the M5 rational congruence and signature; the Goursat
identity for one explicit representative; the AB-POL counterexample
for all rational parameters; the V_G1 exceptional-branch witness.

Not established: any statement about analytic functions on `ℝ^d`,
elliptic regularity, or physical exactness; a general cone-exhaustion
mechanism (the abstract theorem assumes transport, exhaustion, and
domination; the concrete instance is finite and `r ≤ 2` for its
recurrences); a general local biharmonic classification (Goursat is
one representative, with derivative-representative correspondence
unproved in-file); ν/τ values for the actual ANA-301 system
(DepthSeparation's witnesses are toy models); compilation of
`MultidimRigidity.lean` and `ParametricExhaustion.lean` in this pass
(deferred under the one-heavy-build rule — UNASSESSED, not failed).
