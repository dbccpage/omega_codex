# DER-15002 · Explicit-Gap Action Phase Cancellation vs First-Quadrant No-Fixed-Gap Countermodel (`H_refinement` QM Leg)

Registration note for `DER-15002` (Test 1a, `H_refinement` quantum-mechanics leg, `claim_version: v1`, `AuthorityEffect: None`), holding solely on `S0_lean_core_host` (`OWE-01`) with zero new terms introduced.

## 1. Record

| Field | Value |
|---|---|
| Node | `DER-15002` |
| Terms (`holds_on`) | `S0_lean_core_host` (`OWE-01`) |
| `claim_version` | `v1` (all target constants `|(q - 1) D|^2 + |q^K + 1|^2 = 4`, `|D / K|^2 <= 4 / (g K^2)`, `|D / K|^2 >= 1/2`, `|z - 1|^2 <= 4 / K^2` confirmed exact in Lean 4.33.0 core and Rust `BigRational`) |
| `AuthorityEffect` | `None` |
| Lean 4.33.0 core module | [`fm/lean/Math/WitnessedDifference/DiscreteSchrodingerRefinement.lean`](../../../fm/lean/Math/WitnessedDifference/DiscreteSchrodingerRefinement.lean) (`WitnessedDifference.DiscreteSchrodingerRefinement`, Section 4, 6 exported `der15002_*` theorems) |
| `#print axioms` scope | strictly within `{propext, Quot.sound}` (`0` `sorry`, `0` `admit`, `0` `Classical.choice`, `0` `native_decide`, `0` Mathlib) |
| Exact Rust oracle & replay | [`code/rust/math/information_theory/information/discrete_schrodinger_refinement.rs`](../../../code/rust/math/information_theory/information/discrete_schrodinger_refinement.rs), [`code/rust/checks/checks_g07/tests/test_discrete_schrodinger_refinement.rs`](../../../code/rust/checks/checks_g07/tests/test_discrete_schrodinger_refinement.rs) (`BigInt`/`BigRational`, zero floats, zero `unwrap`/`expect`/`panic!`) |
| Statement-mutation suite | [`code/rust/checks/checks_g09/tests/test_discrete_schrodinger_refinement_mutations.rs`](../../../code/rust/checks/checks_g09/tests/test_discrete_schrodinger_refinement_mutations.rs) (`M08` for `DER-15002`; 1 mutated source file rejected by the compiler) |
| Read-only legacy provenance | Adapted from `TFQM@8938928218` (`PathSumCayleyEulerStep.lean`, `code/rust/sciences/physics/quantum_physics/semiclassical/classical_action_wave/lib.rs`); ported cleanly to Lean 4.33.0 core over generic `OrderedField` complex pairs `ComplexOf F` and constructively inhabited over $Q$ and $Q(\sqrt{2})$ without Mathlib |
| Layer | Formal distinction (explicit-gap $O(K^{-2})$ normalized cancellation bound) and algebraic countermodel ($N = 4K, d = 1$ first-quadrant non-cancellation with $|D/K|^2 \ge 1/2$); NOT a nonlinear continuum stationary-phase theorem (`OWE-120` item 3 remains open) |

## 2. Task, Comparison Class, and Cost Measure

- **Task:** Separate certified-gap linear-action phase cancellation from gapless non-cancellation by establishing both (a) an exact rational decay bound $|D / K|^2 \le 4 / (g K^2)$ whenever a positive rational lower gap $0 < g \le |z^d - 1|^2$ is certified, and (b) an explicit countermodel family ($N = 4K, d = 1$) where the phase step shrinks as $|z - 1|^2 \le 4 / K^2$ and normalized cancellation fails uniformly ($|D / K|^2 \ge 1/2$).
- **Comparison class:** Unit-norm phase carriers $z \in \mathrm{ComplexOf}\;F$ ($|z|^2 = 1$) over any linearly ordered field $F$, linear action $S(j) = s_0 + j d$ with $q = z^d$ and finite action sum $D = \sum_{j < K} z^{S(j)}$ ($K \ge 1$), compared between (i) certified-gap instances $0 < g \le |z^d - 1|^2$ and (ii) first-quadrant quarter-turn instances ($z^K = i$, $\mathrm{Re}(z^j) \ge 0 \wedge \mathrm{Im}(z^j) \ge 0$ for all $j < K$).
- **Cost measure:** Normalized squared interval weight $|D / K|^2 = |D|^2 / K^2$ and phase-gap parameter $g \le |z^d - 1|^2$, yielding explicit rate triple $(C, K_0, k) = (4 / g, 1, 2)$ under $g > 0$.

## 3. Checked Lean Results (`WitnessedDifference.DiscreteSchrodingerRefinement`)

| Lean theorem | Verified statement & exact `v1` constant |
|---|---|
| `der15002_geometric_sum_identity` | Exact telescoping identity $(q - 1) D = z^{s_0}(q^K - 1)$ for $q = z^d$ and all $K \in \mathbb{N}$ |
| `der15002_parallelogram_identity` | On $|z|^2 = 1$, $|(q - 1) D|^2 + |q^K + 1|^2 = 4$ |
| `der15002_explicit_gap_cancellation` | For $|z|^2 = 1$, $K > 0$, and $0 < g \le |z^d - 1|^2$: $|D / K|^2 \le \frac{4}{g K^2}$ — rate triple $(C, K_0, k) = (4/g, 1, 2)$ |
| `der15002_first_quadrant_countermodel` | For $|z|^2 = 1$, $K > 0$, $z^K = i$, and all $z^j$ ($j < K$) in the first quadrant: $\frac{1}{2} \le |D / K|^2$ and $|z - 1|^2 \le \frac{4}{K^2}$ |
| `der15002_countermodel_k1_q` | Concrete constructive inhabitation at $K = 1, N = 4$ over $Q$ ($z = i$): $1/2 \le |D/1|^2$ and $|z - 1|^2 \le 4$ |
| `der15002_countermodel_k2_sqrt2` | Concrete constructive inhabitation at $K = 2, N = 8$ over $Q(\sqrt{2})$ ($z = (\frac{\sqrt{2}}{2}, \frac{\sqrt{2}}{2})$): $1/2 \le |D/2|^2$ and $|z - 1|^2 \le 1$ |

## 4. Exact Rust Oracle, Positive Varying-Gap Control, & Rejected Mutations

- `discrete_schrodinger_refinement.rs` verifies the exact telescoping identity, parallelogram identity $|(q - 1) D|^2 + |q^K + 1|^2 = 4$, explicit-gap bound $|D / K|^2 \le 4 / (g K^2)$ across $K \in \{1, 2, 4, 8, 16\}$ on Gaussian-rational and cyclotomic unit phases, and the first-quadrant countermodel ($|D / K|^2 \ge 1/2$ and $|z - 1|^2 \le 4 / K^2$) across $K \in \{1, 2, 3, 4, 5, 8, 16\}$ using exact rational Sturm intervals of width $\le 2^{-20}$ (`test_discrete_schrodinger_refinement.rs::der15002_explicit_gap_cancellation_and_first_quadrant_countermodel`).
- **Shrinking-gap rational positive control (`audit_shrinking_gap_rational_family`):** Over $\mathbb{Q}(i)$, the family $K = m^2$, $q_m = \frac{m^2 - 1}{m^2 + 1} + i \frac{2m}{m^2 + 1}$ ($m \ge 1$) has unit norm $|q_m|^2 = 1$ and shrinking gap $g_m = |q_m - 1|^2 = \frac{4}{m^2 + 1} \to 0$, yet the PR's own estimate yields $\left|\frac{D_{m^2}}{m^2}\right|^2 \le \frac{4}{g_m m^4} = \frac{m^2 + 1}{m^4} \le \frac{2}{m^2} \to 0$ (verified for $m \in \{1, 2, 3, 4, 5, 8\}$). Thus removing a uniform fixed gap **permits** noncancelling families (such as $N = 4K, d = 1$), but does **not** force noncancellation when $K^2 g_K \to \infty$.
- **Refusal & mutation controls covering `DER-15002`:**
  - **Rust oracle refusal control (`mutant_gapless_cancellation_refused`):** enforces the positive-$K$ guard ($k = 0$ returns `Err(Refused::NonPositiveParameter { name: "K" })` before normalization, zero panic paths), verifies `cancellation_gap_bound` rejects $g \le 0$ with `Err(Refused::NonPositiveGap)`, and checks $d = 0$ yields $|D/K|^2 = 1$.
  - **Lean source-regression mutation (`test_discrete_schrodinger_refinement_mutations.rs`):** `M08_der15002_cancellation_drops_gap_pos` (1 mutated source file) drops `(hgPos : 0 < g)` from `der15002_explicit_gap_cancellation` and is rejected by the compiler.

## 5. `OWE-120` Scope Assessment

`OWE-120` (`wdp_action_continuum_owed.md`, item 3) remains **explicitly OPEN**. `DER-15002` establishes a **sufficient condition**: certifying a positive rational gap $0 < g \le |z^d - 1|^2$ yields $|D / K|^2 \le 4 / (g K^2)$ (rate controlled by $K^2 g_K$: uniform $g > 0$ gives $O(K^{-2})$, $g_K \asymp K^{-1}$ gives $O(K^{-1})$, and $g_K \asymp K^{-2}$ gives only an $O(1)$ upper bound from this estimate alone). Removing a uniform fixed gap admits noncancelling families (exhibited by $N = 4K, d = 1$ with $|D / K|^2 \ge 1/2$), while still permitting cancellation when $K^2 g_K \to \infty$ (exhibited by the rational $\mathbb{Q}(i)$ shrinking-gap family $K = m^2, g_m = 4/(m^2 + 1)$). Non-quadratic continuum stationary-phase limits remain uncertified.

## 6. Claim Hygiene Summary

1. **What it supports:** In Lean 4.33.0 core (`S0_lean_core_host`, `#print axioms` within `{propext, Quot.sound}`), linear-action sums on unit-norm phase carriers satisfy $(q - 1) D = z^{s_0}(q^K - 1)$ and $|(q - 1) D|^2 + |q^K + 1|^2 = 4$; a certified positive lower gap $0 < g \le |z^d - 1|^2$ **suffices** for $|D / K|^2 \le 4 / (g K^2)$; the first-quadrant quarter-turn family $N = 4K, d = 1$ has $|z - 1|^2 \le 4 / K^2$ and $|D / K|^2 \ge 1/2$ (inhabited at $K = 1$ over $Q$ and $K = 2$ over $Q(\sqrt{2})$, checked up to $K = 16$ in Rust); and the rational $\mathbb{Q}(i)$ shrinking-gap family $K = m^2, g_m = 4/(m^2 + 1)$ still satisfies $|D_{m^2}/m^2|^2 \le (m^2 + 1)/m^4 \le 2/m^2$ ($m \in \{1, 2, 3, 4, 5, 8\}$).
2. **What it does not support:** Necessity of a uniform positive gap for decay (refuted by the shrinking-gap rational family), non-quadratic stationary-phase asymptotics (`OWE-120` item 3), or continuum oscillatory-integral theorems.
3. **The narrowest defensible claim:** Across 6 constructive Lean 4.33.0 core theorems (`der15002_*`), exact Rust `BigRational` + Sturm-interval checks (`test_discrete_schrodinger_refinement.rs`) including both the first-quadrant noncancelling countermodel and the shrinking-gap $\mathbb{Q}(i)$ cancelling positive control, typed refusal at $K = 0$ and $g \le 0$, and 1 compiler-rejected Lean source mutation (`M08`), certifying a positive gap $g \le |z^d - 1|^2$ is **sufficient** for the upper bound $|D / K|^2 \le 4 / (g K^2)$, whereas dropping a uniform gap permits both noncancelling families ($|D / K|^2 \ge 1/2$) and decaying shrinking-gap families ($K^2 g_K \to \infty$).
4. **The next test needed:** Formalize the three-regime varying-gap rate theorem ($K^2 g_K$ under uniform $g$, $g_K \asymp K^{-1}$, and $g_K \asymp K^{-2}$) directly in Lean and integrate `DER-15000..15002` across Wave 1/Stage 2 under uniform claim hygiene.
