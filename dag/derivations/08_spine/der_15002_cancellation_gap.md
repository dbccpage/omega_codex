# DER-15002 · Explicit-Gap Action Phase Cancellation vs First-Quadrant No-Fixed-Gap Countermodel (`H_refinement` QM Leg)

Registration note for `DER-15002` (Test 1a, `H_refinement` quantum-mechanics leg, `claim_version: v1`, `AuthorityEffect: None`), holding solely on `S0_lean_core_host` (`OWE-01`) with zero new terms introduced.

## 1. Record

| Field | Value |
|---|---|
| Node | `DER-15002` |
| Terms (`holds_on`) | `S0_lean_core_host` (`OWE-01`) |
| `claim_version` | `v1` (all target constants `|(q - 1) D|^2 + |q^K + 1|^2 = 4`, `|D / K|^2 <= 4 / (g K^2)`, `|D / K|^2 >= 1/2`, `|z - 1|^2 <= 4 / K^2` confirmed exact in Lean 4.33.0 core and Rust `BigRational`) |
| `AuthorityEffect` | `None` |
| Lean 4.33.0 core module | [`lean4/WitnessedDifference/DiscreteSchrodingerRefinement.lean`](../../../lean4/WitnessedDifference/DiscreteSchrodingerRefinement.lean) (`WitnessedDifference.DiscreteSchrodingerRefinement`, Section 4, 6 exported `der15002_*` theorems) |
| `#print axioms` scope | strictly within `{propext, Quot.sound}` (`0` `sorry`, `0` `admit`, `0` `Classical.choice`, `0` `native_decide`, `0` Mathlib) |
| Exact Rust oracle & replay | [`code/rust/src/spine/information/discrete_schrodinger_refinement.rs`](../../../code/rust/src/spine/information/discrete_schrodinger_refinement.rs), [`code/rust/checks/checks_g07/tests/test_discrete_schrodinger_refinement.rs`](../../../code/rust/checks/checks_g07/tests/test_discrete_schrodinger_refinement.rs) (`BigInt`/`BigRational`, zero floats, zero `unwrap`/`expect`/`panic!`) |
| Statement-mutation suite | [`code/rust/checks/checks_g09/tests/test_discrete_schrodinger_refinement_mutations.rs`](../../../code/rust/checks/checks_g09/tests/test_discrete_schrodinger_refinement_mutations.rs) (`M08` for `DER-15002`) |
| Read-only legacy provenance | Adapted from `TFQM@8938928218` (`PathSumCayleyEulerStep.lean`, `code/rust/src/classical_action_wave/lib.rs`); ported cleanly to Lean 4.33.0 core over generic `OrderedField` complex pairs `ComplexOf F` and constructively inhabited over $Q$ and $Q(\sqrt{2})$ without Mathlib |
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

## 4. Exact Rust Oracle & Mutation Replay

- `discrete_schrodinger_refinement.rs` verifies the exact telescoping identity, parallelogram identity $|(q - 1) D|^2 + |q^K + 1|^2 = 4$, explicit-gap bound $|D / K|^2 \le 4 / (g K^2)$ across $K \in \{1, 2, 4, 8, 16\}$ on Gaussian-rational and cyclotomic unit phases, and the first-quadrant countermodel ($|D / K|^2 \ge 1/2$ and $|z - 1|^2 \le 4 / K^2$) across $K \in \{1, 2, 3, 4, 5, 8\}$ using exact rational Sturm intervals of width $\le 2^{-20}$ (`test_discrete_schrodinger_refinement.rs::der15002_explicit_gap_cancellation_and_first_quadrant_countermodel`).
- Killed mutation controls covering `DER-15002`:
  - **Rust oracle mutation (`test_discrete_schrodinger_refinement.rs`):** omitting the positivity guard $g > 0$ causes division-by-zero / negative-gap failure, whereas the production oracle rejects $g \le 0$ with typed `Refused::NonPositiveGap`.
  - **Lean statement mutation (`test_discrete_schrodinger_refinement_mutations.rs`):** `M08_der15002_cancellation_drops_gap_pos` drops `(hgPos : 0 < g)` from `der15002_explicit_gap_cancellation` (making the statement false for $g \le 0$) and fails to compile.

## 5. `OWE-120` Scope Assessment

`OWE-120` (`wdp_action_continuum_owed.md`, item 3) remains **explicitly OPEN**. `DER-15002` establishes exact finite linear-action cancellation strictly conditional on an explicit rational phase gap $0 < g \le |z^d - 1|^2$, and demonstrates via the $N = 4K, d = 1$ first-quadrant countermodel that dropping the fixed gap eliminates decay altogether ($|D / K|^2 \ge 1/2$). Non-quadratic continuum stationary-phase limits remain uncertified.

## 6. Claim Hygiene Summary

1. **What it supports:** In Lean 4.33.0 core (`S0_lean_core_host`, `#print axioms` within `{propext, Quot.sound}`), linear-action sums on unit-norm phase carriers satisfy $(q - 1) D = z^{s_0}(q^K - 1)$ and $|(q - 1) D|^2 + |q^K + 1|^2 = 4$; certifying a positive lower gap $0 < g \le |z^d - 1|^2$ yields $|D / K|^2 \le 4 / (g K^2)$, whereas the first-quadrant quarter-turn family $N = 4K, d = 1$ satisfies $|z - 1|^2 \le 4 / K^2$ and $|D / K|^2 \ge 1/2$ (constructively inhabited at $K = 1$ over $Q$ and $K = 2$ over $Q(\sqrt{2})$, and checked up to $K = 8$ via exact Sturm intervals in Rust).
2. **What it does not support:** Gapless path cancellation without an explicit phase-gap lower bound, non-quadratic stationary-phase asymptotics (`OWE-120` item 3), or continuum oscillatory-integral theorems.
3. **The narrowest defensible claim:** Across 6 constructive Lean 4.33.0 core theorems (`der15002_*`), exact Rust `BigRational` + Sturm-interval checks (`test_discrete_schrodinger_refinement.rs`), a typed-refusal Rust mutation control, and 1 killed Lean statement mutation (`M08`), linear-action cancellation obeys $|D / K|^2 \le 4 / (g K^2)$ if and only if an explicit positive gap $g$ is enforced, while the gapless $N = 4K, d = 1$ family stays bounded below by $|D / K|^2 \ge 1/2$.
4. **The next test needed:** Combine `DER-15000..15002` with the gravity (`DER-15010..15012`) and reasoning (`DER-15020..15022`) legs during Wave 2/Stage 2 integration to evaluate `H_refinement` across all three domains under uniform claim hygiene.
