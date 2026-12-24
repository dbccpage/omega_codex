# DER-15001 · Normalized Dense Modular Action Step `V = K conj(G) / p` vs Cayley Scaling and Out-of-Band Sampling (`H_refinement` QM Leg)

Registration note for `DER-15001` (Test 1a, `H_refinement` quantum-mechanics leg, `claim_version: v1`, `AuthorityEffect: None`), holding solely on `S0_lean_core_host` (`OWE-01`) with zero new terms introduced.

## 1. Record

| Field | Value |
|---|---|
| Node | `DER-15001` |
| Terms (`holds_on`) | `S0_lean_core_host` (`OWE-01`) |
| `claim_version` | `v1` (all target rational constants `113/160`, `18432/(625 p^2)`, `9/640000`, `1/50`, `49/50`, `12/25` confirmed exact in Lean 4.33.0 core and Rust `BigRational`) |
| `AuthorityEffect` | `None` |
| Lean 4.33.0 core module | [`fm/lean/Math/WitnessedDifference/DiscreteSchrodingerRefinement.lean`](../../../fm/lean/Math/WitnessedDifference/DiscreteSchrodingerRefinement.lean) (`WitnessedDifference.DiscreteSchrodingerRefinement`, Section 3, 15 exported `der15001_*` theorems) |
| `#print axioms` scope | strictly within `{propext, Quot.sound}` (`0` `sorry`, `0` `admit`, `0` `Classical.choice`, `0` `native_decide`, `0` Mathlib) |
| Exact Rust oracle & replay | [`code/rust/math/information_theory/information/discrete_schrodinger_refinement.rs`](../../../code/rust/math/information_theory/information/discrete_schrodinger_refinement.rs), [`code/rust/checks/checks_g07/tests/test_discrete_schrodinger_refinement.rs`](../../../code/rust/checks/checks_g07/tests/test_discrete_schrodinger_refinement.rs) (exact `Cyclo4p` + Sturm isolating intervals of width $\le 2^{-20}$ on $p \in \{5, 7, 11, 13, 17\}$) |
| Statement-mutation suite | [`code/rust/checks/checks_g09/tests/test_discrete_schrodinger_refinement_mutations.rs`](../../../code/rust/checks/checks_g09/tests/test_discrete_schrodinger_refinement_mutations.rs) (`M04`–`M07` for `DER-15001`; 4 mutated source files rejected by the compiler under `OMEGA_TEST_LEAN_MUTATIONS=1`) |
| Read-only legacy provenance | Adapted from `TFQM@8938928218` (`PathSumCayleyEulerStep.lean`, `U1QuadraticTowerAndCayleyStone.lean`, `code/rust/sciences/physics/quantum_physics/semiclassical/classical_action_wave/lib.rs`); ported cleanly to Lean 4.33.0 core using explicit cyclotomic quotient carrier $Q[w]/\Phi_{4p}(w)$ and constructive quadratic extensions without Mathlib |
| Layer | Formal distinction and algebraic obstruction / countermodel separating normalized dense modular-action iteration from Cayley refinement (`OWE-120` remains explicitly open) |

## 2. Task, Comparison Class, and Cost Measure

- **Task:** Compare the normalized dense quadratic modular-action kernel $V = K \bar{G} / p$ (where $K_{x,y} = z^{a (x - y)^2 \bmod p}$ and $G = \sum_{t < p} z^{a t^2}$) against the periodic discrete Cayley step $U_{p,M}$ across four settings: (i) the degenerate composite modulus $N = 4, a = 1, z = i$; (ii) odd primes $p \ge 5$ over $Q[w]/\Phi_{4p}(w)$ with exact normalization (zero square roots); (iii) rough site-zero impulse $\delta_0$ at $L = 1, \tau = 1/(4 p^2)$ vs smooth two-mode initial state $\psi = (3 \chi_0 + 4 \chi_1)/5$ at fixed physical time $T = 1/64, M = p^2$; and (iv) out-of-band odd-grid sampling without a regularity budget.
- **Comparison class:**
  1. $N = 4$ Gaussian-rational kernel $K_{x,y} = i^{(x-y)^2 \bmod 4}$ on $\mathrm{Fin}\;4 \to Q \times Q$.
  2. Exact cyclotomic quotient $Q[w] / \Phi_{4p}(w)$ for odd primes $p \ge 5$ with $i = w^p$, $z = w^4$, conjugation $w \mapsto w^{-1}$, $a \not\equiv 0 \pmod p$, and $V = K \bar{G} / p$.
  3. Any ordered field $F$ carrying a small-angle root-of-unity embedding `SmallAngleEmbedding p F` ($z^p = 1$, $|z|^2 = 1$, $1 \le \lambda = p^2 |1 - z|^2 / 2 \le 64$, concretely inhabited at $p = 5$ inside $F_5 = Q(\sqrt{5})(\sqrt{(5 + \sqrt{5})/8})$ and verified via exact Sturm intervals of width $\le 2^{-20}$ in Rust for $p \in \{5, 7, 11, 13, 17\}$).
  4. Odd-grid $N \ge 3$ half-turn free step $(-1)^j$ on unit-circle modes $f = (3 + 4 z)/5$ vs $g = (3 z^N + 4 z)/5$.
- **Cost measure:** Mean/counting squared norm $E_p$, site-zero probability $|(T \delta_0)_0|^2$, smooth quadratic readout $P(f) = |\langle w, f \rangle|^2$ for $w = (4 \chi_0 - 3 \chi_1)/5$, regularity budget $E_p(H_p^3 \psi) = \frac{16}{25} \lambda^6 \le \frac{16}{25} 64^6$, and $(1 + z)$-direction projection probability on odd grids.

## 3. Checked Lean Results (`WitnessedDifference.DiscreteSchrodingerRefinement`)

| Lean theorem | Verified statement & exact `v1` constant |
|---|---|
| `der15001_n4_column0` | At $N = 4, a = 1, z = i$, column $0$ of $K$ is $(1, i, 1, i)$ |
| `der15001_n4_modes` | $K \chi_1 = 0$, $K \chi_3 = 0$, $K \chi_0 = (2 + 2i)\chi_0$, $K \chi_2 = (2 - 2i)\chi_2$ |
| `der15001_n4_non_unitary` | $E_4(K \chi_1) = 0 \ne 1 = E_4(\chi_1)$ ($K$ is not norm-preserving) |
| `der15001_n4_no_scalar_positive_power` | No positive power $K^m$ ($m > 0$) equals $c \cdot I$ for any nonzero $c \in Q \times Q$ |
| `der15001_cyclo_relations` | In $Q[w] / \Phi_{4p}(w)$ ($p \ge 5$ odd): $i^2 = -1$, $z^p = 1$, $z \ne 1$, $w \bar{w} = 1$, $\sum_{r < p} z^r = 0$ |
| `der15001_gauss_sum_norm` | Exact Gauss-sum norm $G \bar{G} = p$ in $Q[w] / \Phi_{4p}(w)$ (zero square roots) |
| `der15001_dense_V_eigenvalue` | Exact Fourier diagonalization $V \chi_k = z^{-(4a)^{-1} k^2} \chi_k$ for all $k \in \mathrm{Fin}\;p$ |
| `der15001_dense_V_pow_p_eq_id` | Exact period-$p$ recurrence $V^p f = f$ for every vector $f : \mathrm{Fin}\;p \to Q[w]/\Phi_{4p}(w)$ |
| `der15001_dense_V_delta0_site0_norm` | Exact dense site-zero mass $|(V \delta_0)_0|^2 = 1 / p$ in $Q[w]/\Phi_{4p}(w)$ |
| `der15001_rough_site0_discrepancy` | At $L = 1, \tau = 1/(4 p^2)$ ($p \ge 5$), $\|(U - I)\delta_0\|^2 \le 3/32$, $|(U \delta_0)_0|^2 \ge 29/32$, so $|(U \delta_0)_0|^2 - 1/p \ge 113/160$ uniformly in $p \ge 5$ (refuting any $C / p^k$ decay on rough $\delta_0$) |
| `der15001_smooth_regularity_budget` | For $\psi = (3 \chi_0 + 4 \chi_1)/5$, $E_p(H_p^3 \psi) = \frac{16}{25} \lambda^6 \le \frac{16}{25} 64^6$ uniformly in $p \ge 5$ |
| `der15001_smooth_one_slice_positive` | One-slice smooth positive ($a = 4^{-1} \bmod p$, $\tau = 1/(64 p^2)$): $0 \le P(V \psi) - P(U \psi) \le \frac{18432}{625 p^2}$ |
| `der15001_smooth_fixed_time_negative` | Fixed physical time $T = 1/64, M = p^2$ (any $a \not\equiv 0 \pmod p$): $P(V^{p^2} \psi) = 0$ (since $V^p = I \implies V^{p^2} = I$) while $\frac{9}{640000} \le P(U^{p^2} \psi)$ uniformly in $p \ge 5$ |
| `der15001_small_angle_embedding_p5_inhabited` | Constructive inhabitation of `SmallAngleEmbedding 5 F5` over $F_5 = Q(\sqrt{5})(\sqrt{(5 + \sqrt{5})/8})$ (zero vacuity), concretely certifying both the regularity budget and the $0$ vs $\ge 9/640000$ fixed-time gap at $p = 5$ |
| `der15001_out_of_band_sampling_negative` | For odd $N \ge 3$ at half-turn free step $(-1)^j$, $f = (3 + 4 z)/5$ and $g = (3 z^N + 4 z)/5$ match at all $N$ grid sites initially while $(1 + z)$-direction projection probabilities are $1/50$ vs $49/50$ afterward (discrepancy $48/50$, forcing error $\ge 12/25$ for every sample-only estimator) |

## 3A. Claim-to-Signature Correspondence Record & Smooth Operator-Adapter Boundary

In `WitnessedDifference.DiscreteSchrodingerRefinement`, the dense modular step `denseVC` and periodic recurrence $V^p = I$ operate over `Fin p -> Cyclo4p p`, whereas the smooth two-mode theorems (`isCayleyStepF_twoModeState`, `der15001_smooth_regularity_budget`, `der15001_smooth_one_slice_positive`, `der15001_smooth_fixed_time_negative`) operate over `VecF F p = Fin p -> ComplexOf F` under a `SmallAngleEmbedding p F`. In particular, `der15001_smooth_fixed_time_negative` compares the two constructed two-mode states `twoModeStateF E coneF` (mode-1 scalar multiplier $1$) and `twoModeStateF E (cpowF (cayley1F (smoothTau F p * embLambda E)) (p * p))` (iterated scalar Cayley multiplier) directly; `isCayleyStepF_twoModeState` connects that multiplier update to the $p$-site linear Cayley equation `IsCayleyStepF`. Four adapter components remain open before promoting this scalar comparison into a single-carrier operator theorem over `VecF F p`:
1. Transport of `denseVC` from `Fin p -> Cyclo4p p` into `VecF F p` (or direct construction of $V$ on `VecF F p`).
2. Intertwining of that operator with `twoModeStateF` ($V^m$ action = scalar multiplier update).
3. Uniqueness and $M$-step iteration identification for `IsCayleyStepF` ($U^M \psi$).
4. Explicit `SmallAngleEmbedding p F` constructions for odd primes beyond $p = 5$ (`smallAngleEmb5` over `F5`).

| Exact exported Lean theorem(s) | Inputs required by that theorem | Construction or theorem supplying each application input | Rust fixture scope | Remaining application obligation |
|---|---|---|---|---|
| `der15001_n4_column0`, `der15001_n4_modes`, `der15001_n4_non_unitary`, `der15001_n4_no_scalar_positive_power` | None ($N = 4, a = 1, z = i$ constructed directly) | Self-contained over $Q \times Q$ | Replayed directly in `test_discrete_schrodinger_refinement.rs` (`GaussMat::new` validated) | None |
| `der15001_gauss_sum_norm`, `der15001_dense_V_eigenvalue`, `der15001_dense_V_pow_p_eq_id`, `der15001_dense_V_delta0_site0_norm` | Odd prime $p$ (`IsOddPrime p`), $a \not\equiv 0 \pmod p$ | Operates on `Fin p -> Cyclo4p p` (cyclotomic quotient carrier $Q[w]/\Phi_{4p}(w)$) | Exact `Cyclo4p` (private validated `coeffs`) replayed for $p \in \{5, 7, 11, 13, 17\}$ | Operator transport adapter from `Fin p -> Cyclo4p p` to ordered-field `VecF F p` |
| `der15001_rough_site0_discrepancy` | Odd prime $p \ge 5$ (`IsOddPrime p`), rough impulse $\delta_0$ over `GaussRat` | Constructive Gauss-Jordan Cayley resolvent on $p$ sites (`L = 1`, $\tau = 1/(4p^2)$) | Replayed for $p \in \{5, 7, 11, 13, 17\}$ (`>= 113/160`) | None on `GaussRat` |
| `isCayleyStepF_twoModeState`, `der15001_smooth_regularity_budget`, `der15001_smooth_one_slice_positive`, `der15001_smooth_fixed_time_negative`, `der15001_small_angle_embedding_p5_inhabited` | `5 <= p`, ordered-field carrier `F`, `E : SmallAngleEmbedding p F` | `isCayleyStepF_twoModeState` checks one linear Cayley step on `twoModeStateF`; `smallAngleEmb5` inhabits `p = 5` over `F5`; `der15001_smooth_fixed_time_negative` evaluates `twoModeStateF` at scalar multipliers `1` and `(cayley1F ...)^(p^2)` | Exact Sturm root isolation (width $\le 2^{-20}$) checks $\lambda_1$ and fixed-time separation for $p \in \{5, 7, 11, 13, 17\}$ | Complete operator adapter (transport `V`, intertwining, Cayley iteration uniqueness) + `SmallAngleEmbedding p F` family beyond $p = 5$ |
| `der15001_out_of_band_sampling_negative` | Odd $N \ge 3$ | Direct construction on `TrigPoly` lists | Checked across $N \in \{3, 5, 7, 9\}$ | None for fixed half-turn free step |

## 4. Exact Rust Oracle, Hardened Carriers, & Compiler-Rejected Mutations

- `discrete_schrodinger_refinement.rs` enforces private validated carrier invariants (`GaussMat::new` rejects `n = 0` or mismatched row/column lengths such as `n = 1, rows = []` with typed `Refused`; `Cyclo4p::from_coeffs_checked` and `check_same_p` enforce `coeffs.len() == 2 * (p - 1)`), and checks `N = 4` degeneracy, `Cyclo4p` arithmetic, $G \bar{G} = p$, $V \chi_k = z^{-(4a)^{-1} k^2} \chi_k$, $V^p = I$, rough site-zero discrepancy $\ge 113/160$, smooth one-slice bound $0 \le P(V \psi) - P(U \psi) \le 18432/(625 p^2)$, smooth fixed-time negative $P(V^{p^2} \psi) = 0$ vs $P(U^{p^2} \psi) \ge 9/640000$ via exact Sturm polynomial root isolation of $\cos(2\pi / p)$ to width $\le 2^{-20}$ across $p \in \{5, 7, 11, 13, 17\}$, and odd-grid out-of-band sampling ($1/50$ vs $49/50$, error $\ge 12/25$) across odd $N \in \{3, 5, 7, 9\}$ (`test_discrete_schrodinger_refinement.rs`).
- Semantic Rust oracle mutations (`test_discrete_schrodinger_refinement.rs`): (i) unnormalized $K$ instead of $K \bar{G} / p$ breaks norm keeping and period-$p$ recurrence; (ii) reversing the Fourier multiplier sign on $V$ fails eigenvalue verification on $\chi_1$.
- Lean source-regression mutations (`test_discrete_schrodinger_refinement_mutations.rs`): `M04`–`M07` (4 mutated source files) were rejected by the compiler under `OMEGA_TEST_LEAN_MUTATIONS=1`.

## 5. `OWE-120` Scope Assessment

`DER-15001` does **not** discharge `OWE-120`; on the contrary, it sharpens the finite obstruction landscape around `OWE-120` by showing that even after normalizing the finite quadratic path sum ($V = K \bar{G} / p$ over `Cyclo4p p`) and restricting to smooth two-mode data, scalar-multiplier Cayley evolution ($M = p^2$ at $T = 1/64$) separates from identity return by $\ge 9/640000$ for all primes $p \ge 5$ with `SmallAngleEmbedding p F`, while rough $\delta_0$ separates by $\ge 113/160$ and unregularized odd-grid sampling separates by $\ge 12/25$. Closing the single-carrier operator adapter on `VecF F p` (Section 3A) remains owed before promoting `der15001_smooth_fixed_time_negative` to a full iterated operator theorem.

## 6. Claim Hygiene Summary

1. **What it supports:** In Lean 4.33.0 core (`S0_lean_core_host`, `#print axioms` within `{propext, Quot.sound}`), the $N = 4$ dense quadratic kernel is degenerate and non-unitary; for odd primes $p \ge 5$ in $Q[w]/\Phi_{4p}(w)$, $V = K \bar{G}/p$ satisfies $G \bar{G} = p$, $V \chi_k = z^{-(4a)^{-1} k^2} \chi_k$, and $V^p = I$; on `GaussRat` at $\tau = 1/(4p^2)$, $|(U\delta_0)_0|^2 - 1/p \ge 113/160$; over `ComplexOf F` with `SmallAngleEmbedding p F` (inhabited at $p = 5$ in $F_5$), `twoModeStateF` obeys the one-slice regularity/Cayley estimates (`18432/(625 p^2)`) and fixed-time scalar-multiplier separation ($0$ vs $\ge 9/640000$, checked via Sturm intervals in Rust for $p \in \{5, 7, 11, 13, 17\}$); odd-grid out-of-band sampling incurs error $\ge 12/25$; and `GaussMat`/`Cyclo4p` reject malformed dimensions at public entry points.
2. **What it does not support:** Complete single-carrier operator-level intertwining between `denseVC` (on `Cyclo4p p`) and iterated `IsCayleyStepF` (on `VecF F p`), constructed `SmallAngleEmbedding p F` families beyond $p = 5$, impossibility of every discrete path-sum discretization outside this class, or continuum Schrodinger identification (`OWE-120`).
3. **The narrowest defensible claim:** Across 15 constructive Lean 4.33.0 core theorems (`der15001_*`), exact hardened Rust `Cyclo4p` + `GaussMat` + Sturm interval replay on $p \in \{5, 7, 11, 13, 17\}$, 2 Rust semantic mutations, and 4 compiler-rejected Lean source mutations (`M04`–`M07`), normalized dense quadratic modular-action iteration $V = K \bar{G}/p$ has period $p$ on `Cyclo4p p`, separates from `U` on $\delta_0$ by $\ge 113/160$, and separates at the `twoModeStateF` scalar-multiplier level from fixed-time Cayley evolution by $\ge 9/640000$ under `SmallAngleEmbedding p F` (inhabited at $p = 5$), with the explicit cross-carrier operator adapter left open.
4. **The next test needed:** Check linear-action phase cancellation under sufficient positive gaps vs shrinking-gap positive controls and gapless countermodels (`DER-15002`), and construct the `p = 5` operator-level adapter theorem (`V^(p^2)` vs `U^(p^2)`) on `VecF F5 5`.
