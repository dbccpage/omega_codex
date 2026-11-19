# DER-15001 · Normalized Dense Modular Action Step `V = K conj(G) / p` vs Cayley Scaling and Out-of-Band Sampling (`H_refinement` QM Leg)

Registration note for `DER-15001` (Test 1a, `H_refinement` quantum-mechanics leg, `claim_version: v1`, `AuthorityEffect: None`), holding solely on `S0_lean_core_host` (`OWE-01`) with zero new terms introduced.

## 1. Record

| Field | Value |
|---|---|
| Node | `DER-15001` |
| Terms (`holds_on`) | `S0_lean_core_host` (`OWE-01`) |
| `claim_version` | `v1` (all target rational constants `113/160`, `18432/(625 p^2)`, `9/640000`, `1/50`, `49/50`, `12/25` confirmed exact in Lean 4.33.0 core and Rust `BigRational`) |
| `AuthorityEffect` | `None` |
| Lean 4.33.0 core module | [`lean4/WitnessedDifference/DiscreteSchrodingerRefinement.lean`](../../../lean4/WitnessedDifference/DiscreteSchrodingerRefinement.lean) (`WitnessedDifference.DiscreteSchrodingerRefinement`, Section 3, 15 exported `der15001_*` theorems) |
| `#print axioms` scope | strictly within `{propext, Quot.sound}` (`0` `sorry`, `0` `admit`, `0` `Classical.choice`, `0` `native_decide`, `0` Mathlib) |
| Exact Rust oracle & replay | [`code/rust/src/spine/information/discrete_schrodinger_refinement.rs`](../../../code/rust/src/spine/information/discrete_schrodinger_refinement.rs), [`code/rust/checks/checks_g07/tests/test_discrete_schrodinger_refinement.rs`](../../../code/rust/checks/checks_g07/tests/test_discrete_schrodinger_refinement.rs) (exact `Cyclo4p` + Sturm isolating intervals of width $\le 2^{-20}$ on $p \in \{5, 7, 11, 13, 17\}$) |
| Statement-mutation suite | [`code/rust/checks/checks_g09/tests/test_discrete_schrodinger_refinement_mutations.rs`](../../../code/rust/checks/checks_g09/tests/test_discrete_schrodinger_refinement_mutations.rs) (`M04`, `M05`, `M06`, `M07` for `DER-15001`) |
| Read-only legacy provenance | Adapted from `TFQM@8938928218` (`PathSumCayleyEulerStep.lean`, `U1QuadraticTowerAndCayleyStone.lean`, `code/rust/src/classical_action_wave/lib.rs`); ported cleanly to Lean 4.33.0 core using explicit cyclotomic quotient carrier $Q[w]/\Phi_{4p}(w)$ and constructive quadratic extensions without Mathlib |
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

## 4. Exact Rust Oracle & Mutation Replay

- `discrete_schrodinger_refinement.rs` certifies `N = 4` degeneracy, exact `Cyclo4p` arithmetic (`w^{2p} = -1` mod $\Phi_{4p}(w)$), $G \bar{G} = p$, $V \chi_k = z^{-(4a)^{-1} k^2} \chi_k$, $V^p = I$, rough site-zero discrepancy $\ge 113/160$, smooth one-slice bound $0 \le P(V \psi) - P(U \psi) \le 18432/(625 p^2)$, smooth fixed-time negative $P(V^{p^2} \psi) = 0$ vs $P(U^{p^2} \psi) \ge 9/640000$ via exact Sturm polynomial root isolation of $\cos(2\pi / p)$ to width $\le 2^{-20}$ across all five primes $p \in \{5, 7, 11, 13, 17\}$, and odd-grid out-of-band sampling ($1/50$ vs $49/50$, error $\ge 12/25$) across odd $N \in \{3, 5, 7, 9\}$ (`test_discrete_schrodinger_refinement.rs::der15001_n4_degeneracy_and_cyclotomic_primes_5_7_11_13_17`).
- Killed mutation controls covering `DER-15001`:
  - **Rust oracle mutations (`test_discrete_schrodinger_refinement.rs`):** (i) unnormalized $K$ instead of $K \bar{G} / p$ breaks norm keeping and period-$p$ recurrence; (ii) reversing the Fourier multiplier sign on $V$ fails eigenvalue verification on $\chi_1$.
  - **Lean statement mutations (`test_discrete_schrodinger_refinement_mutations.rs`):** `M04_der15001_n4_claims_odd_mode_preserved`, `M05_der15001_gauss_sum_unnormalized_one`, `M06_der15001_dense_V_reverses_fourier_sign`, and `M07_der15001_smooth_fixed_time_claims_zero`.

## 5. `OWE-120` Scope Assessment

`DER-15001` does **not** discharge `OWE-120`; on the contrary, it sharpens the finite obstruction landscape around `OWE-120` by showing that even after normalizing the finite quadratic path sum ($V = K \bar{G} / p$ with zero square roots) and restricting to smooth two-mode initial data with a uniform regularity budget, iterating the dense modular-action operator to fixed physical time $T = 1/64$ ($M = p^2$) fails to match Cayley evolution by at least $9/640000$ uniformly for all primes $p \ge 5$, while rough $\delta_0$ fails at a single slice by at least $113/160$ and unregularized odd-grid sampling fails by at least $12/25$.

## 6. Claim Hygiene Summary

1. **What it supports:** In Lean 4.33.0 core (`S0_lean_core_host`, `#print axioms` within `{propext, Quot.sound}`), the $N = 4$ dense quadratic kernel is degenerate and non-unitary; for odd primes $p \ge 5$ in $Q[w]/\Phi_{4p}(w)$, the normalized dense operator $V = K \bar{G}/p$ satisfies $G \bar{G} = p$, $V \chi_k = z^{-(4a)^{-1} k^2} \chi_k$, and $V^p = I$; at a single slice $\tau = 1/(4p^2)$ on $\delta_0$ the Cayley vs dense site-zero discrepancy is $\ge 113/160$; on the smooth two-mode state $\psi = (3\chi_0 + 4\chi_1)/5$ one-slice discrepancy obeys $0 \le P(V\psi) - P(U\psi) \le 18432/(625 p^2)$ whereas fixed-time iteration $M = p^2$ yields $P(V^{p^2}\psi) = 0$ vs $P(U^{p^2}\psi) \ge 9/640000$ uniformly (inhabited at $p = 5$ in $F_5$ and checked via $\le 2^{-20}$ Sturm intervals for $p \in \{5, 7, 11, 13, 17\}$); and odd-grid out-of-band sampling incurs error $\ge 12/25$.
2. **What it does not support:** Impossibility of every other discrete path-sum discretization outside this declared modular-action class, continuum Schrodinger identification (`OWE-120`), or empirical statements about physical quantum hardware.
3. **The narrowest defensible claim:** Across 15 constructive Lean 4.33.0 core theorems (`der15001_*`), exact Rust `Cyclo4p` + Sturm interval replay on $p \in \{5, 7, 11, 13, 17\}$, 2 Rust semantic mutations, and 4 killed Lean statement mutations (`M04`–`M07`), normalized dense quadratic modular-action iteration $V = K \bar{G}/p$ matches the Cayley step on smooth data for one slice ($O(p^{-2})$) yet separates uniformly from fixed-time Cayley evolution by $\ge 9/640000$ at $M = p^2$ (and by $\ge 113/160$ at one slice on $\delta_0$), while unregularized odd-grid sampling separates by $\ge 12/25$.
4. **The next test needed:** Check linear-action phase cancellation under explicit rational gaps vs vanishing-gap countermodels (`DER-15002`) and cross-check these QM refinement verdicts against the gravity (`DER-15010..15012`) and reasoning (`DER-15020..15022`) legs of `H_refinement`.
