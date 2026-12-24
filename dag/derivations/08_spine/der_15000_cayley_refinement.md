# DER-15000 · Discrete Schrodinger Cayley Time Doubling, Spatial Doubling, and Spectral Enclosure (`H_refinement` QM Leg)

Registration note for `DER-15000` (Test 1a, `H_refinement` quantum-mechanics leg, `claim_version: v1`, `AuthorityEffect: None`), holding solely on `S0_lean_core_host` (`OWE-01`) with zero new terms introduced.

## 1. Record

| Field | Value |
|---|---|
| Node | `DER-15000` |
| Terms (`holds_on`) | `S0_lean_core_host` (`OWE-01`) |
| `claim_version` | `v1` (all target rational constants confirmed exact in Lean 4.33.0 core and Rust `BigRational`) |
| `AuthorityEffect` | `None` |
| Lean 4.33.0 core module | [`fm/lean/Math/WitnessedDifference/DiscreteSchrodingerRefinement.lean`](../../../fm/lean/Math/WitnessedDifference/DiscreteSchrodingerRefinement.lean) (`WitnessedDifference.DiscreteSchrodingerRefinement`, Sections 1–2, 11 exported `der15000_*` theorems) |
| `#print axioms` scope | strictly within `{propext, Quot.sound}` (`0` `sorry`, `0` `admit`, `0` `Classical.choice`, `0` `native_decide`, `0` Mathlib) |
| Exact Rust oracle & replay | [`code/rust/math/information_theory/information/discrete_schrodinger_refinement.rs`](../../../code/rust/math/information_theory/information/discrete_schrodinger_refinement.rs), [`code/rust/checks/checks_g07/tests/test_discrete_schrodinger_refinement.rs`](../../../code/rust/checks/checks_g07/tests/test_discrete_schrodinger_refinement.rs) (`BigInt`/`BigRational`, zero floats, zero `unwrap`/`expect`/`panic!`) |
| Statement-mutation suite | [`code/rust/checks/checks_g09/tests/test_discrete_schrodinger_refinement_mutations.rs`](../../../code/rust/checks/checks_g09/tests/test_discrete_schrodinger_refinement_mutations.rs) (`M01`–`M03` for `DER-15000`; 3 mutated source files rejected by the compiler) |
| Read-only legacy provenance | Adapted from `TFQM@8938928218` (`PathSumCayleyEulerStep.lean`, `U1QuadraticTowerAndCayleyStone.lean`, `code/rust/sciences/physics/quantum_physics/semiclassical/classical_action_wave/lib.rs`); ported cleanly to Lean 4.33.0 core over `WitnessedDifference.FiniteHermitianization.Q` and Gaussian pairs `Q × Q` without Mathlib |
| Layer | Formal distinction (constructive resolvent, norm keeping, fixed-chord midpoint stationarity, exact stencil identity, dyadic time/space Cauchy bounds, 1-mode spectral Taylor enclosure); NOT a performed witnessing and NOT a continuum identification (`OWE-120` remains explicitly open) |

## 2. Task, Comparison Class, and Cost Measure

- **Task:** Test whether the periodic discrete Schrodinger Cayley propagator $U_{N,M} = (I - i \tau H_N / 2)(I + i \tau H_N / 2)^{-1}$ admits constructive, exact rational dyadic refinement bounds in both time ($M \to 2M$) and space ($N \to 2N$) with explicit rate constants $(C, N_0, 2k)$ in squared norm and regularity budgets independent of the refinement index, together with a 1-mode rational spectral enclosure.
- **Comparison class:** Periodic discrete grids with rational box length $L > 0$, elapsed time $T \ge 0$, spatial size $N \ge 4$, time-step count $M \ge 1$, grid spacing $h = L / N$, time slice $\tau = T / M$, state vectors $\psi : \mathrm{Fin}\;N \to Q \times Q$, discrete periodic Laplacian $(H_N f)(x) = -(f(x+1) - 2 f(x) + f(x-1)) / (2 h^2)$, and even-site restriction $(R f)(j) = f(2j)$ from $\mathrm{Fin}(2N)$ to $\mathrm{Fin}\;N$.
- **Cost measure:** Rational mean squared norm $E_N(f) = \frac{1}{N} \sum_{x \in \mathrm{Fin}\;N} |f(x)|^2$ over $Q$, regularity budgets $B_3 \ge E_N(H_N^3 \psi)$ (independent of $M$) and $B_2 \ge E_{2N}(H_{2N}^2 f)$ (independent of $N$), and 1-mode rational Cayley factor $c(a) = (1 - i a / 2) / (1 + i a / 2)$.

## 3. Checked Lean Results (`WitnessedDifference.DiscreteSchrodingerRefinement`)

The resolvent $(I + i \tau H_N / 2)^{-1}$ is constructed explicitly on $\mathrm{Fin}\;N \to Q \times Q$ via exact Gaussian elimination over $Q \times Q$ (never passed as an unconstructed host assumption), certifying injectivity from $\|(I + A)v\|^2 = \|v\|^2 + \|A v\|^2$ for $A = i \tau H_N / 2$.

| Lean theorem | Verified statement & exact `v1` constant |
|---|---|
| `der15000_resolvent_contraction` | $E_N((I + A)^{-1} v) \le E_N(v)$ via $\|(I + A) w\|^2 = \|w\|^2 + \|A w\|^2$ |
| `der15000_cayley_norm_preserving` | Exact norm keeping: $E_N(U_{N,M} \psi) = E_N(\psi)$ |
| `der15000_fixed_chord_midpoint_variation` | For chord $d = y - x$, midpoint $m = (x + y)/2$, and $F(s; d) = \frac{\tau}{2}\langle s, H_N s\rangle_{\mathbb{R}} - \langle s, i d\rangle_{\mathbb{R}}$, $F(m + v; d) - F(m - v; d) = 2\langle v, \tau H_N m - i d\rangle_{\mathbb{R}}$ |
| `der15000_fixed_chord_midpoint_stationarity` | $(\forall v,\; F(m + v; d) = F(m - v; d)) \iff i(y - x) = \tau H_N((x + y)/2)$ |
| `der15000_one_step_taylor_remainder` | Using $U(A) - (I - 2A + 2A^2) = -2 A^3 (I + A)^{-1}$, $E_N(U_{N,M}\psi - (I - i \tau H_N - \frac{\tau^2}{2} H_N^2)\psi) \le \frac{\tau^6}{16} E_N(H_N^3 \psi)$ |
| `der15000_time_doubling_bound` | For $N \ge 4, M \ge 1, L > 0, T \ge 0$, and $E_N(H_N^3 \psi) \le B_3$ ($B_3$ independent of $M$): $E_N(U_{N,M}^M \psi - U_{N,2M}^{2M} \psi) \le \frac{T^6 B_3}{256 M^4}$ — parameters $(C, M_0, 2k) = (T^6 B_3 / 256, 1, 4)$ |
| `der15000_restriction_norm_bound` | Even-site restriction norm bound $E_N(R f) \le 2 E_{2N}(f)$ (sharp on even-supported states) |
| `der15000_spatial_stencil_identity` | Exact algebraic stencil identity $H_N R - R H_{2N} = -\frac{(L/N)^2}{8} R H_{2N}^2$ |
| `der15000_spatial_doubling_bound` | For $N \ge 4, M \ge 1, L > 0, T \ge 0$, and $E_{2N}(H_{2N}^2 f) \le B_2$ ($B_2$ independent of $N$): $E_N(U_{N,M}^M R f - R U_{2N,M}^M f) \le \frac{T^2 L^4 B_2}{32 N^4}$ — parameters $(C, N_0, 2k) = (T^2 L^4 B_2 / 32, 4, 4)$ |
| `der15000_one_mode_cayley_substep` | Exact rational 1-mode substep identity/bound: $16\,|c(a) c(b) - c(a + b)|^2 \le (a b (a + b))^2$ |
| `der15000_one_mode_taylor_enclosure` | Exact 1-mode 2nd-order Taylor enclosure: $|c(a) - (1 - i a - \frac{a^2}{2})|^2 \le \frac{a^6}{16}$ |

## 4. Exact Rust Oracle & Mutation Replay

- `discrete_schrodinger_refinement.rs` implements exact `BigRational` Gaussian-rational resolvent inversion (verified by exact linear solve residual $(I + A)x = b$ with zero floats and zero `unwrap`/`expect`/`panic!`), norm-keeping check, fixed-chord midpoint stationarity residual, one-step Taylor remainder, time doubling across $N \in \{4, 6\}, M \in \{1, 2, 4\}$ (`L = 1, T = 1/4`), spatial doubling across $N \in \{4, 8\}$ (`2N = 8, 16`), and the 1-mode rational substep inequality (`test_discrete_schrodinger_refinement.rs::der15000_cayley_time_and_spatial_doubling_and_one_mode`).
- Killed mutation controls covering `DER-15000`:
  - **Rust oracle mutation (`test_discrete_schrodinger_refinement.rs`):** dropping the factor `2` in $E_N(R f) \le 2 E_{2N}(f)$ is falsified on the even-site indicator (`1 > 1/2`).
  - **Lean statement mutations (`test_discrete_schrodinger_refinement_mutations.rs`):** `M01_der15000_restriction_drops_factor_two` (drops `2`), `M02_der15000_time_doubling_tightens_256_to_512` (tightens the sharp $1/256$ leading constant to $1/512$), and `M03_der15000_spatial_stencil_flips_sign` (flips the sign on `-(L/N)^2 / 8`).

## 5. `OWE-120` Scope Assessment

`OWE-120` (`wdp_action_continuum_owed.md`) remains **explicitly OPEN**. `DER-15000` supplies finite dyadic time/space Cauchy consistency bounds with explicit rational rates ($M^{-4}$ and $N^{-4}$ in squared norm) and 1-mode rational Taylor enclosures over periodic grids in Lean 4.33.0 core (`S0_lean_core_host`). It does **not** supply real-analysis limits, continuum real-line wavepacket identification, non-quadratic stationary-phase limits, or real-valued action phases (all of which remain owed under `OWE-120` and `OWE-46`/`OWE-48`/`OWE-49`).

## 6. Claim Hygiene Summary

1. **What it supports:** In Lean 4.33.0 core (`S0_lean_core_host`, `#print axioms` within `{propext, Quot.sound}`), the periodic discrete Schrodinger Cayley step $U_{N,M}$ admits a constructive rational resolvent over $Q \times Q$, preserves $E_N$ exactly, characterizes fixed-chord midpoint stationarity, satisfies the one-step remainder $\le \tau^6 E_N(H_N^3 \psi)/16$, obeys dyadic time doubling $\le T^6 B_3 / (256 M^4)$ and dyadic spatial doubling $\le T^2 L^4 B_2 / (32 N^4)$ under explicit $M$-/$N$-independent regularity budgets, and obeys the 1-mode rational substep inequality $16 |c(a) c(b) - c(a+b)|^2 \le (a b (a+b))^2$, confirmed on finite instances by the exact `BigRational` Rust oracle.
2. **What it does not support:** Full continuum Schrodinger identification on $\mathbb{R}$, convergence without a declared regularity budget ($B_3, B_2$), discharge of `OWE-120`, or dense modular-action refinement (separated in `DER-15001`).
3. **The narrowest defensible claim:** Across 11 constructive Lean 4.33.0 core theorems (`der15000_*`), exact `BigRational` Rust checks (`test_discrete_schrodinger_refinement.rs`), and 3 compiler-rejected Lean source mutations (`M01`–`M03`), periodic discrete Cayley evolution satisfies exact rational dyadic time- and space-doubling Cauchy bounds with squared-norm rates $T^6 B_3 / (256 M^4)$ and $T^2 L^4 B_2 / (32 N^4)$ on `S0_lean_core_host`, while `OWE-120` stays open.
4. **The next test needed:** Contrast these Cayley bounds against the normalized dense modular action step $V = K \bar{G} / p$ at fixed physical time (`DER-15001`) and check path-cancellation scaling under explicit vs vanishing phase gaps (`DER-15002`), and later test any continuum real-analysis bridge separately under `OWE-120` / `OWE-46`.
