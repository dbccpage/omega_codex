# DER-12307 · Inner bookkeeping, quarter-turn symmetry, and isotropic norm selection on $\mathbb{Z}[i]$ and $\mathbb{Z}[i]^2$

Milestone 3 (L1 to L2), sub-derivation 3.6 follow-up to [`DER-12306`](der_12306_gaussian_readout.md), testing which inner-pair symmetries or bookkeeping terms narrow the 3-parameter binary PSD family $q(m, n) = d m^2 + 2 e m n + f n^2$ to the isotropic norm readout $\alpha(|a|^2 + |b|^2)$.

- Lean: [`fm/lean/Math/WitnessedDifference/InnerBookkeeping.lean`](../../../fm/lean/Math/WitnessedDifference/InnerBookkeeping.lean), 41 theorems, core only, dependencies within `propext` and `Quot.sound`, imports `WitnessedDifference.GaussianReadout` (`DER-12306`) and `WitnessedDifference.GaussianIntQuantumReadout` (`DER-62`).
- Receipt: [`lean_receipts/wdp_inner_bookkeeping_verification.json`](evidence/lean_receipts/wdp_inner_bookkeeping_verification.json).
- Rust: [`inner_bookkeeping.rs`](../../../code/rust/math/information_theory/information/inner_bookkeeping.rs); checks [`test_inner_bookkeeping.rs`](../../../code/rust/checks/checks_g07/tests/test_inner_bookkeeping.rs) and 8 statement mutations in [`test_inner_bookkeeping_mutations.rs`](../../../code/rust/checks/checks_g09/tests/test_inner_bookkeeping_mutations.rs).

## What is checked in Lean

1. **Exact classification of the two inner-mixing conventions (`M` vs `M'`) and rational boundary.**
   - For $q_{A, B, C}(m, n) = A m^2 + 2 B m n + C n^2$, $M(m, n) = (m + n, m - n)$, and $M'(m, n) = (m - n, m + n)$:
     - `single_M_classification`: $q(M z) = 2 q(z)$ for all $z \in \mathbb{Z}^2$ holds if and only if $C = A - 2 B$. The nonsquare positive-definite form $q_*(m, n) = 3 m^2 + 2 m n + n^2$ satisfies $q_*(M z) = 2 q_*(z)$ while failing $M'$-covariance with defect $q_*(M'(1, 1)) - 2 q_*(1, 1) = -8$ (`qStar_nonsquare_certificate`).
     - `rat_sq_ne_two_sq` and `rational_boundary_pos_def`: in $Q = t I + b M$ ($A = t + b$, $B = b$, $C = t - b$), the singular boundary $t^2 = 2 b^2$ has no nonzero rational solution (via `DER-62` `int_two_mul_sq_ne_sq`), so every nonzero rational member with $t \ge 0$ and $2 b^2 \le t^2$ is strictly positive definite.
     - `single_Mprime_classification`, `quarter_turn_on_qForm`, and `mprime_iff_both_iff_quarter_turn`: on `qForm A B C`, $M'$-covariance $q(M' z) = 2 q(z)$, joint $(M, M')$-covariance, and quarter-turn invariance $q(-n, m) = q(m, n)$ (`J_op`) are all equivalent to `Isotropic A B C` ($A = C \wedge B = 0$).
2. **Operator identities and integral partial-inverse walk (`operator_identities`, `integral_quarter_turn_walk`).**
   - $M' = K \circ M = M \circ D$, $M^2 = 2 I$, $M'^2 = 2 J$, $M \circ M' = 2 D$, and $M' \circ M = 2 K$. Applying $M'$ twice followed by two exact parity-checked halving steps `I_in` executes $z \mapsto M'^2 z = 2 J z \mapsto M J z \mapsto J z$ entirely on integer pairs.
3. **Intrinsic inner separability without prior quadraticity (`intrinsic_split_eigen_classification`).**
   - For an arbitrary nonnegative function $q : \mathbb{Z}^2 \to \mathbb{Q}_{\ge 0}$ (not assumed quadratic in advance) satisfying inner coordinate split $q(m, n) = q(m, 0) + q(0, n)$ and $q(M z) = c q(z)$ ($c > 0$), either $q = 0$ or $c = 2$ and $q(m, n) = w(m^2 + n^2)$ for $w > 0$.
4. **Finite 3-value certificate, output-label equality, 4-slot exchange, and 1-probe lower bound.**
   - `finite_bookkeeping_certificate`: within `qForm A B C`, the two equalities $q(1, 1) = 2 q(1, 0)$ and $q(1, 1) = q(1, 0) + q(0, 1)$ are necessary and sufficient for $A = C \wedge B = 0$.
   - `output_label_classification`: fixed-readout label invariance $q(M z) = q(M' z)$ alone gives $A = C$ without killing $B$.
   - `middle_exchange_iff_common_scalar` and `four_slot_exchange_classification`: $q(a, b) + q(c, d) = q(a, c) + q(b, d)$ with $q(0, 0) = 0$ matches $q(m, n) = q(m, 0) + q(n, 0)$ and singles out $A = C \wedge B = 0$ on `qForm A B C`.
   - `one_linear_probe_is_insufficient`: for the task of separating isotropic triples $(A = C, B = 0)$ from anisotropic strictly positive-definite triples within the comparison class of single homogeneous linear equations $l_A A + l_B B + l_C C = 0$ satisfied by $(1, 0, 1)$ (cost measure: number of linear constraints), one constraint does not suffice; an explicit rational strictly positive-definite anisotropic triple $(A, B, C)$ is constructed for every $(l_A, l_B, -l_A)$.
5. **Arbitrary-depth nonsquare hierarchy, mod-3 nonquadratic witness, and lifted $G^2 = \mathbb{Z}[i]^2$ selectors.**
   - `depth_k_nonsquare_survives`: extending $q_*$ additively across binary `PairTree k` leaves preserves branch additivity, leafwise $M$-covariance, and binary `(Par)` at every depth $k \in \mathbb{N}$.
   - `mod3_nonquadratic_counterexample`: `qMod3` ($m^2 + n^2$ when $3 \mid m, n$, else $2(m^2 + n^2)$) satisfies nonnegativity, $M$-covariance, $M'$-covariance, $J$-invariance, and the 3-value certificate at $(1, 0), (0, 1), (1, 1)$, while violating `(Par)` at $(1, 0), (2, 0)$ ($11 \neq 20$).
   - Lifted $G^2$ selection:
     - `quarter_turn_selects_isotropic_on_G2`: `OK + Mix + Swap + Par + QuarterTurnG2` ($R(i a, i b) = R(a, b)$) holds if and only if $R = 0$ or $c = 2$ with $R(a, b) = \alpha(|a|^2 + |b|^2)$ ($\alpha > 0$).
     - `inner_split_and_inner_mix_selects_isotropic_on_G2`: without `Par`, `Swap`, or $i$-invariance, `OK + Mix + AddAxes + InnerSplitAxisG2 + InnerMixAxisG2` holds if and only if $R = 0$ or $c = 2$ with $R(a, b) = \alpha(|a|^2 + |b|^2)$ ($\alpha > 0$).
     - `outer_mix_and_inner_split_allows_anisotropy`: outer `Mix + Swap + Par + AddAxes` plus `InnerSplitAxisG2` alone (without inner mixing or $i$-invariance) permits anisotropic real/imaginary weights `axisSum 1 0 2` ($R((1, 0), 0) = 1$, $R((0, 1), 0) = 2$).

## Terms and scope

- Holds on `S0_lean_core_host` (`OWE-01`).
- Formal distinction on $\mathbb{Z}[i]$ and $\mathbb{Z}[i]^2$ readouts over constructive rationals; does not discharge `OWE-10300` (`mixing_weight_keeping_terms`) or claim physical necessity outside the stated terms.
