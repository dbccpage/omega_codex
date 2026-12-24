# DER-12308 · Operational inner-slot splitting without complex multiplication and upstream non-derivation

Milestone 3 (L1 to L2), sub-derivation 3.6 follow-up to [`DER-12306`](der_12306_gaussian_readout.md) and [`DER-12307`](der_12307_inner_bookkeeping.md), testing on `OWE-10300`, `DER-11040`, `OWE-14`, `OWE-15`, `DER-262`, and `IMG-03` whether any independent operational record term supplies the unit inner-splitting equality $q(1, 1) = q(1, 0) + q(0, 1)$ without assuming complex multiplication.

- Lean: [`fm/lean/Math/WitnessedDifference/OperationalInnerSplitting.lean`](../../../fm/lean/Math/WitnessedDifference/OperationalInnerSplitting.lean), 25 theorems, core only, dependencies within `propext` and `Quot.sound`, imports `WitnessedDifference.InnerBookkeeping` (`DER-12307`).
- Receipt: [`lean_receipts/wdp_operational_inner_splitting_verification.json`](evidence/lean_receipts/wdp_operational_inner_splitting_verification.json).
- Rust: [`operational_inner_splitting.rs`](../../../code/rust/math/information_theory/information/operational_inner_splitting.rs); checks [`test_operational_inner_splitting.rs`](../../../code/rust/checks/checks_g07/tests/test_operational_inner_splitting.rs) and 8 statement mutations in [`test_operational_inner_splitting_mutations.rs`](../../../code/rust/checks/checks_g09/tests/test_operational_inner_splitting_mutations.rs).

## What is checked in Lean

1. **Inner disjoint-support additivity (`DER-11040` without `AxisHomogeneous`) vs `IntrinsicSplit`.**
   - `inner_disjoint_additive_iff_split`: for an arbitrary map $q : \mathbb{Z}^2 \to \mathbb{Q}$ (no quadratic or mixing condition assumed), slot-disjoint additivity `InnerDisjointAdditive q` ($q(x + y) = q(x) + q(y)$ whenever $(x_1 = 0 \lor y_1 = 0) \wedge (x_2 = 0 \lor y_2 = 0)$) holds if and only if $q(0, 0) = 0 \wedge \mathrm{IntrinsicSplit}\ q$, with no complex multiplication.
   - `der11040_full_incompatible_with_outer_mixing`: importing full `DER-11040` (`InnerDisjointAdditive` together with degree-1 `InnerAxisHomogeneous`) onto the inner pair is incompatible with outer `OWE-10300` mixing weight keeping $R(M s) = c R(s)$ at any rational scale $c > 0$: only $q = 0$ survives.
2. **Five-way equivalence of non-complex operational record terms on outer-kept quadratic forms.**
   - `par1_unit_split_polar_identity`: under inner parallelogram alone (`Par1 q`), $2(q(1, 1) - (q(1, 0) + q(0, 1))) = \mathrm{PolarPair}\ q\ (1, 0)\ (0, 1) = q(1, 1) - q(1, -1)$.
   - `rat_archimedean_linear_escape` and `qForm_probeIndep_iff_bilin_zero`: for any rational PSD binary quadratic form `qForm A B C`, `TwoMoves` operational probe independence $\mathrm{ProbeIndep}_q(u, v)$ ($\forall p, r \in \mathbb{Z},\ 0 < r \to r^2 q(u) \le q(r u + p v)$) holds if and only if the symmetric bilinear cross-term `qBilin A B C u v` vanishes.
   - `five_way_operational_equivalence`: on any rational PSD binary quadratic form `qForm A B C` (already selected on $R(a, b) = q(a) + q(b)$ by outer `Mix + Swap + Par`), five operational conditions — none mentioning complex multiplication $(a + b i)(c + d i)$ or `J_op` — are mutually equivalent to $B = 0$:
     1. unit-atom inner splitting $q(1, 1) = q(1, 0) + q(0, 1)$;
     2. full `InnerDisjointAdditive q` (`DER-11040` extensivity without degree-1 axis homogeneity);
     3. independent slot sign-reversal `SlotSignFlip q` ($q(m, -n) = q(m, n)$);
     4. `TwoMoves` polar orthogonality $\mathrm{PolarPair}\ q\ (1, 0)\ (0, 1) = 0$;
     5. `TwoMoves` one-sided operational probe independence $\mathrm{ProbeIndep}\ q\ (1, 0)\ (0, 1)$.
3. **Upstream non-derivation (`OWE-10300`, `OWE-14`, `OWE-15` do not supply inner splitting).**
   - `qForm_reciprocal`: because `qBilin A B C` is symmetric, every rational PSD binary quadratic form satisfies `TwoMoves` presentation-observation reciprocity `Reciprocal` (`OWE-14`), even when $B \neq 0$.
   - `qStar_upstream_countermodel`: $R_*(a, b) = q_*(a) + q_*(b)$ with $q_*(m, n) = 3 m^2 + 2 m n + n^2$ satisfies `OK`, outer `Mix` at $c = 2$ (`OWE-10300`), outer `Swap`, outer and inner `Par` (`OWE-15`), outer `AddAxes`, inner $M$-covariance, and inner `Reciprocal` (`OWE-14`), while both $\mathrm{ProbeIndep}\ q_*\ (1, 0)\ (0, 1)$ and $\mathrm{ProbeIndep}\ q_*\ (0, 1)\ (1, 0)$ fail and $q_*(1, 1) = 6 \neq 4 = q_*(1, 0) + q_*(0, 1)$. Thus none of `OWE-10300`, `OWE-14`, or `OWE-15` supplies inner-slot independence (`OWE-10310`).
4. **Non-complex isotropic selection vs phase-coupled two-sector mixing.**
   - `inner_disjoint_and_inner_swap_selects_isotropic` and `inner_swap_alone_allows_nonsquare`: combining `InnerDisjointAdditive` with `InnerSwap` ($q(0, 1) = q(1, 0)$) selects `Isotropic A B C` ($w(m^2 + n^2)$) without complex multiplication or inner $M$-mixing, whereas `InnerSwap` alone leaves $(m + n)^2$.
   - `phase_mix_selects_isotropic` and `phase_mix_distinguishes_orientation`: phase-coupled two-sector mixing $M_J(a, b) = (a + J b, a - J b)$ at scale $2$ selects `Isotropic A B C` directly and separates $+J$, $-J$, and real $M$ on $((1, 0), (0, 1))$ via output squared-modulus pairs $(0, 4)$, $(4, 0)$, and $(2, 2)$.

## Terms and scope

- Holds on `S0_lean_core_host` (`OWE-01`).
- Formal distinction and equivalence/separation results over constructive rationals; inner-slot independence itself remains an open term recorded as `OWE-10310` (`inner_slot_independence_terms`).
