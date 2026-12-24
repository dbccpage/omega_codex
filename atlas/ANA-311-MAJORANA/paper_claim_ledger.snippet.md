<!-- Snippet for paper_claim_ledger.md — Slice C (Majorana Pfaffian/projection).
     Insert as a new section; do not renumber existing rows. AuthorityEffect: None. -->

## Pfaffian / projection finite core (Slice C, 17 December 2026)

Independent exact calculations. Lean: `lean4/MajoranaPfaffianProjectionCore.lean`,
core-only, compiled with Lean 4.33.0, standard axioms only
(propext/Classical.choice/Quot.sound; no `sorryAx`). Python:
`code/python/majorana_pfaffian_projection_check.py`, exact `Fraction`
arithmetic, mutation controls included. Abstract CAR/parity and
Jordan–Wigner covariance remain owned by `MajoranaCliffordParity.lean` and
`FermionicCovarianceCore.lean`; these rows are the residue only.

| ID | Claim | Terms / domain | Evidence | Does not establish |
|---|---|---|---|---|
| MAJ-PF-01 | $\gamma_1=c+c^\dagger$, $\gamma_2=-i(c-c^\dagger)$ self-adjoint, $\{\gamma_a,\gamma_b\}=2\delta_{ab}$, $c=(\gamma_1+i\gamma_2)/2$ | One mode, cleared denominators | Lean `gamma1_eq_c_add_cDag`, `gamma2_eq_neg_i_c_sub_cDag`, `gamma1_self_adjoint`, `gamma2_self_adjoint`, `gamma_anticomm`, `recover_c_cleared`; Python one-mode + JW 1–3 modes | All-mode abstract CAR (owned elsewhere) |
| MAJ-PF-02 | $\operatorname{Pf}(BAB^T)=\det(B)\operatorname{Pf}(A)$, $\det A=\operatorname{Pf}(A)^2$ | 2×2 and 4×4, all entries universally quantified over `Int` (hence ℚ) | Lean `pf2_congruence`, `pf4_congruence`, `det2_antisym_eq_pf2_sq`, `det4_antisym_eq_pf4_sq` — `KERNEL_CHECKED` | General $n$ in Lean; general $n$ is Python-checked $n\le6$ (`EXACT_FINITE_CHECK`) and otherwise an imported Term |
| MAJ-PF-03 | Sign of $\operatorname{Pf}$ is orientation/ordering gauge, not an invariant; $\operatorname{Pf}^2$ is permutation-invariant; $|\operatorname{Pf}|$ invariant only for $|\det B|=1$ ($B=2I$ scales 4×4 $\operatorname{Pf}$ by 16); relative sign only as product/ratio under the same transform, both nonzero | Reflection $\det=-1$; label swap; scaling $B=2I$ | Lean `pf2_reflection_flips`, `pf4_swap_first_two_flips`, `pf4_swap_sq_invariant`, `pf4_relative_product_swap_invariant`, `pf4_scaling_not_invariant`; Python relative-product + Householder + scaling checks | Any physical sign without a fixed ordering convention; $|\operatorname{Pf}|$ as general congruence invariant |
| MAJ-PF-04 | Quadratic $H=\frac i4\sum A_{ab}\gamma_a\gamma_b$ self-adjoint, commutes with parity; odd term flips parity | Finite modes, $A$ real antisymmetric | Lean `quadH2_commutes_parity`, `parity_gamma1_anticomm`; Python JW 1–3 modes, random rational $A$ | Dynamics beyond parity-evenness; gap or protection |
| MAJ-PF-05 | Covariance $\Gamma(a)^2=-a^2I$; pure iff $a=\pm1$ in the family; purity preserved under orthogonal congruence; $\operatorname{Pf}$ sign $=\det O$ | One-mode family; 4×4 orthogonal congruence in Python | Lean `covGamma_sq`, `covGamma_pure_pos/neg`, `covGamma_zero/two_not_pure`; Python | General admissibility $I+i\Gamma\succeq0$ (2×2 owned by `FermionicCovarianceCore`) |
| MAJ-PF-06 | Compression $\ne$ subalgebra restriction, not multiplicative: $\Pi_+\gamma_1\Pi_+=0$, $\Pi_+\gamma_1^2\Pi_+=\Pi_+$ for the actual projector $\Pi_+=\operatorname{diag}(1,0)$ | One mode, exact Gaussian rationals (no clearing needed for $\Pi_+$) | Lean `projPlus_idempotent`, `projPlus_self_adjoint`, `compression_odd_vanishes`, `compression_square_survives`, `compression_not_multiplicative` — `COUNTERMODEL`; cleared $2\Pi_+$ corollaries `*_cleared`, $2\Pi_+$ not idempotent | — |
| MAJ-PF-07 | Parity-preserving iff $[M,P]=0$ iff block-diagonal in parity basis; $(|0\rangle+|1\rangle)/\sqrt2$ projection is not parity-preserving | One mode | Lean `commutes_parity_iff`; Python rational 2×2 + plus-projection | — |
| MAJ-PF-08 | Partial trace $\ne$ parity sector $\ne$ energy sector: $\operatorname{Tr}_2$ of even-parity correlated state is $I/2$; ground sector of $\operatorname{diag}(1,0,0,1)$ is the odd parity sector, orthogonal to even | Two modes, diagonal witnesses | Lean `ptrace_parity_state`, `ground_proj_ne_parity_proj`, `ground_proj_orthogonal_parity` — `COUNTERMODEL` | Non-diagonal / interacting sector structure |
| MAJ-PF-09 | Sweet-spot finite Kitaev chain: boundary Majoranas commute with bond $H$ exactly; coupling $\operatorname{Pf}=0$ | $L=2$ Lean; $L=2,3$ matrices and $L=2..6$ coupling Pfaffian in Python | Lean `jw1_commutes_bondH`, `jw4_commutes_bondH`, `bondH_eq_neg_i_jw2_jw3`; Python | Thermodynamic limit, exponential splitting suppression, bulk gap, device claim |
| MAJ-PF-10 | Boundary coupling $\varepsilon i\gamma_1\gamma_{2L}$ lifts the zero: anticommutes with $\gamma_1$, coupling $\operatorname{Pf}=\pm\varepsilon$, effective block eigenvalues $\pm\varepsilon$ | Finite $L$ as above; $\varepsilon$ exact rational | Lean `jw1_anticommutes_boundaryH`, `boundaryH_eq_i_jw1_jw4`; Python $H_{\rm eff}^2=\varepsilon^2 I$, $\operatorname{tr}=0$ | Splitting law away from sweet spot / with disorder |
