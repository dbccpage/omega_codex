# Progressive Building-Block Prompt Sequences for Substantive GR Math & Physics Issues

**AuthorityEffect:** `None`  
**Date:** `2026-11-27`  
**Target Models:** `Fugu Ultra V2` (`fugu-ultra-v2.0`, *Constructive Formalizer & Domain Architect*) and `OpenAI Astra 6.2 XHigh` (`gpt-6.2-astra` / `Codex Astra`, *Adversarial Falsifier & Boundary Auditor*)  
**Scope:** Ten (`Seq 1`–`Seq 10`) substantive mathematical and physical obligations across all five `atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/` directories (`algebraic_quantization_of_gravity_from_the_null_cone/`, `code/`, `src/gr_l1/`, `speculative/`, `lean4/`). Minor lint, docstring, and packaging nitpicks are explicitly excluded.

---

## Global Dispatch Protocol & Acceptance Terms

Every prompt step below `holds_on` the following shared `Terms` (`supplies_terms` from `AGENTS.md`, `.agents/skills/panep-math-and-physics-prof/SKILL.md`, and `panep_math_phys_review.md`):

1. **Authority & Epistemic Ceiling:** Every reply must carry `AuthorityEffect: None`. Claims hold only **on terms** (`holds_on`, `supplies_terms`) over declared finite carriers; never assert unproved continuum limits or unconditional physical claims.
2. **Mandatory 4-Part Landau Gate:** Every step reply must state in writing:
   - `1. INVARIANT` — Exact formal predicate (not prose intuition).
   - `2. BOUNDARY` — Explicit hypotheses $H$, `holds_on` terms, and finite carrier domain.
   - `3. WITNESS` — Exact certificate, rational identity, or calculation discriminating true from false.
   - `4. FALSIFIER` — Explicit counterexample, boundary deformation, or non-zero obstruction that breaks the claim outside $H$.
3. **Observer Quarantine & No-Container Rule:** Whenever physical states or spacetime geometry appear, formulate observables as observer-indexed state-effect pairings $\langle E, \rho \rangle_O = \operatorname{Tr}(E \rho)$ without unindexed total observers or ambient $\mathbb{R}^3 / \mathbb{R}^{1,3}$ containers.
4. **Formal & Executable Gates:**
   - **Core Lean 4 (`v4.33.0`):** Zero `Mathlib`, zero `Std`, zero `Lean` imports, zero `sorry`, zero custom `axiom`, zero `unsafe`, zero `native_decide`; axioms must stay within `{propext, Classical.choice, Quot.sound}` and pass `lake env lean`.
   - **Exact Python:** Use `fractions.Fraction`, `BasicMatrix`, and `Result[T, DomainError]` (`0` `assert` in `src/`, `0` `unittest.mock` in tests, `0` floats inside `domain/presheaf/` and `Fraction`-only simplex arithmetic in `exact_lp.py`), verified by `pytest`, `ruff`, and `mypy`.
5. **Sequential Progression Rule:** `Step k+1` dispatches only after `Fugu Ultra V2` and `OpenAI Astra 6.2 XHigh` reach joint `SETTLED` agreement on `Step k`'s prose, math derivation, Lean 4 snippet, and Python witness.

---

## Seq 1 — Strong LP Duality Existence & Simplicial Čech $H^1$ Exact Sequence

**Covered Obligations:** `1.5-Math-1`, `OMC-GR-2026-11-26-13`, `lean4/GR002/QuotientL1Duality.lean`, `lean4/GR002/SimplicialComplex.lean`, `src/gr_l1/domain/solvers/exact_lp.py`.

### Seq 1 — Fugu Ultra V2 (`fugu-ultra-v2.0`) — Progressive Steps

**Step 1 (Finite Fourier-Motzkin Variable Elimination Lemma):**
> `AuthorityEffect: None`. Target: `atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/lean4/GR002/QuotientL1Duality.lean` (`ExactRat.Q`, `weak_lp_duality`). Construct a pure Core Lean `v4.33.0` (0 `Mathlib`/`Std`) single-variable Fourier-Motzkin projection `eliminateVar` on finite linear inequality systems over `ExactRat.Q`, showing that a projected solution extends back to an interval-feasible point whenever lower bounds never exceed upper bounds. State the 4-part Landau Gate (`1. INVARIANT`, `2. BOUNDARY`, `3. WITNESS`, `4. FALSIFIER`) under strict `Terms` (`holds_on`, `supplies_terms`).
**Step 2 (Strong LP Duality Existence for Quotient $\ell^1$):**
> `AuthorityEffect: None`. Using Step 1's `eliminateVar` lemma in `QuotientL1Duality.lean`, formalize strong LP duality *existence* (`strong_lp_duality_exists`): for any finite `(m n : Nat)` matrix `D` and `omega` over `ExactRat.Q`, construct `alpha` and dual `w` satisfying `D^T w = 0`, `||w||_inf <= 1`, and `||omega - D alpha||_1 = <omega, w>`. Pair with an independent `Fraction` Fourier-Motzkin oracle function in Python to cross-check `exact_lp.solve_exact_l1_quotient_checked`. Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).
**Step 3 (Relative Simplicial Pairs $(K, L)$, Connecting Map & Discrete Gauss-Bonnet):**
> `AuthorityEffect: None`. Target: `lean4/GR002/SimplicialComplex.lean` (`FC V`, `dd`, `delta_sq`, `H1 K`). Extend `FC V` to relative pairs `(K, L)` with connecting homomorphism $\delta^*: H^0(L) \to H^1(K, L)$ and exactness at $H^1(K, L)$, and formalize discrete triangulated-surface Gauss-Bonnet $2\pi V_{\text{int}} + \pi V_b - \pi F = 2\pi \chi$ (`gauss_bonnet_surface_chi`) without ambient Euclidean embedding. Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).

### Seq 1 — OpenAI Astra 6.2 XHigh (`gpt-6.2-astra`) — Adversarial Steps

**Step 1 (Audit Fourier-Motzkin Completeness & Degenerate Bounds):**
> `AuthorityEffect: None`. Adversarially audit Fugu's `eliminateVar` Lean 4 Step 1 against `QuotientL1Duality.lean`. Construct degenerate interval witnesses (zero coefficients, empty variable list `n = 0`, empty constraint list `m = 0`, conflicting rational signs `(-1/2, +1/2)`) to test whether `eliminateVar` silently drops constraints or leaks `Std`/`Mathlib` axioms. Emit a 4-part Landau Gate verdict (`INVARIANT`, `BOUNDARY`, `WITNESS`, `FALSIFIER`).
**Step 2 (Falsify Duality-Existence Gaps & Test `exact_lp.py` Against Oracle):**
> `AuthorityEffect: None`. Challenge Fugu's `strong_lp_duality_exists` proof in `QuotientL1Duality.lean` and Python oracle against `src/gr_l1/domain/solvers/exact_lp.py` (`_exact_l1_simplex_q`). Supply adversarial rank-deficient `D` matrices with fractional duals (`w_i = -1/2`), redundant columns, and `m <= 6, n <= 3` edge cases where weak duality holds while an incomplete existence proof fails. Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).
**Step 3 (Probe Non-Closed Subcomplexes & Boundary Turning Angles):**
> `AuthorityEffect: None`. Audit Fugu's Step 3 extension of `SimplicialComplex.lean`. Attempt to break $\delta^*: H^0(L) \to H^1(K, L)$ using a non-downward-closed subcomplex $L \not\subseteq K$ and test `gauss_bonnet_surface_chi` on a hex disk with corner vs straight boundary vertices (`ReggeDeficit.lean`). Require exact Core Lean 4 proof terms (`0` `sorry`) and 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).

**Seq 1 Acceptance Criteria:** Core Lean `v4.33.0` theorems `strong_lp_duality_exists` and `gauss_bonnet_surface_chi` compile with `0` `sorryAx` and `0` external imports; Python `exact_lp.solve_exact_l1_quotient_checked` matches the independent `Fraction` Fourier-Motzkin oracle across `m <= 6, n <= 3` random & fractional-dual cases (`pytest`, `0` `unittest.mock`).

---

## Seq 2 — General Racah $6j$ Identities, Ponzano-Regge Remainder Bounds & Intrinsic Non-Abelian Bianchi

**Covered Obligations:** `1.5-Math-2`, `OMC-GR-2026-11-26-10`, `OMC-GR-2026-11-26-13`, `OMC-GR-2026-11-27-16`, `lean4/GR002/PonzanoRegge6j.lean`, `src/gr_l1/domain/regge/{ponzano_regge,ponzano_regge_6j,bianchi,lorentzian_regge}.py`.

### Seq 2 — Fugu Ultra V2 (`fugu-ultra-v2.0`) — Progressive Steps

**Step 1 (Racah $6j$ Squared Orthogonality in Core Lean 4 & Exact `Fraction` Python):**
> `AuthorityEffect: None`. Target: `lean4/GR002/PonzanoRegge6j.lean` (`AdmissibleTriad`, `Admissible6j`, `racahZTerm`) and `src/gr_l1/domain/regge/ponzano_regge_6j.py` (`wigner_6j_exact`). Formalize the squared $6j$ orthogonality identity $\sum_x (2x+1)(2k+1)\{j_1\, j_2\, x; j_3\, j_4\, k\}^2 = \delta_{\text{adm}}$ (`racah_orthogonality_sq`) over finite admissible `Nat` triads using cleared rational denominators (`ExactRat.Q`), and verify exact `Fraction` orthogonality in `ponzano_regge_6j.py`. Include the 4-part Landau Gate (`INVARIANT`, `BOUNDARY`, `WITNESS`, `FALSIFIER`).
**Step 2 (Biedenharn-Elliott / Roberts Exterior Asymptotic Remainder Inside $V^2 > 0$):**
> `AuthorityEffect: None`. Target: `src/gr_l1/domain/regge/ponzano_regge.py` (`evaluate_ponzano_regge_asymptotic`, `evaluate_roberts_exterior_convention`, `evaluate_schlafli_path_bound`) and `PonzanoRegge6j.lean`. Derive an explicit finite-order remainder bound $|6j - \cos(S_R + \pi/4)/\sqrt{12\pi V}| \le C j^{-5/2}$ restricted to the strictly positive Cayley-Menger volume cone $V^2 > 0$, preserving Roberts exterior vs interior dihedral convention (`roberts_exterior_plus_interior_eq_pi_sum`). Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).
**Step 3 (Intrinsic No-Container Non-Abelian $SO(3)/SO(3,1)$ Dual-Cell Bianchi):**
> `AuthorityEffect: None`. Target: `src/gr_l1/domain/regge/bianchi.py` and `lorentzian_regge.py` (plus missing F4/F5 E2E surface `freudenthal_bianchi`, `ordered_dual_cell_bianchi_word`). Eliminate ambient $\mathbb{R}^3$ / $\mathbb{R}^{1,3}$ coordinate containers; compute dihedral/boost angles purely from edge-length squares $s_e$ via Cayley-Menger Gram determinants and implement exact non-abelian dual-cell holonomy closure $\prod_h T_h U_h^{\sigma_h} T_h^{-1} = I$ vs the $O(\varepsilon^2)$ abelian gap on the 4D periodic Freudenthal torus (`GR_REVIEW_2026-11-26.md`). Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER) and observer-frame `holds_on` terms.

### Seq 2 — OpenAI Astra 6.2 XHigh (`gpt-6.2-astra`) — Adversarial Steps

**Step 1 (Stress-Test Triad Boundary Violations & Half-Integer Conventions):**
> `AuthorityEffect: None`. Audit Fugu's `racah_orthogonality_sq` in `PonzanoRegge6j.lean` and `ponzano_regge_6j.py`. Supply non-admissible triads, parity-violating sums, `bool` inputs, and half-integer spins where `wigner_6j_exact` must refuse (`ValueError`) and orthogonality must restrict strictly to the declared admissible `Terms` (`Admissible6j`). Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).
**Step 2 (Construct Degenerate $V^2 \le 0$ & Caustic Counterexamples to Asymptotics):**
> `AuthorityEffect: None`. Attack Fugu's Step 2 asymptotic bound using Euclidean-flat ($V^2 = 0$), Lorentzian-degenerate ($V^2 < 0$), and interior-vs-exterior dihedral swaps (`theta_int` vs `pi - theta_int`) where the Roberts $\pi/4$ formula breaks unless restricted to the $V^2 > 0$ cone. Verify Python fails closed (`ValueError`) on `V^2 <= 0`. Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).
**Step 3 (Falsify Linearized Scalar $d_2 \dot{\varepsilon} = 0$ on Freudenthal 4-Torus):**
> `AuthorityEffect: None`. Audit Fugu's intrinsic `bianchi.py` / `freudenthal_bianchi` implementation. Supply the 4D periodic Freudenthal torus edge deformation witnessing abelian failure $d_2 \dot{\varepsilon}(\tau)|_{t=0} = 1 + \sqrt{3}/2 \neq 0$ while the non-abelian framed dual-cell product $\prod_h T_h U_h^{\sigma_h} T_h^{-1} = I$ holds to machine/rational precision, and test coordinate-container independence under vertex relabeling. Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).

**Seq 2 Acceptance Criteria:** Core Lean `v4.33.0` theorems `racah_orthogonality_sq` and `dual_cell_bianchi_commutator_bound` compile with `0` `sorryAx`; Python `ponzano_regge_6j` passes exact `Fraction` orthogonality; `j=80` Roberts asymptotic error stays `< 2e-5` inside $V^2 > 0$ and rejects $V^2 \le 0$; Freudenthal 4-torus non-abelian Bianchi product $= I$ while scalar $d_2\dot{\varepsilon} = 1 + \sqrt{3}/2 \neq 0$.

---

## Seq 3 — Event-Indexed Quantum Presheaf, Joint State Completion & Non-Abelian Holonomy

**Covered Obligations:** `1.5-Math-3`, `OMC-GR-2026-11-26-06`, `OMC-GR-2026-11-26-09`, `src/gr_l1/domain/presheaf/{basic_matrix,causal_set,density,quantum_presheaf,decoherence}.py`, `src/gr_l1/domain/cochain/holonomy.py`, `speculative/quantum_presheaf.py`.

### Seq 3 — Fugu Ultra V2 (`fugu-ultra-v2.0`) — Progressive Steps

**Step 1 (Exact `Fraction`/`GaussianRational` Joint-State Marginal Feasibility LP):**
> `AuthorityEffect: None`. Target: `src/gr_l1/domain/presheaf/quantum_presheaf.py` (`try_overlap_compatibility`) and `domain/solvers/exact_lp.py`. Formulate an exact rational marginal-compatibility LP coupling Hasse-edge partial-trace restrictions to `solve_exact_l1_quotient_checked` (zero floats in `domain/presheaf/`), quantifying the global joint-state obstruction when pairwise Hasse edges agree while multi-event overlaps clash. Include the 4-part Landau Gate (`INVARIANT`, `BOUNDARY`, `WITNESS`, `FALSIFIER`) and $\langle E, \rho \rangle_O$ observer framing.
**Step 2 (Core Lean 4 Čech $H^1$ Crown Obstruction & Trace-Norm Restriction Contractivity):**
> `AuthorityEffect: None`. Target: `lean4/GR002/SimplicialComplex.lean` and `RestrictionContractivity.lean`. Formalize in Core Lean `v4.33.0` (`0` floats, `0` `Mathlib`) a finite exact-rational `cech_h1_crown_nontrivial` theorem separating a `4`-crown causal cover ($H^1 \neq 0$) from a `3`-chain ($H^1 = 0$), together with `partial_trace_l1_contractive_rat` ($\|\operatorname{Tr}_B(\Delta)\|_{1} \le \|\Delta\|_1$ on finite block matrices over `ExactRat.Q`). Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).
**Step 3 (Multi-Face Framed $U(3)/SO(3)$ Dual-Complex Holonomy):**
> `AuthorityEffect: None`. Target: `src/gr_l1/domain/cochain/holonomy.py` (`L151-217`) and `speculative/transport_holonomy_tiling.py`. Generalize single-triangle $U(3)$ loops (`t12_p @ t23_p @ t31_p`) to multi-face framed $U(3)$ / $SO(3)$ dual complexes, cleanly separating unitarity attenuation $\operatorname{Tr}(I - U^\dagger U)/3$ from conjugacy-sensitive Wilson curvature $\operatorname{Re}\operatorname{Tr}(I - U)/3$, with explicit `ExternalScaleTerms` for any non-derived `alpha` arc parameter. Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).

### Seq 3 — OpenAI Astra 6.2 XHigh (`gpt-6.2-astra`) — Adversarial Steps

**Step 1 (Construct Hasse-Compatible States With Trace Distance $1$ Overlap Clash):**
> `AuthorityEffect: None`. Audit Fugu's Step 1 exact presheaf LP. Supply a 3-event / 4-crown causal poset where every single Hasse covering edge passes restriction checks while shared-past marginals exhibit trace distance $1$ (`evaluate_overlap_compatibility`), and verify zero float/complex/numpy imports via AST inspection. Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).
**Step 2 (Falsify Naïve $L^1$ Entrywise Contractivity & Unassigned Edge Swallowing):**
> `AuthorityEffect: None`. Challenge Fugu's Step 2 Lean 4 contractivity and Čech theorems. Exhibit an unassigned covering edge or non-PSD matrix where `try_coboundary_norm` must return `Err` (never `0.0`), and verify that `partial_trace_l1_contractive_rat` holds on exact trace/column-sum norms without confusing operator vs entrywise norms. Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).
**Step 3 (Attack Non-Commuting Diagonal Links & Conjugacy-Blind Metrics in $U(3)$):**
> `AuthorityEffect: None`. Test Fugu's Step 3 multi-face $U(3)$ holonomy using non-scalar diagonal links $\operatorname{diag}(a_1, a_2, a_3)$ (where reversed `t31 @ t23 @ t12` gave a `0.1517` error) and unitary $\operatorname{diag}(-1, -1, 1)$ (zero attenuation $\operatorname{Tr}(I - U^\dagger U)/3 = 0$ yet nonzero curvature $\operatorname{Re}\operatorname{Tr}(I - U)/3 = 4/3$). Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).

**Seq 3 Acceptance Criteria:** Core Lean `v4.33.0` theorems `cech_h1_crown_nontrivial` and `partial_trace_l1_contractive_rat` compile with `0` `sorryAx`; `src/gr_l1/domain/presheaf/` maintains `0` float/numpy imports/literals while coupling `try_overlap_compatibility` to `exact_lp`; `holonomy.py` multi-face tests reject reversed link products and zero-attenuation false flatness.

---

## Seq 4 — Unified Dual-Witness Certification, `CascadeAggregate` & Nonlinear Remainder Bounds

**Covered Obligations:** `1.5-Math-4`, `OMC-GR-2026-11-26-02, 03, 09, 11`, `OMC-GR-2026-11-27-16` (`five_triangle_fan_descent`), `domain/ports.py` (`ExactQuotientPort`), `application/{ddc,solvers}/`.

### Seq 4 — Fugu Ultra V2 (`fugu-ultra-v2.0`) — Progressive Steps

**Step 1 (Implement `ExactQuotientPort` & Retire Float64 `router`/`network_lp`/`phi_l1_lp` Paths):**
> `AuthorityEffect: None`. Target: `src/gr_l1/domain/ports.py:19-26`, `domain/solvers/exact_lp.py`, `application/ddc/router.py:14-83`, `application/solvers/network_lp.py:90-245`, `phi_l1_lp.py:41-129`. Replace `-> Any` in `ExactQuotientPort` with a typed `Result[ExactL1Result, DomainError]` contract implemented by `exact_lp.py`, route `DdcCascadeRouter.phi1_exact` and `network_lp` / `phi_l1_lp` through exact rational or `Result`-checked dual verification, and re-verify `d1 @ d0 == 0` inside `compute_hodge_components`. Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).
**Step 2 (`CascadeAggregate` Unification & Monotone $\gamma_2$ Descent):**
> `AuthorityEffect: None`. Target: `src/gr_l1/application/ddc/{cascade_solver,engine,growth_iterator}.py`. Replace dual mutable `network` references across `CascadeSolver` and `DDCEngine` with one immutable-state `CascadeAggregate` emitting ROP `Result` transitions, replace `growth_iterator.py` midpoint subdivision (which leaves graph 0-cochain $\ell^1$ norm constant) with genuinely norm-reducing face/cell moves, and expose injectable deterministic clocks in `trace_recorder.py`. Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).
**Step 3 (Nonlinear Remainder Bound & 5-Triangle Fan Descent):**
> `AuthorityEffect: None`. Target: `lean4/GR002/NonlinearL1Bound.lean` and missing F4 module `five_triangle_fan_descent` (`test_e2e_nonlinear_and_dual.py`). Formalize `nonlinear_ball_lower_bound` ($\max(0, \langle b, y \rangle - K - \eta)$ for $\eta$-Lipschitz remainder over `ExactRat.Q`) paired with `cascade_attachment_monotone`, and implement the 5-triangle uncoupled vs coupled fan descent witness (`5 -> 20/3` uncoupled failure vs damped coupled convergence) in `src/gr_l1/`. Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).

### Seq 4 — OpenAI Astra 6.2 XHigh (`gpt-6.2-astra`) — Adversarial Steps

**Step 1 (Inject Post-Init `d1`/`d0` Mutation & Ill-Conditioned Dual Divergence):**
> `AuthorityEffect: None`. Audit Fugu's Step 1 `ExactQuotientPort` and `router.py` refactor. Mutate `router.d1` after `__init__` to break `d1 @ d0 == 0`, pass `tol=1e-12` with dual divergence `5e-8` (`OMC-03`), and verify fail-closed `Err(DomainError)` propagation instead of `RuntimeError` or silent acceptance. Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).
**Step 2 (Test Hollow-3-Cycle Desync & Midpoint-Subdivision Stagnation):**
> `AuthorityEffect: None`. Attack Fugu's Step 2 `CascadeAggregate` and `growth_iterator`. Supply a hollow 3-cycle `K_3` with `omega = (1, 1, 1)` before/after `attach_normal_cell` (`phi1` `3.0 -> 0.0`) and a triangle poset section `[1, 0, -1]` verifying that midpoint subdivision stalls (`|u-m|+|m-v| = |u-v|`) while valid face attachment drops $\Phi_1$. Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).
**Step 3 (Falsify Naive Linearized Steps Exceeding Nonlinear Remainder $\eta$):**
> `AuthorityEffect: None`. Audit Fugu's Step 3 `nonlinear_ball_lower_bound` and `five_triangle_fan_descent`. Construct a nonlinear perturbation exceeding $\eta$ where the uncoupled 5-triangle fan increases residual (`5 -> 20/3`) and check that the lower-bound certificate becomes `0` (refusing false certification) rather than claiming descent. Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).

**Seq 4 Acceptance Criteria:** Core Lean `v4.33.0` theorems `nonlinear_ball_lower_bound` and `cascade_attachment_monotone` compile with `0` `sorryAx`; `ExactQuotientPort` has live implementer `exact_lp.py` and callers in `application/`; `test_e2e_nonlinear_and_dual.py::test_f4_t1_five_triangle_fan_descent_failure_and_damped_fixture` passes.

---

## Seq 5 — Ab-Initio Constants, Dimensionless Exponent Obstructions & RGE Circularity

**Covered Obligations:** `1.5-Phys-1`, `1.3-1..8`, `OMC-GR-2026-11-26-04, 06`, `OMC-GR-2026-11-27-20`, `speculative/{dimensional_reduction,gauge_selection_rge}.py`, `src/gr_l1/application/pipelines/pure_diagnostics.py:89`.

### Seq 5 — Fugu Ultra V2 (`fugu-ultra-v2.0`) — Progressive Steps

**Step 1 (General $[L, M, T]$ Exponent Span Rank Obstruction in Core Lean 4):**
> `AuthorityEffect: None`. Target: `lean4/GR002/` (new module `ScalingAudit.lean` extending `ExactRat.Q`) and `speculative/dimensional_reduction.py`. Formalize in Core Lean `v4.33.0` (`0` `Mathlib`/`Std`) the linear-algebra rank theorem `dim_rank_two_cannot_span_three`: any two rational dimension vectors `(l, t)` in the `[L, M, T]` exponent space have `M = 0`, so no rational power product recovers mass-dependent constants (`hbar`, `G`) without supplying a third independent mass scale. Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).
**Step 2 (RGE Two-Target Parameter-Counting Non-Identifiability):**
> `AuthorityEffect: None`. Target: `lean4/GR002/ScalingAudit.lean` and `speculative/gauge_selection_rge.py`. Formalize `rge_two_target_fit_is_tautology` over `ExactRat.Q`: fitting two continuous scales `(ln(M_SUSY/M_Z), ln(M_GUT/M_SUSY))` to two experimental inputs `(alpha_em^-1(M_Z), alpha_s(M_Z))` with non-singular 1-loop $\beta$-difference matrix uniquely solves the scales as an algebraic inversion and therefore carries zero out-of-sample predictive DOF unless a third observable (e.g., $\sin^2\theta_W(M_Z)$ or proton decay bound) is held out. Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).
**Step 3 (`ExternalScaleTerms` Provenance Registry & `pure_diagnostics.py:89` Fix):**
> `AuthorityEffect: None`. Target: `src/gr_l1/application/pipelines/pure_diagnostics.py:80-100`, `domain/regge/alpha_wall.py:12`, `domain/regge/monte_carlo.py:211`, `application/regge/l1_regge.py:1009`. Replace `natural_scale = 1.0` fallback in `pure_diagnostics.py:89` with the computed dimensionless primitive difference or explicit unscaled status, and attach a typed `ExternalScaleTerms` (`holds_on`, `supplies_terms`) provenance record to every imported constant (`QED_ALPHA_INV`, `immirzi_gamma = 0.274066`, `v = 246`, `Lambda ~ 1e-122`, `d = 4`). Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).

### Seq 5 — OpenAI Astra 6.2 XHigh (`gpt-6.2-astra`) — Adversarial Steps

**Step 1 (Test `(c, s*hbar, G/s)` Scaling Symmetry & Numerical `c = 1` Masking):**
> `AuthorityEffect: None`. Audit Fugu's Step 1 Lean 4 rank theorem and `dimensional_reduction.py`. Exhibit the continuous 1-parameter family `(c, s * hbar, G / s)` preserving Planck length $l_P = \sqrt{\hbar G / c^3}$ and Planck time $t_P = l_P / c$ (`1.3-1` probe witness), and test a numerical `c = 1` row mutation in Python that must be caught by symbolic `[L, M, T]` exponent tracking. Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).
**Step 2 (Falsify Circular RGE Predictions Under Perturbed $\beta$-Coefficients):**
> `AuthorityEffect: None`. Challenge Fugu's Step 2 RGE non-identifiability theorem in `gauge_selection_rge.py`. Supply synthetic non-SM $\beta$-coefficients that still fit `(alpha_em^-1(M_Z), alpha_s(M_Z))` to exact zero residual while failing held-out $\sin^2\theta_W(M_Z)$, exposing circular two-parameter fits. Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).
**Step 3 (Verify Zero Silent `1.0` Scale Fallbacks & Complete Constant Inventory):**
> `AuthorityEffect: None`. Audit Fugu's Step 3 `pure_diagnostics.py` and `ExternalScaleTerms` changes. Pass `scaled_masses_gev=None` with distinct `phi_l1_primitive_difference` values (`0.5`, `2.0`) to confirm `natural_scale` is never overwritten to `1.0`, and verify no unannotated NIST/LQG/SM numeric constant remains anywhere in `src/gr_l1/` or `speculative/`. Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).

**Seq 5 Acceptance Criteria:** Core Lean `v4.33.0` theorems `dim_rank_two_cannot_span_three` and `rge_two_target_fit_is_tautology` compile with `0` `sorryAx`; `dimensional_reduction.py` rejects `c=1`-masked missing mass dimensions; `pure_diagnostics.py` never overwrites computed primitive difference with `1.0`.

---

## Seq 6 — 4D Lorentzian Regge EoM, `(1,5)` Indefinite DeWitt Supermetric & Dirac Algebra

**Covered Obligations:** `1.5-Phys-2`, `OMC-GR-2026-11-26-10`, `OMC-GR-2026-11-27-16, 19`, `src/gr_l1/application/regge/wdw_constraint.py`, `domain/regge/{lorentzian_regge,cauchy_sandwich}.py`.

### Seq 6 — Fugu Ultra V2 (`fugu-ultra-v2.0`) — Progressive Steps

**Step 1 (Intrinsic 4D Lorentzian Cayley-Menger Simplex Geometry — No Ambient $\mathbb{R}^{1,3}$):**
> `AuthorityEffect: None`. Target: `src/gr_l1/domain/regge/lorentzian_regge.py`, `cauchy_sandwich.py`, and missing F5 module `lorentz_norm` (`test_e2e_bianchi_returns_lorentz.py`). Remove global Minkowski $\mathbb{R}^{1,3}$ vertex coordinates (`eta = [-1,1,1,1]`); compute signed Cayley-Menger 4-simplex determinants $V^2 < 0$ (Lorentzian) vs $V^2 > 0$ (Euclidean), spacelike/timelike hinge classification, and boost dihedral angles strictly from edge-length squares $s_e$, paired with `LorentzNormObstruction.lean`. Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER) and no-container `Terms`.
**Step 2 (Intrinsic `(1,5)` DeWitt Supermetric & Non-Modulo Tetrahedron Divergence):**
> `AuthorityEffect: None`. Target: `src/gr_l1/application/regge/wdw_constraint.py:445-773` (especially `_accumulate_tet_divergence` at `L587-605`, line `602`) and `lean4/GR002/`. Replace synthetic index-modulo axis assignment `dir_vec[(b - a) % 3] = 1.0 / length` (`L602`) with intrinsic edge unit vectors reconstructed from each tetrahedron's 3-metric Cayley-Menger Gram Cholesky frame (covariant under vertex relabeling), formalize `dewitt_supermetric_conformal_negative` (`(1, 5)` signature witness on `ExactRat.Q`) in Core Lean 4, and retire or quarantine the legacy `diagonal_kinetic_proxy_uncoupled_h_perp` branch (`L116-305`). Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).
**Step 3 (Discrete Dirac Bracket Residuals & 1$\to$5 Pachner Refinement Convergence):**
> `AuthorityEffect: None`. Target: `wdw_constraint.py` (`evaluate_dirac_bracket_residual`, `evaluate_coupled_wdw_system`), `lorentzian_regge.py`, and missing F5 `kasner` (`curved_vacuum_test`). Evaluate Regge EoMs $\partial S_R / \partial \ell_e = 0$ on 4-complexes, track discrete Dirac hypersurface-deformation bracket residuals $\{H_\perp(u), H_\perp(v)\} - D(\dots)$ across 1$\to$5 Pachner subdivisions, and separate non-flat Kasner vacuum behavior from flat trivial solutions. Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).

### Seq 6 — OpenAI Astra 6.2 XHigh (`gpt-6.2-astra`) — Adversarial Steps

**Step 1 (Test Boost Frame Dependence & Degenerate Lightlike Simplices):**
> `AuthorityEffect: None`. Audit Fugu's Step 1 intrinsic Lorentzian geometry. Supply a boosted 4-simplex under `LorentzNormObstruction.lean` (`B3`/`B4`) proving entrywise $L^1$ fails boost invariance while intrinsic Cayley-Menger $s_e$ invariants stay exact, and test null/degenerate edges ($V^2 = 0$) for fail-closed `Err(DomainError)`. Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).
**Step 2 (Permute Tetrahedron Vertices to Catch Non-Covariant Divergence Axes):**
> `AuthorityEffect: None`. Audit Fugu's Step 2 `_accumulate_tet_divergence` fix in `wdw_constraint.py`. Apply all `24` $S_4$ vertex permutations to a non-equilateral tetrahedron's 3-metric: verify that the old `(b - a) % 3` code failed permutation equivariance while the Cayley-Menger Cholesky reconstruction transforms covariantly and preserves the `(1, 5)` DeWitt spectrum (`1` negative, `5` positive). Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).
**Step 3 (Verify Non-Zero Bracket Failure on Coarse Meshes & Sign Parity on $\partial \Delta^4$):**
> `AuthorityEffect: None`. Challenge Fugu's Step 3 Dirac bracket and `kasner.curved_vacuum_test`. Check exact $\partial \Delta^4$ curvature `+4\varepsilon` vs `H_\perp = -4\varepsilon` sign parity, and construct a coarse unrefined triangulation where `{H_perp(u), H_perp(v)}` does not close identically (must be reported honestly as a non-zero discretization obstruction, never masked as exact continuum diffeomorphism invariance). Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).

**Seq 6 Acceptance Criteria:** Core Lean `v4.33.0` theorems `dewitt_supermetric_conformal_negative` and `schlafli_hinge_variation_identity` compile with `0` `sorryAx`; `wdw_constraint.py` passes $S_4$ vertex-permutation covariance with `(1, 5)` DeWitt signature; `test_e2e_bianchi_returns_lorentz.py` (`lorentz_norm`) and `test_e2e_gram_relative_kasner_wall.py` (`kasner.curved_vacuum_test`) surfaces resolve cleanly.

---

## Seq 7 — Born Rule Operational Postulates, Sorkin $I_3$ & Chiral Anomaly Cancellation

**Covered Obligations:** `1.5-Phys-3`, `OMC-GR-2026-11-26-13`, `src/gr_l1/domain/presheaf/decoherence.py`, `domain/fences/l1_sm_susy_proximity.py`, `speculative/gauge_selection_rge.py`.

### Seq 7 — Fugu Ultra V2 (`fugu-ultra-v2.0`) — Progressive Steps

**Step 1 (Separate Decoherence Functional Linearity from Born Weights & Sorkin $I_3$):**
> `AuthorityEffect: None`. Target: `src/gr_l1/domain/presheaf/decoherence.py:296-428` and `speculative/quantum_presheaf.py`. Formalize in Core Lean `v4.33.0` (`sorkin_i3_vanishes_iff_pairwise_decoherence`) over `ExactRat.Q` / `GaussianRational` that pairwise decoherence functional additivity implies $I_3 = 0$ *on the declared term* that probabilities are quadratic diagonal weights $\operatorname{Tr}(C_\alpha \rho C_\alpha^\dagger)$, whereas non-quadratic $p$-norm weights ($p = 4$) produce explicit $I_3 \neq 0$ witnesses in `decoherence.py`. Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER) and $\langle E, \rho \rangle_O$ framing.
**Step 2 (Exact Rational Standard Model Chiral Anomaly Equations in Core Lean 4):**
> `AuthorityEffect: None`. Target: `lean4/GR002/` (new module `ChiralAnomaly.lean` over `ExactRat.Q`) and `speculative/gauge_selection_rge.py`. Formalize `sm_chiral_anomaly_equations_rat`: $\operatorname{Tr}[Y^3] = 0$, $\operatorname{Tr}[SU(3)^2 Y] = 0$, $\operatorname{Tr}[SU(2)^2 Y] = 0$, gravitational $\operatorname{Tr}[Y] = 0$, and the even-doublet Witten $SU(2)$ parity check for one SM fermion generation, explicitly separating algebraic anomaly cancellation from $L^1$ combinatorial minimality. Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).
**Step 3 (Unify Hollow vs Filled $C_3$ Grading & Audit $L^1$ Gauge Selection Limits):**
> `AuthorityEffect: None`. Target: `src/gr_l1/domain/fences/l1_sm_susy_proximity.py:190-200` and `hodge_dirac_susy.py:86-145`. Reconcile hollow $C_3$ `(even_dim=3, odd_dim=3)` vs filled $\Delta^2$ `(n_even=4, n_edge=3)` gradings cleanly, and implement an exact rational test over the 10/20-group catalog confirming whether any finite $L^1$ invariant selects chiral anomaly-free SM representations without importing hypercharges or $N_g = 3$. Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).

### Seq 7 — OpenAI Astra 6.2 XHigh (`gpt-6.2-astra`) — Adversarial Steps

**Step 1 (Exhibit Non-Born Sorkin $I_3 \neq 0$ & Sub-3-Chain `NOT_RUN` Traps):**
> `AuthorityEffect: None`. Audit Fugu's Step 1 Lean theorem and `decoherence.py`. Supply a `< 3` maximal-chain poset (requiring `NOT_RUN`, never `I_3 = 0` pass) and an explicit $L^1$/quartic probability deformation with non-zero $I_3$ on a 3-slit causal presheaf, confirming `born_rule_derived=False`. Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).
**Step 2 (Construct Anomaly-Free Non-SM Vectorlike & Exotic Hypercharge Countermodels):**
> `AuthorityEffect: None`. Challenge Fugu's Step 2 `sm_chiral_anomaly_equations_rat`. Produce non-SM rational hypercharge solutions (e.g., vectorlike doublets or flipped-$U(1)$ assignments) satisfying all 4 polynomial anomaly equations, proving anomaly cancellation alone does not uniquely pin SM hypercharges or $N_g = 3$ without additional irreducibility terms. Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).
**Step 3 (Cross-Check Hollow vs Filled Witten Index & 10-Group Exclusion Ceiling):**
> `AuthorityEffect: None`. Audit Fugu's Step 3 grading reconciliation in `l1_sm_susy_proximity.py` vs `hodge_dirac_susy.py`. Verify hollow $C_3$ has $\chi = 0$ ($\beta_0 = \beta_1 = 1$) whereas filled $\Delta^2$ has Witten index $1$ (`4 - 3 = 1`), and verify `is_sm=False, is_susy=False` holds when an anomaly-free exotic group outside the 10-group menu is tested. Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).

**Seq 7 Acceptance Criteria:** Core Lean `v4.33.0` theorems `sorkin_i3_vanishes_iff_pairwise_decoherence` and `sm_chiral_anomaly_equations_rat` compile with `0` `sorryAx`; `decoherence.py` exhibits explicit $I_3 \neq 0$ under non-quadratic deformations; hollow vs filled $C_3$ grading parity is resolved with `pytest`.

---

## Seq 8 — Observer-Indexed Pairing $\langle E, \rho \rangle_O$ & No-Container Relational Geometry

**Covered Obligations:** `1.5-Phys-4`, `OMC-GR-2026-11-27-16` (`exact_metric_returns`, `relative_extension`), `domain/presheaf/`, `domain/regge/{bianchi,lorentzian_regge,cauchy_sandwich}.py`, `null_cone/{1_README,7_paper_rewritten}.md`.

### Seq 8 — Fugu Ultra V2 (`fugu-ultra-v2.0`) — Progressive Steps

**Step 1 (Typed `ObserverFrame` & Unitary Covariance of $\langle E, \rho \rangle_O$):**
> `AuthorityEffect: None`. Target: `src/gr_l1/domain/presheaf/quantum_presheaf.py`, `lean4/GR002/`, and missing F5 module `relative_extension`. Define a zero-float `ObserverFrame(O)` with exact `BasicMatrix[GaussianRational]` POVM effects $0 \le E \le I$ (`\sum_x E_x = I`) and `try_observer_pairing(E, rho, frame) -> Result[GaussianRational, DomainError]`, and formalize `observer_pairing_covariant_under_unitary` ($\operatorname{Tr}(U E U^\dagger \, U \rho U^\dagger) = \operatorname{Tr}(E \rho)$) in Core Lean `v4.33.0`. Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).
**Step 2 (Čech $H^1$ Obstruction to Total Unindexed Global Frames):**
> `AuthorityEffect: None`. Target: `lean4/GR002/SimplicialComplex.lean` and `src/gr_l1/domain/presheaf/quantum_presheaf.py`. Formalize `cech_h1_obstructs_global_frame` in Core Lean `v4.33.0`: when local observer-frame transitions on overlaps carry a non-trivial cocycle $[\omega] \in H^1(K) \neq 0$, no global frame potential $c \in C^0$ trivializes the transport (`d0 c = omega` has no solution in the finite carrier). Implement `relative_extension` (`triangle_attachment`, `verify_restriction_contractivity_and_loss`, `snf_invariants_2x2`) in `src/gr_l1/`. Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).
**Step 3 (Pure Intrinsic Edge-Length API & Null-Cone Prose Observer Audit):**
> `AuthorityEffect: None`. Target: `src/gr_l1/domain/regge/{lorentzian_regge,cauchy_sandwich,bianchi}.py` (`exact_metric_returns`, `compare_metric_return_reversal`, `spin_lift_test`), `null_cone/1_README.md`, `7_paper_rewritten.md`. Refactor Regge/sandwich signatures to accept intrinsic squared edge lengths $s_e$ + orientation without $(x, y, z, t)$ embedding containers, and specify exact $\langle E, \rho \rangle_O$ observer indexing & `AuthorityEffect: None` annotations for `7_paper_rewritten.md` and `1_README.md`. Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).

### Seq 8 — OpenAI Astra 6.2 XHigh (`gpt-6.2-astra`) — Adversarial Steps

**Step 1 (Attack Non-Hermitian / Unnormalized Effects & Frame-Mismatch Readouts):**
> `AuthorityEffect: None`. Audit Fugu's Step 1 `ObserverFrame` and `observer_pairing_covariant_under_unitary`. Supply non-Hermitian `E`, `E > I` effects, and cross-frame un-transported `(E_{O'}, rho_O)` pairs, requiring fail-closed `Err(DomainError)` on frame mismatch or invalid POVM rather than silent trace evaluation. Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).
**Step 2 (Test Non-Involutory $U \neq U^{-1}$, $\mathrm{Spin}(2)$ Lift & Non-Trivial $H^1$ Gluing):**
> `AuthorityEffect: None`. Audit Fugu's Step 2 `cech_h1_obstructs_global_frame` and `relative_extension` / `spin_lift_test`. Supply a $2\pi$ vs $4\pi$ $\mathrm{Spin}(2)$ lift sign flip (`-I` vs `+I`), reversed metric return loop (`compare_metric_return_reversal`), and a frustrated $C_3$ frame cocycle verifying global frame non-existence. Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).
**Step 3 (Scan for Residual Coordinate Containers & Unindexed "Two Observers" Prose):**
> `AuthorityEffect: None`. Audit Fugu's Step 3 intrinsic Regge API and null-cone observer quarantine. Verify Regge return values remain invariant under arbitrary vertex renumbering and spatial rotations of any external embedding, and locate any remaining unindexed `"freely falling observer"` / `"total state"` claims in `7_paper_rewritten.md`. Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).

**Seq 8 Acceptance Criteria:** Core Lean `v4.33.0` theorems `observer_pairing_covariant_under_unitary` and `cech_h1_obstructs_global_frame` compile with `0` `sorryAx`; `domain/presheaf/` passes unitary frame-transport checks with `0` floats; `test_e2e_bianchi_returns_lorentz.py` (`exact_metric_returns`, `spin_lift_test`) and `test_e2e_gram_relative_kasner_wall.py` (`relative_extension`) surfaces pass without coordinate containers.

---

## Seq 9 — Null-Cone `O1`–`O3`: Nonlinear `(4.2d)` Representation, Clock Operator Domain & Transverse Focusing

**Covered Obligations:** `null_cone/` `O1`–`O3`, `X1`–`X2`, `P1`–`P2`, `P5`–`P5a` (`algebraic_quantization_of_gravity_from_the_null_cone/{6_review_for_the_authors.md,7_paper_rewritten.md,8_proofs.lean,7_paper_rewritten_checks.py}`).

### Seq 9 — Fugu Ultra V2 (`fugu-ultra-v2.0`) — Progressive Steps

**Step 1 (`O1`: Regulated Finite Representation of Nonlinear `(4.2d)–(4.2e)` & Pure-Extension Tracking):**
> `AuthorityEffect: None`. Target: `null_cone/7_paper_rewritten.md` (`H1`–`H5`, `O1`) and `8_proofs.lean`. Construct an explicit finite-dimensional or truncated lattice representation of the nonlinear shift algebra `(4.2d)–(4.2e)` over constrained BF phase-space variables, tracking observable expectation shifts $\Delta \langle E, \rho(\omega) \rangle_O$ across distinct pure-state extensions $\omega$ (fn. 20) and caustic-free covers $\mathscr{B}_\epsilon$. Include the 4-part Landau Gate (`INVARIANT`, `BOUNDARY`, `WITNESS`, `FALSIFIER`).
**Step 2 (`O2`: Occupation-Budgeted Clock Operator & Uniform `(L, K)` Resolvent Tail Bound):**
> `AuthorityEffect: None`. Target: `null_cone/8_proofs.lean:196-285` (`zero_point_angular_sum_diverges`, `two_cutoff_mode_cost_bounds`, `infinite_mean_finite_cutoff_mass`) and `7_paper_rewritten.md` (`X1`, `O2`). Introduce a positive occupation-penalty term $T_{\text{reg}} = \widehat{\bar{u}}_* + \mu \widehat{N}_{\text{occ}}$ replacing Footnote 18's heuristic `(5.16)`, formalizing in Core Lean `v4.33.0` (`uniform_lk_resolvent_tail_bound`) that finite total cost $k + l(l+1)/k + \mu n_{\text{occ}} \le B$ forces a uniform $(L, K)$ tail bound across all `(L, K)` rather than non-uniform `f_N(L) = N/(L+N)`. Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).
**Step 3 (`O3`: Joint `[P_clock, P_Q] != 0` Spectral Markov Bound & Boost-Cut Cycle Control):**
> `AuthorityEffect: None`. Target: `null_cone/8_proofs.lean:555-807` (`spectral_markov_rank_bound`, `weighted_cauchy_schwarz`) and `7_paper_rewritten.md` (`X2`, `O3`). Combine clock and transverse-focusing constraints into one positive operator $T_{\text{comb}} = \widehat{\bar{u}}_* + \alpha \widehat{Q}$ (`combined_pos_op_spectral_markov_bound`) and formalize `noncommuting_projector_gap` showing when `P_clock Q != Q P_clock` destroys idempotence of `P_clock P_Q` while `T_comb` preserves a spectral Markov rank bound without presupposing $\operatorname{Tr}(e^{-s}) < \infty$. Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).

### Seq 9 — OpenAI Astra 6.2 XHigh (`gpt-6.2-astra`) — Adversarial Steps

**Step 1 (Construct Pure-Extension $\omega_1 \neq \omega_2$ Counterexample & Caustic Breakdown):**
> `AuthorityEffect: None`. Audit Fugu's Step 1 `(4.2d)–(4.2e)` representation (`O1`). Supply two distinct pure extensions $\omega_1, \omega_2$ matching on the local subalgebra $\mathcal{A}(\mathscr{B}_\epsilon)$ that yield distinct observer pairings $\langle E, \rho(\omega_1) \rangle_O \neq \langle E, \rho(\omega_2) \rangle_O$ outside $\mathscr{B}_\epsilon$, and test cover-change covariance across caustic boundaries. Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).
**Step 2 (Test Footnote 18 Non-Uniform Regulator Trap Against `T_reg`):**
> `AuthorityEffect: None`. Attack Fugu's Step 2 `uniform_lk_resolvent_tail_bound` (`O2`). Verify `infinite_mean_finite_cutoff_mass` (`sumPow2Down N + 1 = 2^N`) and `f_N(L) = N/(L+N)` (`sup_N f_N = 1`) as negative controls that fail uniform `(L, K)` convergence when $\mu = 0$, confirming the occupation penalty $\mu > 0$ is necessary. Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).
**Step 3 (Exhibit Explicit Non-Commuting `2x2` `[P_clock, P_Q] != 0` Witness):**
> `AuthorityEffect: None`. Audit Fugu's Step 3 `combined_pos_op_spectral_markov_bound` and `noncommuting_projector_gap` (`O3`). Construct the exact integer/rational rank-1 projector counterexample (`8_checks.py:277-287` style) where `P Q != Q P` gives `(P Q)^2 != P Q`, and test that `T_comb = T_1 + alpha T_2` still obeys `spectral_markov_rank_bound` for exact rational inputs. Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).

**Seq 9 Acceptance Criteria:** Core Lean `v4.33.0` theorems `uniform_lk_resolvent_tail_bound`, `combined_pos_op_spectral_markov_bound`, and `noncommuting_projector_gap` compile cleanly inside `NullConeAudit` (`0` `sorryAx`); Python `Fraction` / `SymPy` checks confirm uniform `(L, K)` tail control for $\mu > 0$ and non-idempotence of `PQ` when `[P_clock, P_Q] != 0`.

---

## Seq 10 — Null-Cone `O4`–`O6`, Sen Saddle Pinning, Schur/Hadamard Extensions & Bundle Parity

**Covered Obligations:** `null_cone/` `O4`–`O6`, `T6`, `X3`–`X4`, `P7`, `OMC-GR-2026-11-27-15`, `OMC-GR-2026-11-27-16` (`gram_audit`), `algebraic_quantization_of_gravity_from_the_null_cone/{8_checks.py,7_paper_rewritten_checks.py,8_proofs.lean,2_dag.json,scripts/build_records.py,scripts/gram_audit.py}`.

### Seq 10 — Fugu Ultra V2 (`fugu-ultra-v2.0`) — Progressive Steps

**Step 1 (`O4` & `T6`: Explicit Trace-Class AdS `Z_beta < infinity` Hypothesis & Sen Pinning):**
> `AuthorityEffect: None`. Target: `null_cone/8_proofs.lean:140-151, 842-923` and `7_paper_rewritten.md` (`P3`, `T6`, `O4`). Replace the circular disjoint-cut `(5.44)` derivation of `Z_beta < infinity` with an explicit trace-class AdS Hamiltonian term `TraceClassAdS(H_AdS)` supplying `Q_0` finite-multiplicity ground states, and separate classical Schwarzschild saddle marginality `(5.66)` from operator constraint $\Theta_{(\ell)}|_S = 0$ at the Footnote 23 pinned ratio $x = \sqrt{257/347}$ (reconciling p.47's free $\ell(\mathscr{D})/r_h$ phrasing). Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).
**Step 2 (`O5`, `O6` & Schur: Baby-Universe Variance $\Delta_{\mathrm{BU}}$ & Linearized Smearing Kernel):**
> `AuthorityEffect: None`. Target: `null_cone/8_proofs.lean:943-1023` (`gram_orthogonal_residual_iff_in_span`, `gram_example_schur_witness`), `scripts/gram_audit.py` (plus F5 E2E surface `gram_audit.gram_residual`), and `GR002/GramSchurCompleteness.lean`. Formalize in Core Lean `v4.33.0`: (i) `schur_defect_monotone_under_bu_variance` showing $S_{\text{total}} = S_0 + \Delta_{\mathrm{BU}}$ strictly bounds dynamic disconnected variance $\Delta_{\mathrm{BU}} \succeq 0$; and (ii) `smearing_preserves_kernel_without_commuting` showing $S(\ker E^{(1)}) \subseteq \ker E^{(1)}$ (`O6`) is strictly weaker than $[E^{(1)}, S] = 0$ over finite `ExactRat.Q` matrices, paired with a discrete Hadamard subtraction Ward/Bianchi check. Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).
**Step 3 (Bundle Parity Closure: `8_checks.py`, `7_paper_rewritten_checks.py` & Fail-Closed `build_records.py`):**
> `AuthorityEffect: None`. Target: `null_cone/{8_checks.py,7_paper_rewritten_checks.py,2_dag.json,scripts/build_records.py,records/}` and `test_e2e_null_cone_bundle.py`. Specify exact implementations for the `8` missing split checks (`C7a..C13a`) in `8_checks.py` matching `2_dag.json` (`26` claims, reconciling `6` vs `12` selftest traps), evaluate the `P7` series closed form $1/(4\cosh^2(a/2)) = \sum_{n\ge 1}(-1)^{n-1} n e^{-n a}$ in `7_paper_rewritten_checks.py:139-143`, gate `build_records.py:83` on an actual verified `records/check_execution_receipt.json` (never unconditional `ReviewStatus.SUPPORTED`), and align `test_e2e_null_cone_bundle.py:184-191` with `3_paper.pdf` (no duplicate `sources/`). Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).

### Seq 10 — OpenAI Astra 6.2 XHigh (`gpt-6.2-astra`) — Adversarial Steps

**Step 1 (Verify Paired-Zero vs Negative-Subset Trap in `(5.44)` & Sen `x` Pinning Conflict):**
> `AuthorityEffect: None`. Audit Fugu's Step 1 (`O4`, `T6`). Verify `disjoint_cut_paired_zero_vs_neg_subset` (`8_proofs.lean:917`: paired `(+1/4, -1/4)` rows sum to `0` while negative subset diverges to `-N/4`), confirming `(5.44)` cannot establish `Z_beta < infinity` unconditionally, and verify p.47's free `l(D)/r_h` conflicts with `x^2 = 257/347` unless `O4`/`T6` terms are explicitly declared. Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).
**Step 2 (Exhibit Partial-Sample Schur Bias & Non-Commuting Kernel Preservation):**
> `AuthorityEffect: None`. Audit Fugu's Step 2 (`O5`, `O6`, `gram_audit.py`). Supply the `C^2 \otimes C^2` partial sample `P={|00>}, C={|11>}` (`7_paper_rewritten_checks.py:226-234`, giving `S=[[1]]` despite vanishing on the full 4-basis) and a non-commuting `3x3` operator pair `(E^{(1)}, S)` with `E^{(1)} S != S E^{(1)}` yet `S(ker E^{(1)}) <= ker E^{(1)}`, testing `gram_audit.py` on both PSD and indefinite counterexamples. Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).
**Step 3 (Verify All `35 + 1` Null-Cone Check Failures Become `0` Without Fake `SUPPORTED` Minting):**
> `AuthorityEffect: None`. Adversarially verify Fugu's Step 3 bundle parity specification. Run synthetic mutation traps (`C7a..C13a` missing/corrupted, `P7` sign flip, stale `8_checks.py` SHA-256, absent `check_execution_receipt.json`), requiring `build_records.py` to emit `STALE`/`UNREVIEWED` whenever receipts are missing or mismatched and `0` failures once `8_checks.py`, `7_paper_rewritten_checks.py`, and `records/` match on disk. Include the 4-part Landau Gate (INVARIANT, BOUNDARY, WITNESS, FALSIFIER).

**Seq 10 Acceptance Criteria:** Core Lean `v4.33.0` theorems `schur_defect_monotone_under_bu_variance` and `smearing_preserves_kernel_without_commuting` compile in `8_proofs.lean` (`0` `sorryAx`); `py -3.12 8_checks.py --selftest` and `py -3.12 7_paper_rewritten_checks.py` both exit `0`; `records/typed_claim_reviews.json` (`26` claims) and `records/claim_dag.json` match disk SHA-256 digests and fail closed when `check_execution_receipt.json` is absent or stale.
