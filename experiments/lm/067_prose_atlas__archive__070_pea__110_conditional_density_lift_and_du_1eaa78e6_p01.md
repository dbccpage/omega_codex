# prose bundle for atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/history

Part 1. Unique sources: 6.

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/history/previous_change_log.md`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/history/previous_change_log.md`
- sha256: `e1aaea0ac4994b164333d1487052f008557e174b3522aa323146a7cf46af584b`
- words: 1161
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/_support/history/previous_change_log.md`

```markdown
# Change Log: Conditional Density Lift and Dual-Witness Xi Functional (Paper 009)

All notable changes to this research package are documented in this file.

The format is based on Keep a Changelog, and this project adheres to Semantic Versioning.

## Repair record (2026-10-09)

- Mechanized the finite integer and rational content of C01–C05 in Lean 4 (`lean4/Xi.lean`) and in exact methods on the shipped Python classes. The square-root trace norm and the compactness argument for successive minimization remain classical readings in the monograph.
- Marked C06 as a negative boundary. It is a non-claim.
- Version 2.0.3 and publication date 2026-10-08 are unchanged.
- The proved rows name `weights_sum_to_one`, `weight_scale_cross`, `cauchy_gap_nonneg`, `dual_mass_at_least_one`, `forced_sign`, `zero_mass_convention`, and the four admissibility gates.
- C03 names `test_proved_finite_integer_and_rational_claims`, which calls `integer_cauchy_gap`.

## [2.0.3] - 2026-10-08

### Fixed
- **LP Solver Integration and Certification Boundary:** Replaced unverified labeling of near-exact LP results with `certify_canonical_primal_dual_pair`, explicitly verifying primal feasibility ($\|r_{\text{primal}}\|_\infty / \text{scale} \le 10^{-6}$), dual feasibility ($\|B^T \phi^*\|_\infty \le 10^{-6}$, $\|\phi^*\|_\infty \le 1 + 10^{-6}$), and certified duality gap ($|P - D| \le \text{tol}_{\text{abs}} + \text{tol}_{\text{rel}} \max(P, D)$). Added test verifying that tolerance-level defects ($5\times 10^{-8}$ defect on oriented triangle) are flagged as numerically uncertain rather than erroneously labeled canonical when primal and dual objectives diverge.
- **Safe Finite-Input Normalization:** Scaled inputs by maximum absolute coordinate before summing in `ConditionalDensityLift.lift`, preventing float64 overflow on large inputs (e.g. `lift([1e308, 1e308])`). Added strict input rejection for nonfinite (`NaN`, `Inf`) and empty vectors. Added explicit unit 2-norm and positive finite mass validations in `DensityLift.__post_init__`.
- **Zero-Obstruction Certificate Separation:** Separated verified zero obstructions from caller assertions by introducing `ZeroObstructionCertificate` requiring an explicit boundary certificate $B \alpha = \omega$ with checked residual $\|B \alpha - \omega\|_\infty \le \text{tol}$. Replaced caller parameter `certified_zero` with `zero_certificate: ZeroObstructionCertificate | None` and explicit `unverified_override: bool = False`, strictly enforcing the paper's $\Xi = 0.0$ operational convention.
- **Evaluator State Validation:** Added explicit pre-validation of all state diagnostics (checking finite, non-negative, and $\Xi \le 1.0$) and thresholds ($r_{\max} > 0$, $\epsilon \ge 0$) in `GuardedEvaluator.is_admissible_transition` before branching, immediately rejecting invalid candidates such as `(0, NaN, NaN, NaN)`.
- **Licensing and Metadata Harmonization:** Included full legal text for Creative Commons Attribution 4.0 International (`LICENSE`) and MIT License (`LICENSE-CODE`). Reconciled `zenodo_metadata.json` code license to "MIT".

## [2.0.2] - 2026-10-08

### Fixed
- **Domain Inequality in Definition 4.1:** Replaced false domain comparison $\|\varphi^*\|_1 \ge \Phi_1$ with exact bound $\|\varphi^*\|_1 \ge 1 > 0$, proved via $\|\varphi^*\|_\infty = 1$ under LP strong duality ($\Phi_1 = \langle \varphi^*, h^* \rangle \le \|\varphi^*\|_\infty \|h^*\|_1 = \|\varphi^*\|_\infty \Phi_1 \implies \|\varphi^*\|_1 \ge \|\varphi^*\|_\infty = 1 > 0$).
- **Strict Non-Increase Fences in Evaluator:** Corrected `GuardedEvaluator.is_admissible_transition` and Monograph §5 to enforce literal non-increase: candidate transitions with $\Phi_1(S') > \Phi_1(S)$ or $\Gamma_2(S') > \Gamma_2(S)$ on tie-break are strictly rejected, preventing sub-epsilon creep ($\Phi_1(S') = \Phi_1(S) + 5 \cdot 10^{-10}$) from being accepted on favorable $\Xi$.
- **Zero-Obstruction Threshold Erasure & Uncertainty Handling:** Updated `ConditionalDensityLift.compute_xi` so that small positive obstructions are not falsely collapsed to $\Xi = 0$. Required exact zero cochain (`mass == 0.0`) or explicit `certified_zero=True` to invoke the operational zero-obstruction convention. Defaulted `tolerance=0.0` in `lift` and `compute_xi` to preserve scale invariance down to IEEE 754 underflow limits. Explicit positive tolerances without zero certification raise `ValueError` to treat numerical uncertainty as an explicit condition.
- **LP Integration Relative Scaling:** Updated `solve_canonical_primal_dual_pair` in `test_lp_solver_integration.py` with relative scale normalization ($\|\omega\|_\infty$), ensuring well-conditioned LP solutions and preserving scale invariance for small positive scalings (e.g. $\omega = (0, 0, 10^{-13})$ on oriented triangle yields $\Phi_1 = 10^{-13}$ and $\Xi = \sqrt{2/3}$) while distinguishing exact coboundaries.

### Changed
- **Claim Ledger Disambiguation:** Restructured `conditional_density_lift_and_dual_witness_xi_functional_claim_ledger.md` to cleanly separate exact analytical propositions from float64 implementation checks across all claims (C01–C06).
- **Test Suite Enhancements:** Added test cases in `code/tests/test_conditional_density_lift.py` and `code/tests/test_lp_solver_integration.py` covering sub-epsilon creep rejection, small positive obstruction preservation ($\Xi = \sqrt{2/3}$ on triangle with $h^* = (0, 0, 10^{-13})$), scale invariance across small positive scalings, and explicit numerical uncertainty exceptions.
- Synchronized version 2.0.2 across monograph, claim ledger, README, metadata, pyproject.toml, and descriptions.

## [2.0.1] - 2026-10-07

### Added
- Explicit zero-obstruction domain specification in Definition 4.1 and `compute_xi`: for unobstructed classes ($\Phi_1 = 0$), density lift is undefined and $\Xi = 0.0$ by declared operational convention.
- Canonical representative selection in Section 3 via successive coordinate minimization over compact optimal faces $\mathcal{H}^*$ and $\mathcal{W}^*$ relative to declared edge ordering $e_1 < \dots < e_m$, addressing non-attainment failure of support-first lexicographic ordering.
- Analytical optimal-pair bounds in Proposition 4.2: proved $\Xi \le \sqrt{1 - 1/\|\varphi^*\|_1} \le \sqrt{1 - 1/m} < 1$, precluding orthogonality ($\Xi = 1$) for optimal pairs; characterized exact zero-distance condition $\Xi = 0$ as requiring magnitude uniformity across matching support in addition to sign agreement.
- Unit test `test_zero_obstruction_domain_and_convention` verifying $\Phi_1 = 0$ handling.
- Unit test `test_optimal_pair_bounds_and_strictly_sub_unitary` verifying strictly sub-unitary optimal-pair bounds and the cyclic triangle magnitude-non-uniformity example ($\Xi \approx 0.16910198 > 0$).
- Unit tests validating full tiered priority admission policy and tolerance gating in `GuardedEvaluator`.
- End-to-end integration test suite `code/tests/test_lp_solver_integration.py` pairing an external LP solver (successive coordinate minimization) with `compute_xi` across non-trivial connected cycle topologies (Figure-Eight, Theta, Dumbbell, Complete $K_4$, and disjoint triangles).

### Changed
- Aligned Section 5 prose and `GuardedEvaluator` implementation to tiered priority admission with threshold gating ($\Phi_1 \to \Gamma_2 \to (R_{cl} \text{ gate}, \Xi \text{ tie-breaker})$), explicitly documenting that $R_{cl} \le R_{\max}$ gates candidate admission at the $\Xi$ stage rather than forming a 4-coordinate lexicographical ordering.
- State vector canonicalization in `DensityLift` (float64, contiguous, read-only, +0.0) with exact-type equality and byte-level hash.
- Corrected representation terminology: replaced "mass-preserving embedding" with normalized square-root map into rank-1 density matrices that preserves normalized absolute coordinate weights and real amplitudes without independent phases; noted total mass and common global sign are discarded.
- Purged institutional and sovereign vocabulary ("sovereign", "foundational doctrine", "supremacy", "authority notice") across manuscript, docstrings, ledger, descriptions, and metadata.
- Updated Claim Ledger C04, C05, and C06: distinguished prose proofs from numerical tests, replaced unattainable optimal-pair endpoint claim, and clarified `verify_deposit.py` structural checks.
- Synchronized release version 2.0.1 across monograph, claim ledger, README, metadata, pyproject.toml, and descriptions.
- `verify_deposit.py` aligned with paper template; `tools/rebuild_release.py` registers `deposit_paths` in `sys.modules`.

## [2.0.0] - 2026-10-07

### Added
- Standardized academic research package layout conforming to local-first verification standards.
- Reference implementation `code/mod_conditional_density_lift_core.py` modeling the conditional density lift, pure-state trace distance, and secondary $\Xi$ tie-breaker in NumPy float64 floating-point arithmetic.
- Unit test suite `code/tests/test_conditional_density_lift.py` validating unit trace, scale invariance, pure-state trace distance, $\Xi$ boundary conditions, and evaluator subordination.
- Comprehensive 8-section Unicode documentation standard `docs/descriptions.md`.
- Formatted bibliography in `docs/references.md`.
- Automated manifest generator `scripts/regen_sha256sums.py`, release builder `tools/rebuild_release.py`, and fail-closed deposit verifier `verify_deposit.py`.

### Changed
- Promoted manuscript to publication-grade monograph `conditional_density_lift_and_dual_witness_xi_functional_monograph.md`.
- Harmonized title with Zenodo record 20192297 (*Conditional Density Lift and Dual-Witness Xi Functional*).
- Purged internal house acronyms and promotional vocabulary.
- Enforced strict claim hygiene (`RULE[user_global]`).

## [1.0.0] - 2026-06-09

### Added
- Initial pre-print extraction of density lift and $\Xi$ tie-breaking functional.


```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/history/previous_claim_ledger.md`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/history/previous_claim_ledger.md`
- sha256: `0d1e2f6bcf79e7ca4c18d1fee67c41f4280b28c1d44fe6ca31fc888cb1d4556a`
- words: 852
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/_support/history/previous_claim_ledger.md`

```markdown
# Claim Ledger: Conditional Density Lift and Dual-Witness Xi Functional (Paper 009)

**Package:** `009_conditional_density_lift_and_dual_witness_xi_functional`  
**Monograph:** `conditional_density_lift_and_dual_witness_xi_functional_monograph.md`  
**Version:** 2.0.3  
**Date:** 2026-10-08  

| Claim ID | Formal Claim | Status | Exact Analytical Proposition | Float64 Implementation Verification | Scope Fence & Boundary Conditions |
|---|---|---|---|---|---|
| C01 | For a nonzero integer cochain, the rational weights $|v_e|/\sum_e|v_e|$ sum to 1. This is the normalized-coordinate identity behind unit trace. This deposit does not construct the operator $\rho$ in Lean. The integer identity is `weights_sum_to_one`. | `[PROVED]` | Proved in Monograph §2 (Proposition 2.1). For any cochain with $\|v\|_1 > 0$, normalized coordinate weights $\psi(v)_e^2 = |v_e| / \|v\|_1$ sum identically to 1. Idempotence $\rho^2 = \rho$ and positive semi-definiteness hold identically for outer products of real unit vectors. | Tested in `test_density_lift_properties`, `test_finite_input_normalization_safe_large_coordinates`, and `test_density_lift_validation_in_post_init`. Verifies unit trace $\operatorname{Tr}(\rho) = 1.0 \pm 10^{-9}$, unit 2-norm $\|\psi\|_2 = 1.0 \pm 10^{-9}$, positive finite mass, and overflow-safe normalization for inputs up to float64 limits (e.g. `[1e308, 1e308]`). Nonfinite (`NaN`, `Inf`) and empty vectors raise `ValueError`. | Defined strictly for non-zero cochains $\|v\|_1 > 0$. Discards total cochain mass $M(v)$ and common global sign. |
| C02 | For an integer scalar $c \ge 0$, $(c|x|)\sum|v| = |x|\sum|c\cdot v|$. The rational weights of $c\cdot v$ and $v$ agree when $c>0$ and $v$ is nonzero. The displayed cross identity is `weight_scale_cross`. | `[PROVED]` | Proved in Monograph §2 (Proposition 2.1). For any real $c > 0$, $M(c \cdot v) = c M(v)$, so $\psi(c \cdot v)_e = \operatorname{sgn}(c v_e)\sqrt{c|v_e| / (c M(v))} = \psi(v)_e$, and $\rho(c \cdot v) = \rho(v)$ algebraically. | Tested in `test_density_lift_scale_invariance`, `test_small_positive_obstruction_and_numerical_uncertainty`, and `test_small_positive_scaling_preserves_scale_invariance_in_lp` across scalings $c \in [10^{-15}, 10^3]$ down to IEEE 754 underflow limits. | Holds strictly for positive scalars $c > 0$. In float64 arithmetic, limited by floating-point underflow ($M(v) > 0$). |
| C03 | For equal-length integer vectors, $(\sum a_i^2)(\sum b_i^2)-(\sum a_i b_i)^2 \ge 0$. The formula $\sqrt{1-F^2}$ is the classical square root of the normalized gap. This deposit does not construct that real square root in Lean. The integer gap is `cauchy_gap_nonneg`. | `[PROVED]` | Proved in Monograph §4 (Proposition 4.1). Non-zero eigenvalues of $\rho_1 - \rho_2$ are $\pm \sqrt{1 - \lvert\langle\psi_1\mid\psi_2\rangle\rvert^2}$; trace norm is the sum of singular values. | Pytest `test_proved_finite_integer_and_rational_claims` calls `integer_cauchy_gap`. `test_trace_distance_formula` checks the floating-point trace distance on orthogonal states ($D = 1.0$), identical states ($D = 0.0$), and generic vectors within `rel_tol=1e-9`. Overlap squared clamped to $[0, 1]$ against rounding. | Valid strictly for rank-1 pure-state projectors; does not generalize to mixed states without full spectral decomposition. |
| C04 | If an integer dual lies in the unit infinity ball and the slack $\sum(|h_e|-\varphi_e h_e)$ vanishes on a positive-mass primal, then $\|\varphi\|_1 \ge 1$ and $\varphi$ matches $\operatorname{sgn}(h)$ on the support of $h$. Zero primal mass uses the declared value 0. The bound $\Xi\le\sqrt{1-1/\|\varphi\|_1}<1$ is the monograph's classical reading of that sign agreement and is not a real-square-root theorem in this deposit. The integer bound and sign match are `dual_mass_at_least_one`, `forced_sign`, and `zero_mass_convention`. | `[PROVED]` | Proved in Monograph §4 (Definition 4.1, Proposition 4.2). Strong duality forces $\|\varphi^*\|_\infty = 1 \implies \|\varphi^*\|_1 \ge 1 > 0$. Overlap $\langle\psi(h^*), \psi(\varphi^*)\rangle \ge 1/\sqrt{\|\varphi^*\|_1} \ge 1/\sqrt{m} > 0$. $\Xi = 0$ requires matching signs, matching support, and uniform coordinate magnitude across support. | Tested in `test_optimal_pair_bounds_and_strictly_sub_unitary`, `test_zero_obstruction_domain_and_certificate_separation`, `test_near_exact_lp_uncertainty_and_certification_boundary`, and integration suite `test_lp_solver_integration.py`. Small positive obstructions are preserved. Uncertified zero assertions are rejected; `ZeroObstructionCertificate` checks $\|B\alpha - \omega\|_\infty \le \text{tol}$. LP solver output requires `certify_canonical_primal_dual_pair` checking primal feasibility, dual feasibility, and certified duality gap; tolerance-level defects (e.g. $5\times 10^{-8}$ on oriented triangle) raise `ValueError` for numerical uncertainty. | $\Xi < 1$ requires canonical optimality of both primal and dual representatives; $\Phi_1 = 0$ is a declared operational convention requiring verified certificate or explicit unverified override. |
| C05 | On exact rational diagnostics, a larger $\Phi_1$ is rejected, a tied $\Phi_1$ with a larger $\Gamma_2$ is rejected, a double tie with $R_{cl}>R_{\max}$ is rejected, and a decrease of $\Phi_1$ by more than $\epsilon$ is accepted. The four gates are `primary_increase_rejects`, `secondary_increase_rejects`, `guardrail_rejects`, and `primary_decrease_accepts`. | `[PROVED]` | Specified in Monograph §5. Under no circumstances may favorable $\Xi$ accept increased $\Phi_1$; candidates with $\Phi_1(S') > \Phi_1(S)$ are strictly rejected. Candidates with $\Gamma_2(S') > \Gamma_2(S)$ when $\Phi_1$ is tied are strictly rejected. Feasibility gate $R_{cl} \le R_{\max}$ is strictly checked prior to $\Xi$ tie-break. Evaluator pre-validates state diagnostics (finite, non-negative, $\Xi \le 1.0$) and thresholds ($r_{\max} > 0$, $\epsilon \ge 0$) before branching. | Tested in `test_evaluator_subordination`, `test_evaluator_tie_breaking_on_competing_proposals`, and `test_evaluator_subordination_and_invalid_state_rejection`. Verifies sub-epsilon increases are rejected and invalid candidate states (e.g. `(0, NaN, NaN, NaN)`) raise `ValueError` immediately before branching. | Gated priority policy, not a 4-coordinate lexicographical minimization. $R_{cl}$ is an admissibility gate at the tie-break stage, not an objective to minimize. All diagnostic coordinates must be valid. |
| C06 | Non-claim fence: The density lift carries no assertion of physical quantum emergence, Hilbert space ontology, or Born rule derivation. | `[NEGATIVE BOUNDARY]` | Declarative specification in Monograph §6; audited for document presence and non-emptiness by `verify_deposit.py`. | Audited by `verify_deposit.py` structural checks. | Representation quarantine. |


```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/history/previous_code_init.py.txt`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/history/previous_code_init.py.txt`
- sha256: `e41ef5531c7c09f9813660c825feae6ac040f0cd7a89a8562bd44b598d680c01`
- words: 7
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/_support/history/previous_code_init.py.txt`

```text
"""Conditional density lift and Xi functional core."""

```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/history/previous_manuscript.md`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/history/previous_manuscript.md`
- sha256: `9e7cdb8b2d4af5bac5be536346868592cc9eb47f355c4d756d06f2eb9273a19f`
- words: 2505
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/_support/history/previous_manuscript.md`

```markdown
# Conditional Density Lift and Dual-Witness Xi Functional

**Monograph Series:** Monograph 009 (Finite Obstruction Calculus Program)  
**Author:** Jeremy H. Carroll  
**Date:** 2026-10-08  
**Version:** 2.0.3  
**License:** Creative Commons Attribution 4.0 International (CC-BY-4.0)  
**Status:** RELEASED  
**DOI:** 10.5281/zenodo.20192297  

---

## Abstract

This paper defines a secondary diagnostic functional, $\Xi$, for an $\ell^1$-primary finite obstruction framework. The construction begins with the quotient obstruction magnitude $\Phi_1$, inherited from the finite cochain complex $C^0(P) \to C^1(P)$, and introduces a conditional $\ell^1$-to-density lift using a normalized square-root map that preserves normalized absolute coordinate weights and real amplitudes without independent phases. The real vector retains coordinate signs, while the rank-1 density operator discards total cochain mass and the common global sign. For obstructed classes ($\Phi_1 > 0$), canonical primal and dual representatives are selected via successive coordinate minimization on the compact optimal face relative to a declared edge ordering. $\Xi$ is then defined as the trace-norm distance between the density of the selected primal residual $h_1^*$ and the density of the optimal dual witness $\phi^*$. On unobstructed classes ($\Phi_1 = 0$), the lift is undefined and $\Xi = 0$ by declared convention. For any genuine optimal primal-dual pair with $\Phi_1 > 0$, linear programming complementary slackness forces $\Xi \le \sqrt{1 - 1/\|\varphi^*\|_1} \le \sqrt{1 - 1/m} < 1$, precluding orthogonality ($\Xi = 1$), while $\Xi = 0$ requires magnitude uniformity across the common support in addition to sign agreement. The evaluator integrates $\Xi$ via a tiered priority admission policy with threshold gating: $\Xi$ is evaluated only when $\Phi_1$ and $\Gamma_2$ are tied within tolerance, subject to the boundary guardrail $R_{cl} \le R_{\max}$.

---

## 1. Introduction and Architectural Motivation

In discrete constraint systems and combinatorial optimization, error detection typically terminates in scalar norms or boundary residual metrics. Earlier work in this programme established the quotient obstruction magnitude $\Phi_1([\omega_1]) = \min_{\alpha} \|\omega_1 - d_0 \alpha\|_1$ as the primary quotient norm of unsolvable cycle defects. However, when evaluating competing operator proposals or parameter adjustments, multiple candidate configurations frequently produce identical primary obstruction signatures $(\Phi_1, \Gamma_2)$, where $\Gamma_2$ denotes an externally supplied secondary curvature / closure residual diagnostic from the cochain complex.

Relying solely on $\Phi_1$ leaves an optimization or repair policy blind to finer geometric distinctions among candidate solutions having equal quotient norm. To address this degeneracy without corrupting primary quotient properties, this paper introduces the **Conditional Density Lift** and the secondary **Dual-Witness $\Xi$ Functional**, alongside an externally supplied boundary ratio diagnostic $R_{cl}$ evaluated against a threshold $R_{\max}$.

``​`
                +-----------------------------------------+
                |   Combinatorial Cochain Space C^1(P)    |
                +-----------------------------------------+
                     |                               |
        Primal Residual h*                     Dual Witness phi*
        ||h*||_1 = Phi_1 > 0                   ||phi*||_inf <= 1, div=0
                     |                               |
                     v                               v
             +---------------+               +---------------+
             |  Density Lift |               |  Density Lift |
             |   rho(h*)     |               |   rho(phi*)   |
             +---------------+               +---------------+
                     \                               /
                      \                             /
                       v                           v
                +-----------------------------------------+
                |        Trace Distance Diagnostic        |
                |  Xi = Tr|rho(h*) - rho(phi*)| / 2      |
                |       (Secondary Tie-Breaker)          |
                +-----------------------------------------+
``​`

### The Architectural Subordination Principle
The architectural principle governing this construction is strict subordination:
$$\boxed{\text{The primary quotient norm } \Phi_1 \text{ is primary. The secondary statistic } \Xi \text{ is strictly secondary.}}$$
Under no circumstances may a favorable $\Xi$ value accept a proposal that increases $\Phi_1$, nor may $\Xi$ be applied when the boundary closure guardrail ($R_{cl} \le R_{\max}$) is violated.

---

## 2. The Conditional $\ell^1$-to-Density Lift

Let $P = (V, E)$ be a finite carrier graph with edge coordinate space $C^1(P) \cong \mathbb{R}^E$ of dimension $m = |E|$. For any non-zero vector $v \in C^1(P)$, let its total $\ell^1$ mass be:
$$M(v) = \|v\|_1 = \sum_{e \in E} |v_e| > 0.$$

### Definition 2.1 (Pure-State Density Lift)
For a non-zero cochain $v \in C^1(P)$, the conditional state vector $\psi(v) \in \mathbb{R}^E$ is defined coordinate-wise by:
$$\psi(v)_e = \operatorname{sgn}(v_e) \sqrt{\frac{|v_e|}{M(v)}},$$
where $\operatorname{sgn}(x) = 1$ for $x \ge 0$ and $-1$ for $x < 0$. The associated rank-1 density operator $\rho(v)$ is given by the outer product:
$$\rho(v) = |\psi(v)\rangle \langle \psi(v)| \in \mathcal{S}(\mathcal{H}_E),$$
where $\mathcal{H}_E \cong \mathbb{R}^m$.

### Proposition 2.1 (Properties of the Density Lift)

**Deposit status.** Lean formally mechanizes that the rational absolute weights of a nonzero integer cochain sum to 1, and that nonnegative integer scaling and global sign leave the cleared weight identity unchanged. The rank-1 operator is not constructed in Lean.
1. **Normalized Coordinate Weights and Unit Trace:**
   $$\operatorname{Tr}(\rho(v)) = \langle \psi(v) | \psi(v) \rangle = \sum_{e \in E} \frac{|v_e|}{M(v)} = 1, \quad \psi(v)_e^2 = \frac{|v_e|}{M(v)}.$$
   The map preserves normalized absolute coordinate weights; total cochain mass $M(v)$ is discarded in the projection $\rho(v)$.
2. **Positive Semi-Definiteness and Purity:** $\rho(v) \ge 0$ and $\rho(v)^2 = \rho(v)$ (rank-1 pure state).
3. **Scale Invariance:** For any scalar $c > 0$,
   $$M(c \cdot v) = c \cdot M(v), \quad \psi(c \cdot v) = \psi(v), \quad \rho(c \cdot v) = \rho(v).$$
4. **Coordinate Signs and Global Sign Loss:** The real state vector $\psi(v)$ preserves the coordinate signs $\operatorname{sgn}(v_e)$ of $v$. The density matrix $\rho(v) = \rho(-v)$ is invariant under global sign negation, discarding the common global sign.
5. **Real Amplitudes:** $\psi(v)$ consists of real amplitudes with no independently chosen phases.

---

## 3. Primal-Dual Representative Selection

To define a deterministic functional, non-uniqueness in the optimal primal and dual sets must be resolved.
Let $[\omega_1] \in Q^1 = C^1 / \operatorname{im}(d_0)$ be the quotient class, with quotient norm $\Phi_1([\omega_1]) = \min_{h \in [\omega_1]} \|h\|_1$.

1. **Optimal Primal Residual Set:**
   $$\mathcal{H}^*([\omega_1]) = \arg\min_{h \in [\omega_1]} \|h\|_1 = \left\{ h \in [\omega_1] : \|h\|_1 = \Phi_1([\omega_1]) \right\}.$$
2. **Optimal Dual Witness Set:**
   $$\mathcal{W}^*([\omega_1]) = \left\{ \varphi \in C^1(P) : \|\varphi\|_\infty \le 1, \; d_0^* \varphi = 0, \; \langle \varphi, \omega_1 \rangle = \Phi_1([\omega_1]) \right\}.$$

### Failure of Support-First Lexicographic Selection
A naive rule that sorts non-zero supports and then minimizes coordinates within the minimal support stratum can fail to attain a minimum. Consider two disjoint cyclically oriented triangles on edges $1, 2, 3$ and $4, 5, 6$, with cochain $\omega = (1, 0, 0, 1, 0, 0)$. The optimal primal residual set is:
$$\mathcal{H}^* = \{ h \ge 0 : h_1 + h_2 + h_3 = 1, \; h_4 + h_5 + h_6 = 1 \},$$
with quotient norm $\Phi_1 = 2$, certified by dual circulation $\varphi = (1, 1, 1, 1, 1, 1)$.
Under standard lexicographic ordering of sorted support index lists, the minimal candidate support is $(1, 2, 3, 4)$. On that support, the family
$$h(t) = \left( t, \; \frac{1-t}{2}, \; \frac{1-t}{2}, \; 1, \; 0, \; 0 \right), \quad 0 < t < 1,$$
has an infimum first coordinate $t \to 0$, but the infimum is not attained on that support stratum because at $t = 0$ the support drops to $(2, 3, 4)$. Hence support-first selection does not define a valid minimizer.

### Canonical Successive Coordinate Minimization

**Deposit status.** Existence of the successive minimizer is a classical compactness argument. This deposit does not mechanize that argument.
To ensure existence and uniqueness, fix an arbitrary but declared total ordering on the edges: $e_1 < e_2 < \dots < e_m$.
The set $\mathcal{H}^*([\omega_1])$ is non-empty, closed, and bounded (compact) in $\mathbb{R}^E$, as the intersection of an affine subspace with an $\ell^1$-ball. Define the sequence of nested sets:
$$K_0 = \mathcal{H}^*([\omega_1]), \quad K_k = \arg\min_{h \in K_{k-1}} h_{e_k} \quad (k = 1, \dots, m).$$
Since each coordinate projection $h \mapsto h_{e_k}$ is continuous and each $K_{k-1}$ is non-empty and compact, the Weierstrass extreme value theorem ensures under the declared assumptions that each minimum is attained, so each $K_k$ is non-empty and compact. For any $u, v \in K_m$, $u_{e_k} = v_{e_k}$ for all $k \in \{1, \dots, m\}$, so $K_m = \{ h^* \}$ is a unique singleton.

Similarly, the optimal dual witness set $\mathcal{W}^*([\omega_1])$ is non-empty, closed, and bounded (compact) in $\mathbb{R}^E$. Define:
$$L_0 = \mathcal{W}^*([\omega_1]), \quad L_k = \arg\min_{\varphi \in L_{k-1}} \varphi_{e_k} \quad (k = 1, \dots, m).$$
By identical compactness and continuity arguments, $L_m = \{ \varphi^* \}$ is a unique singleton.

The resulting vectors $h^*$ and $\varphi^*$ are canonical relative to the declared edge ordering. The reference implementation takes externally supplied vectors (for example, from an upstream linear programming solver implementing this selector) and evaluates the functional on those inputs.

---

## 4. The $\Xi$ Diagnostic Functional

### Definition 4.1 (Domain of $\Xi$ and Zero-Obstruction Convention)
1. **Obstructed Domain ($\Phi_1([\omega_1]) > 0$):**
   When $\Phi_1([\omega_1]) > 0$, the canonical primal residual satisfies $\|h^*\|_1 = \Phi_1 > 0$ and the canonical dual witness satisfies $\|\varphi^*\|_1 \ge 1 > 0$. The lower bound $\|\varphi^*\|_1 \ge 1$ holds because linear programming strong duality gives $\Phi_1 = \langle \varphi^*, h^* \rangle \le \|\varphi^*\|_\infty \|h^*\|_1 = \|\varphi^*\|_\infty \Phi_1$, forcing $\|\varphi^*\|_\infty = 1$, and therefore $\|\varphi^*\|_1 \ge \|\varphi^*\|_\infty = 1 > 0$. The density lifts $\rho(h^*)$ and $\rho(\varphi^*)$ are well-defined, and $\Xi$ is given by the normalized trace distance:
   $$\Xi([\omega_1]) = \frac{1}{2} \operatorname{Tr}\left| \rho(h^*) - \rho(\varphi^*) \right|.$$
2. **Zero-Obstruction Convention ($\Phi_1([\omega_1]) = 0$):**
   When $\Phi_1([\omega_1]) = 0$ (including exact cochains and all cochains on trees), every minimizing residual is $h^* = 0$, having zero mass, so $\rho(h^*)$ is undefined. By declared operational convention:
   $$\Xi([\omega_1]) = 0 \quad \text{when } \Phi_1([\omega_1]) = 0.$$
   This declared convention reflects the complete absence of residual defect distortion and is an operational definition, not an evaluation of the trace distance formula. The convention applies strictly to unobstructed cochains ($\Phi_1 = 0$); any positive obstruction ($\Phi_1 > 0$), regardless of its scale, has non-zero mass and evaluates under the density lift without threshold erasure.

### Proposition 4.1 (Generic Pure-State Trace Distance Formula)

**Deposit status.** Lean formally mechanizes the integer Cauchy gap $(\sum a_i^2)(\sum b_i^2)-(\sum a_i b_i)^2 \ge 0$. The square-root trace-distance formula is the classical name of the normalized gap.
For normalized pure-state vectors $\psi_1, \psi_2 \in \mathbb{R}^m$ and their projectors $\rho_1 = |\psi_1\rangle\langle\psi_1|$ and $\rho_2 = |\psi_2\rangle\langle\psi_2|$, the trace distance is:
$$D(\rho_1, \rho_2) = \frac{1}{2}\operatorname{Tr}|\rho_1 - \rho_2| = \sqrt{1 - |\langle \psi_1 | \psi_2 \rangle|^2}.$$
For arbitrary pure states, $0 \le D \le 1$, with $D = 0$ if and only if $\psi_1 = \pm \psi_2$, and $D = 1$ if and only if $\langle \psi_1 | \psi_2 \rangle = 0$.

### Proof
Let $F = |\langle \psi_1 | \psi_2 \rangle| \in [0, 1]$. The non-zero eigenvalues of $\rho_1 - \rho_2$ are $\pm \sqrt{1 - F^2}$. Summing their absolute values gives $\operatorname{Tr}|\rho_1 - \rho_2| = 2\sqrt{1 - F^2}$, so $\frac{1}{2}\operatorname{Tr}|\rho_1 - \rho_2| = \sqrt{1 - F^2}$. $\blacksquare$

### Proposition 4.2 (Optimal Primal-Dual Pair Bounds and Equality Conditions)

**Deposit status.** Lean formally mechanizes that a unit-infinity integer dual with vanishing slack on a positive-mass primal has dual mass at least 1 and matches the primal signs. Zero primal mass uses the declared value 0. The square-root upper bound is not constructed in Lean.
Let $\Phi_1([\omega_1]) > 0$, and let $(h^*, \varphi^*)$ be any optimal primal-dual pair.
1. **Strictly Sub-Unitary Bound ($\Xi < 1$):**
   By linear programming strong duality, $\langle \varphi^*, h^* \rangle = \Phi_1 = \|h^*\|_1$. Because $\|\varphi^*\|_\infty \le 1$, Hölder's inequality holds with equality only if $\varphi^*_e = \operatorname{sgn}(h^*_e)$ and $|\varphi^*_e| = 1$ whenever $h^*_e \ne 0$.
   In particular, $\operatorname{supp}(h^*) \subseteq \operatorname{supp}(\varphi^*)$.
   The state overlap satisfies:
   $$\langle \psi(h^*), \psi(\varphi^*) \rangle = \frac{\sum_{e \in \operatorname{supp}(h^*)} \sqrt{|h^*_e|}}{\sqrt{\Phi_1 \|\varphi^*\|_1}} \ge \frac{\sqrt{\Phi_1}}{\sqrt{\Phi_1 \|\varphi^*\|_1}} = \frac{1}{\sqrt{\|\varphi^*\|_1}} \ge \frac{1}{\sqrt{m}} > 0.$$
   Consequently, $\Xi$ satisfies the strict bound:
   $$\Xi(h^*, \varphi^*) \le \sqrt{1 - \frac{1}{\|\varphi^*\|_1}} \le \sqrt{1 - \frac{1}{m}} < 1.$$
   The orthogonality boundary $\Xi = 1$ is never attained for an optimal primal-dual pair.
2. **Zero-Distance Condition ($\Xi = 0$):**
   $\Xi(h^*, \varphi^*) = 0$ if and only if $\psi(h^*) = \psi(\varphi^*)$.
   This holds if and only if:
   - $\operatorname{supp}(h^*) = \operatorname{supp}(\varphi^*)$ and $\operatorname{sgn}(h^*_e) = \operatorname{sgn}(\varphi^*_e)$ for all $e \in \operatorname{supp}(h^*)$; AND
   - $h^*$ has uniform coordinate magnitude across its support: $|h^*_e| = \Phi_1 / \|\varphi^*\|_1$ for all $e \in \operatorname{supp}(h^*)$.
   Matching support and signs alone is insufficient: for example, on a cyclic triangle with $h^* = (2, 1, 1)$ and $\varphi^* = (1, 1, 1)$, $\Phi_1 = 4$ and $\|\varphi^*\|_1 = 3$, giving overlap $(1 + \sqrt{2})/\sqrt{6} \approx 0.98559856$ and $\Xi \approx 0.16910198 > 0$.

---

## 5. Subordination and Evaluator Integration

**Deposit status.** Lean formally mechanizes the exact rational admission fences: a larger primary coordinate is rejected, a tied primary with a larger secondary coordinate is rejected, a double tie that breaks the guardrail is rejected, and a sufficient primary decrease is accepted.

The guarded evaluator implements a tiered priority admission policy with threshold gating and strict non-increase fences:

$$\text{State Diagnostic: } S = (\Phi_1(S), \; \Gamma_2(S), \; R_{cl}(S), \; \Xi(S)).$$

Here, $\Phi_1$ is the primary quotient norm, $\Gamma_2$ is the secondary curvature diagnostic, $R_{cl}$ is the boundary ratio diagnostic, and $\Xi$ is the tertiary tie-breaker. The policy operates with a declared numerical resolution $\epsilon = 10^{-9}$ for registering meaningful decreases, while enforcing literal non-increase on primary and secondary metrics.

A candidate transition $S \to S'$ is admitted if and only if:
1. **Primary Improvement:** $\Phi_1(S') < \Phi_1(S) - \epsilon$; OR
2. **Secondary Improvement:** $\Phi_1(S) - \epsilon \le \Phi_1(S') \le \Phi_1(S)$ AND $\Gamma_2(S') < \Gamma_2(S) - \epsilon$; OR
3. **Tertiary Tie-Break with Guardrail Gating:** $\Phi_1(S) - \epsilon \le \Phi_1(S') \le \Phi_1(S)$ AND $\Gamma_2(S) - \epsilon \le \Gamma_2(S') \le \Gamma_2(S)$ AND $R_{cl}(S') \le R_{\max}$ AND $\Xi(S') < \Xi(S) - \epsilon$.

### Strict Non-Increase Fences
Under no circumstances may a favorable $\Xi$ accept a proposal that increases the primary obstruction $\Phi_1$. Specifically:
- **Literal Non-Increase of $\Phi_1$:** Any candidate with $\Phi_1(S') > \Phi_1(S)$ is strictly rejected—even when the increase is smaller than $\epsilon$ (e.g. $\Phi_1(S') = \Phi_1(S) + 5 \cdot 10^{-10}$).
- **Literal Non-Increase of $\Gamma_2$ on Tie-Break:** When $\Phi_1$ is tied within $[\Phi_1(S) - \epsilon, \Phi_1(S)]$, any candidate with $\Gamma_2(S') > \Gamma_2(S)$ is strictly rejected.
- **Strict Guardrail Gating:** At the tertiary tie-break stage, if the boundary guardrail is violated ($R_{cl}(S') > R_{\max}$), the candidate is rejected regardless of $\Xi$.

This structure is a tiered priority decision policy with threshold gating and strict non-increase fences, not a lexicographical ordering across four coordinates: $R_{cl}$ is not minimized, but acts as a feasibility gate at the $\Xi$ stage, and is not checked on the primary or secondary improvement branches.

---

## 6. Scope Fences and Nonclaims

1. **No Physical Quantum Claims:** The density lift $\rho(v)$ is a mathematical mapping from normalized $\ell^1$ cochains to trace-class operators. It does not suggest or establish physical quantum mechanics, quantum states, or a derivation of the Born rule.
2. **Diagnostic Scope:** Calculating $\Xi$ produces a secondary diagnostic scalar for tie-breaking; it does not constitute an independent objective or feasibility certificate.
3. **Loss of Total Mass and Global Sign:** The mapping $v \mapsto \rho(v)$ discards total scalar magnitude $M(v) = \|v\|_1$ and the common global sign ($\rho(-v) = \rho(v)$). $\Xi$ evaluates normalized structural alignment between primal residual and dual witness, not absolute defect mass.

---

## 7. Conclusion

The Conditional Density Lift and Dual-Witness $\Xi$ Functional extend finite obstruction calculus with an additional scalar for the declared tie-breaking policy while strictly subordinating it to the primary quotient norm $\Phi_1$. By mapping normalized $\ell^1$ cochains to rank-1 density matrices, $\Xi$ computes geometric alignment between canonical primal residuals and dual witnesses without introducing ungrounded representation metaphysics.


```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/history/previous_metadata.json`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/history/previous_metadata.json`
- sha256: `da2741ffeb9594da14b234af26fdb49ec7911bcfa229d5c9fafbb7c8f21974ad`
- words: 253
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/_support/history/previous_metadata.json`

```json
{
  "title": "Conditional Density Lift and Dual-Witness Xi Functional",
  "upload_type": "publication",
  "publication_type": "preprint",
  "publication_date": "2026-10-08",
  "version": "2.0.3",
  "language": "eng",
  "access_right": "open",
  "license": "cc-by-4.0",
  "doi": "10.5281/zenodo.20192297",
  "creators": [
    {
      "name": "Carroll, Jeremy H."
    }
  ],
  "description": "This paper defines a secondary diagnostic functional, Xi, for an l1-primary finite obstruction framework. The construction begins with the quotient obstruction magnitude Phi_1, inherited from the finite cochain complex C0(P) -> C1(P), and introduces a conditional l1-to-density lift using a normalized square-root map into rank-1 density matrices that preserves normalized absolute coordinate weights and real amplitudes without independent phases (discarding total mass and common global sign). For obstructed classes (Phi_1 > 0), the paper selects canonical primal and dual representatives through successive coordinate minimization on the compact optimal face relative to a declared edge ordering, and defines Xi as the trace-norm distance between the density of the selected primal residual h1* and the density of the optimal dual witness phi*. For unobstructed classes (Phi_1 = 0), Xi = 0 by declared convention. For optimal pairs, LP complementary slackness enforces Xi < 1 strictly. Xi is evaluated strictly as a tertiary tie-breaker under a tiered priority policy when Phi_1 and Gamma_2 are tied within tolerance and boundary guardrail R_cl <= R_max is satisfied.",
  "keywords": [
    "conditional density lift",
    "dual witness",
    "xi functional",
    "finite obstruction calculus",
    "trace distance",
    "guarded descent",
    "tie-breaking"
  ],
  "notes": "Manuscript and documentation: CC-BY-4.0. Python reference implementation and tests: MIT. To verify the deposit locally, run 'py -3.12 -m pytest code/tests' followed by 'py -3.12 verify_deposit.py'."
}
```

## `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/history/registry_record.json`

- original: `atlas/archive/070_pea/110_conditional_density_lift_and_dual_witness_xi_functional/_support/history/registry_record.json`
- sha256: `b48bf1c02d4b9e08fef74e40b9d63ccc9d132736f3dcb1a4c655dee168559dc4`
- words: 50
- also_byte_identical:
  - `atlas/archive/090_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/_support/history/registry_record.json`

```json
{
  "id": "20192297",
  "doi": "10.5281/zenodo.20192297",
  "titles": [
    {
      "title": "Conditional Density Lift and Dual-Witness Xi Functional"
    }
  ],
  "creators": [
    {
      "name": "Carroll, Jeremy H.",
      "nameType": "Personal",
      "givenName": "Jeremy H.",
      "familyName": "Carroll",
      "nameIdentifiers": [],
      "affiliation": []
    }
  ],
  "relatedIdentifiers": [
    {
      "relationType": "IsVersionOf",
      "relatedIdentifier": "10.5281/zenodo.20192296",
      "relatedIdentifierType": "DOI"
    }
  ]
}

```
