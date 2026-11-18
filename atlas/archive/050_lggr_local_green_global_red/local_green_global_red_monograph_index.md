# Local Green, Global Red: manuscript and implementation index

**Author:** Jeremy H. Carroll  
**Date:** 2026-10-15  
**Series:** Local Green, Global Red (Volumes I–VI)

| Volume | Package | Title | Version | Date |
| --- | --- | --- | --- | --- |
| I | [`010_lggr_i_evaluated_path_kernels`](010_lggr_i_evaluated_path_kernels/lggr_i_evaluated_path_kernels.md) | Evaluated Path Kernels for Composed Agent Reliability | 1.2.4 | 2026-10-15 |
| II | [`020_lggr_ii_organizational_gluing`](020_lggr_ii_organizational_gluing/lggr_ii_organizational_gluing.md) | Organizational Evaluator Gluing | 1.3.1 | 2026-10-15 |
| III | [`030_lggr_iii_epk_gtla_overlay`](030_lggr_iii_epk_gtla_overlay/lggr_iii_epk_gtla_overlay.md) | A Finite Evaluator Overlay Across Six System Roles | 1.5.2 | 2026-10-15 |
| IV | [`040_lggr_iv_finite_presentations_completion_relative`](040_lggr_iv_finite_presentations_completion_relative/lggr_iv_finite_presentations_completion_relative.md) | Finite Presentations and Completion-Relative Obstruction | 0.1.1 | 2026-10-15 |
| V | [`050_lggr_v_local_green_global_red`](050_lggr_v_local_green_global_red/lggr_v_local_green_global_red.md) | Local Green, Global Red: When Local Evaluators Cannot Certify Global Exactness | 1.3.2 | 2026-10-15 |
| VI | [`060_lggr_vi_nonlinear_aggregation_and_adjoint_probing`](060_lggr_vi_nonlinear_aggregation_and_adjoint_probing/lggr_vi_nonlinear_aggregation_and_adjoint_probing.md) | Nonlinear Aggregation, Gram Kernels, and Centered Adjoint Probing | 0.1.1 | 2026-10-15 |

This repository index describes the six current manuscripts and selected proof
sources. A source pointer records a declaration and its scope; it is not a fresh
compiler result, a full paper verification, or an empirical reliability claim.
See the [series guide](README.md) for entry points and focused replay commands.

The shared question is whether local reports retain enough information to answer
a specified global question. The volumes use different mathematical models; a
Boolean evaluator defect, a failure of descent, a raw cochain defect, and a repair
class must not be identified without a map and its hypotheses.

## I. Evaluated path kernels

[Manuscript](010_lggr_i_evaluated_path_kernels/lggr_i_evaluated_path_kernels.md),
[Python](010_lggr_i_evaluated_path_kernels/code/epk_core.py).

- The Boolean defect is $\Delta_E=E_g-E_1E_2\in\{-1,0,1\}$.
  Zero means evaluator agreement, including the case where both reject.
- Kernel composition requires a bijection between admitted composed paths and
  compatible pairs, multiplicative weights, and pointwise evaluator
  factorization (G1–G3). Proposal-weighted composition also needs G4.
- Signed defects can cancel in an aggregate. Zero aggregate defect does not
  establish pointwise agreement.
- A carrier collision with different global verdicts prevents a carrier-only
  evaluator from recovering both. The diagnostic pair $(E_1E_2,E_g)$ retains
  more information than the defect alone.

Selected Lean declarations:

| Source | Declaration | Scope |
| --- | --- | --- |
| [Boolean partition](010_lggr_i_evaluated_path_kernels/lean4/02_delta_partition.lean) | `PaperAE004.exactly_one_defect_class` | Boolean inputs and integer defect classes. |
| [Composition](010_lggr_i_evaluated_path_kernels/lean4/03c_g1_set_isomorphism.lean) | `PaperAE004.raw_kernel_composition_under_G1_G2_G3` | Finite lists and integer weights under explicit factorization hypotheses. |
| [Carrier quotient](010_lggr_i_evaluated_path_kernels/lean4/21_carrier_kernel_quotient.lean) | `PaperAE004.carrier_bounded_iff_invariant`, `PaperAE004.verdict_ceiling` | Fiber constancy and a two-trace impossibility witness; no real exponential-weight construction. |

## II. Organizational evaluator gluing

[Manuscript](020_lggr_ii_organizational_gluing/lggr_ii_organizational_gluing.md),
[Python](020_lggr_ii_organizational_gluing/code/organizational_gluing_core.py).

The organizational defect compares $E_G$ with the product of the local Boolean
verdicts. A report can determine $E_G$ without making it equal to that product.
A mixed carrier fiber defeats quotient factorization; an additional local-green
premise produces an LGGR witness in that fiber.

Representational, ownership, temporal, and agreement requirements are declared
closure conditions. Conjoining flags does not establish operational authority.
The Boolean model does not construct a presheaf or prove a general sheaf-gluing
theorem; those require actual restriction maps and compatibility laws.

| Source | Declaration | Scope |
| --- | --- | --- |
| [Boundary sufficiency](020_lggr_ii_organizational_gluing/lean4/02_boundary_sufficiency.lean) | `PaperAE005.weak_boundary_sufficiency_does_not_force_factorization` | Explicit Boolean counterexample. |
| [Carrier obstruction](020_lggr_ii_organizational_gluing/lean4/04_carrier_boundary_obstruction.lean) | `PaperAE005.boundary_carrier_mixing_blocks_quotient_factorization`, `PaperAE005.boundary_carrier_mixing_forces_lggr` | Declared carrier projections; the second theorem also requires local green. |

## III. A finite evaluator overlay across six system roles

[Manuscript](030_lggr_iii_epk_gtla_overlay/lggr_iii_epk_gtla_overlay.md),
[Python](030_lggr_iii_epk_gtla_overlay/code/epk_gtla_overlay_core.py),
[Lean source](030_lggr_iii_epk_gtla_overlay/lean4/Core.lean).

The six roles are **finite obstruction, foundations, representation, observer,
continuum shadow, and action alignment**. They are profiles for recording the
same finite evaluator calculus. They are not planner/worker governance seats.
The manuscript supplies no payoff matrix, anti-collusion theorem, or proof that
truth-telling dominates under a penalty contract.

`LGGR3.factorized_integer_kernel_has_zero_residual` proves a finite integer
factorization identity. `LGGR3.fixed_observation_preserves_defect` says unchanged
verdicts give unchanged defect. `LGGR3.quotient_evaluator_obstruction` addresses
the explicitly defined carrier setoid; it is not a theorem about every possible
organizational quotient. `LGGR3.six_roles` counts the declared list.

## IV. Finite presentations and completion-relative obstruction

[Manuscript](040_lggr_iv_finite_presentations_completion_relative/lggr_iv_finite_presentations_completion_relative.md),
[Python](040_lggr_iv_finite_presentations_completion_relative/code/lggr_iv_core.py),
[Lean source](040_lggr_iv_finite_presentations_completion_relative/lean4/core.lean).

- At a fixed presentation, descent of a question means constancy on every
  realized fiber. Failure at every stage can require different witness pairs.
- The compatible congruences $3x+1\equiv0\pmod{2^n}$ have finite-stage integer
  solutions but no single integer solution at every stage. Their compatible
  limit is $-1/3$ in the separately admitted $2$-adic completion.
- A valid completed witness descends only if it belongs to the reflection image;
  relating validity in the two carriers requires the stated validity condition.
- General cofiltered compactness, derived limits, and Mittag-Leffler results are
  classical mathematical inputs. Failure of Mittag-Leffler is not by itself a
  proof of a nonzero derived-limit obstruction.

| Declaration | Actual formal scope |
| --- | --- |
| `LggrIV.finite_stage_collision_iff` | Enumerated finite carrier and declared question. |
| `LggrIV.finite_stage_identity`, `LggrIV.no_integral_global_solution` | Exact integer congruence construction and impossibility. |
| `LggrIV.reflection_descent_criterion` | Unfolds the definition into validity plus image membership. |
| `LggrIV.finite_chain_limit_nonempty` | A supplied top element pulled back along a finite list of transitions. |

The last theorem is not the general cofiltered theorem in Stacks Tag 086J.
This Lean package does not formalize the general Mittag-Leffler or derived-limit
claims. There are no declarations named `stacks_tag_086j_thread` or
`stacks_tag_07kv_mittag_leffler` in the indexed proof sources.

## V. Finite no-recovery and repair distance

[Manuscript](050_lggr_v_local_green_global_red/lggr_v_local_green_global_red.md),
[exact rational replay](050_lggr_v_local_green_global_red/code/lgr_replay.py),
[exact cochain checker](050_lggr_v_local_green_global_red/code/code_exact_obstruction.py).

Let $D$ be the section-defect map and $Q$ the combined linear observation map.
All-green means **zero observed scores**. Soundness on realizable defects is
$\operatorname{im}D\cap\ker Q=\{0\}$. Triviality of the entire ambient joint
kernel is sufficient but not necessary.

The six-site, three-patch family has raw mass $6|\lambda|$ and all observed scores
zero. With unrestricted real $\lambda$, no finite bound from those scores alone
controls raw mass. This concerns a finite incidence system with unbounded state
values, not a finite state space or a bounded-state impossibility theorem.

Keep its two examples separate:

- A section defect $Ds$ is in the repair image, so its distance to that image is
  zero even when its raw mass is large.
- The separate cochain $\omega=(1,-1)$ has $\ell^1$ distance **2** from the
  diagonal repair image. This is a norm distance, not Hamming distance.

[ObserverVisibility Lean](050_lggr_v_local_green_global_red/lean4/observer_visibility.lean)
contains `ObserverVisibility.master_soundness_iff` with an explicit norm-zero
hypothesis, and `ObserverVisibility.ThreePatch.no_recovery_modulus` for the
scaling family. The [PO000 companion](050_lggr_v_local_green_global_red/lean4/po000_l004_observer_visibility.lean)
contains `PO000.ObserverVisibility.QuotientWitness.repair_mass_ge_two` and
`PO000.ObserverVisibility.QuotientWitness.repair_mass_attained`.
These do not formalize every graph-incidence construction or every norm formula
in the manuscript. The additional `minkowski_repair.lean` file is not a default
Lake root in this package.

## VI. Nonlinear aggregation and adjoint probing

[Manuscript](060_lggr_vi_nonlinear_aggregation_and_adjoint_probing/lggr_vi_nonlinear_aggregation_and_adjoint_probing.md),
[Python](060_lggr_vi_nonlinear_aggregation_and_adjoint_probing/code/lggr_vi_core.py),
[Lean source](060_lggr_vi_nonlinear_aggregation_and_adjoint_probing/lean4/Core.lean).

Deterministic postprocessing cannot distinguish states with the same observation.
For rational matrices, $H=Q^TQ$ satisfies $\ker H=\ker Q$; forming the Gram
operator therefore does not recover hidden components. Centered energy probes
recover directional pairings with $Hx$, and a full sign-cube average recovers
$Hx$. Neither operation reconstructs a component in $\ker Q$.

| Declaration | Actual formal scope |
| --- | --- |
| `LGGRVI.postprocessing_invariance` | Arbitrary functions and equal observations. |
| `LGGRVI.gram_kernel_iff` | Actual finite rational matrices, rather than an assumed Gram-kernel identity. |
| `LGGRVI.centered_directional_identity` | Exact rational two-query identity with nonzero step. |
| `LGGRVI.sign_cube_recovers` | Full finite sign-cube average; no random-prefix convergence guarantee. |

The real singular-value cylinder estimate remains classical supporting analysis
and a numerical helper, explicitly outside this deposit's theorem boundary.
The manuscript's 25-step programme is deferred research, not 25 completed
verification steps or a global optimization theorem.

## Connections to WDP and the Engine

The [WDP manuscript](../witnessed_difference_programme/witnessed_difference_programme.md)
makes several connections explicit:

| WDP location | LGGR connection | Required distinction |
| --- | --- | --- |
| §§10.6, 14.4 and Appendix T | V: realizable defect spaces, invisible kernels, observer completion. | Detecting raw defects and detecting nonzero repair classes are different tasks; realization and repair images may differ. |
| §§11, 16.7 and Appendix J | II–IV: descent and local/global compatibility. | A presheaf needs actual restriction maps and functor laws; Boolean disagreement supplies neither. |
| §14.3 and §17.8 | I–III, VI: report fibers, postprocessing, Gram radical. | Recoverability is relative to declared questions; a small symmetry stabilizer does not guarantee separation. |
| §17.1 | I, III: finite path sums and composition. | Full admitted paths or a faithful augmented carrier are needed before matrix multiplication represents composition. |
| §19.1 | II–IV: compatible local empirical models versus a global distribution. | Bell adds specific measurement, compatibility and positivity assumptions; LGGR alone does not distinguish quantum from classical systems. |

The native package is
[`omega_epk`](../../../../../omega_engine/crates_rs/omega_local_green_global_red_lggr/Cargo.toml),
in `omega_engine/crates_rs/omega_local_green_global_red_lggr`.
[`omega_wdp`](../../../../../omega_engine/crates_rs/omega_wdp/src/lib.rs)
provides WDP adapters; reusable finite report mathematics belongs to
[`omega_category_theory`](../../../../../omega_engine/crates_rs/omega_category_theory/src/lib.rs).
A directory or import is not proof that an application uses these checks.

## Evidence boundary

This index is a source map, not a certification of all six releases. Mathematical
proof, Lean theorem scope, compiler reproduction, exact finite computation,
numerical estimation, and production integration need separate evidence.
No test coverage percentage or publication-ready verdict is asserted here.
Preserved package manifests and historical archives retain their own provenance.
