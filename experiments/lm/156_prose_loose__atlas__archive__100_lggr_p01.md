# prose bundle for loose/atlas/archive/100_lggr

Part 1. Unique sources: 5.

## `atlas/archive/100_lggr/editable_chord_square.md`

- original: `atlas/archive/100_lggr/editable_chord_square.md`
- sha256: `d43bd1ad4ab3e0cdc8a0c50f03c26ca12baeaff2565eef1f68819955cac165f8`
- words: 461

```markdown
# Editable edges on the binary chord-square

The chord-square consists of the two triangular faces `v0–v1–v3` and
`v0–v3–v2`. They share the chord `v0–v3`. Supply a binary label on each of
the five edges and a mask indicating which labels may be flipped. A vertex
labeling fits the edge labels when the XOR of the labels at each edge’s ends
equals its edge label. A fitting labeling exists exactly when both face
parities vanish, by the binary specialization of DER-133.

The repair task is to obtain such a labeling by flipping permitted edges. The
comparison class consists of all subsets of the editable edges, with cost equal
to the size of the subset. Write the initial face parities as `(s₁, s₂)`. Each
outer edge changes only the parity of its own face. The chord changes both.
Consequently the minimum is zero if both parities vanish. For a nonzero pair,
the minimum is one if an editable edge contributes that pair, and two if that
contribution is unavailable but both other contribution types are available.
The remaining cases are infeasible. Two flips of the same type cancel in the
parity calculation, so replacing them with no flips preserves the effect and
lowers the cost. Each available type can be realized by one permitted edge.

## Local repair and shared choices

If each face can choose its own edit, both faces are separately repairable while
the whole graph is infeasible exactly when the chord alone is editable and the
face parities differ. At `(1, 0)`, the first face requires flipping the chord and
the second requires leaving it alone. The odd outer parity certifies the failure
because a chord flip changes both face parities and leaves their XOR fixed.

Now also permit one outer edge of the second face to change. The two-edge edit
repairs the graph at minimum cost two, but either permitted first flip breaks
the initially flat second face. Flipping the chord first leaves the number of
nonflat faces at one. A check on the count and a check on which constraints stay
satisfied therefore give different answers about that intermediate step.

## Verification and provenance

Lean proves the minimum and its attainment, the local conflict characterization,
and the two-flip example. The live Lean classifier, the Rust parity classifier,
exhaustive vertex-label search, and locked-edge propagation agreed on all 1,024
assignment–mask pairs. Minimum costs zero, one, and two occurred in 256, 512,
and 120 cases respectively. The remaining 136 were infeasible, including 16
where the two faces were separately repairable.

The source is DER-133 in Omega Codex at `9297a5b31b0753e3445125f261b3ecadcf39946c`.
Its source record pins 19L57G1 at `217130a61a1c591d42f746f7508ffa27b6f7b03b`.
The new results concern binary labels and a supplied permission mask on that
fixed graph. The [DER-342 derivation](../../../dag/derivations/03_finite_obstruction/der_342_editable_chord_square.md)
gives the theorem dependencies, direct baseline, and commands.

```

## `atlas/archive/100_lggr/hidden_chord_square.md`

- original: `atlas/archive/100_lggr/hidden_chord_square.md`
- sha256: `412389aaf15887597c29911cad931ec18579aba64818ffb4cd3787ecfb1e8ec0`
- words: 476

```markdown
# A hidden chord can conceal the repair even when the cost is known

Take the [binary chord-square with editable edges](editable_chord_square.md).
Reveal the four outer labels and the editable-edge mask. The shared chord has
two possible labels, `0` and `1`. A deterministic repair policy must choose one
set of permitted flips from its report, before receiving any feedback. Its task
is to make both face parities zero, with cost one per flipped edge.

Let the visible side parities be the XORs of the two outer labels on each face.
The two chord completions have the same finite minimum exactly when these side
parities differ and each face has at least one editable outer edge. The common
minimum is one. The chord’s permission has no effect on this criterion.

For example, set the label of `e01` to one and the other three visible labels
to zero. Permit exactly `e01` and `e32` to be flipped. With chord label zero,
the face parities are `(1, 0)` and the unique minimum edit flips `e01`. With
chord label one, they are `(0, 1)` and the unique minimum edit flips `e32`.
If more than one outer edge is editable on a face, its minimum may have several
single-edge realizations. The successful edit sets for the two completions are
disjoint for every mask. The reason is that the same edit adds the same pair of
parity changes to both completions, which already differ in both parities.

## Which observation resolves the repair?

When both completions are feasible, a report permits a correct minimum edit
for each completion exactly when it has different values on them. If the report
is identical, the policy returns the same edit, which cannot repair both. If the
report separates them, it can select a minimum edit from the corresponding set.
This argument also applies to choosing any successful edit.

Reading the chord or either full face parity supplies one sufficient bit. A
full face parity is the visible side parity XOR the hidden chord, so the chord
can be recovered by XORing with the known side parity. The outer parity, which
is the XOR of the two full face parities, has the same value for both
completions. In the equal-cost cases, reporting the minimum cost also gives
the same value for both. The minimum of one bit here concerns the number of
report values required on a fixed, feasible pair. The report is supplied and
its acquisition cost is open.

## Finite check

Of the 512 visible-label and permission-mask pairs, both completions were
feasible in 392, exactly one was feasible in 104, and neither was feasible in
16. Among the 392, 144 had equal minima of one and 248 had unequal minima.
The live Lean minimum-edit sets agreed with direct Rust vertex-label search on
all 1,024 completions. The
[DER-338 derivation](../../../dag/derivations/03_finite_obstruction/der_338_hidden_chord_square.md)
gives the proof outline, evidence, and reproduction commands.

```

## `atlas/archive/100_lggr/local_green_global_red_monograph_index.md`

- original: `atlas/archive/100_lggr/local_green_global_red_monograph_index.md`
- sha256: `450280aece223910d944662fe837e77bd0c7ba9894cdb7679cd171409d47bcf3`
- words: 2225

```markdown
# Local Green, Global Red: manuscript and implementation index

**Author:** Jeremy H. Carroll  
**Date:** 2026-10-24  
**Series:** Local Green, Global Red (Volumes I–VIII)

| Volume | Package | Title | Version | Date |
| --- | --- | --- | --- | --- |
| I | [`lggr_i_evaluated_path_kernels`](lggr_i_evaluated_path_kernels/lggr_i_evaluated_path_kernels.md) | Evaluated Path Kernels for Composed Agent Reliability | 1.2.4 | 2026-10-15 |
| II | [`lggr_ii_organizational_gluing`](lggr_ii_organizational_gluing/lggr_ii_organizational_gluing.md) | Organizational Evaluator Gluing | 1.3.1 | 2026-10-15 |
| III | [`lggr_iii_epk_gtla_overlay`](lggr_iii_epk_gtla_overlay/lggr_iii_epk_gtla_overlay.md) | A Finite Evaluator Overlay Across Six System Roles | 1.5.2 | 2026-10-15 |
| IV | [`lggr_iv_finite_presentations_completion_relative`](lggr_iv_finite_presentations_completion_relative/lggr_iv_finite_presentations_completion_relative.md) | Finite Presentations and Completion-Relative Obstruction | 0.1.1 | 2026-10-15 |
| V | [`lggr_v_local_green_global_red`](lggr_v_local_green_global_red/lggr_v_local_green_global_red.md) | Local Green, Global Red: When Local Evaluators Cannot Certify Global Exactness | 1.3.2 | 2026-10-15 |
| VI | [`lggr_vi_nonlinear_aggregation_and_adjoint_probing`](lggr_vi_nonlinear_aggregation_and_adjoint_probing/lggr_vi_nonlinear_aggregation_and_adjoint_probing.md) | Nonlinear Aggregation, Gram Kernels, and Centered Adjoint Probing | 0.1.1 | 2026-10-15 |
| VII | [`lggr_vii_projection_residuals_and_witness_composition`](lggr_vii_projection_residuals_and_witness_composition/lggr_vii_projection_residuals_and_witness_composition.md) | Positive-Extension Projection Residuals, Observer-Fiber Minimax Floors, and Witnessed Composition | 0.1.0 | 2026-10-23 |
| VIII | [`lggr_viii_online_streaming_discovery_and_runtime_gluing`](lggr_viii_online_streaming_discovery_and_runtime_gluing/lggr_viii_online_streaming_discovery_and_runtime_gluing.md) | Online Streaming LGGG vs. LGGR Discovery for Agentic Swarms | 0.1.0 | 2026-10-24 |


This repository index describes the eight current manuscripts and selected proof
sources. A source pointer records a declaration and its scope; it is not a fresh
compiler result, a full paper verification, or an empirical reliability claim.
See the [series guide](README.md) for entry points and focused replay commands.

The shared question is whether local reports retain enough information to answer
a specified global question. The volumes use different mathematical models; a
Boolean evaluator defect, a failure of descent, a raw cochain defect, and a repair
class must not be identified without a map and its hypotheses.

## I. Evaluated path kernels

[Manuscript](lggr_i_evaluated_path_kernels/lggr_i_evaluated_path_kernels.md),
[Python](lggr_i_evaluated_path_kernels/code/epk_core.py).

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
| [Boolean partition](lggr_i_evaluated_path_kernels/lean4/02_delta_partition.lean) | `PaperAE004.exactly_one_defect_class` | Boolean inputs and integer defect classes. |
| [Composition](lggr_i_evaluated_path_kernels/lean4/03c_g1_set_isomorphism.lean) | `PaperAE004.raw_kernel_composition_under_G1_G2_G3` | Finite lists and integer weights under explicit factorization hypotheses. |
| [Carrier quotient](lggr_i_evaluated_path_kernels/lean4/21_carrier_kernel_quotient.lean) | `PaperAE004.carrier_bounded_iff_invariant`, `PaperAE004.verdict_ceiling` | Fiber constancy and a two-trace impossibility witness; no real exponential-weight construction. |

## II. Organizational evaluator gluing

[Manuscript](lggr_ii_organizational_gluing/lggr_ii_organizational_gluing.md),
[Python](lggr_ii_organizational_gluing/code/organizational_gluing_core.py).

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
| [Boundary sufficiency](lggr_ii_organizational_gluing/lean4/02_boundary_sufficiency.lean) | `PaperAE005.weak_boundary_sufficiency_does_not_force_factorization` | Explicit Boolean counterexample. |
| [Carrier obstruction](lggr_ii_organizational_gluing/lean4/04_carrier_boundary_obstruction.lean) | `PaperAE005.boundary_carrier_mixing_blocks_quotient_factorization`, `PaperAE005.boundary_carrier_mixing_forces_lggr` | Declared carrier projections; the second theorem also requires local green. |

## III. A finite evaluator overlay across six system roles

[Manuscript](lggr_iii_epk_gtla_overlay/lggr_iii_epk_gtla_overlay.md),
[Python](lggr_iii_epk_gtla_overlay/code/epk_gtla_overlay_core.py),
[Lean source](lggr_iii_epk_gtla_overlay/lean4/Core.lean).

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

[Manuscript](lggr_iv_finite_presentations_completion_relative/lggr_iv_finite_presentations_completion_relative.md),
[Python](lggr_iv_finite_presentations_completion_relative/code/lggr_iv_core.py),
[Lean source](lggr_iv_finite_presentations_completion_relative/lean4/core.lean).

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

[Manuscript](lggr_v_local_green_global_red/lggr_v_local_green_global_red.md),
[exact rational replay](lggr_v_local_green_global_red/code/lgr_replay.py),
[exact cochain checker](lggr_v_local_green_global_red/code/code_exact_obstruction.py).

Let $D$ be the section-defect map and $Q$ the combined linear observation map.
All-green means **zero observed scores**. Soundness on realizable defects is
$\mathrm{im}(D)\cap\ker(Q)=\{0\}$. Triviality of the entire ambient joint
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

[ObserverVisibility Lean](lggr_v_local_green_global_red/lean4/observer_visibility.lean)
contains `ObserverVisibility.master_soundness_iff` with an explicit norm-zero
hypothesis, and `ObserverVisibility.ThreePatch.no_recovery_modulus` for the
scaling family. The [PO000 companion](lggr_v_local_green_global_red/lean4/po000_l004_observer_visibility.lean)
contains `PO000.ObserverVisibility.QuotientWitness.repair_mass_ge_two` and
`PO000.ObserverVisibility.QuotientWitness.repair_mass_attained`.
These do not formalize every graph-incidence construction or every norm formula
in the manuscript. The additional `minkowski_repair.lean` file is not a default
Lake root in this package.

## VI. Nonlinear aggregation and adjoint probing

[Manuscript](lggr_vi_nonlinear_aggregation_and_adjoint_probing/lggr_vi_nonlinear_aggregation_and_adjoint_probing.md),
[Python](lggr_vi_nonlinear_aggregation_and_adjoint_probing/code/lggr_vi_core.py),
[Lean source](lggr_vi_nonlinear_aggregation_and_adjoint_probing/lean4/Core.lean).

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

## VII. Positive-extension projection residuals, observer-fiber minimax floors, and witnessed composition

[Manuscript](lggr_vii_projection_residuals_and_witness_composition/lggr_vii_projection_residuals_and_witness_composition.md),
[Python](lggr_vii_projection_residuals_and_witness_composition/code/lggr_vii_core.py),
[Lean source](lggr_vii_projection_residuals_and_witness_composition/lean4/LggrVII.lean).

Unifies the finite report-fiber and cochain repair checks of Volumes I–VI with
positive-extension projection residuals, signed-extension negative mass
($N_{\min}$), contextual fraction ($CF$), and observer-fiber scalar minimax
bounds under evidence-preserving recursion (`Lean 4.35.0`, zero custom axioms).

| Declaration | Actual formal scope |
| --- | --- |
| `LggrVII.collision_blocks_factorization`, `LggrVII.postprocessing_preserves_collision`, `LggrVII.verdict_ceiling_on_collision` | Arbitrary carrier types; explicit colliding pair refutes decoding, survives deterministic postprocessing, and forces report-only evaluator disagreement on at least one member. |
| `LggrVII.evalDefect_partition` | Boolean triples $(E_1, E_2, E_g)$ and integer defect $\Delta_E = E_g - E_1 E_2 \in \{-1, 0, 1\}$. |
| `LggrVII.local_steps_do_not_imply_endpoint_bound`, `LggrVII.every_prefix_strictly_stronger_than_endpoint`, `LggrVII.unsigned_report_collision_good_vs_bad` | Integer step-history telescoping, separation on $(0, 1, 2)$ and $(0, 1, 2, 1)$, and unsigned step-magnitude collision between $(0, 1, 0)$ and $(0, 1, 2)$. |
| `LggrVII.triangle_l1_primal_dual_optimality`, `LggrVII.filled_triangle_closure_vs_budget_exactness`, `LggrVII.retraction_reflects_repair_and_obstruction` | Exact integer-scaled 3-cycle $\ell^1$ optimum $\Phi(1,1,1)=1$, filled-triangle closure failure vs. exact budget coboundary $(1,1,2)=D_0(0,1,2)$, and left-inverse chain-retraction repair reflection. |
| `LggrVII.observer_fiber_two_point_minimax` | Integer two-point fiber error bound $|a - z| + |b - z| \ge b - a$ and midpoint attainment. |
| `LggrVII.contextual_fraction_packing_mass_identity`, `LggrVII.ghz_rnd2_cf_gt_two_neg_mass_and_order_reversal` | Scaled $m$-context mass identity $U - R = S - (mN - N)$ and exact denominator-$768$ certification of $CF(p_*) = 19/64 > 2 N_{\min}(p_*) = 25/128$ and order reversal against $Q_{5/8}$. |

<!-- ## viii -->
## VIII. Online streaming LGGG vs. LGGR discovery for agentic swarms

[Manuscript](lggr_viii_online_streaming_discovery_and_runtime_gluing/lggr_viii_online_streaming_discovery_and_runtime_gluing.md),
[Python](lggr_viii_online_streaming_discovery_and_runtime_gluing/code/lggr_viii_core.py),
[Lean source](lggr_viii_online_streaming_discovery_and_runtime_gluing/lean4/LggrVIII.lean),
[Claim Ledger](lggr_viii_online_streaming_discovery_and_runtime_gluing/lggr_viii_online_streaming_discovery_and_runtime_gluing_claim_ledger.md).

Extends the Local Green, Global Red framework from post-hoc batch evaluation to
online streaming discovery during live agentic swarm execution. Evaluates finite
step witnesses, report-fiber collisions, prefix-by-prefix signed budget drift,
and 1-cochain cycle closure incrementally as steps arrive (`Lean 4.35.0`, zero
custom axioms).

- **Incremental fiber collision:** Monotonicity under streaming trace extension
  ($T \subseteq T' \implies \mathrm{HasCollision}(p, q, T) \implies \mathrm{HasCollision}(p, q, T')$)
  and deterministic postprocessing invariance ($f \circ p$ preserves collision).
- **Streaming defect tracking:** Defect trichotomy $\Delta_E = E_{g,k} - L_k \in \{-1, 0, 1\}$,
  with $\Delta_E = -1$ uniquely identifying Local Green, Global Red (`NGD`).
- **Prefix vs. endpoint drift:** Exact signed step difference telescoping
  $\sum_{i=1}^n (x_i - x_{i-1}) = x_n - x_0$; strict separation of online
  `every_prefix` admissibility from endpoint admissibility on excursion trace
  $[0, 1, 2, 1]$ with budget $B = 1$; monotonic early stopping.
- **Incremental 1-cochain cycle closure:** Directed graph edge addition with
  active spanning forest maintenance; cycle closure defect $(D_1 h)_C$, exact
  rational weighted $\ell^1$ repair distance $\Phi(h)$, and dual witness $z$
  with $D_0^\top z = 0$ and $\|z\|_{\infty,w^{-1}} \le 1$.
- **Boundary sufficiency:** Certification of composable LGGG ($\Delta_E = 0$)
  when boundary reports preserve fiber constancy on declared queries; proof that
  colliding fibers force defect $\Delta_E = -1$ on at least one branch.
- **Empirical benchmarks & live swarm receipts:** Live OpenRouter completions
  ($N = 8$, $\mathrm{LPR} = 1$, $\mathrm{GPR} = 1$, $\mathrm{NGD} = 0$, $\mathrm{ZDR} = 1$,
  $\mathrm{PGD} = 0$) and structured replay receipts across Tests 1–4.

| Declaration | Actual formal scope |
| --- | --- |
| `LggrVIII.collision_monotonicity`, `LggrVIII.postprocessing_preserves_streaming_collision`, `LggrVIII.streaming_verdict_ceiling` | Arbitrary finite trace carrier; trace extension monotonicity and report-only verdict ceiling on colliding fibers. |
| `LggrVIII.streaming_evalDefect_partition`, `LggrVIII.streaming_chain_telescoping` | Boolean local/global pairs, defect trichotomy $\Delta_E \in \{-1, 0, 1\}$, and signed step-history telescoping identity. |
| `LggrVIII.online_prefix_strictly_stronger_than_endpoint`, `LggrVIII.prefix_violation_monotonicity`, `LggrVIII.streaming_unsigned_report_collision` | Excursion trace separation, monotonic early stopping under prefix violation, and unsigned report collision between $[0, 1, 0]$ and $[0, 1, 2]$. |
| `LggrVIII.open_chain_exactness`, `LggrVIII.incremental_cycle_closure_obstruction` | Acyclic spanning forest exactness ($D_1 = 0$, $\ell^1 = 0$) vs. closing edge circulation failure with dual witness $z = (1, 1, -1)$. |
| `LggrVIII.boundary_sufficient_gluing_certifies_lggg`, `LggrVIII.boundary_insufficiency_forces_defect` | Composable LGGG ($\Delta_E = 0$) under boundary sufficiency vs. forced LGGR ($\Delta_E = -1$) under colliding boundary fibers. |

### Artifact Summary — Volume VIII

1. **What it supports:** Exact finite theorems for streaming collision monotonicity, prefix budget early stopping, incremental 1-cochain cycle closure, dual witness certification, and empirical benchmark defect rate calculations.
2. **What it does not support:** Does not establish that unobserved agent behaviors satisfy safety invariants, nor does it replace full end-to-end integration testing with local checks.
3. **Narrowest defensible claim:** Online monitoring of realized report fibers, prefix sums, and spanning cycle defects detects composability obstructions at the exact step of occurrence and emits verified machine-readable receipts.
4. **Next test needed:** Continuous multi-agent swarm deployment with dynamic task graphs and online automated boundary schema adaptation.

## Connections to WDP and the Engine

The [WDP manuscript](../000_witnessed_difference_programme/witnessed_difference_programme.md)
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

```

## `atlas/archive/100_lggr/priced_hidden_chord_square.md`

- original: `atlas/archive/100_lggr/priced_hidden_chord_square.md`
- sha256: `21121442dc6be905ca0e3d006a73835967e30bd49d58d6d9358ce34804896699`
- words: 373

```markdown
# The cost of observing the hidden chord

Fix the four visible outer labels and the editable-edge mask of the
[hidden chord-square](hidden_chord_square.md). Assume each of the two possible
chord completions has a repair. Supply three read prices in a common unit, one
for reading the chord label and one for reading each full face parity. Each
read has a fixed positive price and leaves the assignment unchanged.

A deterministic policy may choose its next read from previous answers. It
must finish by choosing a minimum edit for the actual completion. A policy's
observation cost is the greater of the two sums of read prices, one sum for
each completion. The least observation cost is the minimum of the three read
prices. Every instrument at that price is an optimal first choice.

To see the lower bound, the two completions start with the same visible
record. A policy that stops immediately would have to return one edit for
both. DER-338 proves that their successful edits are disjoint. The first read
therefore occurs on both paths and costs at least the least instrument price.
For attainment, buy any read at that price. The chord label distinguishes the
completions directly. Either full face parity also distinguishes them, since
it is the XOR of a known side parity and the chord. Each outcome then admits
a minimum edit, so the policy can stop after the read.

For instance, take prices 3 for the chord, 2 for the first face, and 1 for the
second face. Reading the second face gives an optimal observation cost of 1.
In the equal-cost example from DER-338 each completion needs one flip. If the
flip costs one in the same unit as the reads, the least worst-case total is
then 2. In general on the equal-cost pairs, it is the cheapest read price
plus one. The observation optimum itself charges only reads.

The Rust search evaluated 392 pairs with two feasible completions at each of
27 price triples. It matched the optimal price and the set of optimal first
reads in all 10,584 comparisons. The other 120 pairs contain a completion
with no repair, which excludes a policy that must repair both. The
[DER-339 derivation](../../../dag/derivations/03_finite_obstruction/der_339_priced_hidden_chord_square.md)
gives the proof, bounds, and reproduction commands.

```

## `atlas/archive/100_lggr/README.md`

- original: `atlas/archive/100_lggr/README.md`
- sha256: `a18a465a26b76a23297154074c61933f517327985ef973415b375d99383cf898`
- words: 585

```markdown
# Local Green, Global Red foundational series

AuthorityEffect: None.

The seven volumes study when local observations or verdicts fail to determine a
specified global question. Start with the
[manuscript and implementation index](local_green_global_red_monograph_index.md)
for theorem names, assumptions, WDP connections, and formalization limits.

## Reading order

| Volume | Main result and scope |
| --- | --- |
| [I: Evaluated path kernels](lggr_i_evaluated_path_kernels/lggr_i_evaluated_path_kernels.md) | Boolean evaluator defects, conditional composition, and carrier collisions. |
| [II: Organizational gluing](lggr_ii_organizational_gluing/lggr_ii_organizational_gluing.md) | Boundary sufficiency, quotient obstructions, and separately declared closure conditions. |
| [III: Six-role overlay](lggr_iii_epk_gtla_overlay/lggr_iii_epk_gtla_overlay.md) | The same finite evaluator calculus across six mathematical role profiles. |
| [IV: Completion-relative obstruction](lggr_iv_finite_presentations_completion_relative/lggr_iv_finite_presentations_completion_relative.md) | Finite-stage solutions, compatible threads, and the extra obligation of descent to the original carrier. |
| [V: Finite no-recovery](lggr_v_local_green_global_red/lggr_v_local_green_global_red.md) | Hidden raw defects, soundness on realizable defects, and separate distance-to-repair examples. |
| [VI: Aggregation and probing](lggr_vi_nonlinear_aggregation_and_adjoint_probing/lggr_vi_nonlinear_aggregation_and_adjoint_probing.md) | Postprocessing preserves blind spots; rational Gram and full sign-cube identities. |
| [VII: Projection residuals and witness composition](lggr_vii_projection_residuals_and_witness_composition/lggr_vii_projection_residuals_and_witness_composition.md) | Positive-extension projection residuals, observer-fiber minimax error floors, $CF$ vs. $N_{\min}$ separation, and witnessed transition composition. |

In I–III, $\Delta_E=E_g-\prod_iE_i$ lies in $\{-1,0,1\}$.
The value $-1$ means local green/global red; zero means agreement and can include
joint rejection. In V–VI, all-green instead means zero observed defect scores.
These conventions should not be interchanged.

III's roles are finite obstruction, foundations, representation, observer,
continuum shadow, and action alignment. Its proofs do not establish
anti-collusion or truth-telling payoff dominance. IV separates classical
completion theorems from its finite Lean results. V separates raw inconsistency
from repair distance. VI's Gram operator remains blind on the original kernel.

## WDP and native owners

[WDP](../000_witnessed_difference_programme/witnessed_difference_programme.md)
§10.6 directly connects LGGR V to observer completion; Appendix T allows
realization and repair images to differ. §§14.3–14.4 connect report sufficiency
to the kernel results, and §17.1 connects finite path sums to conditional
composition. The index states the premises of these connections.

The Rust package is
[`omega_epk`](../../../../../omega_engine/crates_rs/omega_local_green_global_red_lggr/Cargo.toml).
Its source directory is `omega_engine/crates_rs/omega_local_green_global_red_lggr`.
[`omega_wdp`](../../../../../omega_engine/crates_rs/omega_wdp/src/lib.rs)
and [`omega_category_theory`](../../../../../omega_engine/crates_rs/omega_category_theory/src/lib.rs)
are related owners. Application integration must be checked at the actual call
site; the existence of a crate does not establish that connection.

## Focused local reproduction

Use Python 3.12 with each volume's declared dependencies. Run one row at a time,
from that volume's directory. These are selected regressions, not a full release
verification or a proof of all manuscript claims.

| Volume | Command |
| --- | --- |
| I | `python -m pytest -o addopts='' code/tests/test_finite_theorem_witnesses.py code/tests/test_carrier_kernel_census.py` |
| II | `python -m pytest -o addopts='' code/tests/test_organizational_gluing_core.py` |
| III | `python -m pytest -o addopts='' code/tests/test_epk_gtla_overlay_core.py` |
| IV | `python -m pytest -o addopts='' code/tests/test_finite_chain_and_overlap.py code/tests/test_lggr_iv_core.py` |
| V | `python -m pytest -o addopts='' code/test_lgr_replay.py code/test_exact_obstruction.py` |
| VI | `python -m pytest -o addopts='' code/tests/test_lggr_vi_core.py` |
| VII | `python -m unittest discover -s code/tests -v` |

Lean reproduction requires the toolchain in each `lean4/lean-toolchain`, its
`lakefile.lean` targets, and any pinned dependencies. I–IV currently pin Lean
4.33.1; V–VI pin 4.34.0-rc1. A run on another compiler must be reported separately.
A declaration's presence is not a successful build receipt. General cofiltered
compactness and Mittag-Leffler results in IV are not proved by its finite-chain
Lean module.

Each volume owns its package verification script and manifests. Check that
script's actual options and execution scope before a release replay; this guide
does not instruct simultaneous or unbounded test sweeps. The series index and
this guide sit outside the six individual deposit directories. Updating these
navigation files does not regenerate or recertify their historical archives.

```
