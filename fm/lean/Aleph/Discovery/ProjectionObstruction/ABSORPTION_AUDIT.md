# Slice B — Absorption audit + generalizations (PR #1531 head 81b193e2, base stage)

AuthorityEffect: None. GenesisEffect: None. **Not pushed.** Staged in
`work_b/stage/fm/lean/Aleph/` (3 modified modules, mirroring repo paths).
Gauge-owner appends audited, not modified. No sorry/admit/new axioms;
no new definitions in Slice B (all generalizations use existing
`KernelLe`/`AdmissibleRefinement`/`Joint`/`findObstruction`/`O`/`Factors`,
plain decoder/fiber form in the import-free Observer module, and
`CapBoundedElimination.capSearch` in CoveringHigher).

Classes: **G** genuinely new · **O** already owned / exact transfer ·
**S** specialization or package of owners · **C** countermodel ·
**R** redundant (defeq restatement / duplicate statement).
Primary class only; notes carry secondary character.

## Census (pre-existing declarations in the 3 modules + gauge appends)

| Module | Decls | G | O | S | C | R |
|---|---:|---:|---:|---:|---:|---:|
| 0.2.3.1.8.FiberDescentClassifier | 36 | 13 | 7 | 8 | 3 | 5 |
| 0.4.1.13.11.CoveringHigherSynthesis | 19 | 1 | 2 | 11 | 5 | 0 |
| 0.4.2.11.0.ObserverDynamicsSeparation | 37 | 7 | 0 | 11 | 14 | 5 |
| Gauge appends (11.0/12.1/12.2/6.0) | 19 | 5 | 0 | 8 | 3 | 3 |
| **Total audited** | **111** | **26** | **9** | **38** | **25** | **13** |

Transferred (O+S, i.e. content already owned, repackaged/applied): 47.
Genuinely new: 26 (of which 7 are fixture definitions in Observer,
3 are gauge definitions). Countermodels: 25. Redundant: 13.
CoveringHigherSynthesis is almost entirely transfer: 18/19 decls are
packages/exact terms of the 0.4.1.13.* owners; its one genuinely new
decl is the explicit noncommuting-idempotents countermodel.
FiberDescentClassifier's genuinely new core is computable extraction
(`findPartner`/`findObstruction` + sound/complete/bridge) and the
all-inner selected-composition converse. Observer is a countermodel
fixture module: 14 countermodels, no general theorem before Slice B.

## Per-declaration classification

### 0.2.3.1.8.FiberDescentClassifier (`Aleph.Discovery.FiberDescent` — owner namespace, correct; no alias needed)
- R: `KernelLe` (defeq `FiberConstant` and `Refines` — third name for one
  predicate; keep only for crosswalk stability, do not alias further),
  `kernelLe_iff_fiberConstant`, `kernelLe_iff_refines` (both `Iff.rfl`),
  `mistake_iff_O` (`Iff.rfl`), `selectedMap` (duplicate of
  `AbsorbResidue.sel`, restated as statement carrier).
- O: `kernelLe_iff_realized_decode` (`Obstruction.realized_fiber_decode_iff`.symm),
  `kernelLe_iff_subtype_decoder` (`ImageFactor.…`.symm, Classical.choose inside owner),
  `kernelLe_iff_recoverable` (`InstitutionalReasoning.…`.symm),
  `ambient_factors_iff_kernelLe_and_nonempty` (FiberWidth boundary + congr),
  `directed_not_obstruction_applied`, `descent_unique_applied`,
  `induced_unique_on_image_applied` (exact owner terms).
- S: `descent_classifier` (package; obstruction-existence component is
  classical), `findObstruction_singleton_none` (vacuous boundary),
  `joint_admissible`, `admissible_iff_refines_joint`, `joint_kernel_eq_of_kernelLe`,
  `adequate_of_selected_comp_all_inner` (universe-restricted to `Type`,
  weaker than `fiber_law_of_selected_comp_all_inner`),
  `quotient_descent_iff_and_unique` (package), `surjective_of_unique_descent`.
- G: `findPartner`, `findPartner_some/none/complete`, `findObstruction`,
  `findObstruction_some/none/complete`,
  `obstructionIn_eq_true_iff_findObstruction_some`,
  `kernelLe_of_findObstruction_none_cover`, `AdmissibleRefinement`
  (packaging def), `joint_coarsest_admissible` (**stronger than owner**
  `refines_joint_of_refines_both`: candidate codomain `Type t`, owner `Type u`),
  `fiber_law_of_selected_comp_all_inner` (promoted from AbsorbResidue;
  no section/surjectivity/inhabitedness — genuinely strong).
- C: `findObstruction_none_not_covering_countermodel`,
  `joint_strictly_finer_at_obstruction`, `selected_comp_single_inner_not_enough_T2`.

### 0.4.1.13.11.CoveringHigherSynthesis (`Aleph.CoveringHigher` — new namespace; owners are mixed `Aleph.Discovery.*` and top-level `CapBoundedElimination`/`FiniteSupportGluing`/`PairwiseGlobalObstruction`/`ContextGraphBoundary`. No alias added: synthesis theorems are packages, aliasing them to owners would misstate the conjunctions. Namespace inconsistency is pre-existing in owners, not created here.)
- O: `cap_search_none_is_family_exact`, `retraction_defect_separation` (exact owner terms).
- S: `pairwise_agree_glues`, `finite_support_defect_criterion`,
  `flatness_is_the_triple_condition`, `cech_cocycle_without_generic_h2`,
  `holonomy_exactness`, `hollow_vs_filled_triangle`,
  `context_graph_boundary_exactness`, `complementary_projection_dynamics`,
  `product_projector_dynamics`, `zero_residual_is_not_demand_fidelity`,
  `graded_square_fence` (projection `.1`, weaker than owner conjunction).
- C (transferred countermodels, owner-proved): `pairwise_satisfiable_not_joint`,
  `cycle_family_local_green_global_red`, `bell_local_green_global_red`,
  `payload_green_curvature_red`, `coefficient_dependence_of_exactness`.
- G/C: `noncommuting_idempotents` (explicit integer matrices, `decide`).

### 0.4.2.11.0.ObserverDynamicsSeparation (`Aleph.ObserverDynamicsSeparation`, import-free — deliberate isolation, but it re-derives owner content in plain form; no alias possible without adding an import, which Slice B does not do)
- R/O: `no_decoder_of_collision` (specialization of
  `Obstruction.O_blocks_factors`), `sqNorm_sign_blind` (**statement
  identical** to `sqNorm_not_vector_demand`; only witness differs — duplicate),
  `coarseReport`/`refinedReport` (aliases of `Prod.fst`/`id`),
  `checkDefectBound` (`decide (· ≤ ·)` wrapper).
- C: `scalar_sum_not_vector_demand`, `sqNorm_not_vector_demand`,
  `quadratic_sign_blind`, `indefinite_isotropic_nonzero`,
  `abs_det_orientation_blind`, `frame_coordinates_ambiguous`,
  `population_shadow_coherence_blind`,
  `static_adequate_dynamically_inadequate`, `zero_residual_not_fidelity`
  (duplicates CoveringHigher's zero-residual separation in fixture form),
  `projections_do_not_commute` (Bool form of CoveringHigher's matrix form),
  `adaptive_refinement_separates`, `budget_exhaustion_not_impossibility`,
  `replay_one_trajectory_not_universal`, `asserted_certificate_not_authority`.
- S: `quadratic_plus_linear_separates` (one pair only, no decoder),
  `int_sq_eq_zero`, `positive_form_faithful_at_zero` (zero only),
  `dynamical_adequate_of_report_preserving` (Bool×Bool/fst only — generalized in Slice B),
  `axisProj_idempotent`, `leakage_grows_report_constant` (statement is the
  iterate equality; "report constant" is not in the statement),
  `projAxis_idempotent`, `projDiag_idempotent`,
  `checked_certificate_sound/rejects_violation/accepts_valid`.
- G (fixture defs): `axisProj`, `leakage`, `leakStep`, `projAxis`,
  `projDiag`, `budgetedReport`, `AssertedCertificate`.

### Gauge appends (owner namespaces, correct; no aliases needed)
- 11.0 MaximalGaugeEndpoint: `greatest_monoid_least_gauge_class` S
  (**hypothesis–conclusion**: antitone + greatest unpack directly; no gauge
  content), `maximal_admissible_not_greatest` G/C, `compat_comp` G
  (product bound, not a declared composite bound — doc admits the gap),
  `compat_scale` S, `compat_not_literal_unique` C.
- 12.1 PlanarRotationGauge: `quarterTurn`, `l1Gauge2`, `maxGauge2` G defs
  (`l1Gauge2` duplicates the ℓ¹ idea of SignedCoordinateGauge at `Int×Int`),
  four invariance theorems S, `quarterTurn_invariance_not_select` G/C package.
- 12.2 CycleQuotient: `weighted_cycle_zero_weight_not_faithful` C/S,
  `empty_cycle_circulation_zero` S (vacuous `Fin 0`),
  `weighted_quotient_faithful_needs_positive` R/S (**`hS : S ≠ 0` unused**;
  conclusion follows from `0 < w eMin * S.natAbs` alone).
- 6.0 SignedCoordinateGauge: `coordWeighted_eq_zero_of_forall_zero` S,
  `coordWeighted_basis` G, `coordWeighted_weights_unique` G/S
  (uniqueness only inside the `coordWeighted` family).

## Adversarial findings (vacuous / hypothesis–conclusion / classical / empty / nonsurjective / restricted quantifiers / stronger-or-weaker than existing)

1. **Defeq triple naming**: `KernelLe` = `FiberConstant` = `Refines`;
   `mistake_iff_O`, two `kernelLe_iff_*` are `Iff.rfl`. Harmless, but any
   claim of three notions is false. Slice B adds no fourth name.
2. **Classical entry points** (axiom audit): subtype decoder
   (Classical.choose in owner), ambient boundary, `descent_classifier`
   obstruction component, `dyn_no_obstruction_iff` (owner
   `no_obstruction_iff_fiberConstant`). Realized-quotient decoding needs
   only Quot.sound; extraction/joint/search-representative theorems are
   axiom-free or propext-only where decidability is supplied. Slice B
   decidable forms (`joint_least_obstruction_removing`,
   `joint_separates_iff`, Observer `dyn_adequate_iff_no_collision`) avoid
   classical where the unrestricted form cannot.
3. **Empty/nonsurjective boundaries are load-bearing and were only
   implicit**: ambient decoding ≠ kernel inclusion (Empty/Unit/Empty);
   decoder uniqueness only on realized image. Slice B makes both explicit
   (`dyn_empty_ambient_boundary`, `dyn_nonsurjective_decoder_not_unique`,
   Observer Int/Empty forms). `payload_green_curvature_red` needs
   `x : P` (empty `P` breaks the curvature half);
   `pairwise_agree_glues` needs `Inhabited A` and uniqueness is only on
   covered variables (restricted quantifier, correctly fenced).
4. **Restricted quantifiers**: `finite_support_defect_criterion` positivity
   clause needs `found : solve contexts = some selected` (solver-output
   hypothesis); `cap_search_none_is_family_exact` is perms-of-vertices only;
   `findObstruction` none is list-relative; `replay_one_trajectory…` is one
   fixed-point trajectory; `budget_exhaustion…` is budget 0 vs existence,
   no minimality. Slice B coverage theorems state the exact price of
   lifting each restricted negative to a universal.
5. **Hypothesis stronger than needed**: fiber law / pointwise preservation
   for dynamical adequacy (constant-demand and negation countermodels);
   literal covering `∀ a, a ∈ l` for negative search (representative
   coverage strictly weaker); `weighted_quotient_faithful_needs_positive`'s
   unused `hS`; `greatest_monoid_least_gauge_class` antitone hypothesis is
   the conclusion in disguise.
6. **Weaker than existing**: `adequate_of_selected_comp_all_inner` (`Type`
   vs universe-polymorphic fiber law), `graded_square_fence` (`.1` of owner),
   Observer fixtures vs general owners. **Stronger than existing**:
   `joint_coarsest_admissible` universe, `fiber_law_of_selected_comp_all_inner`
   (no section law), `findObstruction` extraction vs Boolean `obstructionIn`.
7. **Statement/title gaps**: `leakage_grows_report_constant` (report
   constancy not stated), `quadratic_plus_linear_separates` (pair, not
   decoder), `positive_form_faithful_at_zero` (zero only),
   `adaptive_refinement_separates` (one pair). Titles must not be cited
   for more than statements.
8. **All-inner quantifier is essential**: `selected_comp_single_inner_not_enough_T2`;
   conversely all-inner with empty mark type is vacuous only when the
   carrier is empty too (a report `X → Empty` forces `X` empty), so the
   theorem is not vacuous where it matters.

## Slice B generalizations (44 new theorems, 0 new definitions)

### Dynamical fiber descent — `KernelLe P (D ∘ T)` iff `D∘T` constant on P-fibers
Classifier §6 (11): `dyn_kernelLe_iff_fiberConstant` (defeq, fenced as such),
`dyn_kernelLe_iff_realized_decode`, `dyn_ambient_factors_iff`,
`dyn_no_obstruction_iff`, `dyn_kernelLe_of_static_of_fiberLaw`,
`static_not_dyn_countermodel`, `dyn_not_static_countermodel`,
`dyn_fiberLaw_not_necessary`, `dyn_empty_ambient_boundary`,
`dyn_nonsurjective_decoder_not_unique`,
`dyn_kernelLe_iterate_of_static_of_fiberLaw` (owner `iter`, `Type`).
Observer (8): `dyn_adequate_iff_no_collision` (decidable),
`dyn_fiberConstant_of_decoder`,
`dyn_decoder_of_static_of_report_preserving` (generalizes the Bool fixture),
`report_preserving_not_necessary`, `static_not_dyn_int`, `dyn_not_static`,
`dyn_empty_no_ambient_decoder`, `dyn_decoder_not_unique_int`.
Static ⇏ dynamical and dynamical ⇏ static, both directions, Bool + Int.

### Minimal obstruction-removing joint refinement = least informative
Classifier §7 (10): `joint_obstruction_removing`,
`joint_least_informative_admissible`, `joint_least_obstruction_removing`
(decidable; obstruction-removing refinements of `p` = admissible, hence
refine Joint), `admissible_separates_demand`, `joint_separates_iff`
(decidable; Joint separates exactly `p`- or `d`-distinguished pairs),
`joint_kernel_eq_of_admissible_of_joint_refines` (uniqueness up to kernel),
`joint_coarsest_not_literal_unique`, `joint_not_globally_least_countermodel`
(least only among refinements of `p`), `dyn_joint_coarsest`,
`joint_static_not_dyn_countermodel` (adjoin `D∘T`, not `D`).

### Restricted search coverage — negative finite search → universal adequacy
Classifier §8 (8): `kernelLe_of_findObstruction_none_representatives`
(representative coverage: same report+demand representative in list),
`representatives_of_cover`, `representatives_strictly_weaker`,
`kernelLe_of_obstructionIn_false_representatives`,
`dyn_kernelLe_of_findObstruction_none_representatives`,
`dyn_not_kernelLe_of_findObstruction_some` (positive detection needs no
coverage), `findObstruction_nil_boundary` (empty list coverage ⟹ empty
carrier), `restricted_search_not_universal_int` (coverage cannot be dropped).
Observer (2): `dyn_decoder_of_restricted_representatives`,
`restricted_decoder_not_universal`.
CoveringHigher (5): `restricted_search_none_of_representatives`,
`restricted_search_not_covering_countermodel`,
`restricted_representatives_strictly_weaker`,
`cap_search_none_not_universal_outside_family`,
`cap_search_none_perm_invariant`.

Coverage condition, exact form: representative coverage is sufficient
and strictly weaker than literal covering; dropping it is refuted by
countermodel. It is not claimed necessary for a fixed `(r,d)` — adequacy
can hold, or search can be positive, without it. Necessity holds only
uniformly over demands, which is not asserted (it needs decidable
equality on the carrier to even state the separating demand).

## Verification
Assembled closure (40 modules: fetched owners + base stage 7 modules +
Slice B stage 3 modules) compiles with pinned Lean 4.33.0
(`leanprover--lean4---v4.33.0`), every module exit 0. Slice B diffs are
pure appends vs base stage: Classifier +366/−0 lines, CoveringHigher
+77/−0, Observer +143/−0. Axiom audit: all 44 new theorems printed
(`axiom_audit_b.txt`), sorryAx 0; 33 axiom-free, rest standard
only (propext / Quot.sound / Classical.choice in the ambient-boundary
and no-obstruction forms, inherited from owners). No sorry/admit/new
axiom declarations in staged files (grep clean).

## Residuals / fences
- Assembled closure only (fetched owners + base stage + Slice B stage);
  no HEAD mirror, `lake build Aleph` / aggregate / DAG / import-boundary
  checks not run — same fence as PR #1531. Do not merge on this alone.
- Observer module remains import-free; its plain-form theorems duplicate
  Classifier content at statement level (deliberate, to avoid changing
  its dependency profile in this slice). Consolidation = add import +
  delete plain forms; that is a separate, owner-visible change.
- `KernelLe` triple naming and `sqNorm_sign_blind` duplicate statement
  left in place (crosswalk stability); recommended for a future
  deprecation-alias pass, not silent deletion.
- Representative-coverage necessity (uniform form) not proved; see above.
