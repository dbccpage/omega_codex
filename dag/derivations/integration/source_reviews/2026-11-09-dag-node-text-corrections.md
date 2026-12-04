# DAG node text corrections (wave 1, slice S09)

Date: 2026-11-09. Scope: the `title` and `statement` fields of nine existing DERIVED nodes in `dag/derivation_dag.json`. No node, edge, Lean file or receipt was added, removed or edited.

Sources: verifier findings from integrating 19L57G1@217130a and H3V7N5QF@e38945d (units H3V-01..06, L57-paper-misc, L57-research-18/19/20/24, L57-textbook-02). Each defect was confirmed against the node's `artifacts.lean_file` before the edit. Each new statement names only declarations that grep finds in that file; a script checked every snake_case identifier in the new text against the file's `theorem`/`def` names.

Checks after the edit: `python3 scripts/validate_derivation_dag.py` passes.

## DER-70

Lean file: `fm/lean/WitnessedDifference/AdmissionCount.lean`

Evidence: `fm/lean/WitnessedDifference/AdmissionCount.lean` declares no budget, remaining-budget or spent-admission quantity (grep for `budget` and `conserv` returns nothing). Its laws are `every_step_potential_upper` (line 40, `potential b <= potential a + 1`), `every_step_mass_monotone` (line 43) and `potential_is_exact_aggregate_minimum` (line 115). The new text states the minimum's task, comparison class and cost.

Old title:

> Exact Admission Event Counting, Monotone Ledger Accumulation, and Budget Conservation Identities

New title:

> Exact Aggregate Admission Counting: Per-Step Potential Upper Bound, Mass Monotonicity, and Exact Change Minimum

Old statement:

> Constructive Lean 4.33.0 port of WitnessedDifference.AdmissionCount (12 theorems, zero sorry, zero Classical.choice): formalizes additive admission event counting across concatenated trace segments, establishing budget conservation initial_budget = remaining_budget + spent_admissions on accepted runs.

New statement:

> Constructive Lean 4.33.0 port of WitnessedDifference.AdmissionCount (12 theorems, zero sorry, zero Classical.choice) on aggregate totals (n, r, s, l) with potential n + r + s + 2l and mass r + s + l: every one of the eight aggregate steps raises the potential by at most 1 (every_step_potential_upper) and never lowers the mass (every_step_mass_monotone); runs compose additively (runs_compose) and inherit both bounds (every_run_potential_upper, every_run_mass_monotone). Exact minimum (potential_is_exact_aggregate_minimum): task = reach a target totals record from empty; comparison class = all finite Run traces of the eight aggregate steps; cost = number of steps; the explicit trace build_target attains the potential and from_empty_lower_bound bounds every run below. No budget identity or budget conservation law is stated in this module.

## DER-72

Lean file: `fm/lean/WitnessedDifference/WdpBatch10.lean`

Evidence: `WdpBatch10.lean` header lists L1-IMP-COMPLEX-FIELD and rungs 2a, 3, 4, 5. It has no transport-composition, trace-concatenation or quotient-coherence lemma (grep for `quotient`, `concatenat`, `composition` returns nothing). The new text names only declarations at lines 42-458.

Old title:

> WDP Batch 10 Synthesis: Multi-Step Transport Composition and Quotient Coherence

New title:

> WDP Batch 10 Synthesis: Complex-Field Dimension Selection, Stake-Declared Labels, First-Demand Index, and Rung Symmetry Step Law

Old statement:

> Constructive Lean 4.33.0 port of WitnessedDifference.WdpBatch10 (18 theorems, zero sorry, zero Classical.choice): extends WdpBatch9 with multi-step transport composition identities, guarded trace concatenation invariants, and quotient coherence lemmas.

New statement:

> Constructive Lean 4.33.0 port of WitnessedDifference.WdpBatch10 (18 theorems, zero sorry, zero Classical.choice) over the WdpBatch9 rung regime: composite dimension multiplicativity K_d(4) = K_d(2) * K_d(2) selects d = 2 and the Gaussian norm is multiplicative (composite_dimension_multiplicativity_selects_d_eq_two, gratNormSq_mul, l1_imp_complex_field_selection_and_gaussian_standin); the free stake carries no demand and supply preserves demands, while growth without instances generates apart pairs (free_stake_carries_no_demand, supply_preserves_demands, growth_generates_apart_of_no_insts, rung2a_stake_declared_label_and_growth_cases); the first-demand index is unique without decidability, is not a function of the reached regime, and a demand can cease (first_demand_unique, index_is_not_a_function_of_the_reached_regime, demand_can_cease, rung3_first_demand_index_uniqueness_and_countermodels); uniform stakes transport demand pairs along datum bijections while a non-uniform reader escapes (uniform_stake_transports_demand_pair, rung4_uniform_transport_and_nonuniform_escape); every valid step keeps the regime or adds one element (stepRung_eq_or_elems_succ, rung5_symmetry_step_law_and_both_ways_witness).

## DER-73

Lean file: `fm/lean/WitnessedDifference/WdpBatch11.lean`

Evidence: `WdpBatch11.lean` header lists rungs 6-10. There is no window, glueing or subadditivity content (grep returns nothing). `size_iso` (line 160) takes `hIso : sameComponentCounts r1 r2`, defined at line 151 as equality of `data` and of four list lengths, so the iso is assumed as count equality.

Old title:

> WDP Batch 11 Synthesis: Windowed Obstruction Bounds and Local-Global Glueing Certificates

New title:

> WDP Batch 11 Synthesis: Succession Counts, Duration Readings, Element Count Across Component-Count Isomorphism, Two-Ness, and Exhaustion

Old statement:

> Constructive Lean 4.33.0 port of WitnessedDifference.WdpBatch11 (12 theorems, zero sorry, zero Classical.choice): extends WdpBatch10 with finite-window obstruction bounds, local-global overlap compatibility certificates, and additive defect subadditivity.

New statement:

> Constructive Lean 4.33.0 port of WitnessedDifference.WdpBatch11 (12 theorems, zero sorry, zero Classical.choice) covering rungs 6-10 over the WdpBatch10 rung regime: the change indicator of a valid step equals the element-count difference and the admitting count is at most the every count (stepRung_change_eq_elems_diff, admittingCount_le_everyCount, rung6_succession_element_count_and_countermodels); duration under the CHANGING reading with gap countermodels (rung7_duration_under_changing_and_gap_countermodels); size_iso derives equal rungElems from the hypothesis sameComponentCounts (equal data and equal form, instance, rule and requirement list lengths), which it assumes and does not construct from a regime isomorphism, and no_return_class_and_recurrence_is_stutter excludes return to a component-count class (rung8_element_count_across_iso_and_clean_stutter); observational collapse is an equivalence with explicit two-ness stage bounds (collapsedRung_equivalence, rung9_twoness_observational_classes_and_stage_bounds); a form is exhausted iff it distinguishes no admitted pair and a uniform rule exhausts its form (exhausted_iff_not_distinguishes, uniform_rule_exhausts_form, rung10_exhaustion_and_responder_move_witness).

## DER-74

Lean file: `fm/lean/WitnessedDifference/WdpBatch12.lean`

Evidence: `WdpBatch12.lean` header lists PGW-C1-ENGINE-CLASS-144, PG-WDP-GENESIS-BRIDGE-OBLIGATIONS, TFQ-0385 and the O02/O04 bridge slices. There is no Bianchi, holonomy or Gauss-Bonnet content (grep returns nothing).

Old title:

> WDP Batch 12 Synthesis: Simplicial Bianchi Conservation and Curvature-Holonomy Coupling

New title:

> WDP Batch 12 Synthesis: Engine Class Census, Scoped Bridge Slices, Uniform-Rule Separation Erasure, and Exact Born Numerator Readout

Old statement:

> Constructive Lean 4.33.0 port of WitnessedDifference.WdpBatch12 (18 theorems, zero sorry, zero Classical.choice): extends WdpBatch11 with simplicial Bianchi conservation identities, curvature-holonomy coupling relations, and discrete Gauss-Bonnet invariant checks.

New statement:

> Constructive Lean 4.33.0 port of WitnessedDifference.WdpBatch12 (18 theorems, zero sorry, zero Classical.choice): the 144-member engine declaration census has capability counts between 6 and 10 and no member is included in its opposite-measure partner, so the class has no initial member (engineCapCount1_bounds, engine_not_subset_opposite_measure, c1_engine_class_144_and_no_initial); a scoped finite bridge slice in which symmetrised pair defect is not a directed-step certificate while identity adjacency is, and diamond schedule totals agree iff the price curl vanishes (bridgePairDefect_false_iff, bridgeIdAdj_is_cert, bridgePairDefect_not_directed_step_cert, diamond_price_curl_zero_iff, pg_wdp_genesis_bridge_scoped_finite_slice); a uniform rule erases separation without return (tfq_0385_uniform_rule_erases_separation_and_no_return); preservation-reflection maps compose and a cost collision refutes preservation-reflection (o02_preservation_reflection_comp, o02_collision_refutes_preservation_reflection, wdp_bridge_o02_scoped_preservation_reflection_characterization); exact Gaussian-integer 2x2 Born Gram-trace numerator identity with a diagonal-readout countermodel (int_sq_nonneg, gintNormSq_nonneg, gmatFrobSq_nonneg, gintMul_conj_left_re, gmat_born_numerator_identity, wdp_bridge_o04_scoped_operational_readout_and_countermodel). No simplicial Bianchi, curvature-holonomy or Gauss-Bonnet statement appears in this module.

## DER-16

Lean file: `fm/lean/Studies/InternalMetatheory.lean`

Evidence: `InternalMetatheory.lean` line 310: `d20_unique_compliant : allDescs.filter compliantB = [kernelDesc] /\ ...` is a uniqueness statement over the 64 descriptors in `allDescs`. No arrow or factorization structure is declared, so 'initiality' overstates it. The legacy refutation is in 19L57G1@217130a `lean4/Derivation/ControllerCategory.lean` (unit map L57-lean4-code/controller-category: constant simulation refutes initiality of the full controller over 1024 event grammars).

Old title:

> Six-Guard Constitutional Self-Description, Behavioral Initiality, and Conservative Retract

New title:

> Six-Guard Constitutional Self-Description, Class-Relative Uniqueness over the 64-Descriptor Six-Probe Class, and Conservative Retract

Old statement:

> Operational support supp determines single-step and multi-step replay; the 6-boolean descriptor kernelDesc executes under the family interpreter interpStep to the exact sealed step function (interp_describe); across all 64 descriptors in allDescs, kernelDesc is the unique descriptor passing all six behavioral probes (dedupAdmit, guardRequire, guardAccept, gateBudget, gateLicense, certRefusal), each guard has an independent countermodel failing only its dedicated probe, and the panel-extended kernel CWorld retracts conservatively to World on base events.

New statement:

> Operational support supp determines single-step and multi-step replay; the 6-boolean descriptor kernelDesc executes under the family interpreter interpStep to the exact sealed step function (interp_describe); across all 64 descriptors in allDescs, kernelDesc is the unique descriptor passing all six behavioral probes (dedupAdmit, guardRequire, guardAccept, gateBudget, gateLicense, certRefusal), each guard has an independent countermodel failing only its dedicated probe, and the panel-extended kernel CWorld retracts conservatively to World on base events. The uniqueness (d20_unique_compliant) is relative to the 64-descriptor six-probe class allDescs and is not an initiality theorem; the legacy 19L57G1@217130a ControllerCategory census over 1024 event grammars refutes initiality of the full controller, and that larger class is not modelled here.

## DER-17

Lean file: `fm/lean/Studies/InternalMetatheory.lean`

Evidence: `InternalMetatheory.lean` line 141: `supp w = <data, views, reqs, refusals, budget, augLicensed>` omits `notes`. Lines 541-543: `diagEvent` returns `{ w with notes := List.replicate (maxNote ns + 1) 0 }`, and `tower_persists` (line 548) compares `notes.length` only. The difference is invisible to `supp`.

Old title:

> Effectual-Outside Dichotomy, Panel Equivalence, and Interpreter Diagonal Non-Exhaustion

New title:

> (unchanged)

Old statement:

> Worlds agreeing on operational support replay to identical support and identical violation/quiescence verdicts, whereas panel re-entry grows the represented view store by the re-entered panel size (effectual_outside_dichotomy); panel signature agreement is an equivalence relation; no internal evaluator eval : Code -> Code -> Bool represents its own diagonal negation diagNeg, and for any finite code list cs : List C and evaluator ev : C -> World -> Event -> World, diagEvent cs ev differs from every c in cs at (genesis, note 0), while Option ConstitutionDesc provides a typed refusal extension evalOpt.

New statement:

> Worlds agreeing on operational support replay to identical support and identical violation/quiescence verdicts, whereas panel re-entry grows the represented view store by the re-entered panel size (effectual_outside_dichotomy); panel signature agreement is an equivalence relation; no internal evaluator eval : Code -> Code -> Bool represents its own diagonal negation diagNeg, and for any finite code list cs : List C and evaluator ev : C -> World -> Event -> World, diagEvent cs ev differs from every c in cs at (genesis, note 0), while Option ConstitutionDesc provides a typed refusal extension evalOpt. The diagonal world diagEvent cs ev w e changes only the notes field of w, which lies outside supp; tower_persists therefore exhibits a support-invisible difference (in notes length) from every listed code, not a semantic incompleteness of the operational support.

## DER-40

Lean file: `fm/lean/Math/WitnessedDifference/ContextReflection.lean`

Evidence: `ContextReflection.lean` declares none of `run_empty`, `run_append`, `context_kernel_refl`, `context_kernel_symm`, `context_kernel_trans`, `empty_word_kernel_iff_observation`, `enlarged_words_refine_kernel`, `empty_included_refines_observation`, `all_words_kernel_invariant`, `constant_context_collapses_pairs`, `identity_only_no_strict_refinement`, `single_step_separation_witness`, `multi_step_horizon_lower_bound` or `reflection_requires_separating_context`. The file (lines 35-177) is a relation-coarsening reflection with `reflection_initial` and `no_reflecting_completion`. The new text names only the 14 theorems that are in the node's lean_theorems list.

Old title:

> Witnessed-Difference Context-Word Kernel Refinement, Pair-Resolution Budget Lower Bounds, and Unconditional Refinement Failure

New title:

> Witnessed-Difference Relation-Coarsening Reflection: Congruence Completion Initiality and Reflecting-Unit Obstruction

Old statement:

> In fm/lean/Math/WitnessedDifference/ContextReflection.lean, establishes context-word observation kernel properties and append/empty laws (run_empty, run_append, context_kernel_refl, context_kernel_symm, context_kernel_trans, empty_word_kernel_iff_observation), monotone kernel refinement under word-set enlargement and closure under identity/all-words (enlarged_words_refine_kernel, empty_included_refines_observation, all_words_kernel_invariant), pair-resolution counting and horizon budget lower bounds, and explicit countermodels to unconditional strict refinement when contexts are constant or collapsing (constant_context_collapses_pairs, identity_only_no_strict_refinement, single_step_separation_witness, multi_step_horizon_lower_bound, reflection_requires_separating_context).

New statement:

> In fm/lean/Math/WitnessedDifference/ContextReflection.lean, systems with an equivalence relation and a context action form a category with extensional arrows (hom_ext, identity_left, identity_right, composition_associative); the closure reflection is congruent and the unit preserves the closure (reflection_congruent, closure_preserved); for arbitrary carriers the reflection is initial among arrows from S into congruent systems (reflection_initial) and is functorial and natural (reflection_identity, reflection_composition, unit_natural); a profile-reflecting arrow into a congruent system forces S to be congruent already, so a noncongruent system has no reflecting completion (reflecting_unit_requires_congruence, no_reflecting_completion), with an explicit 3-state countermodel (countermodel_noncongruent, countermodel_has_no_reflecting_initial_object).

## DER-41

Lean file: `fm/lean/Math/WitnessedDifference/FaithfulRepresentation.lean`

Evidence: `FaithfulRepresentation.lean` has no profile map, profile quotient or 3-state escape countermodel (grep for `profile` and `escape` returns nothing). Its 20 theorems (lines 51-249) cover transported soundness, coverage, fair search and guarded reentry.

Old title:

> Witnessed-Difference Faithful Profile Representation, Quotient Profile Injectivity, and 3-State Unfaithful Escape Countermodels

New title:

> Witnessed-Difference Faithful Representation: Transported Soundness, Coverage-Relative Search Completeness, and Guarded Reentry Budget

Old statement:

> In fm/lean/Math/WitnessedDifference/FaithfulRepresentation.lean, characterizes faithful state-to-profile representation and injective descent to the profile quotient, establishes when dynamics descend deterministically along a profile map versus when same-profile states escape to distinct successor profiles, and constructs concrete 3-state countermodels separating static profile faithfulness from dynamic update congruence.

New statement:

> In fm/lean/Math/WitnessedDifference/FaithfulRepresentation.lean, soundness transports along every history of witness-system transports (transported_sound, every_history_sound); with soundness and forward coverage a solution exists iff the final system accepts a certificate, and target emptiness reflects back only with coverage (solution_iff_certificate, reflected_exhaustion), while soundness alone can discard the sole solution (soundness_does_not_give_coverage); finite scans are sound and exhaustive (scan_sound, scan_none_iff, finite_exhaustion); fair enumerations test every certificate in a finite prefix and give coverage-relative search completeness (enumeration_prefix_contains, fair_certificate_eventually_tested, fair_finite_prefix_discovery, faithful_fair_search_complete), and interleaving retains proposals within a length bound (interleave_retains, interleave_length_bound); guarded reentry keeps anchor and ceiling, spends one unit per step within the ceiling, refuses changed anchors and cannot reset (reentry_invariants, reentry_budget_bound, changed_anchor_refused, reentry_cannot_reset); a whole-space formal repair need not solve, while a realized zero candidate is sound (whole_space_repair_does_not_solve, realized_repair_is_sound).

## DER-43

Lean file: `fm/lean/Math/WitnessedDifference/ObserverDescent.lean`

Evidence: `ObserverDescent.lean` declares no kernel-inclusion descent and no `Quotient.ind` factorization (grep for `Quotient`, `kernel` and `fiber` returns nothing). Its six theorems (lines 27-99) are sheaf/glue statements with a Bool countermodel.

Old title:

> Witnessed-Difference Observer Kernel Descent, Unique Quotient Factorization, and Cross-Fiber Collapse Obstruction

New title:

> Witnessed-Difference Constrained Pointwise Observer Descent: Sheaf Condition Split, Unique Union Glue, and Admissibility Countermodel

Old statement:

> In fm/lean/Math/WitnessedDifference/ObserverDescent.lean, establishes the necessary and sufficient kernel-inclusion condition for an observer readout or update map to descend across a quotient projection, uniqueness of the factored quotient map via Quotient.ind, and explicit obstruction witnesses whenever two states in the same fiber produce distinct target observations.

New statement:

> In fm/lean/Math/WitnessedDifference/ObserverDescent.lean, the cover sheaf condition is equivalent to existence plus separation of glued sections (sheaf_iff_existence_and_separated); with an explicit owner selector supplying the cover, compatible local sections have a pointwise union that restricts to each section and is the unique glued report (union_restricts, glued_report_unique); a constrained target family admits a glue exactly when that union is admissible (constrained_glue_iff_union_admissible); a Bool countermodel has compatible sections and no global glue satisfying the equality constraint, so compatibility does not force admissibility (equality_constraint_countermodel_compatible, equality_constraint_countermodel_no_global).
