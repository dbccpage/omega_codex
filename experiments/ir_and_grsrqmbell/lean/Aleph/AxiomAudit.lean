/-
  Aleph/AxiomAudit.lean
  Prints the exact axiom dependencies for every ledger theorem.
  Run with: `lake env lean Aleph/AxiomAudit.lean`
-/

import Aleph

-- Foundation (M01–M03, M05–M06)
#print axioms Aleph.Foundation.local_records_do_not_determine_incidence
#print axioms Aleph.Foundation.gluing_represents_finite_chain
#print axioms Aleph.Foundation.orientation_forget_obstruction
#print axioms Aleph.Foundation.forget_orientation_equal
#print axioms Aleph.Foundation.contraction_terminates_of_measure
#print axioms Aleph.Foundation.newman_confluent
#print axioms Aleph.Foundation.unique_normal_form_of_confluent

-- Exhaustion (E05–E06, E08–E09)
#print axioms Aleph.Exhaustion.isMin_minkowski
#print axioms Aleph.Exhaustion.isMax_minkowski
#print axioms Aleph.Exhaustion.minkowski_assoc
#print axioms Aleph.Exhaustion.Istar_add_closed
#print axioms Aleph.Exhaustion.Istar_indecomposable
#print axioms Aleph.Exhaustion.extremal_monoid_not_finitely_generated

-- Comparison Networks (W01–W03, W06–W09)
#print axioms Aleph.Comparison.global_section_implies_closed_walk_survival
#print axioms Aleph.Comparison.bijective_holonomy_fixed_point_equiv
#print axioms Aleph.Comparison.spanning_tree_unique_descent
#print axioms Aleph.Comparison.natural_join_assoc
#print axioms Aleph.Comparison.W_concat
#print axioms Aleph.Comparison.naive_does_not_enforce_binding_equality
#print axioms Aleph.Comparison.endpoint_projection_exact_iff
#print axioms Aleph.Comparison.endpoint_projection_shared_overlap_exact_iff

-- Aleph IR (A01–A14)
#print axioms Aleph.IR.equivD_equivalence
#print axioms Aleph.IR.equivD_congr
#print axioms Aleph.IR.equivD_maximal
#print axioms Aleph.IR.equivD_union
#print axioms Aleph.IR.quotient_sound
#print axioms Aleph.IR.unsound_iff_obstruction
#print axioms Aleph.IR.sound_surjective_factorization
#print axioms Aleph.IR.profile_complete_invariant
#print axioms Aleph.IR.subset_sat
#print axioms Aleph.IR.profile_sat
#print axioms Aleph.IR.sat_idem
#print axioms Aleph.IR.sat_unique_maximal
#print axioms Aleph.IR.equivL_unrestricted
#print axioms Aleph.IR.full_recovery_iff
#print axioms Aleph.IR.lift_exists_iff_receipt_sufficient
#print axioms Aleph.IR.obstruction_does_not_imply_repair
#print axioms Aleph.IR.receipt_coarsening_can_destroy_lift
#print axioms Aleph.IR.lift_requires_larger_carrier
#print axioms Aleph.IR.pigeonhole
#print axioms Aleph.IR.no_fixed_finite_receipt_budget
#print axioms Aleph.IR.internal_reducedness_not_external_adequacy
#print axioms Aleph.IR.receipt_equiv_characterizes_sufficiency

-- Counterexample Regression Checks (C01, C03–C05, C07–C11, C15–C17, Part 4)
#print axioms Aleph.Counterexamples.c01_local_records_not_composition
#print axioms Aleph.Counterexamples.c03_orientation_obstruction
#print axioms Aleph.Counterexamples.c04_boolean_blocking_quotient
#print axioms Aleph.Counterexamples.c05_single_role_reversing_gluing_irreducible
#print axioms Aleph.Counterexamples.c07_non_unique_exhaustion_depth
#print axioms Aleph.Counterexamples.c08_zero_one_not_in_Istar
#print axioms Aleph.Counterexamples.c09_four_vertex_tree_no_global_section
#print axioms Aleph.Counterexamples.c10_k4_three_color_closed_walk_no_global
#print axioms Aleph.Counterexamples.c11_ambiguous_transport_globally_realizable
#print axioms Aleph.Counterexamples.c15_incomplete_observable_region
#print axioms Aleph.Counterexamples.c16_non_unique_minimal_generators
#print axioms Aleph.Counterexamples.c17_same_receipt_noniso_refinements
#print axioms Aleph.Counterexamples.p4_three_history_clock_spin_underdetermination
