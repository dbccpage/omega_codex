import Aleph.IRSource
import Lean

#print axioms Aleph.Foundation.local_records_do_not_determine_incidence
#print axioms Aleph.Foundation.gluing_represents_finite_chain
#print axioms Aleph.Foundation.orientation_forget_obstruction
#print axioms Aleph.Foundation.forget_orientation_equal
#print axioms Aleph.Foundation.contraction_terminates_of_measure
#print axioms Aleph.Foundation.newman_confluent
#print axioms Aleph.Foundation.unique_normal_form_of_confluent

#print axioms Aleph.Exhaustion.isMin_minkowski
#print axioms Aleph.Exhaustion.isMax_minkowski
#print axioms Aleph.Exhaustion.minkowski_assoc
#print axioms Aleph.Exhaustion.Istar_add_closed
#print axioms Aleph.Exhaustion.Istar_indecomposable
#print axioms Aleph.Exhaustion.extremal_monoid_not_finitely_generated

#print axioms Aleph.Comparison.global_section_implies_closed_walk_survival
#print axioms Aleph.Comparison.bijective_holonomy_fixed_point_equiv
#print axioms Aleph.Comparison.spanning_tree_unique_descent
#print axioms Aleph.Comparison.natural_join_assoc
#print axioms Aleph.Comparison.W_concat
#print axioms Aleph.Comparison.naive_does_not_enforce_binding_equality
#print axioms Aleph.Comparison.endpoint_projection_exact_iff
#print axioms Aleph.Comparison.endpoint_projection_shared_overlap_exact_iff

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

#print axioms Aleph.TwoShipMemory.left_profile_preserved
#print axioms Aleph.TwoShipMemory.right_profile_preserved
#print axioms Aleph.TwoShipMemory.separate_profiles_exact
#print axioms Aleph.TwoShipMemory.joint_message_eq_iff
#print axioms Aleph.TwoShipMemory.joint_profile_preserved
#print axioms Aleph.TwoShipMemory.joint_message_exact
#print axioms Aleph.TwoShipMemory.diagonal_forces_injective
#print axioms Aleph.TwoShipMemory.histories_exact
#print axioms Aleph.TwoShipMemory.Q8.diagonal_left
#print axioms Aleph.TwoShipMemory.Q8.diagonal_right
#print axioms Aleph.TwoShipMemory.Q8.local_encoders_injective
#print axioms Aleph.TwoShipMemory.Q8.sign_loss
#print axioms Aleph.TwoShipMemory.Q8.relative_factor
#print axioms Aleph.TwoShipMemory.Q8.every_relative_history_occurs
#print axioms Aleph.TwoShipMemory.Q8.opposite_contrast_same_right_relative
#print axioms Aleph.TwoShipMemory.Q8.allHistories_complete
#print axioms Aleph.TwoShipMemory.Q8.joint_counts
#print axioms Aleph.TwoShipMemory.Q8.sign_composition
#print axioms Aleph.TwoShipMemory.Q8.no_homomorphic_section

-- Check all imported declarations owned by this package, including generated definitions.
open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  let mut theorems : Nat := 0
  for (name, info) in env.constants.toList do
    let some index := env.getModuleIdxFor? name | continue
    unless (`Aleph).isPrefixOf env.allImportedModuleNames[index.toNat]! do
      continue
    if info.isUnsafe then
      throwError "Unsafe declaration: {name}"
    if let .axiomInfo _ := info then
      throwError "Custom axiom: {name}"
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError "{name} depends on {axiomName}"
    checked := checked + 1
    if let .thmInfo _ := info then
      theorems := theorems + 1
  if checked = 0 then
    throwError "No standalone declarations found"
  logInfo m!"Axiom audit: {checked} declarations, including {theorems} theorems"
