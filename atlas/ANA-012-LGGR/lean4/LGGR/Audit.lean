import LGGR.ChordSquare
import LGGR.DescentAndTransport
import LGGR.FiberBounds
import LGGR.FiniteStages
import LGGR.GramProbes
import LGGR.JointCarriers
import LGGR.MathlibBridge
import LGGR.NumberedClaims
import LGGR.ObserverVisibility
import LGGR.PhoneFixtures
import LGGR.RationalProjections
import LGGR.Streaming
import Lean.Util.CollectAxioms
import Lean.Elab.Command

#print axioms MinkowskiRepair.diag_l1_iff
#print axioms MinkowskiRepair.diag_l2_sq_iff
#print axioms MinkowskiRepair.diag_linf_iff
#print axioms MinkowskiRepair.diag_zero_l1_iff
#print axioms MinkowskiRepair.diag_zero_l2_iff
#print axioms MinkowskiRepair.diag_zero_linf_iff
#print axioms MinkowskiRepair.diag_vanish_iff
#print axioms MinkowskiRepair.r2_l1_iff
#print axioms MinkowskiRepair.r2_l2_sq_iff
#print axioms MinkowskiRepair.r2_linf_iff
#print axioms MinkowskiRepair.skew_l1_iff
#print axioms MinkowskiRepair.skew_l2_sq_iff
#print axioms MinkowskiRepair.skew_linf_iff
#print axioms MinkowskiRepair.skew_vanish_iff
#print axioms MinkowskiRepair.skew_points_coincide_iff
#print axioms MinkowskiRepair.skew_pair_values
#print axioms MinkowskiRepair.skew_zero_l1_iff
#print axioms MinkowskiRepair.skew_zero_l2_iff
#print axioms MinkowskiRepair.skew_zero_linf_iff
#print axioms ObserverVisibility.tally_le_rawNorm
#print axioms ObserverVisibility.localGreen_of_globalGreen
#print axioms ObserverVisibility.allGreen_iff_kernel
#print axioms ObserverVisibility.rawNorm_eq_zero_of_allGreen
#print axioms ObserverVisibility.coverage_of_jointTrivial
#print axioms ObserverVisibility.ThreePatch.three_patch_witness
#print axioms ObserverVisibility.ThreePatch.rawNorm_scaled
#print axioms ObserverVisibility.ThreePatch.no_recovery_modulus
#print axioms ObserverVisibility.Coupled.full_coverage
#print axioms ObserverVisibility.Coupled.joint_kernel_nontrivial
#print axioms ObserverVisibility.Coupled.allGreen_forces_zero
#print axioms ObserverVisibility.QuotientWitness.repair_mass_ge_two
#print axioms ObserverVisibility.QuotientWitness.repair_mass_attained
#print axioms ObserverVisibility.QuotientWitness.omega_not_exact
#print axioms ObserverVisibility.MinkowskiQuotient.normLinf_le_normL2
#print axioms ObserverVisibility.MinkowskiQuotient.normL2_le_normL1
#print axioms ObserverVisibility.MinkowskiQuotient.norm_minkowski_chain
#print axioms ObserverVisibility.MinkowskiQuotient.quotient_residual_minkowski_chain
#print axioms ObserverVisibility.MinkowskiQuotient.quotient_attained_minkowski_chain
#print axioms ObserverVisibility.MinkowskiQuotient.general_normLinf_le_general_normL2
#print axioms ObserverVisibility.MinkowskiQuotient.general_normL2_le_general_normL1
#print axioms ObserverVisibility.MinkowskiQuotient.general_normL1_le_sqrt_card_mul_general_normL2
#print axioms ObserverVisibility.MinkowskiQuotient.general_norm_minkowski_chain
#print axioms ObserverVisibility.MinkowskiQuotient.general_normL1_le_card_mul_general_normLinf
#print axioms ObserverVisibility.MinkowskiQuotient.generalNormL1_equiv_comp
#print axioms ObserverVisibility.MinkowskiQuotient.generalNormL2_equiv_comp
#print axioms ObserverVisibility.MinkowskiQuotient.generalNormL1_sign_flip
#print axioms ObserverVisibility.MinkowskiQuotient.generalNormL2_sign_flip
#print axioms ObserverVisibility.MinkowskiQuotient.generalNormLinf_sign_flip
#print axioms ObserverVisibility.MinkowskiQuotient.quotient_residual_l1_isometry
#print axioms ObserverVisibility.MinkowskiQuotient.quotient_residual_l2_isometry
#print axioms ObserverVisibility.MinkowskiQuotient.generalNormL1_triangle
#print axioms ObserverVisibility.MinkowskiQuotient.generalNormLinf_triangle
#print axioms ObserverVisibility.MinkowskiQuotient.quotient_residual_l1_subadditive
#print axioms ObserverVisibility.MinkowskiQuotient.quotient_residual_linf_subadditive
#print axioms ObserverVisibility.master_soundness_iff
#print axioms ObserverVisibility.ThreePatch.scaledDefect_is_section_defect
#print axioms ObserverVisibility.ThreePatch.vector_no_recovery_modulus
#print axioms ObserverVisibility.NonlinearEvaluation.nonlinear_obs_contractive_bound
#print axioms ObserverVisibility.NonlinearEvaluation.nonlinear_lipschitz_obs_bound
#print axioms ObserverVisibility.NonlinearEvaluation.nonlinear_bilipschitz_quotient_lower_bound
#print axioms ObserverVisibility.NonlinearEvaluation.nonlinear_perturbed_residual_upper_bound
#print axioms ObserverVisibility.NonlinearEvaluation.nonlinear_perturbed_residual_lower_bound
#print axioms ObserverVisibility.CycleBlindSpot.cycleDefect_sum
#print axioms ObserverVisibility.CycleBlindSpot.cycleDefect_potential
#print axioms ObserverVisibility.CycleBlindSpot.realizable_iff_sum_eq_zero
#print axioms ObserverVisibility.CycleBlindSpot.cycle_blind_spot_dependence
#print axioms ObserverVisibility.CycleBlindSpot.cycle_unsound_of_finrank_lt
#print axioms ObserverVisibility.CycleBlindSpot.cycle_allGreen_iff_dependent
#print axioms ObserverVisibility.CycleBlindSpot.C3.gen_pairwise_independent
#print axioms ObserverVisibility.CycleBlindSpot.C3.gen_dependent
#print axioms ObserverVisibility.CycleBlindSpot.C3.false_green
#print axioms ObserverVisibility.CycleBlindSpot.C3.scaled_defect
#print axioms ObserverVisibility.CycleBlindSpot.transDefect_gauge
#print axioms ObserverVisibility.CycleBlindSpot.gauge_blind_spot_dependence
#print axioms ObserverVisibility.CycleBlindSpot.gaugeTrans_frame
#print axioms ObserverVisibility.CycleBlindSpot.holonomy_blind_spot_dependence
#print axioms ObserverVisibility.CycleBlindSpot.realizable_of_holonomy_surjective
#print axioms ObserverVisibility.CycleBlindSpot.unsound_of_holonomy_surjective
#print axioms ObserverVisibility.CycleBlindSpot.unsound_of_holonomy_fixed_point_free
#print axioms ObserverVisibility.CycleBlindSpot.SignFlip.unsound
#print axioms ObserverVisibility.Redundancy.allGreen_of_kernel_le
#print axioms ObserverVisibility.Redundancy.sound_iff_of_kernel_eq
#print axioms ObserverVisibility.Redundancy.augment_allGreen_iff
#print axioms ObserverVisibility.Redundancy.duplicate_allGreen_iff
#print axioms ObserverVisibility.Redundancy.augment_preserves_false_green
#print axioms ObserverVisibility.Redundancy.augment_cycle_allGreen_iff_dependent

#print axioms LGGR.reportKernel_eq_ker
#print axioms LGGR.gram_kernel
#print axioms LGGR.sum_pairwise_products
#print axioms LggrVII.factorization_iff_no_collision
#print axioms LggrIV.finite_stage_collision_iff
#print axioms ObserverVisibility.CycleBlindSpot.realizable_iff_holonomy_range
#print axioms LGGR.ChordSquare.cheapest_read

open Lean in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless Name.isPrefixOf `LGGR env.allImportedModuleNames[idx.toNat]! do continue
    if info.isAxiom then throwError "LGGR declares an axiom: {name}"
    unless info.isTheorem do continue
    let axs ← collectAxioms name
    for ax in axs do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "{name} depends on {ax}"
    count := count + 1
  if count == 0 then throwError "No LGGR theorems found"
  logInfo m!"Audited {count} theorem declarations, including private and generated lemmas."
