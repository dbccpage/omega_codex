/-
Audit.lean — complete axiom audit (PR #1285 remediation).

Every `theorem` declaration in every retained module (active and
retired-legacy) appears exactly once below: 410 theorems across
13 modules (381 active + 29 retired legacy). Generated inventory;
regenerate by parsing `^theorem` with namespace stack per module.
Standard-core axioms (`propext`, `Classical.choice`, `Quot.sound`)
may appear where core lemmas/tactics use them; reported, not hidden.
No custom axioms, no `sorry`/`admit`/`native_decide` (grep-verified).
-/

import AlephMonster.Genesis
import AlephMonster.Engine
import AlephMonster.UniversalLift
import AlephMonster.Unit
import AlephMonster.Arithmetic
import AlephMonster.EulerCore
import AlephMonster.ToyGriess
import AlephMonster.Rivals
import AlephMonster.Moonshine
import AlephMonster.MetaSynthesis
import AlephMonster.LiftForget
import AlephMonster.RoundTrip
import AlephMonster.Scalars


-- Genesis
#print axioms AlephMonster.Genesis.ne_of_irrefl_witness
#print axioms AlephMonster.Genesis.exists_two_distinct_of_irrefl_witness
#print axioms AlephMonster.Genesis.residual_const_forget
#print axioms AlephMonster.Genesis.not_isDistinction_of_const
#print axioms AlephMonster.Genesis.exists_two_distinct_of_isDistinction
#print axioms AlephMonster.Genesis.not_residual_of_separated
#print axioms AlephMonster.Genesis.exists_separating_forget_prop
#print axioms AlephMonster.Genesis.first_distinction_of_irrefl_witness
#print axioms AlephMonster.Genesis.constFalseOp_no_unit
#print axioms AlephMonster.Genesis.negLeftOp_not_assoc
#print axioms AlephMonster.Genesis.negLeftOp_not_comm

-- Engine
#print axioms AlephMonster.Engine.residual_irrefl
#print axioms AlephMonster.Engine.residual_symm
#print axioms AlephMonster.Engine.injective_iff_no_residual
#print axioms AlephMonster.Engine.collision_blocks_factors
#print axioms AlephMonster.Engine.fiberConstant_of_factors
#print axioms AlephMonster.Engine.factors_unique_on_image
#print axioms AlephMonster.Engine.injective_of_section
#print axioms AlephMonster.Engine.surjective_of_retraction
#print axioms AlephMonster.Engine.bijective_of_mutual_inverse
#print axioms AlephMonster.Engine.uf_compose_iff
#print axioms AlephMonster.Engine.roundtrip_idempotent
#print axioms AlephMonster.Engine.roundtrip_residual_or_eq
#print axioms AlephMonster.Engine.factors_of_fiberConstant_of_section
#print axioms AlephMonster.Engine.factors_iff_fiberConstant_of_nonempty
#print axioms AlephMonster.Engine.factors_iff_fiberConstant_of_surjective
#print axioms AlephMonster.Engine.residual_refine_subset
#print axioms AlephMonster.Engine.residual_refine_separated
#print axioms AlephMonster.Engine.refinement_strict_at_collision
#print axioms AlephMonster.Engine.residual_refine_eq_of_factors
#print axioms AlephMonster.Engine.factors_iff_no_separated_residual
#print axioms AlephMonster.Engine.forgetBoolUnit_section
#print axioms AlephMonster.Engine.lift_after_forget_not_id
#print axioms AlephMonster.Engine.forgetBoolUnit_residual
#print axioms AlephMonster.Engine.snd_not_factors_fst
#print axioms AlephMonster.Engine.GaloisPair.lift_monotone
#print axioms AlephMonster.Engine.GaloisPair.forget_monotone
#print axioms AlephMonster.Engine.GaloisPair.forget_lift_inflationary
#print axioms AlephMonster.Engine.GaloisPair.lift_forget_deflationary
#print axioms AlephMonster.Engine.GaloisPair.forget_lift_monotone
#print axioms AlephMonster.Engine.GaloisPair.lift_forget_monotone
#print axioms AlephMonster.Engine.GaloisPair.forget_lift_idempotent_le
#print axioms AlephMonster.Engine.GaloisPair.lift_forget_idempotent_le
#print axioms AlephMonster.Engine.GaloisPair.forget_lift_idempotent_of_antisymm
#print axioms AlephMonster.Engine.GaloisPair.lift_forget_idempotent_of_antisymm
#print axioms AlephMonster.Engine.ClosureOp.cl_isClosed
#print axioms AlephMonster.Engine.ClosureOp.closure_least_closed
#print axioms AlephMonster.Engine.FreeLift.existsUnique_forget
#print axioms AlephMonster.Engine.FreeLift.η_injective
#print axioms AlephMonster.Engine.FreeLift.endo_eq_id
#print axioms AlephMonster.Engine.FreeLift.η_forget_eq_id
#print axioms AlephMonster.Engine.FreeLift.forget_twoSided_inverse
#print axioms AlephMonster.Engine.FreeLift.freeLift_unit_bijective
#print axioms AlephMonster.Engine.FreeLift.η_isBijective
#print axioms AlephMonster.Engine.FreeLift.no_residual_η
#print axioms AlephMonster.Engine.FreeLift.no_residual_forget
#print axioms AlephMonster.Engine.FreeLift.existsUnique_counit
#print axioms AlephMonster.Engine.FreeLift.unique_iso

-- UniversalLift
#print axioms AlephMonster.UniversalLift.Refinement.residual_refined_subset
#print axioms AlephMonster.UniversalLift.Refinement.separated_not_residual
#print axioms AlephMonster.UniversalLift.Extension.not_surjective_of_missed
#print axioms AlephMonster.UniversalLift.Extension.no_residual_of_injective
#print axioms AlephMonster.UniversalLift.Extension.bijective_of_freeLift
#print axioms AlephMonster.UniversalLift.UniversalExtension.restrict_injective_up_to_eq
#print axioms AlephMonster.UniversalLift.UniversalExtension.extend_injective_up_to_eq
#print axioms AlephMonster.UniversalLift.UniversalExtension.extend_unique
#print axioms AlephMonster.UniversalLift.UniversalExtension.extend_natural
#print axioms AlephMonster.UniversalLift.UniversalExtension.extend_id
#print axioms AlephMonster.UniversalLift.UniversalExtension.extend_comp
#print axioms AlephMonster.UniversalLift.UniversalExtension.restrict_surjective_up_to_eq

-- Unit
#print axioms AlephMonster.UnitalAlgebra.zero_add
#print axioms AlephMonster.UnitalAlgebra.mul_zero
#print axioms AlephMonster.UnitalAlgebra.zero_mul
#print axioms AlephMonster.UnitalAlgebra.smul_zero_elem
#print axioms AlephMonster.UnitalAlgebra.carrier_nonempty
#print axioms AlephMonster.UnitalAlgebra.empty_carrier_no_unital_algebra
#print axioms AlephMonster.UnitalAlgebra.unit_unique_op
#print axioms AlephMonster.UnitalAlgebra.eq_one_of_isUnit
#print axioms AlephMonster.UnitalAlgebra.map_one_of_mul_pres_surj
#print axioms AlephMonster.UnitalAlgebra.automorphism_fixes_one
#print axioms AlephMonster.UnitalAlgebra.map_smul_one_of_scalar_linear
#print axioms AlephMonster.UnitalAlgebra.scalar_line_mul
#print axioms AlephMonster.UnitalAlgebra.scalar_line_add
#print axioms AlephMonster.UnitalAlgebra.scalar_line_mul_comm
#print axioms AlephMonster.UnitalAlgebra.scalar_line_mul_assoc
#print axioms AlephMonster.UnitalAlgebra.scalar_line_add_comm
#print axioms AlephMonster.UnitalAlgebra.scalar_line_add_assoc
#print axioms AlephMonster.UnitalAlgebra.scalar_line_smul
#print axioms AlephMonster.UnitalAlgebra.scalar_line_zero_one
#print axioms AlephMonster.UnitalAlgebra.scalarLine_zero
#print axioms AlephMonster.UnitalAlgebra.scalarLine_one
#print axioms AlephMonster.UnitalAlgebra.scalarLine_injective_of_zero_ne_one
#print axioms AlephMonster.UnitalAlgebra.zero_ne_one_of_scalarLine_injective
#print axioms AlephMonster.UnitalAlgebra.scalarLine_injective_iff
#print axioms AlephMonster.UnitalAlgebra.generated_mono
#print axioms AlephMonster.UnitalAlgebra.generated_idempotent
#print axioms AlephMonster.UnitalAlgebra.generated_empty
#print axioms AlephMonster.UnitalAlgebra.generatedZeroSeeded_empty
#print axioms AlephMonster.UnitalAlgebra.generatedBare_empty
#print axioms AlephMonster.UnitalAlgebra.generated_empty_three_way
#print axioms AlephMonster.trivialAlgebra_scalarLine_residual
#print axioms AlephMonster.trivialAlgebra_scalarLine_not_injective
#print axioms AlephMonster.ratAlgebra_scalarLine_no_residual
#print axioms AlephMonster.nonAssocNonComm_not_assoc
#print axioms AlephMonster.nonAssocNonComm_not_comm
#print axioms AlephMonster.nonAssoc_no_assoc_extension

-- Arithmetic
#print axioms AlephMonster.Arithmetic.AddCommGroup.zero_add
#print axioms AlephMonster.Arithmetic.AddCommGroup.neg_add_cancel
#print axioms AlephMonster.Arithmetic.AddCommGroup.neg_unique
#print axioms AlephMonster.Arithmetic.AddCommGroup.neg_neg
#print axioms AlephMonster.Arithmetic.AddCommGroup.neg_add
#print axioms AlephMonster.Arithmetic.AddCommGroup.add_add_neg_cancel
#print axioms AlephMonster.Arithmetic.AddCommGroup.add_left_cancel
#print axioms AlephMonster.Arithmetic.CommRing.zero_add
#print axioms AlephMonster.Arithmetic.CommRing.one_mul
#print axioms AlephMonster.Arithmetic.CommRing.mul_add
#print axioms AlephMonster.Arithmetic.CommRing.neg_add_cancel
#print axioms AlephMonster.Arithmetic.CommRing.add_add_add_comm
#print axioms AlephMonster.Arithmetic.CommRing.neg_unique
#print axioms AlephMonster.Arithmetic.CommRing.neg_neg
#print axioms AlephMonster.Arithmetic.CommRing.add_left_cancel
#print axioms AlephMonster.Arithmetic.CommRing.mul_zero
#print axioms AlephMonster.Arithmetic.CommRing.zero_mul
#print axioms AlephMonster.Arithmetic.CommRing.neg_mul
#print axioms AlephMonster.Arithmetic.CommRing.mul_neg
#print axioms AlephMonster.Arithmetic.CommRing.mul_mul_mul_comm
#print axioms AlephMonster.Arithmetic.CommRing.eq_of_mul_eq_mul_of_unit
#print axioms AlephMonster.Arithmetic.CommRing.inv_unique
#print axioms AlephMonster.Arithmetic.CommRing.mul_inv_mul
#print axioms AlephMonster.Arithmetic.CommRing.div_eq_div_of_cross
#print axioms AlephMonster.Arithmetic.RingHom.map_zero
#print axioms AlephMonster.Arithmetic.RingHom.map_neg
#print axioms AlephMonster.Arithmetic.commRingInt_mul
#print axioms AlephMonster.Arithmetic.commRingInt_add
#print axioms AlephMonster.Arithmetic.commRingInt_one
#print axioms AlephMonster.Arithmetic.commRingRat_mul
#print axioms AlephMonster.Arithmetic.commRingRat_add
#print axioms AlephMonster.Arithmetic.commRingRat_one
#print axioms AlephMonster.Arithmetic.commRingRat_neg
#print axioms AlephMonster.Arithmetic.NNO.induction
#print axioms AlephMonster.Arithmetic.NNO.s_ne_z
#print axioms AlephMonster.Arithmetic.NNO.s_injective
#print axioms AlephMonster.Arithmetic.NNO.eq_z_or_succ
#print axioms AlephMonster.Arithmetic.junk_induction_fails
#print axioms AlephMonster.Arithmetic.junk_no_iter
#print axioms AlephMonster.Arithmetic.nat_add_eq_zero
#print axioms AlephMonster.Arithmetic.nat_no_add_inv_one
#print axioms AlephMonster.Arithmetic.int_add_inv_one
#print axioms AlephMonster.Arithmetic.int_neg_one_ne_one
#print axioms AlephMonster.Arithmetic.int_neg_one_mul_neg_one
#print axioms AlephMonster.Arithmetic.residual_natCast_empty
#print axioms AlephMonster.Arithmetic.int_grothendieck_universal
#print axioms AlephMonster.Arithmetic.int_no_inv_two
#print axioms AlephMonster.Arithmetic.rat_inv_two
#print axioms AlephMonster.Arithmetic.residual_intCast_empty
#print axioms AlephMonster.Arithmetic.rat_neg_one_ne_one
#print axioms AlephMonster.Arithmetic.rat_neg_one_mul_neg_one
#print axioms AlephMonster.Arithmetic.rat_add_inv_unique
#print axioms AlephMonster.Arithmetic.int_mul_eq_zero
#print axioms AlephMonster.Arithmetic.rat_mul_ne_zero
#print axioms AlephMonster.Arithmetic.rat_mul_inv_unique
#print axioms AlephMonster.Arithmetic.rat_no_sqrt_neg_one
#print axioms AlephMonster.Arithmetic.rat_localization_universal_data
#print axioms AlephMonster.Arithmetic.rat_localization_universal
#print axioms AlephMonster.Arithmetic.additive_map_zero
#print axioms AlephMonster.Arithmetic.ringHom_intCast_inv_mul
#print axioms AlephMonster.Arithmetic.natIntExtension_missed_neg_one
#print axioms AlephMonster.Arithmetic.natCast_not_surjective
#print axioms AlephMonster.Arithmetic.intRatExtension_missed_half
#print axioms AlephMonster.Arithmetic.intCast_not_surjective
#print axioms AlephMonster.Arithmetic.AddCommGroup.add_add_add_comm
#print axioms AlephMonster.Arithmetic.AddCommGroup.neg_zero
#print axioms AlephMonster.Arithmetic.AddCommGroup.add_add_add_neg_cancel
#print axioms AlephMonster.Arithmetic.additive_map_zero_of
#print axioms AlephMonster.Arithmetic.IntPairs.mk_eq_mk
#print axioms AlephMonster.Arithmetic.IntPairs.add_mk
#print axioms AlephMonster.Arithmetic.IntPairs.neg_mk
#print axioms AlephMonster.Arithmetic.intPairs_grothendieck_universal
#print axioms AlephMonster.Arithmetic.intPairsToInt_mk
#print axioms AlephMonster.Arithmetic.intToIntPairs_intPairsToInt
#print axioms AlephMonster.Arithmetic.intPairsToInt_intToIntPairs
#print axioms AlephMonster.Arithmetic.intPairsToInt_add
#print axioms AlephMonster.Arithmetic.natIntPairsExtension_missed
#print axioms AlephMonster.Arithmetic.intPairs_ofNat_not_surjective
#print axioms AlephMonster.Arithmetic.RatPairs.mk_eq_mk
#print axioms AlephMonster.Arithmetic.RatPairs.add_mk
#print axioms AlephMonster.Arithmetic.RatPairs.mul_mk
#print axioms AlephMonster.Arithmetic.RatPairs.neg_mk
#print axioms AlephMonster.Arithmetic.ringHom_ratPairs_inv_mul
#print axioms AlephMonster.Arithmetic.ratPairs_localization_universal_data
#print axioms AlephMonster.Arithmetic.ratPairsToRat_mk
#print axioms AlephMonster.Arithmetic.ratToRatPairs_ratPairsToRat
#print axioms AlephMonster.Arithmetic.ratPairsToRat_ratToRatPairs
#print axioms AlephMonster.Arithmetic.ratPairsToRat_add
#print axioms AlephMonster.Arithmetic.ratPairsToRat_mul
#print axioms AlephMonster.Arithmetic.intRatPairsExtension_missed
#print axioms AlephMonster.Arithmetic.ratPairs_ofInt_not_surjective
#print axioms AlephMonster.Arithmetic.Nat.toNatC_toNat
#print axioms AlephMonster.Arithmetic.NatC.toNat_toNatC

-- EulerCore
#print axioms AlephMonster.EulerCore.QGauss.i_mul_i
#print axioms AlephMonster.EulerCore.QGauss.neg_one_ne_one
#print axioms AlephMonster.EulerCore.QGauss.neg_one_mul_neg_one
#print axioms AlephMonster.EulerCore.QGauss.residual_inl_empty
#print axioms AlephMonster.EulerCore.QGauss.snd_not_factors_fst
#print axioms AlephMonster.EulerCore.QGauss.rat_sq_nonneg
#print axioms AlephMonster.EulerCore.QGauss.rat_sum_sq_eq_zero
#print axioms AlephMonster.EulerCore.QGauss.mul_inv_cancel
#print axioms AlephMonster.EulerCore.QGauss.mul_eq_zero
#print axioms AlephMonster.EulerCore.QGauss.eq_inl_add_inl_mul_i
#print axioms AlephMonster.EulerCore.QGauss.qgauss_universal
#print axioms AlephMonster.EulerCore.qgauss_scalarLine_eq_inl
#print axioms AlephMonster.EulerCore.EulerTerm.exp_iPi_add_self
#print axioms AlephMonster.EulerCore.EulerTerm.exp_iPi_ne_one
#print axioms AlephMonster.EulerCore.EulerTerm.exp_iPi_add_one_eq_zero
#print axioms AlephMonster.EulerCore.EulerTerm.euler_transport
#print axioms AlephMonster.EulerCore.paritySign_add
#print axioms AlephMonster.EulerCore.ratQGaussExtension_missed_i
#print axioms AlephMonster.EulerCore.inl_not_surjective

-- ToyGriess
#print axioms AlephMonster.ToyGriess.toQuad_sum_zero
#print axioms AlephMonster.ToyGriess.toQuad_injective
#print axioms AlephMonster.ToyGriess.toQuad_surjective_onto
#print axioms AlephMonster.ToyGriess.bullet_sum_zero
#print axioms AlephMonster.ToyGriess.bullet3_eq
#print axioms AlephMonster.ToyGriess.thirdCoord_mulToy
#print axioms AlephMonster.ToyGriess.mulToy_comm
#print axioms AlephMonster.ToyGriess.mulToy_one_mul
#print axioms AlephMonster.ToyGriess.mulToy_mul_one
#print axioms AlephMonster.ToyGriess.mulToy_zero_mul
#print axioms AlephMonster.ToyGriess.mulToy_mul_zero
#print axioms AlephMonster.ToyGriess.mulToy_add_left
#print axioms AlephMonster.ToyGriess.mulToy_add_right
#print axioms AlephMonster.ToyGriess.addToy_negToy
#print axioms AlephMonster.ToyGriess.negToy_addToy
#print axioms AlephMonster.ToyGriess.algToy_scalar_line
#print axioms AlephMonster.ToyGriess.nonassoc_left_value
#print axioms AlephMonster.ToyGriess.nonassoc_right_value
#print axioms AlephMonster.ToyGriess.mulToy_not_assoc
#print axioms AlephMonster.ToyGriess.exists_nonassoc_triple
#print axioms AlephMonster.ToyGriess.formToy_comm
#print axioms AlephMonster.ToyGriess.formToy_assoc
#print axioms AlephMonster.ToyGriess.formToy_add_left
#print axioms AlephMonster.ToyGriess.formToy_smul_left
#print axioms AlephMonster.ToyGriess.formToy_nondegenerate
#print axioms AlephMonster.ToyGriess.formToy_one_right
#print axioms AlephMonster.ToyGriess.permId_aut
#print axioms AlephMonster.ToyGriess.permSwap12_aut
#print axioms AlephMonster.ToyGriess.permSwap13_aut
#print axioms AlephMonster.ToyGriess.permSwap23_aut
#print axioms AlephMonster.ToyGriess.permCycle123_aut
#print axioms AlephMonster.ToyGriess.permCycle132_aut
#print axioms AlephMonster.ToyGriess.perms_aut
#print axioms AlephMonster.ToyGriess.perms_length
#print axioms AlephMonster.ToyGriess.S3.all_length
#print axioms AlephMonster.ToyGriess.S3.mem_all
#print axioms AlephMonster.ToyGriess.S3.mul_assoc
#print axioms AlephMonster.ToyGriess.S3.one_mul
#print axioms AlephMonster.ToyGriess.S3.mul_one
#print axioms AlephMonster.ToyGriess.S3.inv_mul
#print axioms AlephMonster.ToyGriess.S3.mul_inv
#print axioms AlephMonster.ToyGriess.s3Act_one
#print axioms AlephMonster.ToyGriess.s3Act_mul
#print axioms AlephMonster.ToyGriess.s3Act_injective_pointwise
#print axioms AlephMonster.ToyGriess.s3Act_aut
#print axioms AlephMonster.ToyGriess.s3Act_mem_perms
#print axioms AlephMonster.ToyGriess.fixed_by_perms_iff_scalar
#print axioms AlephMonster.ToyGriess.fixed_by_perms_iff_smul_one
#print axioms AlephMonster.ToyGriess.isToyAut_fixed_scalar
#print axioms AlephMonster.ToyGriess.fixed_by_all_aut_iff_scalar
#print axioms AlephMonster.ToyGriess.fixed_by_all_aut_iff_smul_one
#print axioms AlephMonster.ToyGriess.fixed_by_all_aut_iff_fixed_by_perms
#print axioms AlephMonster.ToyGriess.scalar_line_closed
#print axioms AlephMonster.ToyGriess.toy_griess_package
#print axioms AlephMonster.ToyGriess.forgetScalar_eq_fst
#print axioms AlephMonster.ToyGriess.liftScalar_eq_smul_one
#print axioms AlephMonster.ToyGriess.forgetScalar_liftScalar
#print axioms AlephMonster.ToyGriess.scalar_sectionRetraction
#print axioms AlephMonster.ToyGriess.liftScalar_injective
#print axioms AlephMonster.ToyGriess.forgetScalar_surjective
#print axioms AlephMonster.ToyGriess.reynoldsProjector_eq
#print axioms AlephMonster.ToyGriess.s3Average_eq_reynoldsProjector
#print axioms AlephMonster.ToyGriess.reynoldsProjector_idempotent
#print axioms AlephMonster.ToyGriess.fixed_by_s3Act_iff_scalar
#print axioms AlephMonster.ToyGriess.lift_forget_fixed_iff_scalar
#print axioms AlephMonster.ToyGriess.lift_forget_fixed_iff_s3_invariant
#print axioms AlephMonster.ToyGriess.lift_forget_fixed_iff_aut_invariant
#print axioms AlephMonster.ToyGriess.residual_forgetScalar_iff
#print axioms AlephMonster.ToyGriess.reynolds_roundtrip_residual_or_eq
#print axioms AlephMonster.ToyGriess.forgetScalar_residual_witness
#print axioms AlephMonster.ToyGriess.scalarCoord_forget_residual

-- Rivals
#print axioms AlephMonster.Rivals.mulSplit_comm
#print axioms AlephMonster.Rivals.mulDual_comm
#print axioms AlephMonster.Rivals.mulSplit_assoc
#print axioms AlephMonster.Rivals.mulDual_assoc
#print axioms AlephMonster.Rivals.mulSplit_one_mul
#print axioms AlephMonster.Rivals.mulSplit_mul_one
#print axioms AlephMonster.Rivals.mulDual_one_mul
#print axioms AlephMonster.Rivals.mulDual_mul_one
#print axioms AlephMonster.Rivals.rat_mul_mul_comm_aux
#print axioms AlephMonster.Rivals.rivals_same_one
#print axioms AlephMonster.Rivals.rivals_same_scalar_line
#print axioms AlephMonster.Rivals.dual_nilpotent
#print axioms AlephMonster.Rivals.split_idempotent
#print axioms AlephMonster.Rivals.split_no_nonzero_nilpotent
#print axioms AlephMonster.Rivals.no_injective_mul_map_dual_to_split
#print axioms AlephMonster.Rivals.dimension_unitality_line_do_not_select
#print axioms AlephMonster.Rivals.forgetMul_one
#print axioms AlephMonster.Rivals.forgetMul_scalarLine
#print axioms AlephMonster.Rivals.forgetMul_zero
#print axioms AlephMonster.Rivals.forgetMul_eq_iff
#print axioms AlephMonster.Rivals.one_factors_forgetMul
#print axioms AlephMonster.Rivals.scalarLine_factors_forgetMul
#print axioms AlephMonster.Rivals.forgetMul_factors_forgetRefined
#print axioms AlephMonster.Rivals.nilpotent_factors_forgetRefined
#print axioms AlephMonster.Rivals.associator_factors_forgetRefined
#print axioms AlephMonster.Rivals.forgetRefined_eq_refineForget
#print axioms AlephMonster.Rivals.forgetMul_split_dual
#print axioms AlephMonster.Rivals.algSplit_ne_algDual
#print axioms AlephMonster.Rivals.residual_split_dual
#print axioms AlephMonster.Rivals.nilpotentInvariant_dual
#print axioms AlephMonster.Rivals.not_nilpotentInvariant_split
#print axioms AlephMonster.Rivals.nilpotentInvariant_split_ne_dual
#print axioms AlephMonster.Rivals.not_factors_forgetMul_nilpotent
#print axioms AlephMonster.Rivals.associatorVanishes_split
#print axioms AlephMonster.Rivals.associatorVanishes_dual
#print axioms AlephMonster.Rivals.forgetRefined_separates_split_dual
#print axioms AlephMonster.Rivals.refinement_strict_split_dual
#print axioms AlephMonster.Rivals.forgetMul_fiber_nontrivial
#print axioms AlephMonster.Rivals.mulAssoc3_comm
#print axioms AlephMonster.Rivals.mulAssoc3_assoc
#print axioms AlephMonster.Rivals.algAssoc3_scalar_line
#print axioms AlephMonster.Rivals.forgetMul_toy_assoc3
#print axioms AlephMonster.Rivals.mulToy_ne_mulAssoc3_at_witness
#print axioms AlephMonster.Rivals.algToy_ne_algAssoc3
#print axioms AlephMonster.Rivals.residual_toy_assoc3
#print axioms AlephMonster.Rivals.associatorVanishes_assoc3
#print axioms AlephMonster.Rivals.not_associatorVanishes_toy
#print axioms AlephMonster.Rivals.associatorVanishes_toy_ne_assoc3
#print axioms AlephMonster.Rivals.not_factors_forgetMul_associator
#print axioms AlephMonster.Rivals.forgetRefined_separates_toy_assoc3
#print axioms AlephMonster.Rivals.refinement_strict_toy_assoc3

-- Moonshine
#print axioms AlephMonster.Moonshine.epsilon_sq
#print axioms AlephMonster.Moonshine.mulGraded_one_mul
#print axioms AlephMonster.Moonshine.mulGraded_mul_one
#print axioms AlephMonster.Moonshine.dimension_projection_loses_product
#print axioms AlephMonster.Moonshine.no_graded_mul_map_one_to_zero
#print axioms AlephMonster.Moonshine.datumZero_ne_datumOne
#print axioms AlephMonster.Moonshine.residual_datumZero_datumOne
#print axioms AlephMonster.Moonshine.mul_not_factors_forgetToDimSeq
#print axioms AlephMonster.Moonshine.dimension_projection_loses_product_engine
#print axioms AlephMonster.Moonshine.refinement_strict_datumZero_datumOne
#print axioms AlephMonster.Moonshine.modPlus_ne_modSignFlip
#print axioms AlephMonster.Moonshine.residual_modPlus_modSignFlip
#print axioms AlephMonster.Moonshine.forgetDims_modPlus_eq_modSignFlip
#print axioms AlephMonster.Moonshine.traceId_modPlus_eq_modSignFlip
#print axioms AlephMonster.Moonshine.traceNontrivial_modPlus_two
#print axioms AlephMonster.Moonshine.traceNontrivial_modSignFlip_two
#print axioms AlephMonster.Moonshine.traceNontrivial_modPlus_ne_modSignFlip
#print axioms AlephMonster.Moonshine.trace_not_factors_forgetDims
#print axioms AlephMonster.Moonshine.forgetDimsRefined_eq_refineForget
#print axioms AlephMonster.Moonshine.forgetDims_factors_forgetDimsRefined
#print axioms AlephMonster.Moonshine.trace_factors_forgetDimsRefined
#print axioms AlephMonster.Moonshine.refinement_strict_modPlus_modSignFlip
#print axioms AlephMonster.Moonshine.equivariant_trace_refinement_strict
#print axioms AlephMonster.Moonshine.arithmetic_sanity_196884
#print axioms AlephMonster.Moonshine.arithmetic_sanity_196883

-- MetaSynthesis
#print axioms AlephMonster.MetaSynthesis.separating_datum_not_factors
#print axioms AlephMonster.MetaSynthesis.factors_constant_on_residual
#print axioms AlephMonster.MetaSynthesis.collision_no_unique_inverse
#print axioms AlephMonster.MetaSynthesis.residual_no_unique_inverse
#print axioms AlephMonster.MetaSynthesis.forget_to_unit_no_inverse
#print axioms AlephMonster.MetaSynthesis.empty_signature_no_bare_generation
#print axioms AlephMonster.MetaSynthesis.positive_verdict
#print axioms AlephMonster.MetaSynthesis.negative_verdict
#print axioms AlephMonster.MetaSynthesis.two_sided_verdict
#print axioms AlephMonster.MetaSynthesis.stageRegistry_length
#print axioms AlephMonster.MetaSynthesis.stageRegistry_all_proved
#print axioms AlephMonster.MetaSynthesis.engine_tier2_tier3_reference
#print axioms AlephMonster.MetaSynthesis.openStages_length
#print axioms AlephMonster.MetaSynthesis.tierTable_length
#print axioms AlephMonster.MetaSynthesis.completion_instances
#print axioms AlephMonster.MetaSynthesis.completionInstanceRefs_length

-- LiftForget
#print axioms AlephMonster.LiftForget.injective_of_section
#print axioms AlephMonster.LiftForget.surjective_of_retraction
#print axioms AlephMonster.LiftForget.bijective_of_mutual_inverse
#print axioms AlephMonster.LiftForget.forget_after_lift_id
#print axioms AlephMonster.LiftForget.lift_after_forget_not_id
#print axioms AlephMonster.LiftForget.forgetBoolUnit_nonunique_lifts
#print axioms AlephMonster.LiftForget.fst_nonunique_lifts

-- RoundTrip
#print axioms AlephMonster.RoundTrip.fu_compose
#print axioms AlephMonster.RoundTrip.uf_compose
#print axioms AlephMonster.RoundTrip.uf_compose_iff
#print axioms AlephMonster.RoundTrip.uf_iff_injective
#print axioms AlephMonster.RoundTrip.factors_iff_fiberConstant
#print axioms AlephMonster.RoundTrip.collision_blocks_factors
#print axioms AlephMonster.RoundTrip.collision_blocks_uf
#print axioms AlephMonster.RoundTrip.uniqueLift_of_inverse
#print axioms AlephMonster.RoundTrip.unpack_pack
#print axioms AlephMonster.RoundTrip.pack_unpack
#print axioms AlephMonster.RoundTrip.notOnto_uf
#print axioms AlephMonster.RoundTrip.notOnto_not_fu

-- Scalars
#print axioms AlephMonster.Scalars.neg_one_ne_one_rat
#print axioms AlephMonster.Scalars.neg_one_mul_neg_one_rat
#print axioms AlephMonster.Scalars.add_inv_unique_rat
#print axioms AlephMonster.Scalars.rat_mul_ne_zero
#print axioms AlephMonster.Scalars.scalar_line_mul
#print axioms AlephMonster.Scalars.scalar_line_add
#print axioms AlephMonster.Scalars.scalar_line_mul_comm
#print axioms AlephMonster.Scalars.scalar_line_mul_assoc
#print axioms AlephMonster.Scalars.scalar_line_smul
#print axioms AlephMonster.Scalars.euler_transport
