/-
Audit.lean — axiom audit for every principal theorem in the project.

`#print axioms` output is captured at build time. Standard-core
axioms (`propext`, `Classical.choice`, `Quot.sound`) may appear where
core lemmas/tactics use them (in particular `grind`-closed exact `Rat`
identities in ToyGriess/Rivals/Moonshine, and Engine's choice-based
factoring converses); that is reported honestly, not hidden. There
are no custom axioms, and no `sorry`/`admit`/`native_decide` in the
Cycle 3-4 sources (grep-verified at integration).

Cycle 3-4 note: `LiftForget.lean` is absorbed by `Engine.lean`
(per Engine's header), so the audit prints the Engine forms instead
of the Pass-1 LiftForget names. `Arithmetic.lean` and `EulerCore.lean` are imported here, with selected
principal declarations printed below. The 204 prints are a selected
audit, not a complete census of all 285 core theorem declarations.
`RoundTrip` retains its own 12 prints and is imported by the root.
The unchanged BUILD_RECEIPT.txt records the pre-review import graph;
see REVIEW_1285.md for the scope of the checks actually rerun.
-/

import AlephMonster.Genesis
import AlephMonster.Engine
import AlephMonster.Unit
import AlephMonster.Arithmetic
import AlephMonster.EulerCore
import AlephMonster.ToyGriess
import AlephMonster.Rivals
import AlephMonster.Moonshine
import AlephMonster.MetaSynthesis

-- Genesis (11 theorems)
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

-- Engine (Tier 1) (24 theorems)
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

-- Engine (Tiers 2-3) (15 theorems)
#print axioms AlephMonster.Engine.GaloisPair.lift_monotone
#print axioms AlephMonster.Engine.GaloisPair.forget_monotone
#print axioms AlephMonster.Engine.GaloisPair.forget_lift_inflationary
#print axioms AlephMonster.Engine.GaloisPair.lift_forget_deflationary
#print axioms AlephMonster.Engine.GaloisPair.forget_lift_idempotent_le
#print axioms AlephMonster.Engine.GaloisPair.lift_forget_idempotent_le
#print axioms AlephMonster.Engine.GaloisPair.forget_lift_idempotent_of_antisymm
#print axioms AlephMonster.Engine.GaloisPair.lift_forget_idempotent_of_antisymm
#print axioms AlephMonster.Engine.ClosureOp.cl_isClosed
#print axioms AlephMonster.Engine.ClosureOp.closure_least_closed
#print axioms AlephMonster.Engine.FreeLift.existsUnique_forget
#print axioms AlephMonster.Engine.FreeLift.η_injective
#print axioms AlephMonster.Engine.FreeLift.endo_eq_id
#print axioms AlephMonster.Engine.FreeLift.existsUnique_counit
#print axioms AlephMonster.Engine.FreeLift.unique_iso

-- Unit (10 theorems)
#print axioms AlephMonster.UnitalAlgebra.carrier_nonempty
#print axioms AlephMonster.UnitalAlgebra.empty_carrier_no_unital_algebra
#print axioms AlephMonster.UnitalAlgebra.unit_unique_op
#print axioms AlephMonster.UnitalAlgebra.eq_one_of_isUnit
#print axioms AlephMonster.UnitalAlgebra.map_one_of_mul_pres_surj
#print axioms AlephMonster.UnitalAlgebra.automorphism_fixes_one
#print axioms AlephMonster.UnitalAlgebra.map_smul_one_of_scalar_linear
#print axioms AlephMonster.UnitalAlgebra.generated_empty
#print axioms AlephMonster.UnitalAlgebra.generatedZeroSeeded_empty
#print axioms AlephMonster.UnitalAlgebra.generatedBare_empty

-- Arithmetic residues + Unit scalar line + EulerCore transport
#print axioms AlephMonster.Arithmetic.rat_neg_one_ne_one
#print axioms AlephMonster.Arithmetic.rat_neg_one_mul_neg_one
#print axioms AlephMonster.Arithmetic.rat_add_inv_unique
#print axioms AlephMonster.Arithmetic.rat_mul_ne_zero
#print axioms AlephMonster.UnitalAlgebra.scalar_line_mul
#print axioms AlephMonster.UnitalAlgebra.scalar_line_add
#print axioms AlephMonster.UnitalAlgebra.scalar_line_mul_comm
#print axioms AlephMonster.UnitalAlgebra.scalar_line_mul_assoc
#print axioms AlephMonster.UnitalAlgebra.scalar_line_smul
#print axioms AlephMonster.EulerCore.EulerTerm.euler_transport

-- ToyGriess (38 theorems)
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
#print axioms AlephMonster.ToyGriess.fixed_by_perms_iff_scalar
#print axioms AlephMonster.ToyGriess.fixed_by_perms_iff_smul_one
#print axioms AlephMonster.ToyGriess.scalar_line_closed
#print axioms AlephMonster.ToyGriess.toy_griess_package

-- Rivals (51 theorems)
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

-- Moonshine (25 theorems)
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

-- MetaSynthesis (13 theorems)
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


-- Arithmetic / EulerCore principal theorems (integration)
#print axioms AlephMonster.Arithmetic.NNO.induction
#print axioms AlephMonster.Arithmetic.NNO.s_ne_z
#print axioms AlephMonster.Arithmetic.NNO.s_injective
#print axioms AlephMonster.Arithmetic.int_grothendieck_universal
#print axioms AlephMonster.Arithmetic.rat_no_sqrt_neg_one
#print axioms AlephMonster.EulerCore.QGauss.i_mul_i
#print axioms AlephMonster.EulerCore.QGauss.qgauss_universal
