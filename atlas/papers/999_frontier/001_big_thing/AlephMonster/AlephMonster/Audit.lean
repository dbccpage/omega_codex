/-
Audit.lean — axiom audit for every principal theorem in the project.

`#print axioms` output is captured in BUILD_RECEIPT.txt. Standard-core
axioms (`propext`, `Classical.choice`, `Quot.sound`) may appear where
core lemmas/tactics use them; that is reported honestly, not hidden.
There are no custom axioms, and no `sorry`/`admit` in any source file
(grep-verified in the receipt).
-/

import AlephMonster.Genesis
import AlephMonster.LiftForget
import AlephMonster.Unit
import AlephMonster.Scalars
import AlephMonster.Rivals
import AlephMonster.Moonshine
import AlephMonster.RoundTrip

#print axioms AlephMonster.Genesis.ne_of_irrefl_witness
#print axioms AlephMonster.Genesis.exists_two_distinct_of_irrefl_witness
#print axioms AlephMonster.Genesis.constFalseOp_no_unit
#print axioms AlephMonster.Genesis.negLeftOp_not_assoc

#print axioms AlephMonster.LiftForget.injective_of_section
#print axioms AlephMonster.LiftForget.surjective_of_retraction
#print axioms AlephMonster.LiftForget.bijective_of_mutual_inverse
#print axioms AlephMonster.LiftForget.forget_after_lift_id
#print axioms AlephMonster.LiftForget.lift_after_forget_not_id
#print axioms AlephMonster.LiftForget.forgetBoolUnit_nonunique_lifts
#print axioms AlephMonster.LiftForget.fst_nonunique_lifts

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

#print axioms AlephMonster.Rivals.mulSplit_comm
#print axioms AlephMonster.Rivals.mulDual_comm
#print axioms AlephMonster.Rivals.mulSplit_assoc
#print axioms AlephMonster.Rivals.mulDual_assoc
#print axioms AlephMonster.Rivals.rivals_same_scalar_line
#print axioms AlephMonster.Rivals.dual_nilpotent
#print axioms AlephMonster.Rivals.split_idempotent
#print axioms AlephMonster.Rivals.split_no_nonzero_nilpotent
#print axioms AlephMonster.Rivals.no_injective_mul_map_dual_to_split
#print axioms AlephMonster.Rivals.dimension_unitality_line_do_not_select

#print axioms AlephMonster.Moonshine.epsilon_sq
#print axioms AlephMonster.Moonshine.mulGraded_one_mul
#print axioms AlephMonster.Moonshine.mulGraded_mul_one
#print axioms AlephMonster.Moonshine.dimension_projection_loses_product
#print axioms AlephMonster.Moonshine.no_graded_mul_map_one_to_zero
#print axioms AlephMonster.Moonshine.arithmetic_sanity_196884
#print axioms AlephMonster.Moonshine.arithmetic_sanity_196883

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
