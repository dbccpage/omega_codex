import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceRelation.SecondOrderExpansion
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.SurfaceRelation.DualNumbers

namespace ProPGrothendieck.SurfaceGroupOuterActions.B
theorem lk : LinearisedRelationProperties := fun _ _ _ _ _ _ α β => ⟨isLinearMap_relationDerivative α β, trace_relationDerivative α β, fun _ _ f => relationDerivative_map α β f, taylor_relation_sub_linearisation_mem_sq α β,
  fun K ξ h k l => ⟨relationDerivative_sub_symplectic_sum_mem_sq α β K ξ h k l, relation_sub_symplectic_sum_mem_cube α β K h k l⟩, fun h => ⟨lr_eq_zero_iff_rel_dualNumber_eq_one α β h, exists_lr_eq_of_trace_eq_zero α β⟩⟩
end ProPGrothendieck.SurfaceGroupOuterActions.B
