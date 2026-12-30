import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NonarchimedeanAnalysis.MaximumOnAffinoid

noncomputable section
namespace ProPGrothendieck.SurfaceActionLimitTower.A
open Filter Topology Polynomial Metric Classical

theorem maximum_principle_of_gaussNormOnDisc : GaussNormOnDisc → PolePartSplitting → DiscDomainNormalFormMaximumPrinciple := fun hG hS p _ C _ _ _ _ _ hp _ hW =>
  ⟨isClosedDiscsLessOpenDiscs_isClopen hW, exists_isDiscLessDisjointBalls hW, fun _ N r _ => norm_eval_le_of_gaussNorm_le_on_affinoid (gaussNormPropertiesOverField_of_gaussNormOnDisc hG p C hp) (hS p C hp) N _ r, fun _ hd =>
    ⟨fun _ h ⟨_, hM⟩ => (hasNoPoleOn_and_norm_le_of_dense (isClosedDiscsLessOpenDiscs_isClopen hW).isOpen hd h hM).1,
      fun _ _ ha hb => ⟨affinoid_an_add ha hb, affinoid_an_mul ha hb, fun _ hδ h => affinoid_an_inv_of_norm_ge hb hδ h⟩⟩⟩

end ProPGrothendieck.SurfaceActionLimitTower.A
