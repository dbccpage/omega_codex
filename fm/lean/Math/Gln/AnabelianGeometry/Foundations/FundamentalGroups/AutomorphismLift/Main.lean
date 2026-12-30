import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AutomorphismLift.LayerMatching
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AutomorphismLift.StableRingLift
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AutomorphismLift.ResiduesPreservedMain
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.DecompositionSurjective
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SpecializationMap.Defs

noncomputable section

namespace PadicSections
namespace G

open B

theorem GrdOne2Rho2_holds : LayerResidueAutomorphismMatched := by
  intro _ _ p l n g _ _ _ k₁ L A _ _ _ _ _ _ _ _ S _ _ O _ _ W hW hSt Sb _ hin τ N hN
  exact exists_match_reducedTower_aut_on_layer (stable_residue_aut_lift_of_residue_surjective GrdResSurj_holds) layerElementRootOfSplitProduct_holds
    W hW hSt Sb hin τ N hN

end G
end PadicSections
