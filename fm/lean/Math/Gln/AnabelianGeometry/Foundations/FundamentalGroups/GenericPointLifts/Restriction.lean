import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericPointLifts.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OuterActionFactoring.Lifts

noncomputable section

namespace PadicSections
namespace G

theorem automorphismRestrictsToTower_main : AutomorphismRestrictsToTower := by
  intro k L A _ _ _ _ _ l S si
  haveI : IsGalois L (twT k L A l S) := isGalois_proLTower k L A l S
  refine ⟨si.restrictNormal (twT k L A l S), fun y => ?_⟩
  exact AlgEquiv.restrictNormal_commutes si _ y

end G
end PadicSections
