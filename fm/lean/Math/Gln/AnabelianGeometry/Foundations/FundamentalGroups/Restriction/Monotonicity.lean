import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.TowerMonotonicity

noncomputable section

namespace PadicSections
namespace G
namespace TowerMonotoneProof

theorem mono_holds : PadicSections.G.TowerRestriction.TowerMonotone := by
  intro k L A _ _ _ _ _ l S₀ S₁ _ h
  exact PadicSections.G.UnramifiedOutsideMonotone.unramifiedTower_mono k L A l h

end TowerMonotoneProof
end G
end PadicSections
