import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.Tower
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldTower.PlaceStatements

namespace PadicSections
namespace G

theorem inducedConstantPlaceBijection_of_leaves (hT : TLeaves) (hTB : TBetaLeaf) (hop : PartnerSubgroupIsOpen) : InducedPlaceBijectionOverConstants := by
  intro l ka₁ ka₂ K₁ K₂ _ _ _ _ _ _ _ _ _ _ al z z' be hH hA H hHo
  exact hTB l ka₁ ka₂ K₁ K₂ al z z' be hH hA H hHo (hop l ka₁ ka₂ K₁ K₂ al H hHo) _ _
    (tIsConst_towerFieldConstants hT H) (tIsConst_towerFieldConstants hT (partner al H))

end G
end PadicSections
