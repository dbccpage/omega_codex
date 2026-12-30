import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.Statements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.NormalIntermediateFields

noncomputable section

namespace PadicSections
namespace G
namespace RestrictionExistence₂

open B FrattiniFrame TowerRestriction

theorem resEx_holds : RestrictionExistsSurjective := by
  intro k L A _ _ _ _ _ l S₀ S₁ _ hS
  have := normal_unramifiedTower (A := A) l S₀
  obtain ⟨f, hf, hc, hs⟩ := exists_continuous_restriction_of_normal_le (twT k L A l S₀) (twT k L A l S₁)
    (unramifiedTower_le_of_subset (A := A) l hS)
  exact ⟨f, fun si y y' hy => hf si y y' hy, hc, hs (normal_unramifiedTower (A := A) l S₁)⟩

end RestrictionExistence₂
end G
end PadicSections
