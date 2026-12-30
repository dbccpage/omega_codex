import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChangeOfConstants.InvariantsReduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OddCharacteristic.CoverInvariantsReduction

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem constantsEquivGenus_same {k₀ k₁ F : Type} [Field k₀] [Field k₁] [Field F] [Algebra k₀ F]
    [Algebra k₁ F] (e : k₀ ≃+* k₁) (he : ∀ x, algebraMap k₁ F (e x) = algebraMap k₀ F x) :
    SameAlgebraMapRange k₁ k₀ F := by
  intro a
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨e.symm c, algebraMap_symm_of_constantsEquiv e he c⟩
  · rintro ⟨c, rfl⟩; exact ⟨e c, he c⟩

theorem constantsEquivGenus_of (h : GenusConstantsChange) : ConstantsEquivGenus := by
  intro k₀ k₁ F _ _ _ _ _ e he g hg
  exact h k₁ k₀ F (constantsEquivGenus_same e he) g hg

end G
end PadicSections

end
