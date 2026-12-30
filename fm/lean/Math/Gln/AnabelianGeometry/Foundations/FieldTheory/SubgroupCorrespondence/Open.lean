import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.LinearEquivalence.TowerFields

namespace PadicSections
namespace G

theorem partner_isOpen_of_isOpen : PartnerSubgroupIsOpen := by
  intro l ka₁ ka₂ K₁ K₂ _ _ _ _ al H hH
  have h : ((partner al H : Subgroup (Gal ka₁ K₁ l)) : Set (Gal ka₁ K₁ l)) = al '' (H : Set _) := by
    ext x; simp [partner]; rfl
  unfold IsOpenSub
  rw [h]
  exact al.toHomeomorph.isOpenMap _ hH

end G
end PadicSections
