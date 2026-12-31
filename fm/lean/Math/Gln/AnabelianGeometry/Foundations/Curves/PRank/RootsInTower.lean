import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.PRank.Towers
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRelation.Statements

namespace PadicSections
namespace G

theorem bRootOf_div (hD : MaxProLIsDivisible) : ExistsLthRootInTower := by
  intro l ka₁ ka₂ K₁ K₂ _ _ _ _ _ _ _ _ _ _ al h H _ f _
  obtain ⟨y, hy⟩ := hD l ka₂ K₂ h.1 h.2.2.1 (f : M ka₂ K₂ l) 1
  exact ⟨y, by simpa using hy⟩

end G
end PadicSections
