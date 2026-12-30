import Mathlib
import Gln.AnabelianGeometry.Foundations.WildCovers.NonTorsion.DivisorExistence
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.KummerTheory.PlacesCharZero

namespace PadicSections
namespace V

theorem S8DivV_in : PadicSections.Y.PrincipalDivisorExists.{0} := by
  intro k F _ _ _ hAC hCZ hF f hf
  have := hAC
  have := hCZ
  obtain ⟨D, hD⟩ := exists_isDivOf_of_isAlgClosed hF f hf
  exact ⟨D, hD, fun V _ => place_deg_eq_one_of_isAlgClosed₅ hF V⟩

end V
end PadicSections
