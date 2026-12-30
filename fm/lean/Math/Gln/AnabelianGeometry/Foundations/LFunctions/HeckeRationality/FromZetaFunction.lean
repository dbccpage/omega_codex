import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeRationality.NondegenerateCharacters
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeRationality.DegreeCharacterCase

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem heckeLFunctionRoots_of (hHK : HeckeFunctionalEquationCoeff) (hGG : GaussSumInverseCharacterProduct) (hEul : EulerProductCoefficientIdentity) (hFin : FunctionFieldDivisorFiniteness) (hBase : Base)
    (hZ : ZetaRationalityFunctionalEquation) (hD1 : ExistsDivisorDegreeOne) : HeckeLFunctionRoots := by
  intro l p _ hp hlp ka K _ _ _ _ _ g K0 om ψ pi henv M ch hH
  by_cases hne : ∃ (E : B.HDiv ka K) (u : Ide ka K), E.deg = 0 ∧ IsUnitAtAllPlaces u ∧ ch (piE pi E * u) ≠ 1
  · exact exists_powerSum_sub_of_nontrivial_on_degree_zero hHK hGG hEul hFin hBase l p hp hlp ka K g K0 om ψ pi henv M ch hH hne
  · have hdeg : ∀ (E : B.HDiv ka K) (u : Ide ka K), E.deg = 0 → IsUnitAtAllPlaces u → ch (piE pi E * u) = 1 := by
      intro E u h1 h2
      by_contra h3
      exact hne ⟨E, u, h1, h2, h3⟩
    exact exists_powerSum_sub_of_trivial_on_degree_zero hZ hD1 hEul hFin l p hp hlp ka K g K0 om ψ pi henv M ch hH hdeg

end FunctionFieldLFunctionRoots
end G
end PadicSections
