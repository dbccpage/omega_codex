import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.GreenLifting.Statements

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

theorem frobeniusInductionFormula_holds : FrobeniusInductionFormula := by
  intro G _ _ H θ φ hθ g
  classical
  simp only [inducedClassFunction₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx : θ (x⁻¹ * g * x) = θ g := by simpa using hθ x⁻¹ g
  split_ifs with h
  · rw [hx]; ring
  · simp

end GreenBrauerCharacters
end G
end PadicSections
