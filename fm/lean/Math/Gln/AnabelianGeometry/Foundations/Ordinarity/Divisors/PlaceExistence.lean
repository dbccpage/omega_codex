import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.Frobenius.ModelStatements

universe u

namespace PadicSections
namespace O
open PadicSections.B

theorem functionFieldHasPlace_holds : FunctionFieldHasPlace₂.{u} := by
  intro k F _ _ _ _ hF
  obtain ⟨x, hx, -⟩ := hF.2.1
  have hxR : x ∉ (integralClosure k F).toSubring := fun h => hx (IsIntegral.isAlgebraic h)
  obtain ⟨V, hV, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hxR
  refine ⟨⟨V, fun c => hV ((integralClosure k F).algebraMap_mem c), ?_⟩⟩
  rintro rfl
  exact hxV (ValuationSubring.mem_top x)

end O
end PadicSections
