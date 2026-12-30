import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PoleOrders.Statements

universe u

namespace PadicSections
namespace V

open B

theorem regularEverywhereConstant_holds : RegularEverywhereConstant.{u} := by
  intro L _ FL _ _ hF f hf
  refine hF.2.2 f ?_
  by_contra hna
  have hfR : f ∉ (integralClosure L FL).toSubring := fun h =>
    hna (show IsIntegral L f from h).isAlgebraic
  have : IsIntegrallyClosedIn (integralClosure L FL).toSubring FL :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure L FL) FL)
  obtain ⟨V, hRV, hfV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hfR
  have hL : ∀ c : L, algebraMap L FL c ∈ V := fun c =>
    hRV ((integralClosure L FL).algebraMap_mem c)
  have hVtop : V ≠ ⊤ := by
    rintro rfl
    exact hfV (ValuationSubring.mem_top f)
  exact hfV (hf ⟨V, hL, hVtop⟩)

end V
end PadicSections
