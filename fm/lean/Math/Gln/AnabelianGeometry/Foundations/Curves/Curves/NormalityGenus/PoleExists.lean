import Mathlib

noncomputable section

namespace PadicSections
namespace V

theorem exists_valuationSubring_notMem_of_transcendental {K F : Type*} [Field K] [Field F] [Algebra K F] {x : F}
    (hx : Transcendental K x) :
    ∃ V : ValuationSubring F, (∀ a : K, algebraMap K F a ∈ V) ∧ x ∉ V := by
  have hxR : x ∉ (integralClosure K F).toSubring := fun h => hx (h : IsIntegral K x).isAlgebraic
  obtain ⟨V, hle, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hxR
  exact ⟨V, fun a => hle ((integralClosure K F).algebraMap_mem a), hxV⟩

end V
end PadicSections
