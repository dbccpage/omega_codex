import Mathlib

namespace PadicSections
namespace G

open Polynomial

theorem top_of_triv {E A : Type} [Field E] [Field A] [Algebra E A]
    [Algebra.IsIntegral E A] (W : ValuationSubring A) (h : ∀ e : E, algebraMap E A e ∈ W) :
    W = ⊤ := by
  ext a
  simp only [ValuationSubring.mem_top, iff_true]
  obtain ⟨P, hPm, hP⟩ := Algebra.IsIntegral.isIntegral (R := E) a
  let g : E →+* W := (algebraMap E A).codRestrict W.toSubring h
  have hint : IsIntegral W a := ⟨P.map g, hPm.map g, by rw [eval₂_map]; exact hP⟩
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hb]
  exact b.2

end G
end PadicSections
