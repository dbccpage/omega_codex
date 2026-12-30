import Mathlib

namespace PadicSections
namespace G

theorem ptUpInt_mem {L F : Type} [Field L] [Field F] [Algebra L F] (V : ValuationSubring F)
    (hV : ∀ c : L, algebraMap L F c ∈ V) {y : F} (hy : IsIntegral L y) : y ∈ V := by
  obtain ⟨p, hp, hpy⟩ := hy
  let f : L →+* V := (algebraMap L F).codRestrict V.toSubring hV
  have hq : IsIntegral V y := ⟨p.map f, hp.map f, by rw [Polynomial.eval₂_map]; exact hpy⟩
  obtain ⟨z, hz⟩ := (IsIntegrallyClosed.isIntegral_iff (R := V) (K := F)).1 hq
  rw [← hz]; exact z.2

theorem ptUpInt_ne_top {L F E : Type} [Field L] [Field F] [Field E] [Algebra L F] [Algebra L E]
    (i : E →+* F) (hi : ∀ c, i (algebraMap L E c) = algebraMap L F c)
    (hF : ∀ y : F, IsIntegral L y) (V : ValuationSubring F) (hV : V ≠ ⊤) : V.comap i ≠ ⊤ := by
  intro h
  apply hV
  rw [eq_top_iff]
  intro y _
  refine ptUpInt_mem V (fun c => ?_) (hF y)
  have : algebraMap L E c ∈ (⊤ : ValuationSubring E) := ValuationSubring.mem_top _
  rw [← h] at this
  rw [← hi]; exact this

end G
end PadicSections
