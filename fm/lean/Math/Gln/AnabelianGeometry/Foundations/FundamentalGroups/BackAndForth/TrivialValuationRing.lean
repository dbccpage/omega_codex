import Mathlib

namespace PadicSections
namespace G

theorem top_of_comap {L E : Type} [Field L] [Field E] [Algebra L E] [Algebra.IsIntegral L E]
    (W : ValuationSubring E) (hW : W.comap (algebraMap L E) = ⊤) : W = ⊤ := by
  have hL : ∀ x : L, algebraMap L E x ∈ W := fun x => by
    have : x ∈ W.comap (algebraMap L E) := by rw [hW]; trivial
    exact ValuationSubring.mem_comap.1 this
  have hv : W.valuation.Integers W :=
    ⟨Subtype.val_injective, fun x => (W.valuation_le_one_iff _).2 x.2,
      fun {x} h => ⟨⟨x, (W.valuation_le_one_iff _).1 h⟩, rfl⟩⟩
  let f : L →+* W := (algebraMap L E).codRestrict W.toSubring hL
  rw [eq_top_iff]
  intro e _
  obtain ⟨p, hm, hp⟩ := Algebra.IsIntegral.isIntegral (R := L) e
  have hI : IsIntegral W e := by
    refine ⟨p.map f, hm.map f, ?_⟩
    rw [Polynomial.eval₂_map]
    have : (algebraMap W E).comp f = algebraMap L E := by ext x; rfl
    rw [this]; exact hp
  have := hv.mem_of_integral hI
  rw [← W.valuation_le_one_iff]
  exact this

end G
end PadicSections
