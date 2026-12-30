import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B

theorem placeComapAut_lt {K : Type} [Field K] (W : ValuationSubring K) (x : K) :
    W.valuation x < 1 ↔ x ∈ W ∧ ¬ (x ≠ 0 ∧ x⁻¹ ∈ W) := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  constructor
  · intro h
    refine ⟨(W.valuation_le_one_iff x).1 h.le, fun ⟨_, hi⟩ => ?_⟩
    have h1 : W.valuation x⁻¹ ≤ 1 := (W.valuation_le_one_iff _).2 hi
    have h2 : W.valuation x * W.valuation x⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
    have h3 : (1 : _) ≤ W.valuation x := by
      calc (1 : _) = W.valuation x * W.valuation x⁻¹ := h2.symm
        _ ≤ W.valuation x * 1 := by gcongr
        _ = W.valuation x := mul_one _
    exact absurd h (not_lt.2 h3)
  · rintro ⟨hm, hn⟩
    have hle := (W.valuation_le_one_iff x).2 hm
    refine lt_of_le_of_ne hle fun he => hn ⟨hx0, (W.valuation_le_one_iff _).1 ?_⟩
    rw [map_inv₀, he, inv_one]

theorem placeComapAut_comap_lt {K : Type} [Field K] (W : ValuationSubring K) (e : K ≃+* K) (x : K) :
    (W.comap e.toRingHom).valuation x < 1 ↔ W.valuation (e x) < 1 := by
  rw [placeComapAut_lt, placeComapAut_lt, ValuationSubring.mem_comap, ValuationSubring.mem_comap]
  simp only [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, map_inv₀, ne_eq,
    map_eq_zero_iff _ e.injective]

def PlaceComapAut {k F : Type} [Field k] [Field F] [Algebra k F] (e : F ≃+* F)
    (he : ∀ c : k, ∃ c' : k, e (algebraMap k F c) = algebraMap k F c') (V : HPlace k F) :
    HPlace k F :=
  ⟨V.1.comap e.toRingHom, fun c => by
      obtain ⟨c', hc'⟩ := he c
      rw [ValuationSubring.mem_comap]
      change e (algebraMap k F c) ∈ V.1
      rw [hc']; exact V.2.1 c',
    fun htop => V.2.2 (by
      ext x
      refine ⟨fun _ => ValuationSubring.mem_top _, fun _ => ?_⟩
      have : e.symm x ∈ V.1.comap e.toRingHom := by rw [htop]; exact ValuationSubring.mem_top _
      rw [ValuationSubring.mem_comap] at this
      simpa using this)⟩

theorem placeComapAut_mem {k F : Type} [Field k] [Field F] [Algebra k F] (e : F ≃+* F)
    (he : ∀ c : k, ∃ c' : k, e (algebraMap k F c) = algebraMap k F c') (V : HPlace k F) (x : F) :
    x ∈ (PlaceComapAut e he V).1 ↔ e x ∈ V.1 := ValuationSubring.mem_comap

end G
end PadicSections
