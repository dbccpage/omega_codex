import Mathlib
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

noncomputable section

namespace PadicSections
namespace G

theorem valuation_algebraMap_le_iff_of_comap_eq {L A : Type} [Field L] [Field A] [Algebra L A] {O : ValuationSubring A}
    {W : ValuationSubring L} (hO : O.comap (algebraMap L A) = W) (a b : L) :
    O.valuation (algebraMap L A a) ≤ O.valuation (algebraMap L A b) ↔
      W.valuation a ≤ W.valuation b := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  constructor
  · rintro ⟨a', ha'⟩
    by_cases hb : b = 0
    · subst hb
      rw [map_zero, mul_zero, eq_comm, map_eq_zero_iff _ (algebraMap L A).injective] at ha'
      exact ⟨0, by rw [ha']; simp⟩
    · have hab : (a' : A) = algebraMap L A (a / b) := by
        rw [map_div₀, ← ha', mul_div_cancel_right₀ _ ((map_ne_zero_iff _ (algebraMap L A).injective).2 hb)]
      have hmem : a / b ∈ W := by
        rw [← hO, ValuationSubring.mem_comap, ← hab]; exact a'.2
      exact ⟨⟨a / b, hmem⟩, div_mul_cancel₀ a hb⟩
  · rintro ⟨a'', ha''⟩
    have hmem : algebraMap L A a'' ∈ O := by
      have : (a'' : L) ∈ O.comap (algebraMap L A) := by rw [hO]; exact a''.2
      exact this
    exact ⟨⟨_, hmem⟩, by rw [← ha'', map_mul]⟩

theorem valuation_algebraMap_lt_one_iff_of_comap_eq₃ {L A : Type} [Field L] [Field A] [Algebra L A] {O : ValuationSubring A}
    {W : ValuationSubring L} (hO : O.comap (algebraMap L A) = W) (a : L) :
    O.valuation (algebraMap L A a) < 1 ↔ W.valuation a < 1 := by
  have h := valuation_algebraMap_le_iff_of_comap_eq hO 1 a
  rw [map_one, map_one, map_one] at h
  rw [← not_le, ← not_le, h]

theorem valuation_algebraMap_eq_one_iff_of_comap_eq {L A : Type} [Field L] [Field A] [Algebra L A] {O : ValuationSubring A}
    {W : ValuationSubring L} (hO : O.comap (algebraMap L A) = W) (a : L) :
    O.valuation (algebraMap L A a) = 1 ↔ W.valuation a = 1 := by
  have h1 := valuation_algebraMap_le_iff_of_comap_eq hO 1 a
  have h2 := valuation_algebraMap_le_iff_of_comap_eq hO a 1
  rw [map_one, map_one, map_one] at h1 h2
  rw [le_antisymm_iff, le_antisymm_iff, h1, h2]

theorem hPlace_valuation_constant_eq_one {k L : Type} [Field k] [Field L] [Algebra k L] (V : B.HPlace k L)
    {x : k} (hx : x ≠ 0) : V.1.valuation (algebraMap k L x) = 1 := by
  have h1 : V.1.valuation (algebraMap k L x) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 x)
  have h2 : V.1.valuation (algebraMap k L x⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 _)
  have h0 : 0 < V.1.valuation (algebraMap k L x) := by
    rw [zero_lt_iff, Valuation.ne_zero_iff, map_ne_zero_iff _ (algebraMap k L).injective]; exact hx
  rw [map_inv₀, map_inv₀, inv_le_one₀ h0] at h2
  exact le_antisymm h1 h2

theorem isUnif_ne_zero₃ {k L : Type} [Field k] [Field L] [Algebra k L] (V : B.HPlace k L)
    {t : L} (ht : B.IsUnif V t) : t ≠ 0 := by
  intro h0
  subst h0
  apply V.2.2
  rw [eq_top_iff]
  intro a _
  by_contra ha
  have h1 : 1 < V.1.valuation a := by
    rw [← not_le, V.1.valuation_le_one_iff]; exact ha
  have ha0 : a ≠ 0 := by rintro rfl; exact ha V.1.zero_mem
  have h2 : V.1.valuation a⁻¹ < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h1
  have h3 := ht.2 _ h2
  rw [map_zero, le_zero_iff, Valuation.zero_iff] at h3
  exact ha0 (inv_eq_zero.1 h3)

end G
end PadicSections

end
