import Mathlib

namespace PadicSections
namespace G

variable {L M : Type} [Field L] [Field M]

theorem valuation_eq_one_of_mem_of_inv_mem₅ (R : ValuationSubring L) {x : L} (hx : x ≠ 0) (h1 : x ∈ R) (h2 : x⁻¹ ∈ R) :
    R.valuation x = 1 := by
  have a := (R.valuation_le_one_iff x).2 h1
  have b := (R.valuation_le_one_iff _).2 h2
  rw [map_inv₀] at b
  have c : R.valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  exact le_antisymm a ((inv_le_one₀ (zero_lt_iff.2 c)).1 b)

theorem mem_and_inv_mem_of_valuation_eq_one₅ (R : ValuationSubring L) {x : L} (h : R.valuation x = 1) :
    x ∈ R ∧ x⁻¹ ∈ R :=
  ⟨(R.valuation_le_one_iff x).1 h.le, (R.valuation_le_one_iff _).1 (by rw [map_inv₀, h, inv_one])⟩

theorem comap_valuation_eq_one (φ : L →+* M) (R : ValuationSubring M) {x : L} (hx : x ≠ 0)
    (h : R.valuation (φ x) = 1) : (R.comap φ).valuation x = 1 := by
  obtain ⟨h1, h2⟩ := mem_and_inv_mem_of_valuation_eq_one₅ R h
  exact valuation_eq_one_of_mem_of_inv_mem₅ _ hx (ValuationSubring.mem_comap.2 h1)
    (ValuationSubring.mem_comap.2 (by rw [map_inv₀]; exact h2))

theorem valuation_map_eq_one_of_comap₅ (φ : L →+* M) (R : ValuationSubring M) {x : L} (hx : x ≠ 0)
    (h : (R.comap φ).valuation x = 1) : R.valuation (φ x) = 1 := by
  obtain ⟨h1, h2⟩ := mem_and_inv_mem_of_valuation_eq_one₅ _ h
  exact valuation_eq_one_of_mem_of_inv_mem₅ _ ((map_ne_zero φ).2 hx) (ValuationSubring.mem_comap.1 h1)
    (by rw [← map_inv₀]; exact ValuationSubring.mem_comap.1 h2)

theorem valuation_eq_of_valuation_div_eq_one (R : ValuationSubring L) {a b : L} (hb : b ≠ 0)
    (h : R.valuation (a / b) = 1) : R.valuation a = R.valuation b := by
  rw [map_div₀] at h
  exact (div_eq_one_iff_eq ((Valuation.ne_zero_iff _).2 hb)).1 h

theorem valuation_div_eq_one_of_eq (R : ValuationSubring L) {a b : L} (hb : b ≠ 0)
    (h : R.valuation a = R.valuation b) : R.valuation (a / b) = 1 := by
  rw [map_div₀, h, div_self ((Valuation.ne_zero_iff _).2 hb)]

end G
end PadicSections
