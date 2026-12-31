import Mathlib

noncomputable section

namespace PadicSections
namespace G

theorem valuation_le_iff_of_comap_eq₂ {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (A : ValuationSubring L) (B : ValuationSubring K) (h : A.comap f = B) (x y : K) :
    B.valuation x ≤ B.valuation y ↔ A.valuation (f x) ≤ A.valuation (f y) := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hy' : f y ≠ 0 := by simpa using hy
  have e1 : B.valuation x ≤ B.valuation y ↔ x * y⁻¹ ∈ B := by
    rw [← B.valuation_le_one_iff, map_mul, map_inv₀]
    have : B.valuation y ≠ 0 := by simpa using hy
    rw [mul_inv_le_iff₀ (zero_lt_iff.2 this), one_mul]
  have e2 : A.valuation (f x) ≤ A.valuation (f y) ↔ f x * (f y)⁻¹ ∈ A := by
    rw [← A.valuation_le_one_iff, map_mul, map_inv₀]
    have : A.valuation (f y) ≠ 0 := by simpa using hy'
    rw [mul_inv_le_iff₀ (zero_lt_iff.2 this), one_mul]
  rw [e1, e2, ← h, ValuationSubring.mem_comap, map_mul, map_inv₀]

theorem valuation_lt_iff_of_comap_eq {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (A : ValuationSubring L) (B : ValuationSubring K) (h : A.comap f = B) (x y : K) :
    B.valuation x < B.valuation y ↔ A.valuation (f x) < A.valuation (f y) := by
  rw [← not_le, ← not_le, valuation_le_iff_of_comap_eq₂ f A B h]

theorem valuation_lt_one_iff_of_comap_eq {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (A : ValuationSubring L) (B : ValuationSubring K) (h : A.comap f = B) (x : K) :
    B.valuation x < 1 ↔ A.valuation (f x) < 1 := by
  have := valuation_lt_iff_of_comap_eq f A B h x 1
  simpa using this

end G
end PadicSections
