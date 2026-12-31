import Mathlib

namespace PadicSections
namespace G

variable {A : Type} [Field A]

theorem valuation_eq_one_of_pow_eq_self (W : ValuationSubring A) {q : ℕ} (hq : 2 ≤ q) {c : A} (hc : c ^ q = c)
    (h0 : c ≠ 0) : W.valuation c = 1 := by
  have hv : W.valuation c ^ q = W.valuation c := by rw [← map_pow, hc]
  have hpos : 0 < W.valuation c := by
    rw [pos_iff_ne_zero]; simpa using h0
  rcases lt_trichotomy (W.valuation c) 1 with h | h | h
  · have := pow_lt_pow_right_of_lt_one₀ hpos h (show 1 < q by omega)
    rw [hv, pow_one] at this; exact absurd this (lt_irrefl _)
  · exact h
  · have := pow_lt_pow_right₀ h (show 1 < q by omega)
    rw [hv, pow_one] at this; exact absurd this (lt_irrefl _)

end G
end PadicSections
