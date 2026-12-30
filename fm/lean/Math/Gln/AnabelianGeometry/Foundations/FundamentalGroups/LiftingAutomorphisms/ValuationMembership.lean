import Mathlib

namespace PadicSections
namespace G
namespace HR

theorem one_lt_valuation_iff_notMem {K : Type} [Field K] (W : ValuationSubring K) (x : K) :
    1 < W.valuation x ↔ x ∉ W := by
  rw [← W.valuation_le_one_iff, not_le]

theorem valuationSubring_lt_one_iff_inv_notMem {K : Type} [Field K] (W : ValuationSubring K) (x : K) :
    W.valuation x < 1 ↔ (x = 0 ∨ x⁻¹ ∉ W) := by
  by_cases hx : x = 0
  · subst hx; simp
  · rw [← one_lt_valuation_iff_notMem, map_inv₀]
    have h0 : W.valuation x ≠ 0 := by simpa using hx
    constructor
    · intro h; right; exact one_lt_inv₀ (pos_iff_ne_zero.2 h0) |>.2 h
    · rintro (h | h)
      · exact absurd h hx
      · exact (one_lt_inv₀ (pos_iff_ne_zero.2 h0)).1 h

end HR
end G
end PadicSections
