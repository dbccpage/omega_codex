import Mathlib

namespace PadicSections
namespace G

section
variable {T : Type} [Field T] (W : ValuationSubring T)

theorem valuation_eq_one_of_sub_lt_one₂ {a b : T} (hb : W.valuation b = 1) (h : W.valuation (a - b) < 1) :
    W.valuation a = 1 := by
  have : a = (a - b) + b := by ring
  rw [this, Valuation.map_add_eq_of_lt_right]
  · exact hb
  · rw [hb]; exact h

theorem valuation_sub_lt_one_symm₃ {a b : T} (h : W.valuation (a - b) < 1) : W.valuation (b - a) < 1 := by
  rwa [Valuation.map_sub_swap]

theorem valuation_sub_lt_one_trans₃ {a b c : T} (h1 : W.valuation (a - b) < 1) (h2 : W.valuation (b - c) < 1) :
    W.valuation (a - c) < 1 := by
  have : a - c = (a - b) + (b - c) := by ring
  rw [this]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h1 h2)

theorem valuation_mul_sub_mul_lt_one₉ {a b a' b' : T} (ha : W.valuation a ≤ 1) (hb' : W.valuation b' ≤ 1)
    (h : W.valuation (a - b) < 1) (h' : W.valuation (a' - b') < 1) :
    W.valuation (a * a' - b * b') < 1 := by
  have : a * a' - b * b' = a * (a' - b') + (a - b) * b' := by ring
  rw [this]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    calc W.valuation a * W.valuation (a' - b') ≤ 1 * W.valuation (a' - b') :=
          mul_le_mul_left ha _
      _ < 1 := by rw [one_mul]; exact h'
  · rw [map_mul]
    calc W.valuation (a - b) * W.valuation b' ≤ W.valuation (a - b) * 1 :=
          mul_le_mul_right hb' _
      _ < 1 := by rw [mul_one]; exact h

theorem valuation_div_sub_one_lt_one_of_congr {a b ζ : T} (hζ : W.valuation ζ = 1) (ha : W.valuation (a - ζ) < 1)
    (hb : W.valuation (b - ζ) < 1) : W.valuation (a / b - 1) < 1 := by
  have hb1 := valuation_eq_one_of_sub_lt_one₂ W hζ hb
  have hb0 : b ≠ 0 := by intro h; rw [h, map_zero] at hb1; exact zero_ne_one hb1
  have : a / b - 1 = (a - b) / b := by field_simp
  rw [this, map_div₀, hb1, div_one]
  exact valuation_sub_lt_one_trans₃ W ha (valuation_sub_lt_one_symm₃ W hb)

theorem valuation_mul_sub_one_lt_one₆ {x y : T} (hx : W.valuation (x - 1) < 1) (hy : W.valuation (y - 1) < 1) :
    W.valuation (x * y - 1) < 1 := by
  have hx1 : W.valuation x ≤ 1 := (valuation_eq_one_of_sub_lt_one₂ W (map_one _) hx).le
  have := valuation_mul_sub_mul_lt_one₉ W hx1 (map_one _).le hx hy
  rwa [one_mul] at this

theorem valuation_inv_sub_one_lt_one₃ {x : T} (hx : W.valuation (x - 1) < 1) : W.valuation (x⁻¹ - 1) < 1 := by
  have hx1 := valuation_eq_one_of_sub_lt_one₂ W (map_one _) hx
  have hx0 : x ≠ 0 := by intro h; rw [h, map_zero] at hx1; exact zero_ne_one hx1
  have : x⁻¹ - 1 = -((x - 1) / x) := by field_simp; ring
  rw [this, Valuation.map_neg, map_div₀, hx1, div_one]
  exact hx

theorem valuation_pow_sub_one_lt_one₇ {x : T} (hx : W.valuation (x - 1) < 1) (n : ℕ) :
    W.valuation (x ^ n - 1) < 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact valuation_mul_sub_one_lt_one₆ W ih hx

theorem valuation_zpow_sub_one_lt_one₂ {x : T} (hx : W.valuation (x - 1) < 1) (n : ℤ) :
    W.valuation (x ^ n - 1) < 1 := by
  rcases n with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast]; exact valuation_pow_sub_one_lt_one₇ W hx n
  · rw [zpow_negSucc]; exact valuation_inv_sub_one_lt_one₃ W (valuation_pow_sub_one_lt_one₇ W hx _)

theorem iff_div {a ζ : T} (hζ : W.valuation ζ = 1) :
    W.valuation (a - ζ) < 1 ↔ W.valuation (a / ζ - 1) < 1 := by
  have hζ0 : ζ ≠ 0 := by intro h; rw [h, map_zero] at hζ; exact zero_ne_one hζ
  have : a / ζ - 1 = (a - ζ) / ζ := by field_simp
  rw [this, map_div₀, hζ, div_one]

theorem valuation_lt_one_of_le₂ {x y : T} (h : W.valuation x ≤ W.valuation y) (hy : W.valuation y < 1) :
    W.valuation x < 1 := lt_of_le_of_lt h hy

end

end G
end PadicSections
