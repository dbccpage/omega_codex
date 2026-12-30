import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.TameInertia.ValuationInvariant

noncomputable section

namespace PadicSections
namespace G

variable {K : Type} [Field K] {u : ValuationSubring (HE.Cl K)}

theorem valuation_div_sub_one_lt_one {x y : HE.Cl K} (hy : u.valuation y = 1)
    (h : u.valuation (x - y) < 1) : u.valuation (x / y - 1) < 1 := by
  have hy0 : y ≠ 0 := by
    intro h0; rw [h0, map_zero] at hy; exact zero_ne_one hy
  have e : x / y - 1 = (x - y) / y := by field_simp
  rw [e, map_div₀, hy, div_one]; exact h

theorem valuation_eq_one_of_sub_lt_one {x y : HE.Cl K} (hy : u.valuation y = 1)
    (h : u.valuation (x - y) < 1) : u.valuation x = 1 := by
  rw [← hy]; exact Valuation.map_eq_of_sub_lt _ (by rw [hy]; exact h)

theorem valuation_mul_sub_mul_lt_one_of_sub_lt_one {x x' y y' : HE.Cl K} (hx : u.valuation x ≤ 1)
    (hy' : u.valuation y' ≤ 1) (h1 : u.valuation (x - x') < 1) (h2 : u.valuation (y - y') < 1) :
    u.valuation (x * y - x' * y') < 1 := by
  have e : x * y - x' * y' = x * (y - y') + (x - x') * y' := by ring
  rw [e]
  apply Valuation.map_add_lt
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le hx) h2
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hy') h1

theorem valuation_pow_sub_pow_lt_one₉ {x y : HE.Cl K} (hx : u.valuation x ≤ 1) (hy : u.valuation y ≤ 1)
    (h : u.valuation (x - y) < 1) (n : ℕ) : u.valuation (x ^ n - y ^ n) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact valuation_mul_sub_mul_lt_one_of_sub_lt_one (by rw [map_pow]; exact pow_le_one₀ zero_le hx) hy ih h

variable {g : HE.GK K} (hk : ∀ x, g x ∈ u ↔ x ∈ u) (hi : ∀ x ∈ u, u.valuation (g x - x) < 1)
include hk

theorem valuation_galois_apply_div_eq_one {a : HE.Cl K} (ha : a ≠ 0) : u.valuation (g a / a) = 1 := by
  rw [map_div₀, valuation_galois_apply_eq_of_stabilizes hk, div_self ((Valuation.ne_zero_iff _).2 ha)]

include hi

theorem valuation_ratio_sub_ratio_lt_one {a b : HE.Cl K} (ha : a ≠ 0)
    (hab : u.valuation b = u.valuation a) : u.valuation (g b / b - g a / a) < 1 := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c * a := ⟨b / a, (div_mul_cancel₀ b ha).symm⟩
  have hc : u.valuation c = 1 := by
    have h1 : u.valuation c * u.valuation a = 1 * u.valuation a := by
      rw [← map_mul, hab, one_mul]
    exact mul_right_cancel₀ ((Valuation.ne_zero_iff _).2 ha) h1
  have hcm : c ∈ u := (u.valuation_le_one_iff c).1 hc.le
  rw [map_mul, mul_div_mul_comm]
  have e : g c / c * (g a / a) - g a / a = g a / a * (g c / c - 1) := by ring
  rw [e, map_mul, valuation_galois_apply_div_eq_one hk ha, one_mul]
  exact valuation_div_sub_one_lt_one hc (hi c hcm)

theorem valuation_pow_apply_div_sub_pow_lt_one {c : HE.Cl K} (hc : c ≠ 0) (n : ℕ) :
    u.valuation ((g ^ n) c / c - (g c / c) ^ n) < 1 := by
  induction n with
  | zero => simp [hc]
  | succ n ih =>
    have hn0 : (g ^ n) c ≠ 0 := by
      intro h0; apply hc; exact (map_eq_zero_iff _ (g ^ n).injective).1 h0
    have e : (g ^ (n + 1)) c / c = g ((g ^ n) c) / (g ^ n) c * ((g ^ n) c / c) := by
      rw [pow_succ', AlgEquiv.mul_apply]; field_simp
    rw [e, pow_succ']
    have hv : u.valuation ((g ^ n) c) = u.valuation c :=
      valuation_galois_apply_eq_of_stabilizes (pow_apply_mem_valuationSubring_iff hk n) c
    apply valuation_mul_sub_mul_lt_one_of_sub_lt_one (valuation_galois_apply_div_eq_one hk hn0).le
    · rw [map_pow, valuation_galois_apply_div_eq_one hk hc, one_pow]
    · exact valuation_ratio_sub_ratio_lt_one hk hi hc hv
    · exact ih

end G
end PadicSections
