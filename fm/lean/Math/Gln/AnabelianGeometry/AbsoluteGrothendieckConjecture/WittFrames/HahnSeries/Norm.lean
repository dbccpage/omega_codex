import Mathlib

namespace AbsoluteGrothendieck.WittFrames.NormedHahnSeries
noncomputable section
open HahnSeries

variable {k : Type} [Field k]

open Classical in
def nv (x : HahnSeries ℝ k) : ℝ := if x = 0 then 0 else Real.exp (-x.order)

theorem hahnNorm_zero : nv (0 : HahnSeries ℝ k) = 0 := by simp [nv]

theorem hahnNorm_eq_exp_neg_order {x : HahnSeries ℝ k} (hx : x ≠ 0) : nv x = Real.exp (-x.order) := by
  simp [nv, hx]

theorem hahnNorm_nonneg (x : HahnSeries ℝ k) : 0 ≤ nv x := by
  unfold nv; split_ifs
  · exact le_refl 0
  · exact (Real.exp_pos _).le

theorem hahnNorm_eq_zero_iff {x : HahnSeries ℝ k} : nv x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    rw [hahnNorm_eq_exp_neg_order hx] at h
    exact (Real.exp_pos _).ne' h
  · rintro rfl; exact hahnNorm_zero

theorem hahnNorm_neg (x : HahnSeries ℝ k) : nv (-x) = nv x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [hahnNorm_eq_exp_neg_order hx, hahnNorm_eq_exp_neg_order (neg_ne_zero.2 hx), order_neg]

theorem hahnNorm_sub_comm (x y : HahnSeries ℝ k) : nv (x - y) = nv (y - x) := by
  rw [← hahnNorm_neg, neg_sub]

theorem hahnNorm_mul (x y : HahnSeries ℝ k) : nv (x * y) = nv x * nv y := by
  by_cases hx : x = 0
  · simp [hx, hahnNorm_zero]
  by_cases hy : y = 0
  · simp [hy, hahnNorm_zero]
  rw [hahnNorm_eq_exp_neg_order hx, hahnNorm_eq_exp_neg_order hy, hahnNorm_eq_exp_neg_order (mul_ne_zero hx hy), ← Real.exp_add,
    order_mul_of_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.2 hx) (leadingCoeff_ne_zero.2 hy))]
  congr 1
  ring

theorem hahnNorm_add_le_max (x y : HahnSeries ℝ k) : nv (x + y) ≤ max (nv x) (nv y) := by
  by_cases hxy : x + y = 0
  · rw [hxy, hahnNorm_zero]; exact le_max_of_le_left (hahnNorm_nonneg x)
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [hahnNorm_eq_exp_neg_order hx, hahnNorm_eq_exp_neg_order hy, hahnNorm_eq_exp_neg_order hxy]
  have h := min_order_le_order_add hxy
  rcases le_total x.order y.order with h' | h'
  · rw [min_eq_left h'] at h
    exact le_max_of_le_left (Real.exp_le_exp.2 (neg_le_neg h))
  · rw [min_eq_right h'] at h
    exact le_max_of_le_right (Real.exp_le_exp.2 (neg_le_neg h))

def av (k : Type) [Field k] : AbsoluteValue (HahnSeries ℝ k) ℝ where
  toFun := nv
  map_mul' := hahnNorm_mul
  nonneg' := hahnNorm_nonneg
  eq_zero' _ := hahnNorm_eq_zero_iff
  add_le' x y := (hahnNorm_add_le_max x y).trans (max_le_add_of_nonneg (hahnNorm_nonneg x) (hahnNorm_nonneg y))

theorem hahnNorm_le_exp_neg_iff_coeff_eq_zero (z : HahnSeries ℝ k) (c : ℝ) :
    nv z ≤ Real.exp (-c) ↔ ∀ γ : ℝ, γ < c → z.coeff γ = 0 := by
  constructor
  · intro h γ hγ
    by_cases hz : z = 0
    · simp [hz]
    rw [hahnNorm_eq_exp_neg_order hz, Real.exp_le_exp, neg_le_neg_iff] at h
    exact coeff_eq_zero_of_lt_order (lt_of_lt_of_le hγ h)
  · intro h
    by_cases hz : z = 0
    · rw [hz, hahnNorm_zero]; exact (Real.exp_pos _).le
    rw [hahnNorm_eq_exp_neg_order hz, Real.exp_le_exp, neg_le_neg_iff]
    by_contra hc
    exact hz (coeff_order_eq_zero.1 (h _ (not_le.1 hc)))

theorem hahnNorm_lt_one_of_coeff_eq_zero (z : HahnSeries ℝ k) (h : ∀ γ : ℝ, γ ≤ 0 → z.coeff γ = 0) : nv z < 1 := by
  by_cases hz : z = 0
  · rw [hz, hahnNorm_zero]; exact one_pos
  rw [hahnNorm_eq_exp_neg_order hz, ← Real.exp_zero, Real.exp_lt_exp, neg_lt_zero]
  by_contra hc
  exact hz (coeff_order_eq_zero.1 (h _ (not_lt.1 hc)))

theorem hahnNorm_single (a : ℝ) : nv (single a (1 : k)) = Real.exp (-a) := by
  rw [hahnNorm_eq_exp_neg_order (single_ne_zero one_ne_zero), order_single one_ne_zero]

theorem hahnNorm_C_le_one (a : k) : nv (C a : HahnSeries ℝ k) ≤ 1 := by
  unfold nv
  split_ifs
  · exact zero_le_one
  · rw [order_C, neg_zero, Real.exp_zero]

theorem coeff_C' (a : k) (γ : ℝ) : (C a : HahnSeries ℝ k).coeff γ = if γ = 0 then a else 0 := by
  rw [C_apply, coeff_single]

end
end AbsoluteGrothendieck.WittFrames.NormedHahnSeries
