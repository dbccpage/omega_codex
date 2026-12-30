import Gln.ForMathlib.CatZeroCone.Opposite

open CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace EuclideanCone

variable {X : Type*} [CatZeroCone X] {h x y : X}

variable {Y ι : Type*} [CatZeroCone Y] [Fintype ι] {z : ι → Y} {n n' : Y} {m m' : X}

theorem IsOpposite.inner_le_sum_inner_of_splits (hm : IsOpposite m m') (hz : ∀ i, Splits n n' (z i))
    (le : ∑ i, ⟪z i, n'⟫ ≤ ⟪h, m'⟫) : ⟪h, m⟫ ≤ ∑ i, ⟪z i, n⟫ := by
  simp only [(hz _).inner_eq_neg, Finset.sum_neg_distrib] at le
  linarith [hm.inner_add_inner_nonpos h]

theorem norm_coneAdd_smul_mul_norm_le (x y : X) {t : ℝ≥0} (ht : t ≠ 0) :
    ‖x ∔ t • y‖ * ‖y‖ ≤ t * ‖y‖ ^ 2 + ⟪x, y⟫ + ‖x‖ ^ 2 / (2 * t) := by
  calc ‖x ∔ t • y‖ * ‖y‖ ≤ (‖x ∔ t • y‖ ^ 2 + (t * ‖y‖) ^ 2) / (2 * t) := by
        rw [le_div_iff₀ (by positivity)]
        linarith [two_mul_le_add_sq ‖x ∔ t • y‖ (t * ‖y‖)]
    _ = t * ‖y‖ ^ 2 + ⟪x, y⟫ + ‖x‖ ^ 2 / (2 * t) := by
        rw [norm_coneAdd_sq, norm_smul, inner_smul_right]
        field

theorem exists_norm_sq_div_le (y : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ≥0, t ≠ 0 ∧ ‖y‖ ^ 2 / (2 * t) ≤ ε :=
  have lim := (NNReal.tendsto_coe_atTop.2 Filter.tendsto_id).const_mul_atTop two_pos
  ((Filter.eventually_ne_atTop 0).and ((lim.const_div_atTop _).eventually_le_const hε)).exists

theorem dist_smul_mul_le {ρ : ℝ} (hx : ‖x‖ ≤ ρ) (y : X) {t : ℝ≥0} (pos : 0 < t) :
    dist y (t • x) * ρ ≤ t * ρ ^ 2 - ⟪x, y⟫ + ‖y‖ ^ 2 / (2 * t) := by
  have sq_le : dist y (t • x) ^ 2 ≤ ‖y‖ ^ 2 + (t * ρ) ^ 2 - 2 * (t * ⟪x, y⟫) := by
    grw [dist_sq_eq, norm_smul, inner_smul_right, inner_comm, hx]
    exact mul_nonneg t.2 (norm_nonneg _)
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  linarith [two_mul_le_add_sq (dist y (t • x)) (t * ρ)]

theorem dist_inv_smul_sq_le {t : ℝ≥0} (pos : 0 < t) {ρ e : ℝ} (hy : ‖y‖ ≤ ρ) (hx : ‖x‖ ≤ t * ρ)
    (le : t * ρ ^ 2 - e ≤ ⟪y, x⟫) : dist y (t⁻¹ • x) ^ 2 ≤ 2 * e / t := by
  grw [dist_sq_eq, norm_smul, inner_smul_right, hy, hx, ← le]
  · exact le_of_eq (by push_cast; field)
  all_goals positivity [norm_nonneg y, norm_nonneg x]

end EuclideanCone
