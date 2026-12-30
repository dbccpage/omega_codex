import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.PadicLogarithm.DoubleSeries

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights

noncomputable section

open Finset

variable {p : ℕ} [Fact p.Prime]

theorem natCast_mul_choose_eq_choose_succ_mul (j m : ℕ) :
    (((j + 1 + m : ℕ) : ℂ_[p])) * (((m + j).choose j : ℕ) : ℂ_[p]) =
      (((j + 1 + m).choose (j + 1) : ℕ) : ℂ_[p]) * ((j + 1 : ℕ) : ℂ_[p]) := by
  have h := Nat.add_one_mul_choose_eq (m + j) j
  have e : m + j + 1 = j + 1 + m := by omega
  rw [e] at h
  exact_mod_cast h

set_option maxHeartbeats 1000000 in
theorem logOneAddDoubleTerm_succ (w b : ℂ_[p]) (j m : ℕ) :
    logOneAddDoubleTerm p w b (j + 1, m) =
      ((-1) ^ (j + 1 + 1) / ((j + 1 : ℕ) : ℂ_[p]) * w ^ (j + 1)) *
        ((((m + j).choose j : ℕ) : ℂ_[p]) * (-b) ^ m) := by
  unfold logOneAddDoubleTerm logOneAddCoeff
  simp only
  rw [if_neg (by omega)]
  have hN : (((j + 1 + m : ℕ) : ℂ_[p])) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    omega
  have hJ : (((j + 1 : ℕ) : ℂ_[p])) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    omega
  have hc : (((j + 1 + m).choose (j + 1) : ℕ) : ℂ_[p]) =
      (((j + 1 + m : ℕ) : ℂ_[p])) * (((m + j).choose j : ℕ) : ℂ_[p]) /
        ((j + 1 : ℕ) : ℂ_[p]) := by
    rw [eq_div_iff hJ, natCast_mul_choose_eq_choose_succ_mul]
  rw [hc, neg_pow b m]
  field_simp
  ring

theorem tsum_logOneAddDoubleTerm_inner (u v : ℂ_[p]) (hv : ‖v - 1‖ < 1) (hv0 : v ≠ 0) (i : ℕ) :
    ∑' m, logOneAddDoubleTerm p (v * (u - 1)) (v - 1) (i, m) =
      (if i = 0 then padicLogSeries p v else 0) + logOneAddCoeff p i * (u - 1) ^ i := by
  cases i with
  | zero =>
    have hc0 : logOneAddCoeff p 0 = 0 := by unfold logOneAddCoeff; exact if_pos rfl
    rw [if_pos rfl, hc0, zero_mul, add_zero, padicLogSeries_eq hv]
    congr 1
    funext m
    unfold logOneAddDoubleTerm
    simp
  | succ j =>
    rw [if_neg (Nat.succ_ne_zero j), zero_add]
    rw [tsum_congr (logOneAddDoubleTerm_succ (v * (u - 1)) (v - 1) j), tsum_mul_left,
      tsum_choose_mul_geometric_of_norm_lt_one j (by rwa [norm_neg])]
    have h1 : (1 : ℂ_[p]) - -(v - 1) = v := by ring
    rw [h1]
    unfold logOneAddCoeff
    rw [if_neg (Nat.succ_ne_zero j), mul_pow]
    have hvj : v ^ (j + 1) ≠ 0 := pow_ne_zero _ hv0
    have hJ : (((j + 1 : ℕ) : ℂ_[p])) ≠ 0 := by
      rw [Nat.cast_ne_zero]
      omega
    field_simp

theorem LogMul_thm : padicLogMul p := by
  intro u v hu hv
  have hv0 : v ≠ 0 := by
    rintro rfl
    simp at hv
  have hvn : ‖v‖ ≤ 1 := by
    have h := IsUltrametricDist.norm_add_le_max (v - 1) 1
    rw [sub_add_cancel, norm_one] at h
    exact h.trans (max_le hv.le le_rfl)
  have hR1 : max ‖u - 1‖ ‖v - 1‖ < 1 := max_lt hu hv
  have hw : ‖v * (u - 1)‖ ≤ max ‖u - 1‖ ‖v - 1‖ := by
    rw [norm_mul]
    calc ‖v‖ * ‖u - 1‖ ≤ 1 * ‖u - 1‖ := mul_le_mul_of_nonneg_right hvn (norm_nonneg _)
      _ ≤ max ‖u - 1‖ ‖v - 1‖ := by rw [one_mul]; exact le_max_left _ _
  have hb : ‖v - 1‖ ≤ max ‖u - 1‖ ‖v - 1‖ := le_max_right _ _
  have huv : u * v - 1 = v * (u - 1) + (v - 1) := by ring
  have huv1 : ‖u * v - 1‖ < 1 := by
    rw [huv]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (hw.trans_lt hR1) hv)
  have hFs := logOneAddDoubleTerm_summable (p := p) (v * (u - 1)) (v - 1) _ hR1 hw hb
  have e1 : ∑' k, logOneAddCoeff p k * (v * (u - 1) + (v - 1)) ^ k =
      ∑' q, logOneAddDoubleTerm p (v * (u - 1)) (v - 1) q := by
    rw [tsum_antidiag hFs]
    congr 1
    funext k
    rw [logOneAddDoubleTerm_antidiag]
  rw [padicLogSeries_eq huv1, huv, e1, hFs.tsum_prod]
  rw [tsum_congr (tsum_logOneAddDoubleTerm_inner u v hv hv0)]
  rw [Summable.tsum_add ((hasSum_ite_eq 0 (padicLogSeries p v)).summable) (summable_logOneAddCoeff_mul_pow hu),
    tsum_ite_eq, ← padicLogSeries_eq hu, add_comm]

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights
