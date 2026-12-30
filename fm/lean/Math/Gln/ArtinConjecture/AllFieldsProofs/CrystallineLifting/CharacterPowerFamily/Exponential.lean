import Mathlib

open NormedSpace
open scoped Nat
noncomputable section
namespace ArtinAllFieldsProofs.UnramifiedQuadraticLogarithm
variable {p : ℕ} [hp : Fact p.Prime] {x y : ℂ_[p]}

theorem p_gt : (1 : ℝ) < p := mod_cast hp.1.one_lt

theorem norm_p : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]

theorem norm_fac (n : ℕ) : ‖((n ! : ℕ) : ℚ_[p])⁻¹‖ = (p : ℝ) ^ padicValNat p n ! := by
  rw [norm_inv, Padic.norm_eq_zpow_neg_valuation (mod_cast n.factorial_ne_zero), Padic.valuation_natCast, zpow_neg, inv_inv,
    zpow_natCast]

variable (h7 : 7 ≤ p)
include h7

theorem val_fac (n : ℕ) : 6 * padicValNat p n ! ≤ n :=
  (Nat.mul_le_mul_right _ (by omega : 6 ≤ p - 1)).trans (by rw [sub_one_mul_padicValNat_factorial]; omega)

theorem norm_term (h : ‖x‖ ≤ (p : ℝ)⁻¹) (n : ℕ) :
    ‖((n ! : ℕ) : ℚ_[p])⁻¹ • x ^ (n + 0)‖ ≤ (p : ℝ) ^ padicValNat p n ! * ((p : ℝ)⁻¹) ^ n := by
  rw [norm_smul, norm_fac, norm_pow, add_zero]; gcongr

theorem mem_radius (h : ‖x‖ ≤ (p : ℝ)⁻¹) : x ∈ Metric.eball (0 : ℂ_[p]) (expSeries ℚ_[p] ℂ_[p]).radius := by
  have l : ‖x‖₊ < 2 * (p : NNReal)⁻¹ := by
    rw [← NNReal.coe_lt_coe, coe_nnnorm]; push_cast
    have : 0 < (p : ℝ)⁻¹ := inv_pos.2 (one_pos.trans p_gt)
    linarith
  refine lt_of_lt_of_le (by rw [edist_lt_coe, nndist_zero_right]; exact l)
    ((expSeries ℚ_[p] ℂ_[p]).le_radius_of_bound (r := 2 * (p : NNReal)⁻¹) 1 fun n => ?_)
  grw [expSeries, norm_smul, norm_fac, ContinuousMultilinearMap.norm_mkPiAlgebraFin_le]
  rw [max_eq_left (by simp), mul_one]
  push_cast
  rw [mul_pow, inv_pow, ← mul_assoc, ← div_eq_mul_inv, div_le_one (pow_pos (one_pos.trans p_gt) _)]
  have v := val_fac h7 n
  calc (p : ℝ) ^ padicValNat p n ! * 2 ^ n ≤ (p : ℝ) ^ padicValNat p n ! * 4 ^ (n - padicValNat p n !) := by
        gcongr
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ (p : ℝ) ^ padicValNat p n ! * (p : ℝ) ^ (n - padicValNat p n !) := by gcongr; exact_mod_cast (by omega : 4 ≤ p)
    _ = (p : ℝ) ^ n := by rw [← pow_add]; congr 1; omega

theorem hasSum_exp (h : ‖x‖ ≤ (p : ℝ)⁻¹) : HasSum (fun n : ℕ => ((n ! : ℕ) : ℚ_[p])⁻¹ • x ^ n) (exp x) :=
  expSeries_hasSum_exp_of_mem_ball' (𝕂 := ℚ_[p]) x (mem_radius h7 h)

theorem norm_exp_sub (h : ‖x‖ ≤ (p : ℝ)⁻¹) : ‖exp x - 1 - x‖ ≤ (p : ℝ)⁻¹ * ‖x‖ := by
  have := ((hasSum_nat_add_iff' 2).2 (hasSum_exp h7 h)).tsum_eq
  rw [← show _ = exp x - 1 - x from this.trans (by simp [Finset.sum_range_succ, sub_sub])]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun n => ?_
  rw [norm_smul, norm_fac, norm_pow, pow_succ, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  grw [h]
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos (one_pos.trans p_gt) _), inv_mul_eq_div, le_div_iff₀ (one_pos.trans p_gt),
    ← pow_succ]
  exact pow_le_pow_right₀ p_gt.le (by have := val_fac h7 (n + 2); omega)

theorem norm_exp (h : ‖x‖ ≤ (p : ℝ)⁻¹) : ‖exp x - 1‖ = ‖x‖ := by
  obtain rfl | e := eq_or_ne x 0
  · simp
  have l := (norm_exp_sub h7 h).trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.2 e) (inv_lt_one_of_one_lt₀ p_gt))
  simpa [l.le] using IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm l.ne

theorem norm_exp_one (h : ‖x‖ ≤ (p : ℝ)⁻¹) : ‖exp x‖ = 1 := by
  have l : ‖exp x - 1‖ < ‖(1 : ℂ_[p])‖ := by
    rw [norm_exp h7 h, norm_one]; exact h.trans_lt (inv_lt_one_of_one_lt₀ p_gt)
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm l.ne
  rwa [sub_add_cancel, max_eq_right l.le, norm_one] at this

theorem exp_add' (h : ‖x‖ ≤ (p : ℝ)⁻¹) (k : ‖y‖ ≤ (p : ℝ)⁻¹) : exp (x + y) = exp x * exp y :=
  exp_add_of_mem_ball (mem_radius h7 h) (mem_radius h7 k)

theorem exp_dist (h : ‖x‖ ≤ (p : ℝ)⁻¹) (k : ‖y‖ ≤ (p : ℝ)⁻¹) : ‖exp x - exp y‖ = ‖x - y‖ := by
  have l : ‖x - y‖ ≤ (p : ℝ)⁻¹ := (sub_eq_add_neg x y).symm ▸ (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h (by rwa [norm_neg]))
  have e := exp_add' h7 l k
  rw [sub_add_cancel] at e
  rw [e, ← sub_one_mul, norm_mul, norm_exp_one h7 k, mul_one, norm_exp h7 l]

theorem exp_inj (h : ‖x‖ ≤ (p : ℝ)⁻¹) (k : ‖y‖ ≤ (p : ℝ)⁻¹) (e : exp x = exp y) : x = y := by
  have := exp_dist h7 h k
  rw [e, sub_self, norm_zero] at this
  exact norm_sub_eq_zero_iff.1 this.symm

theorem exp_nat_mul (n : ℕ) (h : ‖x‖ ≤ (p : ℝ)⁻¹) : exp ((n : ℂ_[p]) * x) = exp x ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have l : ‖(n : ℂ_[p]) * x‖ ≤ (p : ℝ)⁻¹ := by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ n)).trans h
    rw [Nat.cast_succ, add_one_mul, exp_add' h7 l h, ih, pow_succ]

end ArtinAllFieldsProofs.UnramifiedQuadraticLogarithm
