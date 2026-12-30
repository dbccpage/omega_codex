import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.TorusIntegral.ScalarFactorisation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Finset
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ReductionTorusIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k]

theorem one_le_mul_decayWeight (N : ℕ) (x : Ad k) (D : ℝ) (hD : ‖pinf x‖ ≤ D) (hi : IsIntegralAdele₂ x) : 1 ≤ (1 + D) ^ N * gz N 1 x := by
  have h1 : IsIntegralAdele₂ ((1 : (Ad k)ˣ).val * x) := by simpa using hi
  have hp : (0 : ℝ) < (1 + ‖pinf x‖) ^ N := pow_pos (by linarith [norm_nonneg (pinf x)]) N
  simp only [gz, if_pos h1]
  rw [← div_eq_mul_inv, le_div_iff₀ hp, one_mul]
  exact pow_le_pow_left₀ (by linarith [norm_nonneg (pinf x)]) (by linarith) N

theorem box_meas (hb : AdeleComponentProperties k) (C : ℝ) : MeasurableSet (box C : Set (Ad k)) := by
  have : (box C : Set (Ad k)) = {x | ‖pinf x‖ ≤ C} ∩ {x | IsIntegralAdele₂ x} := rfl
  rw [this]
  exact (isClosed_le (hb.cont.1.norm) continuous_const).measurableSet.inter hb.opn.isOpen.measurableSet

variable (k) in
def f0 (C : ℝ) (a : (Ad k)ˣ) : ℝ≥0∞ := {a : (Ad k)ˣ | (a * zr k (-ln a)).val ∈ box C}.indicator 1 a

theorem f0_meas (hb : AdeleComponentProperties k) (hl : IdeleLogNormProperties k) (C : ℝ) : Measurable (f0 k C) := by
  refine measurable_const.indicator ?_
  have hc : Continuous fun a : (Ad k)ˣ => (a * zr k (-ln a)).val :=
    Units.continuous_val.comp (continuous_id.mul (hl.zr'.1.comp hl.cont.neg))
  exact hc.measurable (box_meas hb C)

theorem f0_inv (hl : IdeleLogNormProperties k) (C : ℝ) (s : ℝ) (a : (Ad k)ˣ) : f0 k C (zr k s * a) = f0 k C a := by
  have e : zr k s * a * zr k (-ln (zr k s * a)) = a * zr k (-ln a) := by
    rw [hl.mul, logNorm_logNormSection hl, show -(s + ln a) = -s + -ln a by ring, logNormSection_add hl]
    calc zr k s * a * (zr k (-s) * zr k (-ln a)) = a * zr k (-ln a) * (zr k s * zr k (-s)) := by
          simp only [mul_comm, mul_assoc, mul_left_comm]
      _ = a * zr k (-ln a) := by rw [← logNormSection_add hl, add_neg_cancel, logNormSection_zero hl, mul_one]
  simp only [f0, Set.indicator, Set.mem_ofPred_eq, e, Pi.one_apply]

theorem dpos : (1 : ℝ) ≤ Module.finrank ℚ k := Nat.one_le_cast.mpr Module.finrank_pos

theorem nrm_bd (hb : AdeleComponentProperties k) (hl : IdeleLogNormProperties k) (C : ℝ) (a : (Ad k)ˣ) (h : (a * zr k (-ln a)).val ∈ box C)
    (h0 : 0 ≤ ln a) (h1 : ln a ≤ 1) : ‖pinf a.val‖ ≤ |C| * (Real.exp 1 * ‖(1 : EE k)‖) ∧ IsIntegralAdele₂ a.val := by
  have ea : a = a * zr k (-ln a) * zr k (ln a) := (mul_zr_neg_mul_zr_cancel hl a (ln a)).symm
  set b := a * zr k (-ln a) with hbdef
  have hv : a.val = b.val * (zr k (ln a)).val := by rw [← Units.val_mul, ← ea]
  constructor
  · rw [hv, map_mul, (hl.zr _).2.1]
    refine (norm_mul_le _ _).trans ?_
    rw [norm_algebraMap, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have he : Real.exp (ln a / Module.finrank ℚ k) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr ((div_le_self h0 dpos).trans h1)
    have hC : ‖pinf b.val‖ ≤ |C| := h.1.trans (le_abs_self C)
    exact mul_le_mul hC (mul_le_mul_of_nonneg_right he (norm_nonneg _)) (by positivity) (abs_nonneg _)
  · intro v
    show ‖pv v a.val‖ ≤ 1
    rw [hv, map_mul, (hl.zr _).2.2 v, mul_one]; exact h.2 v

end GeneralLinearForms.Proofs₂.ReductionTorusIntegral
