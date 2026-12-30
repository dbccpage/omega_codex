import Mathlib

open Filter Topology MeasureTheory Real Set

namespace GeneralLinearForms.LanglandsGroupStatements

theorem abel_int (W : ℝ → ℝ) (hc : Continuous W) (h0 : ∀ x ≤ 0, W x = 0) (hW : Tendsto W atTop (𝓝 0)) :
    Tendsto (fun ε : ℝ => ε * ∫ x, W x * exp (-ε * x)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ x, ‖W x‖ ≤ M := by
    obtain ⟨X, hX⟩ := eventually_atTop.1 (hW.norm.eventually (eventually_le_nhds (b := 1) (by simp)))
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := X)).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max 1 C, fun x => ?_⟩
    rcases le_total x 0 with h | h
    · simp [h0 x h]
    rcases le_total x X with h' | h'
    · exact (hC x ⟨h, h'⟩).trans (le_max_right _ _)
    · exact (hX x h').trans (le_max_left _ _)
  have h := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := 𝓝[>] (0 : ℝ)) (F := fun ε t => W (t / ε) * exp (-t)) (f := fun _ => 0)
    ((Ioi 0).indicator fun t => M * exp (-t)) (.of_forall fun ε => (by fun_prop : Continuous fun t => W (t / ε) * exp (-t)).aestronglyMeasurable)
    (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) => .of_forall fun t => by
      rcases le_or_gt t 0 with h | h
      · simp [h0 _ (div_nonpos_of_nonpos_of_nonneg h hε.le), h]
      · rw [indicator_of_mem (show t ∈ Ioi 0 from h), norm_mul, norm_of_nonneg (exp_pos _).le]
        exact mul_le_mul_of_nonneg_right (hM _) (exp_pos _).le)
    ((integrable_indicator_iff measurableSet_Ioi).2 ((integrableOn_exp_neg_Ioi 0).const_mul M))
    (.of_forall fun t => by
      rcases le_or_gt t 0 with h | h
      · refine tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) => ?_)
        simp [h0 _ (div_nonpos_of_nonpos_of_nonneg h hε.le)]
      · simpa [div_eq_mul_inv] using (hW.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop h)).mul_const (exp (-t)))
  rw [integral_zero] at h
  refine h.congr' (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) => ?_)
  have := Measure.integral_comp_div (fun x => W x * exp (-ε * x)) ε
  rw [abs_of_pos hε, smul_eq_mul] at this
  beta_reduce
  rw [← this]
  congr 1 with t
  congr 2
  field_simp

theorem exists_bump : ∃ u : ℝ → ℝ, Continuous u ∧ HasCompactSupport u ∧ (∀ y, 0 ≤ u y ∧ u y ≤ 1) ∧ (∀ y, u y ≠ 0 → -2 < y ∧ y < 0) ∧ u (-1) ≠ 0 := by
  have h : ∀ y : ℝ, max 0 (1 - |y + 1|) ≠ 0 → -2 < y ∧ y < 0 := fun y h => by
    have : |y + 1| < 1 := by
      by_contra h'
      exact h (max_eq_left (by linarith [not_lt.1 h']))
    constructor <;> linarith [(abs_lt.1 this).1, (abs_lt.1 this).2]
  refine ⟨fun y => max 0 (1 - |y + 1|), by fun_prop, HasCompactSupport.intro (isCompact_Icc (a := -2) (b := 0)) fun y hy => ?_,
    fun y => ⟨le_max_left _ _, max_le zero_le_one (by linarith [abs_nonneg (y + 1)])⟩, h, by simp⟩
  by_contra h'
  exact hy ⟨(h y h').1.le, (h y h').2.le⟩

theorem abel_sum {ι : Type} [Countable ι] (a l : ι → ℝ) (hl : ∀ i, 0 ≤ l i) (hs : ∀ ε : ℝ, 0 < ε → Summable fun i => |a i| * exp (-ε * l i))
    (hW : ∀ u : ℝ → ℝ, Continuous u → HasCompactSupport u → Tendsto (fun x : ℝ => ∑' i, a i * u (l i - x)) atTop (𝓝 0)) :
    Tendsto (fun ε : ℝ => ε * ∑' i, a i * exp (-ε * l i)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨u, uc, us, u01, u0, u1⟩ := exists_bump
  have hc : Continuous fun x : ℝ => ∑' i, a i * u (l i - x) := by
    have : Continuous fun x : ℝ => ∑' i, a i * u (l i - x) * exp (-x) := by
      refine continuous_tsum (fun i => by fun_prop) (hs 1 one_pos) fun i x => ?_
      rcases eq_or_ne (u (l i - x)) 0 with h | h
      · rw [h, mul_zero, zero_mul, norm_zero]; positivity
      · rw [mul_assoc, norm_mul, norm_eq_abs, norm_of_nonneg (mul_nonneg (u01 _).1 (exp_pos _).le)]
        refine mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (exp_pos _).le (u01 _).2).trans (exp_le_exp.2 ?_)) (abs_nonneg _)
        linarith [(u0 _ h).2]
    refine (this.mul continuous_exp).congr fun x => ?_
    rw [Pi.mul_apply, tsum_mul_right, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  have h := abel_int _ hc (fun x hx => by
    have : ∀ i, u (l i - x) = 0 := fun i => by
      by_contra h
      linarith [(u0 _ h).2, hl i]
    simp [this]) (hW u uc us)
  have ui : ∀ ε : ℝ, Integrable fun y => u y * exp (ε * y) := fun ε =>
    (by fun_prop : Continuous fun y => u y * exp (ε * y)).integrable_of_hasCompactSupport us.mul_right
  have pos : 0 < ∫ y, u y := uc.integral_pos_of_hasCompactSupport_nonneg_nonzero us (fun y => (u01 y).1) u1
  have pos' : 0 < (∫ y, u y) * exp (-2) := mul_pos pos (exp_pos _)
  have h' := h.norm.div_const ((∫ y, u y) * exp (-2))
  rw [norm_zero, zero_div] at h'
  refine squeeze_zero_norm' ?_ h'
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with ε ⟨hε, hε1⟩
  have low : (∫ y, u y) * exp (-2) ≤ ∫ y, u y * exp (ε * y) := by
    rw [← integral_mul_const]
    refine integral_mono ((uc.integrable_of_hasCompactSupport us).mul_const _) (ui ε) fun y => ?_
    rcases eq_or_ne (u y) 0 with h | h
    · simp [h]
    · exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith [(u0 _ h).1, (u0 _ h).2])) (u01 y).1
  have e : ∀ (b : ℝ) i, (fun x => b * u (l i - x) * exp (-ε * x)) = fun x => b * exp (-ε * l i) * (u (l i - x) * exp (ε * (l i - x))) := fun b i => by
    funext x
    rw [show -ε * x = -ε * l i + ε * (l i - x) by ring, exp_add]; ring
  have e' : ∀ (b : ℝ) i, ∫ x, b * u (l i - x) * exp (-ε * x) = b * exp (-ε * l i) * ∫ y, u y * exp (ε * y) := fun b i => by
    rw [e, integral_const_mul, integral_sub_left_eq_self (fun y => u y * exp (ε * y))]
  have key := integral_tsum_of_summable_integral_norm (μ := volume) (F := fun i x => a i * u (l i - x) * exp (-ε * x))
    (fun i => by rw [e]; exact ((ui ε).comp_sub_left (l i)).const_mul _)
    (((hs ε hε).mul_right (∫ y, u y * exp (ε * y))).congr fun i => by
      rw [← e']
      congr 1 with x
      rw [norm_mul, norm_mul, norm_eq_abs, norm_of_nonneg (u01 _).1, norm_of_nonneg (exp_pos _).le])
  simp only [e', tsum_mul_right] at key
  rw [← key, le_div_iff₀ pos', ← mul_assoc ε, norm_mul (ε * _), norm_of_nonneg (pos'.le.trans low)]
  exact mul_le_mul_of_nonneg_left low (norm_nonneg _)

end GeneralLinearForms.LanglandsGroupStatements
