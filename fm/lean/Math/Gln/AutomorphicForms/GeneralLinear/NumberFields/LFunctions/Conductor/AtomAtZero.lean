import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.Conductor.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.Zeros

open Filter MeasureTheory Set Topology Real
open GaussianFoundations GaussianFoundations.Zeros GeneralLinearForms.B.zeros
open scoped ContDiff

noncomputable section
namespace GeneralLinearForms.EpsilonFactors₂
namespace atom

theorem poisson' {y : ℝ} (hy : 0 < y) (x : ℝ) : ∫ u, exp (-y * |u|) * cos (x * u) = 2 * (y / (y ^ 2 + x ^ 2)) := by
  rw [← poisson hy, ← integral_comp_abs]
  congr; ext u
  rw [← cos_abs (x * u), ← cos_abs (x * _), abs_mul, abs_mul, abs_abs]

theorem int_exp {y : ℝ} (hy : 0 < y) : Integrable fun u => exp (-y * |u|) :=
  .of_integral_ne_zero fun h => by simpa [← neg_mul, h, hy.ne'] using poisson' hy 0

theorem int_cosh {y : ℝ} (hy : 1 ≤ y) : Integrable fun u => exp (-y * |u|) * cosh (u / 2) := by
  refine (int_exp one_half_pos).mono' (by fun_prop) (.of_forall fun u => ?_)
  have f (a : ℝ) (h : a ≤ -(1 / 2) * |u|) := exp_le_exp.2 h
  have := mul_le_mul_of_nonneg_right hy (abs_nonneg u)
  rw [norm_of_nonneg (by positivity), cosh_eq, ← mul_div_assoc, mul_add, ← exp_add, ← exp_add]
  linarith [f (-y * |u| + u / 2) (by linarith [le_abs_self u]), f (-y * |u| + -(u / 2)) (by linarith [neg_abs_le u])]

theorem peak {m : Measure ℝ} {f : ℝ → ℝ} (c : Continuous f) (h : Integrable (fun u => exp (-1 * |u|) * f u) m) :
    Tendsto (fun y : ℝ => ∫ u, exp (-y * |u|) * f u ∂m) atTop (𝓝 ((m {0}).toReal * f 0)) := by
  rw [← smul_eq_mul, ← Measure.real, ← integral_indicator_const _ (measurableSet_singleton 0)]
  refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun y => by fun_prop)
    ((eventually_ge_atTop 1).mono fun y hy => .of_forall fun u => ?_) h.norm (.of_forall fun u => ?_)
  · simp only [norm_mul, norm_eq_abs, abs_exp]; gcongr
  · rcases eq_or_ne u 0 with rfl | h
    · simp
    · simpa [h] using (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.atBot_mul_const (abs_pos.2 h))).mul_const (f u)

variable {ν : ℝ → ℝ} {c : ℝ} {m : Measure ℝ}

theorem finite (H : IsFourierDualMeasure ν c m) : IsFiniteMeasureOnCompacts m := ⟨fun K hK => by
  obtain ⟨R, hR, h⟩ := hK.isBounded.subset_closedBall_lt 0 0
  let f : ContDiffBump (0 : ℝ) := ⟨R, R + 1, hR, by simp⟩
  exact (measure_mono fun x hx => by simp [f.one_of_mem_closedBall (h hx)]).trans_lt ((H f f.contDiff f.hasCompactSupport).1.measure_norm_ge_lt_top one_pos)⟩

theorem smoothed (hm : Summable fun γ : ℝ => |ν γ| / (1 + γ ^ 2)) (H : IsFourierDualMeasure ν c m) {b : ℝ → ℝ} (s : ContDiff ℝ ∞ b) (hc : HasCompactSupport b) (b0 : ∀ ξ, 0 ≤ b ξ)
    {y : ℝ} (hy : 1 ≤ y) : Integrable (fun ξ => ∫ u, exp (-y * |u|) * (b (ξ - u) + b (ξ + u))) m ∧
    ∑' x, ν x * (2 * ∫ ξ, b ξ * cos (x * ξ)) * (2 * (y / (y ^ 2 + x ^ 2))) =
      c * (2 * ∫ ξ, b ξ * cosh (ξ / 2)) * (∫ u, exp (-y * |u|) * cosh (u / 2)) - ∫ ξ, (∫ u, exp (-y * |u|) * (b (ξ - u) + b (ξ + u))) ∂m := by
  have := finite H
  have y0 : 0 < y := by linarith
  have H' (u : ℝ) := H (fun ξ => b (ξ - u) + b (ξ + u)) (by fun_prop) ((hc.comp_homeomorph (.subRight u)).add (hc.comp_homeomorph (.addRight u)))
  set F : ℝ → ℝ → ℝ := fun x u => ν x * (2 * ∫ ξ, b ξ * cos (x * ξ)) * (exp (-y * |u|) * cos (x * u))
  have one (u : ℝ) : ∑' x, F x u = c * (2 * ∫ ξ, b ξ * cosh (ξ / 2)) * (exp (-y * |u|) * cosh (u / 2)) - ∫ ξ, exp (-y * |u|) * (b (ξ - u) + b (ξ + u)) ∂m := by
    have e {g : ℝ → ℝ} (cg : Continuous g) (h : ∀ ξ, g (ξ + u) + g (ξ - u) = 2 * g ξ * g u) : ∫ ξ, (b (ξ - u) + b (ξ + u)) * g ξ = (2 * ∫ ξ, b ξ * g ξ) * g u := by
      rw [pair s hc cg, ← integral_const_mul, ← integral_mul_const]
      congr; ext ξ; rw [h]; ring
    convert ((H' u).2.mul_left (exp (-y * |u|))).tsum_eq using 1
    · congr; ext x
      rw [e (by fun_prop) fun ξ => by rw [mul_add x, mul_sub x, cos_add, cos_sub]; ring]; ring
    · rw [e (by fun_prop) fun ξ => by rw [add_div, sub_div, cosh_add, cosh_sub]; ring, integral_const_mul]; ring
  obtain ⟨C, hC⟩ := GaussianFoundations.SlidingFunctions.Consequences.transform_decay (smooth s 0) (compact hc 0)
  have bd (u x : ℝ) : |F x u| ≤ |ν x| / (1 + x ^ 2) * (2 * C) * exp (-y * |u|) := by
    have h : |∫ ξ, b ξ * cos (x * ξ)| ≤ C / (1 + x ^ 2) := by
      rw [le_div_iff₀' (by positivity)]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hC x)
      simpa only [← re_transform s hc 0, add_zero] using Complex.abs_re_le_norm _
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_exp, abs_two, div_mul_eq_mul_div, mul_div_assoc, mul_div_assoc]
    exact mul_le_mul (by gcongr) (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)) (by positivity) (mul_nonneg (abs_nonneg _) (by linarith [(abs_nonneg _).trans h]))
  have := s.continuous
  have cf : Continuous (Function.uncurry fun u ξ => exp (-y * |u|) * (b (ξ - u) + b (ξ + u))) := by fun_prop
  have i1 := (int_cosh hy).const_mul (c * (2 * ∫ ξ, b ξ * cosh (ξ / 2)))
  have i2 : Integrable fun u => ∫ ξ, exp (-y * |u|) * (b (ξ - u) + b (ξ + u)) ∂m := by
    refine (i1.norm.add ((int_exp y0).const_mul (∑' x, |ν x| / (1 + x ^ 2) * (2 * C)))).mono' cf.stronglyMeasurable.integral_prod_right.aestronglyMeasurable (.of_forall fun u => ?_)
    rw [eq_sub_iff_add_eq'.2 (eq_sub_iff_add_eq.1 (one u))]
    exact norm_sub_le_of_le le_rfl (tsum_of_norm_bounded ((hm.mul_right _).hasSum.mul_right _) (bd u))
  have i3 : Integrable _ (volume.prod m) := (integrable_prod_iff cf.aestronglyMeasurable).2 ⟨.of_forall fun u => (H' u).1.const_mul (exp (-y * |u|)), by
    convert i2 using 4 with u ξ
    exact norm_of_nonneg (mul_nonneg (exp_nonneg _) (add_nonneg (b0 _) (b0 _)))⟩
  refine ⟨i3.integral_prod_right, ?_⟩
  have a := swap (F := F) (hm.mul_right _) (int_exp y0) (i1.sub i2) (fun x => by fun_prop) (.of_forall bd) (.of_forall fun u => (one u).le)
  have a' := swap (F := fun x u => -F x u) (hm.mul_right _) (int_exp y0) (i1.sub i2).neg (fun x => by fun_prop) (.of_forall fun u x => (abs_neg _).trans_le (bd u x))
    (.of_forall fun u => by rw [tsum_neg, one]; rfl)
  simp only [integral_neg, integral_neg', tsum_neg, neg_le_neg_iff] at a'
  have := a.antisymm a'
  rw [integral_sub' i1 i2, integral_integral_swap i3] at this
  simpa only [F, integral_const_mul, poisson' y0] using this

theorem bd {x y Y : ℝ} (v : ℝ) (hy : 1 ≤ y) (hY : y ≤ Y) : |v * (y / (y ^ 2 + x ^ 2))| ≤ |v| / (1 + x ^ 2) * Y := by
  rw [abs_mul, abs_of_pos (a := _ / _) (by positivity), div_mul_eq_mul_div, mul_div_assoc]
  gcongr
  exacts [by linarith, by nlinarith]

theorem exact (hm : Summable fun γ : ℝ => |ν γ| / (1 + γ ^ 2)) (H : IsFourierDualMeasure ν c m) {y : ℝ} (hy : 1 ≤ y) : Integrable (fun ξ => exp (-y * |ξ|) * 1) m ∧
    ∑' x, ν x * (y / (y ^ 2 + x ^ 2)) = (c * (∫ u, exp (-y * |u|) * cosh (u / 2)) - ∫ ξ, exp (-y * |ξ|) * 1 ∂m) / 2 := by
  obtain ⟨b, hb⟩ := Zeta.exists_bumps
  have hc k : HasCompactSupport (b k) := isCompact_Icc.of_isClosed_subset isClosed_closure ((hb.4 k).trans Ioc_subset_Icc_self)
  have ib k := (hb.1 k).continuous.integrable_of_hasCompactSupport (μ := volume) (hc k)
  have S k := smoothed hm H (hb.1 k) (hc k) (hb.2 k) hy
  have T {g : ℝ → ℝ} (cg : Continuous g) : Tendsto (fun k => ∫ ξ, b k ξ * g ξ) atTop (𝓝 (g 0)) := by
    simpa only [← Complex.ofReal_mul, integral_complex_ofReal, Function.comp_def, Complex.ofReal_re] using
      (Complex.continuous_re.tendsto _).comp (hb.tendsto (w := fun ξ => (g ξ : ℝ)) (by fun_prop))
  have e k ξ : ∫ u, exp (-y * |u|) * (b k (ξ - u) + b k (ξ + u)) = 2 * ∫ t, b k t * exp (-y * |ξ - t|) := by
    have i := int (hb.1 k) (hc k) (h := fun t => exp (-y * |ξ - t|)) (by fun_prop)
    rw [two_mul]
    nth_rw 1 [← integral_sub_left_eq_self (fun t => b k t * _) _ ξ]
    rw [← integral_add_left_eq_self (fun t => b k t * _) ξ, ← integral_add (i.comp_sub_left ξ) (i.comp_add_left ξ)]
    simp only [sub_sub_cancel, sub_add_cancel_left, abs_neg, mul_add, mul_comm (b k _)]
  have le k {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g) (h : ∀ t, |t| ≤ 1 → f t ≤ g t) : ∫ t, b k t * f t ≤ ∫ t, b k t * g t := by
    refine integral_mono (int (hb.1 k) (hc k) cf) (int (hb.1 k) (hc k) cg) fun t => ?_
    by_cases z : b k t = 0
    · simp [z]
    obtain ⟨h0, h1⟩ := hb.4 k (subset_tsupport _ z)
    exact mul_le_mul_of_nonneg_left (h t (abs_le.2 ⟨by linarith, h1.trans (div_le_one_of_le₀ (by simp) (by positivity))⟩)) (hb.2 k t)
  simp only [e] at S
  have i : Integrable (fun ξ => exp (-y * |ξ|) * 1) m := by
    refine ((S 0).1.const_mul (exp y / 2)).mono' (by fun_prop) (.of_forall fun ξ => ?_)
    have := le 0 (f := fun _ => exp (-y * |ξ|)) (g := fun t => exp (-y * |ξ - t|) * exp y) (by fun_prop) (by fun_prop) fun t h => by
      rw [← exp_add]; gcongr; nlinarith [abs_sub ξ t]
    simp only [← mul_assoc, integral_mul_const, hb.3] at this
    rw [norm_of_nonneg (by positivity)]; linarith
  have A := tendsto_integral_of_dominated_convergence (μ := m) (f := fun ξ => 2 * exp (-y * |ξ - 0|)) _ (fun k => (S k).1.1) (i.const_mul (2 * exp y))
    (fun k => .of_forall fun ξ => ?_) (.of_forall fun ξ => (T (by fun_prop)).const_mul 2)
  · have B := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (hm.mul_right (4 * y))
      (fun x => (((T (g := fun ξ => cos (x * ξ)) (by fun_prop)).const_mul 2).const_mul (ν x)).mul_const (2 * (y / (y ^ 2 + x ^ 2)))) (.of_forall fun k x => ?_)
    · simp only [fun k => (S k).2] at B
      have := tendsto_nhds_unique B (((((T (g := fun ξ => cosh (ξ / 2)) (by fun_prop)).const_mul 2).const_mul c).mul_const _).sub A)
      simp only [mul_zero, cos_zero, mul_one, zero_div, cosh_zero, sub_zero, integral_const_mul, mul_assoc, mul_left_comm (ν _), tsum_mul_left] at this ⊢
      exact ⟨by simpa only [mul_one] using i, by linarith⟩
    · have : ‖∫ ξ, b k ξ * cos (x * ξ)‖ ≤ 1 := hb.3 k ▸ norm_integral_le_of_norm_le (ib k) (.of_forall fun ξ => by
        rw [norm_mul, norm_of_nonneg (hb.2 k ξ)]; exact mul_le_of_le_one_right (hb.2 k ξ) (abs_cos_le_one _))
      have h := mul_le_mul (bd (x := x) (ν x) hy le_rfl) this (norm_nonneg _) (by positivity)
      simp only [norm_eq_abs, abs_mul, abs_two] at h ⊢
      linarith
  · have := le k (f := fun t => exp (-y * |ξ - t|)) (g := fun _ => exp y * exp (-y * |ξ|)) (by fun_prop) (by fun_prop) fun t h => by
      rw [← exp_add]; gcongr; nlinarith [abs_sub_abs_le_abs_sub ξ t]
    rw [integral_mul_const, hb.3] at this
    rw [norm_of_nonneg (mul_nonneg two_pos.le (integral_nonneg fun t => mul_nonneg (hb.2 k t) (exp_nonneg _)))]; linarith

theorem integral_poissonKernel_eq_logKernel {σ : ℝ} (h : 2 ≤ σ) (x : ℝ) : ∫ y in Ioc (σ - 1 / 2) (σ + 3 / 2), y / (y ^ 2 + x ^ 2) = lk σ x := by
  have : 0 < σ - 1 / 2 := by linarith
  have p {y : ℝ} (hy : y ∈ uIcc (σ - 1 / 2) (σ + 3 / 2)) : y ^ 2 + x ^ 2 ≠ 0 := by
    rw [uIcc_of_le (by linarith)] at hy
    have := this.trans_le hy.1
    positivity
  rw [← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => log (y ^ 2 + x ^ 2) / 2), lk,
    log_div (by positivity) (by positivity), sub_div]
  · intro y hy
    convert (((hasDerivAt_pow 2 y).add_const (x ^ 2)).log (p hy)).div_const 2 using 1
    norm_num; ring
  · exact (ContinuousOn.div (by fun_prop) (by fun_prop) fun y => p).intervalIntegrable

theorem upper (hm : Summable fun γ : ℝ => |ν γ| / (1 + γ ^ 2)) {a : ℝ} (h : ∀ᶠ y : ℝ in atTop, ∑' x, ν x * (y / (y ^ 2 + x ^ 2)) ≤ a / 2) :
    ∀ᶠ σ : ℝ in atTop, ∑' x, ν x * lk σ x ≤ a := by
  obtain ⟨Y, h⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (Y + 1)] with σ h1 h2
  have := swap (μ := volume.restrict (Ioc (σ - 1 / 2) (σ + 3 / 2))) (F := fun x y => ν x * (y / (y ^ 2 + x ^ 2))) hm (integrable_const (σ + 3 / 2)) (integrable_const (a / 2))
    (fun x => Measurable.aestronglyMeasurable (by fun_prop)) ((ae_restrict_mem measurableSet_Ioc).mono fun y hy x => bd _ (by linarith [hy.1]) hy.2)
    ((ae_restrict_mem measurableSet_Ioc).mono fun y hy => h y (by linarith [hy.1]))
  simp only [integral_const_mul, integral_poissonKernel_eq_logKernel h1] at this
  norm_num at this
  linarith

end atom
open atom

theorem s_atom : St_atom := by
  intro ν c m hm H
  have := finite H
  have T : Tendsto (fun y : ℝ => ∑' x, ν x * (y / (y ^ 2 + x ^ 2))) atTop (𝓝 (-(m {0}).toReal / 2)) := by
    simpa using ((((peak (by fun_prop) (int_cosh le_rfl)).const_mul c).sub (peak continuous_const (exact hm H le_rfl).1)).div_const 2).congr'
      ((eventually_ge_atTop 1).mono fun y hy => (exact hm H hy).2.symm)
  refine ⟨isCompact_singleton.measure_ne_top, tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩⟩ <;> obtain ⟨d, h1, h2⟩ := exists_between ha
  · refine (upper (ν := fun x => -ν x) (a := -d) (by simpa using hm) ((T.eventually_const_le (u := d / 2) (by linarith)).mono fun y h => ?_)).mono fun σ h => ?_ <;>
      simp only [neg_mul, tsum_neg] at h ⊢ <;> linarith
  · exact (upper hm (T.eventually_le_const (by linarith))).mono fun σ h => h.trans_lt h2

end GeneralLinearForms.EpsilonFactors₂
