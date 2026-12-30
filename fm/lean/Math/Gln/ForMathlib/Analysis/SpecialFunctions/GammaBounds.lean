import Gln.ForMathlib.Analysis.Complex.ExpLowerBound
import Gln.ForMathlib.Analysis.Complex.VerticalStrips

noncomputable section
namespace AnalyticNumberTheory
open Complex MeasureTheory
open scoped Classical ComplexConjugate Real

lemma norm_cos_le_exp_abs_im (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  have h1 : ‖cexp (z * I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.2; simpa using neg_le_abs z.im
  have h2 : ‖cexp (-z * I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.2; simpa using le_abs_self z.im
  have h3 := norm_add_le (cexp (z * I)) (cexp (-z * I))
  rw [Complex.cos, norm_div]
  simp only [Complex.norm_ofNat]
  linarith

lemma norm_Gammaℝ_conj (s : ℂ) : ‖Gammaℝ (conj s)‖ = ‖Gammaℝ s‖ := by
  rw [Gammaℝ_def, Gammaℝ_def, norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
    norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  have : conj s / 2 = conj (s / 2) := by simp [map_ofNat]
  rw [this, Gamma_conj, Complex.norm_conj]
  simp

lemma exp_neg_half_le_of_one_le_sq_mul {x c y : ℝ} (hx : 0 ≤ x) (hc : 0 < c) (hc1 : c ≤ Real.exp y) (h : 1 ≤ x ^ 2 * c) :
    Real.exp (-(y / 2)) ≤ x := by
  refine (pow_le_pow_iff_left₀ (Real.exp_pos _).le hx two_ne_zero).1 ?_
  have h1 : Real.exp (-(y / 2)) ^ 2 * Real.exp y = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; simp; ring
  have h2 : x ^ 2 * c ≤ x ^ 2 * Real.exp y := mul_le_mul_of_nonneg_left hc1 (sq_nonneg x)
  exact le_of_mul_le_mul_right (by linarith) (Real.exp_pos y)

lemma expBoundedBelow_Gammaℝ_one : ExpBoundedBelow (fun t => Gammaℝ (1 + t * I)) := by
  refine ⟨π / 4, fun t => ?_⟩
  have h := Gammaℝ_one_sub_mul_Gammaℝ_one_add (t * I)
  have hc : (1 - t * I : ℂ) = conj (1 + t * I) := by simp [sub_eq_add_neg]
  have hne : Gammaℝ (1 + t * I) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp)
  have hne' : Gammaℝ (1 - t * I) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp)
  have hcos : Complex.cos (π * (t * I) / 2) ≠ 0 := by
    intro h0; rw [h0, inv_zero] at h; exact mul_ne_zero hne' hne h
  have h2 := congrArg norm h
  rw [norm_mul, hc, norm_Gammaℝ_conj, norm_inv] at h2
  have hp := norm_pos_iff.2 hcos
  have h3 := exp_neg_half_le_of_one_le_sq_mul (norm_nonneg (Gammaℝ (1 + t * I))) hp (norm_cos_le_exp_abs_im _)
    (by rw [sq, h2, inv_mul_cancel₀ hp.ne'])
  refine le_trans (Real.exp_le_exp.2 ?_) h3
  have : (π * (t * I) / 2 : ℂ).im = π * t / 2 := by simp
  rw [this, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]
  nlinarith [Real.pi_pos]

lemma expBoundedBelow_Gammaℝ_three : ExpBoundedBelow (fun t => Gammaℝ (2 + t * I + 1)) := by
  have h2 : ExpBoundedBelow (fun t => (1 + t * I) / 2 / π) := by
    refine ExpBoundedBelow.of_le (c := 1 / 2 / π) (by positivity) fun t => ?_
    rw [norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat]
    have : 1 ≤ ‖(1 + t * I : ℂ)‖ := by simpa using re_le_norm (1 + t * I)
    gcongr
  refine (expBoundedBelow_Gammaℝ_one.mul h2).mono fun t => le_of_eq ?_
  have hne : (1 + t * I : ℂ) ≠ 0 := fun h => by simpa using congrArg re h
  rw [show (2 + t * I + 1 : ℂ) = 1 + t * I + 2 by ring, Gammaℝ_add_two hne]
  congr 1; ring

lemma expBoundedBelow_Gammaℝ_two : ExpBoundedBelow (fun t => Gammaℝ (2 + t * I)) := by
  refine ExpBoundedBelow.of_one_le_abs (fun t => Gammaℝ_ne_zero_of_re_pos (by simp))
    (differentiable_Gammaℝ_inv.continuous.comp (by fun_prop)) π fun t ht => ?_
  have ht0 : t ≠ 0 := fun h => by rw [h] at ht; norm_num at ht
  have hz : (-(t * I) : ℂ) ≠ 0 := by simp [ht0]
  have h := Gammaℝ_one_sub_mul_Gammaℝ_one_add (1 + t * I)
  rw [show (1 - (1 + t * I) : ℂ) = -(t * I) by ring, show (1 + (1 + t * I) : ℂ) = 2 + t * I by ring] at h
  have h1 := Gammaℝ_add_two hz
  have hc : (-(t * I) + 2 : ℂ) = conj (2 + t * I) := by simp [map_ofNat]; ring
  have hne : Gammaℝ (2 + t * I) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp)
  have hne' : Gammaℝ (-(t * I)) ≠ 0 := by
    intro h0
    rw [h0] at h1
    exact Gammaℝ_ne_zero_of_re_pos (s := -(t * I) + 2) (by simp) (by simpa using h1)
  have hcos : Complex.cos (π * (1 + t * I) / 2) ≠ 0 := by
    intro h0; rw [h0, inv_zero] at h; exact mul_ne_zero hne' hne h
  have hp := norm_pos_iff.2 hcos
  have h2 := congrArg norm h
  rw [norm_mul, norm_inv] at h2
  have h3 := congrArg norm h1
  rw [hc, norm_Gammaℝ_conj, norm_div, norm_div, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_ofNat] at h3
  have h4 : ‖(-(t * I) : ℂ)‖ = |t| := by simp
  rw [h4] at h3
  have him : (π * (1 + t * I) / 2 : ℂ).im = π * t / 2 := by simp
  have hb := norm_cos_le_exp_abs_im (π * (1 + t * I) / 2)
  rw [him, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two] at hb
  have hpi := Real.pi_pos
  have h5 := exp_neg_half_le_of_one_le_sq_mul (c := 2 * π * ‖Complex.cos (π * (1 + t * I) / 2)‖) (y := 2 * π + π * |t| / 2)
    (norm_nonneg (Gammaℝ (2 + t * I))) (by positivity)
    (by
      rw [Real.exp_add]
      exact mul_le_mul (by linarith [Real.add_one_le_exp (2 * π)]) hb hp.le (Real.exp_pos _).le)
    (by
      have : ‖Gammaℝ (2 + t * I)‖ ^ 2 * (2 * π * ‖Complex.cos (π * (1 + t * I) / 2)‖) =
          |t| * ((‖Gammaℝ (-(t * I))‖ * ‖Gammaℝ (2 + t * I)‖) * ‖Complex.cos (π * (1 + t * I) / 2)‖) := by
        rw [sq]; nth_rewrite 1 [h3]; field_simp
      rw [this, h2, inv_mul_cancel₀ hp.ne', mul_one]; exact ht)
  refine le_trans (Real.exp_le_exp.2 ?_) h5
  nlinarith [abs_nonneg t]

theorem norm_sin_le_exp_abs_im (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  simpa [cos_pi_div_two_sub] using norm_cos_le_exp_abs_im (π / 2 - z)

theorem norm_Gamma_le_Gamma_re {s : ℂ} (hs : 0 < s.re) : ‖Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Gamma_eq_integral hs, Real.Gamma_eq_integral hs, GammaIntegral]
  refine (norm_integral_le_integral_norm _).trans
    (setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_).le
  simp [norm_cpow_eq_rpow_re_of_pos (show 0 < t from ht), Complex.norm_exp]

theorem exists_norm_inv_Gamma_le_of_re_le_half (a : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ 1 / 2 →
    ‖(Gamma z)⁻¹‖ ≤ C * Real.exp (π * |z.im|) := by
  have hc : ContinuousOn Real.Gamma (Set.Icc (1 / 2) (1 - a)) := fun x hx =>
    (Real.differentiableAt_Gamma fun m h => by
      have := hx.1
      have : (0 : ℝ) ≤ m := m.cast_nonneg
      linarith).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max M 0 / π, by positivity, fun z h1 h2 => ?_⟩
  have hr : 0 < (1 - z).re := by simp; linarith
  have h0 : Gamma (1 - z) ≠ 0 := Gamma_ne_zero_of_re_pos hr
  have e : (Gamma z)⁻¹ = Gamma (1 - z) * (Complex.sin (π * z) / π) := by
    rw [show Complex.sin (π * z) / π = ((π : ℂ) / Complex.sin (π * z))⁻¹ by rw [inv_div],
      ← Gamma_mul_Gamma_one_sub, mul_inv, mul_comm (Gamma z)⁻¹, ← mul_assoc, mul_inv_cancel₀ h0, one_mul]
  have hg : ‖Gamma (1 - z)‖ ≤ max M 0 := by
    refine (norm_Gamma_le_Gamma_re hr).trans ((le_abs_self _).trans ?_)
    refine (le_trans ?_ (hM (1 - z).re ⟨?_, ?_⟩)).trans (le_max_left _ _)
    · exact le_of_eq (Real.norm_eq_abs _).symm
    · simp; linarith
    · simp; linarith
  have hs : ‖Complex.sin (π * z)‖ ≤ Real.exp (π * |z.im|) := by
    refine (norm_sin_le_exp_abs_im _).trans (le_of_eq ?_)
    simp [abs_mul, abs_of_pos Real.pi_pos]
  rw [e, norm_mul, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  calc ‖Gamma (1 - z)‖ * (‖Complex.sin (π * z)‖ / π) ≤ max M 0 * (Real.exp (π * |z.im|) / π) := by
        gcongr
    _ = _ := by ring

theorem norm_inv_Gamma_le_norm_inv_Gamma_sub_nat (n : ℕ) (z : ℂ) (h : 1 ≤ |z.im|) :
    ‖(Gamma z)⁻¹‖ ≤ ‖(Gamma (z - n))⁻¹‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine ih.trans ?_
    have hn : 1 ≤ ‖z - (n + 1 : ℕ)‖ := h.trans (le_trans (by simp) (abs_im_le_norm _))
    have hne : z - (n + 1 : ℕ) ≠ 0 := fun h0 => by rw [h0, norm_zero] at hn; linarith
    rw [show z - (n : ℂ) = z - (n + 1 : ℕ) + 1 by push_cast; ring, Gamma_add_one _ hne, mul_inv, norm_mul]
    refine mul_le_of_le_one_left (norm_nonneg _) ?_
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ hn

theorem expGrowthInStrips_inv_Gamma : ExpGrowthInStrips fun z => (Gamma z)⁻¹ := by
  intro a b
  obtain ⟨n, hn⟩ := exists_nat_ge (b - 1 / 2)
  obtain ⟨C, hC0, hC⟩ := exists_norm_inv_Gamma_le_of_re_le_half (a - n)
  obtain ⟨M, hM⟩ := (Metric.isCompact_of_isClosed_isBounded (isClosed_Icc.reProdIm isClosed_Icc)
    ((Metric.isBounded_Icc a b).reProdIm (Metric.isBounded_Icc (-1 : ℝ) 1))).exists_bound_of_continuousOn
      differentiable_one_div_Gamma.continuous.continuousOn
  refine ⟨max (max M C) π, fun z h1 h2 => ?_⟩
  have hp : 0 ≤ max (max M C) π := Real.pi_pos.le.trans (le_max_right _ _)
  rcases le_or_gt |z.im| 1 with h | h
  · have := hM z ⟨⟨h1, h2⟩, abs_le.1 h⟩
    refine le_trans (this.trans ((le_max_left M C).trans (le_max_left _ π))) (le_mul_of_one_le_right hp ?_)
    exact Real.one_le_exp (by positivity)
  · refine (norm_inv_Gamma_le_norm_inv_Gamma_sub_nat n z h.le).trans ((hC _ (by simp; linarith) (by simp; linarith)).trans ?_)
    simp only [sub_im, natCast_im, sub_zero]
    gcongr
    · exact (le_max_right M C).trans (le_max_left _ _)
    · exact le_max_right _ _

theorem expGrowthInStrips_inv_Gammaℝ : ExpGrowthInStrips fun s => (Gammaℝ s)⁻¹ := by
  intro a b
  obtain ⟨C, hC0, hC⟩ := ExpGrowthInStrips.exists_nonneg expGrowthInStrips_inv_Gamma (a / 2) (b / 2)
  refine ⟨C * (π ^ (b / 2) + 1), fun s h1 h2 => ?_⟩
  simp only []
  rw [Gammaℝ_def, mul_inv, norm_mul, norm_inv, norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
    ← Real.rpow_neg Real.pi_pos.le]
  have e1 : π ^ (-(-s / 2).re) ≤ π ^ (b / 2) + 1 := by
    refine le_trans (Real.rpow_le_rpow_of_exponent_le ?_ ?_) (le_add_of_nonneg_right zero_le_one)
    · linarith [Real.pi_gt_three]
    · simp; linarith
  have hb : 0 ≤ π ^ (b / 2) := by positivity
  refine (mul_le_mul e1 (hC (s / 2) (by simp; linarith) (by simp; linarith)) (norm_nonneg _) (by linarith)).trans ?_
  rw [← mul_assoc, mul_comm _ C]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have : |(s / 2).im| ≤ |s.im| := by simp [abs_div]
  calc C * |(s / 2).im| ≤ C * |s.im| := mul_le_mul_of_nonneg_left this hC0
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC0 (by linarith)) (abs_nonneg _)

theorem exists_norm_Gammaℝ_ratio_le : ∃ C : ℝ, 1 ≤ C ∧ ∀ (k : ℕ) (s : ℂ), k ≤ 1 → s.re = -3 / 2 →
    ‖(Gammaℝ (s + k))⁻¹ * Gammaℝ (1 - s + k)‖ ≤ C * (1 + |s.im|) ^ 2 := by
  refine ⟨1, le_rfl, fun k s hk hs => ?_⟩
  have hk' : (k : ℝ) ≤ 1 := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have hu : s + k ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  have hu2 : s + k + 2 ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  have e : 1 - s + k = conj (s + k + 2 + 2) := by
    apply Complex.ext
    · simp [hs]; ring
    · simp
  have hp : 2 ≤ π := Real.two_le_pi
  have b0 : ‖(s + k) / 2 / π‖ ≤ 1 + |s.im| := by
    rw [norm_div, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_ofNat,
      div_div, div_le_iff₀ (by positivity)]
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    have : |(s + k).re| ≤ 2 := by rw [abs_le]; simp [hs]; constructor <;> linarith
    simp only [add_im, natCast_im, add_zero]
    nlinarith [abs_nonneg s.im, mul_nonneg (abs_nonneg s.im) Real.pi_pos.le]
  have b1 : ‖(s + k + 2) / 2 / π‖ ≤ 1 + |s.im| := by
    rw [norm_div, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_ofNat,
      div_div, div_le_iff₀ (by positivity)]
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    have : |(s + k + 2).re| ≤ 2 := by rw [abs_le]; simp [hs]; constructor <;> linarith
    have e : (s + k + 2).im = s.im := by simp
    rw [e]
    nlinarith [abs_nonneg s.im, mul_nonneg (abs_nonneg s.im) Real.pi_pos.le]
  have e2 : Gammaℝ (s + k + 2 + 2) = Gammaℝ (s + k) * (((s + k) / 2 / π) * ((s + k + 2) / 2 / π)) := by
    rw [Gammaℝ_add_two hu2, Gammaℝ_add_two hu]; ring
  rw [e, norm_mul, norm_Gammaℝ_conj, e2, ← norm_mul, ← mul_assoc, norm_mul, norm_mul _ ((s + k + 2) / 2 / π)]
  have h1 : ‖(Gammaℝ (s + k))⁻¹ * Gammaℝ (s + k)‖ ≤ 1 := by
    by_cases h : Gammaℝ (s + k) = 0
    · simp [h]
    · simp [h]
  rw [sq]
  exact mul_le_mul h1 (mul_le_mul b0 b1 (norm_nonneg _) (by positivity)) (by positivity) zero_le_one

theorem norm_Gamma_add_mul_I_le {c : ℝ} (hc : 1 ≤ c) (t : ℝ) :
    ‖Gamma (c + t * I)‖ ≤ Real.Gamma (c + 2) * (1 + t ^ 2)⁻¹ := by
  set s : ℂ := c + t * I
  have hre : s.re = c := by simp [s]
  have n0 : s ≠ 0 := fun h => by simp [h] at hre; linarith
  have n1 : s + 1 ≠ 0 := fun h => by
    have := congrArg re h; simp only [add_re, hre, one_re, zero_re] at this; linarith
  have h2 : Gamma (s + 2) = (s + 1) * (s * Gamma s) := by
    rw [← Gamma_add_one _ n0, ← Gamma_add_one _ n1]; ring_nf
  have h3 := norm_Gamma_le_Gamma_re (s := s + 2) (by simp [s]; linarith)
  rw [h2, norm_mul, norm_mul, show (s + 2).re = c + 2 by simp [s]] at h3
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have a1 : 1 + t ^ 2 ≤ ‖s‖ ^ 2 := by
    rw [Complex.sq_norm, normSq_add_mul_I]; nlinarith
  have a2 : ‖s‖ ≤ ‖s + 1‖ := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    simp only [Complex.sq_norm, normSq_apply]
    simp [s]; nlinarith
  calc ‖Gamma s‖ * (1 + t ^ 2) ≤ ‖Gamma s‖ * (‖s + 1‖ * ‖s‖) := by
        refine mul_le_mul_of_nonneg_left (a1.trans ?_) (norm_nonneg _)
        rw [sq]; gcongr
    _ ≤ _ := le_of_eq_of_le (by ring) h3

theorem inv_Gammaℝ_eq_mul_inv_Gammaℝ_add_two (s : ℂ) : (Gammaℝ s)⁻¹ = s * ((Gammaℝ (s + 2))⁻¹ / (2 * π)) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [Gammaℝ_def]
  have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [Gammaℝ_add_two hs]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  field_simp

theorem inv_Gammaℂ_eq_mul_inv_Gammaℂ_add_one (s : ℂ) : (Gammaℂ s)⁻¹ = s * ((Gammaℂ (s + 1))⁻¹ / (2 * π)) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp [Gammaℂ]
  have : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [Gammaℂ_add_one hs]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  field_simp

end AnalyticNumberTheory
