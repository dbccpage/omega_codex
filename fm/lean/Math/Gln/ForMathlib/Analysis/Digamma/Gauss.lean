import Gln.ForMathlib.Analysis.Digamma.Kernel

open Complex MeasureTheory Set Filter Topology

namespace Science.Digamma

private lemma image_exp_neg : (fun u : ℝ => Real.exp (-u)) '' Ioi 0 = Ioo 0 1 := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by simpa using hu)⟩
  · rintro ⟨h0, h1⟩
    refine ⟨-Real.log x, ?_, by simp [Real.exp_log h0]⟩
    simpa using Real.log_neg h0 h1

private lemma beta_sub_eq {s : ℂ} (hs : 0 < s.re) {h : ℝ} (hh : 0 < h) :
    betaIntegral 1 h - betaIntegral s h = ∫ u in Ioi (0 : ℝ),
      (cexp (-u) - cexp (-s * u)) / (1 - cexp (-u)) * ((1 - Real.exp (-u)) ^ h : ℝ) := by
  have hh' : 0 < (h : ℂ).re := by simpa using hh
  rw [betaIntegral, betaIntegral, ← intervalIntegral.integral_sub
    (betaIntegral_convergent (by simp) hh') (betaIntegral_convergent hs hh'),
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, ← image_exp_neg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (f' := fun u => -Real.exp (-u))]
  · refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hu' : 0 < u := hu
    have h1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h2 : (1 : ℂ) - cexp (-u) = ((1 - Real.exp (-u) : ℝ) : ℂ) := by push_cast; ring
    have h3 : (1 : ℂ) - cexp (-u) ≠ 0 := by
      rw [h2]; exact ofReal_ne_zero.mpr (by linarith)
    have h4 : ((Real.exp (-u) : ℝ) : ℂ) ^ (s - 1) = cexp (-s * u) / cexp (-u) := by
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
        ← ofReal_log (Real.exp_pos _).le, Real.log_exp, ← Complex.exp_sub]
      congr 1; push_cast; ring
    simp only [abs_neg, abs_of_pos (Real.exp_pos _), sub_self, cpow_zero, one_mul, h4, real_smul]
    rw [ofReal_cpow (by linarith), ← h2]
    push_cast
    rw [cpow_sub _ _ h3, cpow_one]
    field_simp
  · intro u _
    simpa using (hasDerivAt_neg u).exp.hasDerivWithinAt
  · intro a _ b _ hab
    simpa using hab

private lemma tendsto_beta_sub {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun h : ℝ => betaIntegral 1 h - betaIntegral s h) (𝓝[>] 0)
      (𝓝 (digamma s + Real.eulerMascheroniConstant)) := by
  have hs' : ∀ m : ℕ, s ≠ -m := by
    intro m hm
    rw [hm] at hs
    simp at hs
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hG := Gamma_ne_zero hs'
  have d1 : HasDerivAt (fun h : ℂ => Gamma (1 + h)) (-Real.eulerMascheroniConstant) 0 := by
    refine HasDerivAt.comp_const_add 1 0 ?_
    simpa using hasDerivAt_Gamma_one
  have d2 : HasDerivAt (fun h : ℂ => Gamma (s + h)) (deriv Gamma s) 0 := by
    refine HasDerivAt.comp_const_add s 0 ?_
    simpa using (differentiableAt_Gamma s hs').hasDerivAt
  have d3 : HasDerivAt (fun h : ℂ => -(Gamma s * Gamma (1 + h) / Gamma (s + h)))
      (digamma s + Real.eulerMascheroniConstant) 0 := by
    refine ((d1.const_mul (Gamma s)).div d2 (by simpa using hG)).neg.congr_deriv ?_
    simp only [digamma_def, logDeriv_apply, add_zero, Gamma_one]
    field_simp
    ring
  have t1 : Tendsto (fun h : ℝ => (h : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (continuous_ofReal.tendsto' 0 0 rfl).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact ofReal_ne_zero.mpr (ne_of_gt hh)
  refine (d3.tendsto_slope_zero.comp t1).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh0 : (0 : ℝ) < h := hh
  have hh' : 0 < (h : ℂ).re := by simpa using hh0
  have hne : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh0.ne'
  have hsh : Gamma (s + h) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hb : betaIntegral s h = Gamma s * Gamma h / Gamma (s + h) := by
    rw [Gamma_mul_Gamma_eq_betaIntegral hs hh']; field_simp
  simp only [Function.comp, zero_add, add_zero, Gamma_one, smul_eq_mul]
  rw [betaIntegral_symm _ 1, betaIntegral_eval_one_right hh', hb, add_comm 1 (h : ℂ),
    Gamma_add_one _ hne]
  field_simp
  ring

theorem digamma_eq_integral {s : ℂ} (hs : 0 < s.re) :
    digamma s = -Real.eulerMascheroniConstant
      + ∫ u in Ioi (0 : ℝ), (cexp (-u) - cexp (-s * u)) / (1 - cexp (-u)) := by
  have hδ : 0 < min s.re 1 := lt_min hs one_pos
  have t2 : Tendsto (fun h : ℝ => ∫ u in Ioi (0 : ℝ),
      (cexp (-u) - cexp (-s * u)) / (1 - cexp (-u)) * ((1 - Real.exp (-u)) ^ h : ℝ)) (𝓝[>] 0)
      (𝓝 (∫ u in Ioi (0 : ℝ), (cexp (-u) - cexp (-s * u)) / (1 - cexp (-u)))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u => √(2 * ‖s - 1‖) * majorant (min s.re 1) u) ?_ ?_
      ((integrableOn_majorant hδ).const_mul _) ?_
    · exact Eventually.of_forall fun h => Measurable.aestronglyMeasurable (by fun_prop)
    · filter_upwards [self_mem_nhdsWithin] with h hh
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
      have hu' : 0 < u := hu
      have h1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have h2 := Real.exp_pos (-u)
      rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
      refine le_trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
        (norm_kernel_le (min_le_right _ _) (min_le_left _ _) hu')
      exact Real.rpow_le_one (by linarith) (by linarith) (le_of_lt hh)
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun u hu => ?_)
      have hu' : 0 < u := hu
      have h1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have c : Continuous fun h : ℝ => (((1 - Real.exp (-u)) ^ h : ℝ) : ℂ) :=
        continuous_ofReal.comp (Real.continuous_const_rpow (by linarith))
      have := ((c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).const_mul
        ((cexp (-u) - cexp (-s * u)) / (1 - cexp (-u)))
      simpa using this
  have t3 := (tendsto_beta_sub hs).congr' (by
    filter_upwards [self_mem_nhdsWithin] with h hh using beta_sub_eq hs hh)
  rw [← tendsto_nhds_unique t3 t2]
  ring

end Science.Digamma
