import Gln.AutomorphicForms.GeneralLinear.MatrixZetaIntegrals.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Metric
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ArchimedeanBumpIntegral

theorem norm_exp_le (s : ℂ) (l T : ℝ) (h : |l| ≤ T) : ‖exp (s * l)‖ ≤ Real.exp (‖s‖ * T) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.2
  have e : (s * (l : ℂ)).re = s.re * l := by simp
  rw [e]
  calc s.re * l ≤ |s.re * l| := le_abs_self _
    _ = |s.re| * |l| := abs_mul _ _
    _ ≤ ‖s‖ * T := mul_le_mul (Complex.abs_re_le_norm s) h (abs_nonneg _) (norm_nonneg _)

theorem an {Y : Type} [MeasurableSpace Y] (ν : Measure Y) (F : Y → ℝ) (c : Y → ℂ) (L : Y → ℝ) (C T : ℝ)
    (hF : Integrable F ν) (hc : Measurable c) (hL : Measurable L) (hsupp : ∀ y, F y ≠ 0 → ‖c y‖ ≤ C ∧ |L y| ≤ T) :
    Differentiable ℂ (fun s : ℂ => ∫ y, F y * c y * exp (s * L y) ∂ν) ∧
    ∀ (R κ : ℝ) (ζ : ℂ), 0 < κ → (∀ y, 0 ≤ F y) → (∀ y, F y ≠ 0 → ∀ s : ℂ, ‖s‖ ≤ R → κ ≤ (ζ * c y * exp (s * L y)).re) →
      0 < ∫ y, F y ∂ν → ∀ s : ℂ, ‖s‖ ≤ R → (∫ y, F y * c y * exp (s * L y) ∂ν) ≠ 0 := by
  set Φ : ℂ → Y → ℂ := fun s y => F y * c y * exp (s * L y) with hΦ
  have hFc : Integrable (fun y => (F y : ℂ)) ν := hF.ofReal
  have hLm : Measurable fun y : Y => ((L y : ℝ) : ℂ) := Complex.measurable_ofReal.comp hL
  have hmeas : ∀ s, AEStronglyMeasurable (Φ s) ν := fun s =>
    (hFc.aestronglyMeasurable.mul hc.aestronglyMeasurable).mul ((measurable_const.mul hLm).cexp).aestronglyMeasurable
  have hbd : ∀ s y, ‖Φ s y‖ ≤ C * Real.exp (‖s‖ * T) * ‖F y‖ := fun s y => by
    by_cases h0 : F y = 0
    · simp [hΦ, h0]
    · obtain ⟨h1, h2⟩ := hsupp y h0
      have he := norm_exp_le s (L y) T h2
      simp only [hΦ, norm_mul, Complex.norm_real]
      calc ‖F y‖ * ‖c y‖ * ‖exp (s * L y)‖ = ‖c y‖ * ‖exp (s * L y)‖ * ‖F y‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul h1 he (norm_nonneg _) ((norm_nonneg _).trans h1)) (norm_nonneg _)
  have hint : ∀ s, Integrable (Φ s) ν := fun s =>
    Integrable.mono' (hF.norm.const_mul (C * Real.exp (‖s‖ * T))) (hmeas s) (Eventually.of_forall (hbd s))
  refine ⟨?_, ?_⟩
  · intro s0
    set Φ' : ℂ → Y → ℂ := fun s y => F y * c y * (exp (s * L y) * L y) with hΦ'
    have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (F := Φ) (F' := Φ')
      (x₀ := s0) (bound := fun y => C * (Real.exp ((‖s0‖ + 1) * T) * T) * ‖F y‖)
      (ball_mem_nhds s0 zero_lt_one) (Eventually.of_forall hmeas) (hint s0)
      ((hFc.aestronglyMeasurable.mul hc.aestronglyMeasurable).mul
        (((measurable_const.mul hLm).cexp).mul hLm).aestronglyMeasurable)
      (by
        filter_upwards with y
        intro s hs
        by_cases h0 : F y = 0
        · simp [hΦ', h0]
        · obtain ⟨h1, h2⟩ := hsupp y h0
          have hT : 0 ≤ T := (abs_nonneg _).trans h2
          have hs' : ‖s‖ ≤ ‖s0‖ + 1 := by
            have := mem_ball.1 hs
            calc ‖s‖ = ‖(s - s0) + s0‖ := by rw [sub_add_cancel]
              _ ≤ ‖s - s0‖ + ‖s0‖ := norm_add_le _ _
              _ ≤ _ := by rw [← dist_eq_norm]; linarith
          have he : ‖exp (s * L y)‖ ≤ Real.exp ((‖s0‖ + 1) * T) :=
            (norm_exp_le s (L y) T h2).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hs' hT))
          have hC : 0 ≤ C := (norm_nonneg _).trans h1
          have hE : 0 ≤ Real.exp ((‖s0‖ + 1) * T) := (Real.exp_pos _).le
          simp only [hΦ', norm_mul, Complex.norm_real, Real.norm_eq_abs]
          calc |F y| * ‖c y‖ * (‖exp (s * L y)‖ * |L y|) = ‖c y‖ * (‖exp (s * L y)‖ * |L y|) * |F y| := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul h1 (mul_le_mul he h2 (abs_nonneg _) hE)
              (by positivity) hC) (abs_nonneg _))
      ((hF.norm.const_mul _))
      (by
        filter_upwards with y
        intro s _
        have := (((hasDerivAt_id s).mul_const (L y : ℂ)).cexp).const_mul ((F y : ℂ) * c y)
        simpa [hΦ, hΦ'] using this)
    exact hd.2.differentiableAt
  · intro R κ ζ hκ hF0 hub hpos s hs h0
    have hre : (ζ * ∫ y, Φ s y ∂ν).re = ∫ y, (ζ * Φ s y).re ∂ν := by
      rw [← integral_const_mul]
      have := ContinuousLinearMap.integral_comp_comm Complex.reCLM ((hint s).const_mul ζ)
      simpa [Complex.reCLM_apply] using this.symm
    rw [h0, mul_zero, Complex.zero_re] at hre
    have hmono : ∫ y, κ * F y ∂ν ≤ ∫ y, (ζ * Φ s y).re ∂ν := by
      refine integral_mono (hF.const_mul κ) ((hint s).const_mul ζ).re ?_
      intro y
      by_cases hz : F y = 0
      · simp [hz, hΦ]
      · have e2 : ζ * Φ s y = (ζ * c y * exp (s * L y)) * (F y : ℂ) := by
          simp only [hΦ]; ring
        show κ * F y ≤ (ζ * Φ s y).re
        rw [e2, Complex.re_mul_ofReal]
        exact mul_le_mul_of_nonneg_right (hub y hz s hs) (hF0 y)
    rw [integral_const_mul] at hmono
    have : 0 < κ * ∫ y, F y ∂ν := mul_pos hκ hpos
    linarith

theorem re_ge (w s : ℂ) (l R : ℝ) (hw : ‖w - 1‖ ≤ 1 / 8) (hl : |l| * (|R| + 1) ≤ 1 / 8) (hs : ‖s‖ ≤ R) :
    1 / 2 ≤ (w * exp (s * l)).re := by
  have hz : ‖s * (l : ℂ)‖ ≤ 1 / 8 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have : ‖s‖ ≤ |R| + 1 := hs.trans ((le_abs_self R).trans (by linarith))
    calc ‖s‖ * |l| ≤ (|R| + 1) * |l| := mul_le_mul_of_nonneg_right this (abs_nonneg _)
      _ ≤ 1 / 8 := by linarith
  have he : ‖exp (s * l) - 1‖ ≤ 2 * ‖s * (l : ℂ)‖ := Complex.norm_exp_sub_one_le (hz.trans (by norm_num))
  have he1 : ‖exp (s * l)‖ ≤ 5 / 4 := by
    calc ‖exp (s * l)‖ = ‖(exp (s * l) - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖exp (s * l) - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 5 / 4 := by rw [norm_one]; linarith
  have h1 : ‖w * exp (s * l) - 1‖ ≤ 1 / 2 := by
    have e : w * exp (s * l) - 1 = (w - 1) * exp (s * l) + (exp (s * l) - 1) := by ring
    rw [e]
    calc _ ≤ ‖(w - 1) * exp (s * l)‖ + ‖exp (s * l) - 1‖ := norm_add_le _ _
      _ ≤ 1 / 8 * (5 / 4) + 1 / 4 := by
          rw [norm_mul]
          exact add_le_add (mul_le_mul hw he1 (norm_nonneg _) (by norm_num)) (by linarith)
      _ ≤ 1 / 2 := by norm_num
  have h2 : |(w * exp (s * l) - 1).re| ≤ 1 / 2 := (Complex.abs_re_le_norm _).trans h1
  have h3 := (abs_le.1 h2).1
  simp only [Complex.sub_re, Complex.one_re] at h3
  linarith

end GeneralLinearForms.Proofs₂.ArchimedeanBumpIntegral
