import Gln.AnabelianGeometry.RiemannExistence.PuncturedPlaneCoverings

noncomputable section

namespace NonPolarizableAndCovers

open MeasureTheory Complex Metric
open scoped Classical

theorem sq_le_avg (u : ℂ → ℂ) (z : ℂ) (r : ℝ) (hr : 0 < r)
    (hu : DifferentiableOn ℂ u (closedBall z r)) :
    ‖u z‖ ^ 2 ≤ (Real.pi * r ^ 2)⁻¹ * ∫ w in ball z r, ‖u w‖ ^ 2 := by
  classical
  set c := u z with hc
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcont : ContinuousOn u (closedBall z r) := hu.continuousOn
  have hcircle : ∀ ρ : ℝ, 0 < ρ → ρ < r →
      2 * Real.pi * ‖c‖ ^ 2 ≤ ∫ θ in (-Real.pi)..Real.pi, ‖u (circleMap z ρ θ)‖ ^ 2 := by
    intro ρ hρ hρr
    have hsub : closedBall z ρ ⊆ closedBall z r := closedBall_subset_closedBall hρr.le
    have hdc : DiffContOnCl ℂ u (ball z |ρ|) := by
      rw [abs_of_pos hρ]
      apply DifferentiableOn.diffContOnCl
      rw [closure_ball z hρ.ne']
      exact hu.mono hsub
    have hav := hdc.circleAverage
    rw [Real.circleAverage_eq_integral_add (-Real.pi), intervalIntegral.integral_comp_add_right
      (fun θ => u (circleMap z ρ θ))] at hav
    have e1 : (0 : ℝ) + -Real.pi = -Real.pi := by ring
    have e2 : 2 * Real.pi + -Real.pi = Real.pi := by ring
    rw [e1, e2] at hav
    have hmem : ∀ θ : ℝ, circleMap z ρ θ ∈ closedBall z r := fun θ =>
      hsub (sphere_subset_closedBall (circleMap_mem_sphere z hρ.le θ))
    have hg : Continuous fun θ => u (circleMap z ρ θ) :=
      hcont.comp_continuous (continuous_circleMap z ρ) hmem
    have hgn : Continuous fun θ => ‖u (circleMap z ρ θ)‖ := hg.norm
    have hab : -Real.pi ≤ Real.pi := by linarith
    have hI : ‖∫ θ in (-Real.pi)..Real.pi, u (circleMap z ρ θ)‖ ≤
        ∫ θ in (-Real.pi)..Real.pi, ‖u (circleMap z ρ θ)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab
    have hcn : ‖c‖ = (2 * Real.pi)⁻¹ * ‖∫ θ in (-Real.pi)..Real.pi, u (circleMap z ρ θ)‖ := by
      rw [hc, ← hav, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h1 : 2 * Real.pi * ‖c‖ ≤ ∫ θ in (-Real.pi)..Real.pi, ‖u (circleMap z ρ θ)‖ := by
      rw [hcn, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      exact hI
    have hpt : (fun θ => 2 * ‖c‖ * ‖u (circleMap z ρ θ)‖ - ‖c‖ ^ 2) ≤
        fun θ => ‖u (circleMap z ρ θ)‖ ^ 2 := by
      intro θ
      nlinarith [sq_nonneg (‖u (circleMap z ρ θ)‖ - ‖c‖)]
    have hmono : ∫ θ in (-Real.pi)..Real.pi, (2 * ‖c‖ * ‖u (circleMap z ρ θ)‖ - ‖c‖ ^ 2) ≤
        ∫ θ in (-Real.pi)..Real.pi, ‖u (circleMap z ρ θ)‖ ^ 2 :=
      intervalIntegral.integral_mono (μ := volume) hab
        (((continuous_const.mul hgn).sub continuous_const).intervalIntegrable _ _)
        ((hgn.pow 2).intervalIntegrable _ _) hpt
    have hi1 : IntervalIntegrable (fun θ => 2 * ‖c‖ * ‖u (circleMap z ρ θ)‖) volume
        (-Real.pi) Real.pi := (continuous_const.mul hgn).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun _ : ℝ => ‖c‖ ^ 2) volume (-Real.pi) Real.pi :=
      continuous_const.intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul] at hmono
    have hcnn : 0 ≤ ‖c‖ := norm_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * ‖c‖)]
  set F : ℂ → ENNReal := (ball z r).indicator (fun w => ENNReal.ofReal (‖u w‖ ^ 2)) with hF
  have hFc : ContinuousOn (fun w => ENNReal.ofReal (‖u w‖ ^ 2)) (ball z r) :=
    ENNReal.continuous_ofReal.comp_continuousOn
      (((hcont.mono ball_subset_closedBall).norm).pow 2)
  have hFm : Measurable F := by
    rw [hF, ← Set.piecewise_eq_indicator]
    exact hFc.measurable_piecewise continuousOn_const measurableSet_ball
  have polarization_condition : ∫⁻ w, F w = ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 * F (z + (↑p.1 * (↑(Real.cos p.2) + ↑(Real.sin p.2) * I))) := by
    rw [← lintegral_add_left_eq_self F z,
      ← Complex.lintegral_comp_polarCoord_symm (fun w => F (z + w)), polarCoord_target]
    simp only [Complex.polarCoord_symm_apply, smul_eq_mul]
  have hmeas : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal p.1 * F (z + (↑p.1 * (↑(Real.cos p.2) + ↑(Real.sin p.2) * I))) := by
    have hφ : Measurable fun p : ℝ × ℝ =>
        z + (↑p.1 * (↑(Real.cos p.2) + ↑(Real.sin p.2) * I) : ℂ) := by
      apply Continuous.measurable
      fun_prop
    exact (ENNReal.measurable_ofReal.comp measurable_fst).mul (hFm.comp hφ)
  rw [Measure.volume_eq_prod, setLIntegral_prod _ hmeas.aemeasurable] at polarization_condition
  have hpt : ∀ ρ ∈ Set.Ioo (0 : ℝ) r,
      ENNReal.ofReal (2 * Real.pi * ‖c‖ ^ 2 * ρ) ≤ ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (ρ, θ).1 *
          F (z + (↑(ρ, θ).1 * (↑(Real.cos (ρ, θ).2) + ↑(Real.sin (ρ, θ).2) * I))) := by
    rintro ρ ⟨hρ, hρr⟩
    have hpoint : ∀ θ : ℝ, z + (↑ρ * (↑(Real.cos θ) + ↑(Real.sin θ) * I)) = circleMap z ρ θ := by
      intro θ
      simp only [circleMap, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have hball : ∀ θ : ℝ, circleMap z ρ θ ∈ ball z r := by
      intro θ
      have h := circleMap_mem_sphere z hρ.le θ
      rw [mem_sphere] at h
      rw [mem_ball, h]
      exact hρr
    have hval : ∀ θ : ℝ, F (z + (↑ρ * (↑(Real.cos θ) + ↑(Real.sin θ) * I))) =
        ENNReal.ofReal (‖u (circleMap z ρ θ)‖ ^ 2) := by
      intro θ
      rw [hpoint θ, hF, Set.indicator_of_mem (hball θ)]
    simp only [hval]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hg : Continuous fun θ => ‖u (circleMap z ρ θ)‖ ^ 2 :=
      ((hcont.comp_continuous (continuous_circleMap z ρ) fun θ =>
        ball_subset_closedBall (hball θ)).norm).pow 2
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hg.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
      (Filter.Eventually.of_forall fun θ => by positivity),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
      ← ENNReal.ofReal_mul hρ.le]
    apply ENNReal.ofReal_le_ofReal
    have := hcircle ρ hρ hρr
    nlinarith
  have hlow : ENNReal.ofReal (Real.pi * r ^ 2 * ‖c‖ ^ 2) ≤ ∫⁻ w, F w := by
    rw [polarization_condition]
    refine le_trans ?_ (lintegral_mono_set (Set.Ioo_subset_Ioi_self : Set.Ioo (0 : ℝ) r ⊆ Set.Ioi 0))
    refine le_trans (le_of_eq ?_) (setLIntegral_mono' measurableSet_Ioo hpt)
    have hint : Continuous fun ρ : ℝ => 2 * Real.pi * ‖c‖ ^ 2 * ρ := by fun_prop
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hint.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
      ((ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun ρ hρ => by
        have := hρ.1
        positivity)),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
      intervalIntegral.integral_const_mul, integral_id]
    congr 1
    ring
  have hIon : IntegrableOn (fun w => ‖u w‖ ^ 2) (ball z r) :=
    ((hcont.norm.pow 2).integrableOn_compact (isCompact_closedBall z r)).mono_set
      ball_subset_closedBall
  have hFeq : ∫⁻ w, F w = ENNReal.ofReal (∫ w in ball z r, ‖u w‖ ^ 2) := by
    rw [hF, lintegral_indicator measurableSet_ball, ofReal_integral_eq_lintegral_ofReal hIon
      (Filter.Eventually.of_forall fun w => by positivity)]
  rw [hFeq, ENNReal.ofReal_le_ofReal_iff (setIntegral_nonneg measurableSet_ball
    fun w _ => by positivity)] at hlow
  rw [le_inv_mul_iff₀ (by positivity)]
  linarith

end NonPolarizableAndCovers

end
