import Gln.AbcConjecture.NumberFields.Torelli.Curve.Plane.Wirtinger

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real

variable {f g : ℂ → ℂ} {z c r : ℂ}

theorem Plane_int_fderiv (h : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (v : ℂ) :
    ∫ u, fderiv ℝ f u v = 0 := by
  have hcf : Continuous fun u => fderiv ℝ f u v := (h.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := fun _ : ℂ => (1 : ℂ)) (g := f)
    (v := v) (by simp) (by simpa using hcf.integrable_of_hasCompactSupport (hc.fderiv_apply (𝕜 := ℝ) v))
    (by simpa using h.continuous.integrable_of_hasCompactSupport hc)
    (fun _ _ => differentiableAt_const _) (fun x _ => (h.differentiable one_ne_zero) x)
  simpa using this

theorem Plane_int_apply (h : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (v : ℂ) :
    Integrable fun u => fderiv ℝ f u v :=
  ((h.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
    (hc.fderiv_apply (𝕜 := ℝ) v)

theorem integral_dzBar_eq_zero (h : ContDiff ℝ 1 f) (hc : HasCompactSupport f) : ∫ u, dzBar f u = 0 := by
  simp only [dzBar]
  rw [integral_div, integral_add (Plane_int_apply h hc 1) ((Plane_int_apply h hc I).const_mul I),
    integral_const_mul, Plane_int_fderiv h hc, Plane_int_fderiv h hc]
  simp
theorem integral_wirtingerDz_eq_zero (h : ContDiff ℝ 1 f) (hc : HasCompactSupport f) : ∫ u, dz f u = 0 := by
  simp only [dz]
  rw [integral_div, integral_sub (Plane_int_apply h hc 1) ((Plane_int_apply h hc I).const_mul I),
    integral_const_mul, Plane_int_fderiv h hc, Plane_int_fderiv h hc]
  simp

theorem integrableOn_inv_norm (b : ℝ) : IntegrableOn (fun u : ℂ => ‖u - c‖⁻¹) (ball c b) := by
  have h0 : IntegrableOn (fun u : ℂ => ‖u‖⁻¹) (ball 0 b) := by
    refine integrableOn_ball_of_norm_le_rpow (μ := volume) (C := 1) (α := 1) (by simp) (by simp)
      (Eventually.of_forall fun x => ?_) (by fun_prop)
    simp [Real.rpow_neg_one]
  have := (h0.integrable_indicator measurableSet_ball).comp_sub_right c
  rw [← integrable_indicator_iff measurableSet_ball]
  convert this using 1
  funext u
  simp only [indicator, mem_ball, dist_eq_norm, sub_zero]

end AbcNumberFields.Torelli
