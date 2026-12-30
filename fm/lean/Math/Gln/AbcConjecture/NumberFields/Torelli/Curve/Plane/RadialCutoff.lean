import Gln.AbcConjecture.NumberFields.Torelli.Curve.Plane.PolarCoordinates

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real

variable {f g : ℂ → ℂ} {z c r : ℂ}

theorem Plane_circle_sym (t : ℝ) (F : ℂ → ℂ) :
    (∮ z in C(c, t), F z) = ∫ θ in (-π)..π, circleMap 0 t θ * I * F (circleMap c t θ) := by
  simp only [circleIntegral, deriv_circleMap, smul_eq_mul]
  have hp : Function.Periodic (fun θ => circleMap 0 t θ * I * F (circleMap c t θ)) (2 * π) := fun θ => by
    simp only [periodic_circleMap _ _ θ]
  have := hp.intervalIntegral_add_eq 0 (-π)
  rw [zero_add, show -π + 2 * π = π by ring] at this
  exact this

theorem Plane_chi_const {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) {a : ℝ} (h0 : ∀ t, t < a → deriv χ t = 0)
    {t : ℝ} (ht0 : 0 ≤ t) (hta : t < a) : χ t = χ 0 := by
  have := constant_of_has_deriv_right_zero (f := χ) (a := 0) (b := t)
    (hχ.continuous.continuousOn) (fun x hx => by
      have hd := ((hχ.differentiable one_ne_zero) x).hasDerivAt
      rw [h0 x (by linarith [hx.2])] at hd
      exact hd.hasDerivWithinAt) t ⟨ht0, le_rfl⟩
  exact this

theorem integral_radial {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h0 : ∀ t, t ∉ Icc a b → deriv χ t = 0) (hf : ContinuousOn f (closedBall c b \ ball c a)) :
    ∫ u, dzBar (fun v => (χ ‖v - c‖ : ℝ)) u * f u =
      ∫ t in a..b, (deriv χ t : ℝ) * ((2 * I : ℂ)⁻¹ * ∮ z in C(c, t), f z) := by
  set ψ : ℂ → ℂ := fun v => ((χ ‖v - c‖ : ℝ) : ℂ) with hψ
  have hrad : ∀ u, u ≠ c → dzBar ψ u = ((deriv χ ‖u - c‖ : ℝ) : ℂ) * (u - c) / (2 * ‖u - c‖) :=
    fun u hu => dzBar_radial hχ hu
  have descentField1 : dzBar ψ c = 0 := by
    have : ψ =ᶠ[𝓝 c] fun _ => ((χ 0 : ℝ) : ℂ) := by
      filter_upwards [ball_mem_nhds c ha] with v hv
      rw [mem_ball, dist_eq_norm] at hv
      simp only [ψ]
      rw [Plane_chi_const hχ (fun t ht => h0 t fun h' => by linarith [h'.1]) (norm_nonneg _) hv]
    rw [dzBar_congr this, dzBar_const]
  have hzero : ∀ u, u ∉ closedBall c b \ ball c a → dzBar ψ u * f u = 0 := by
    intro u hu
    by_cases huc : u = c
    · rw [huc, descentField1, zero_mul]
    rw [hrad u huc]
    have : ‖u - c‖ ∉ Icc a b := fun h' => hu ⟨mem_closedBall.2 (by rw [dist_eq_norm]; exact h'.2),
      fun h'' => by rw [mem_ball, dist_eq_norm] at h''; linarith [h'.1]⟩
    rw [h0 _ this]; simp
  have hdc : Continuous (deriv χ) := hχ.continuous_deriv le_rfl
  have hcont : ContinuousOn (fun u => dzBar ψ u * f u) (closedBall c b \ ball c a) := by
    intro u hu
    have huc : u ≠ c := fun h' => hu.2 (by rw [h']; exact mem_ball_self ha)
    refine ContinuousAt.continuousWithinAt ?_ |>.mul (hf u hu)
    have hev : dzBar ψ =ᶠ[𝓝 u] fun v => ((deriv χ ‖v - c‖ : ℝ) : ℂ) * (v - c) / (2 * ‖v - c‖) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds huc] with v hv using hrad v hv
    refine ContinuousAt.congr ?_ hev.symm
    have hn : (2 * (‖u - c‖ : ℂ)) ≠ 0 := by
      have : (‖u - c‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (sub_ne_zero.2 huc)
      simpa using this
    refine ContinuousAt.div ?_ (by fun_prop) hn
    exact ((continuous_ofReal.comp (hdc.comp (continuous_id.sub continuous_const).norm)).continuousAt).mul
      (by fun_prop)
  rw [Plane_polar_ann ha _ hzero hcont]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hab] at ht
  have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
  rw [Plane_circle_sym t f, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [hrad _ (circleMap_ne_center ht0.ne'), Plane_norm_circleMap ht0.le, circleMap_sub_center]
  have : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
  field_simp

end AbcNumberFields.Torelli
