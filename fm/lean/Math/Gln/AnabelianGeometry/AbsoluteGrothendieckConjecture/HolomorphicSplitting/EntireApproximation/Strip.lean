import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HolomorphicSplitting.EntireApproximation.GaussianIntegral

namespace AbsoluteGrothendieck.BanachHolomorphicSplitting.EntireApproximation
open MeasureTheory Complex

theorem norm_gaussian_average_sub_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {k L : ℝ}
    (hk : 0 < k) (hL : 0 ≤ L) (g : ℝ → E) (v : E) (hg : Continuous g) (h : ∀ y : ℝ, ‖g y - v‖ ≤ L * |y|) :
    ‖(((√(Real.pi / k ^ 2))⁻¹ : ℝ) : ℂ) • (∫ y : ℝ, ((Real.exp (-(k ^ 2) * y ^ 2) : ℝ) : ℂ) • g y) - v‖
      ≤ 2 * L / k := by
  have hk2 : 0 < k ^ 2 := by positivity
  have hG : 0 < √(Real.pi / k ^ 2) := Real.sqrt_pos.mpr (div_pos Real.pi_pos hk2)
  have hb : ∀ y : ℝ, ‖((Real.exp (-(k ^ 2) * y ^ 2) : ℝ) : ℂ) • (g y - v)‖
      ≤ (L * k⁻¹) * Real.exp (-(k ^ 2 / 2) * y ^ 2) := fun y => by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc _ ≤ Real.exp (-(k ^ 2) * y ^ 2) * (L * |y|) :=
          mul_le_mul_of_nonneg_left (h y) (Real.exp_pos _).le
      _ = L * (Real.exp (-(k ^ 2) * y ^ 2) * |y|) := by ring
      _ ≤ L * (k⁻¹ * Real.exp (-(k ^ 2 / 2) * y ^ 2)) :=
          mul_le_mul_of_nonneg_left (gaussian_mul_abs_le k y hk) hL
      _ = _ := by ring
  have hi : Integrable fun y : ℝ => (L * k⁻¹) * Real.exp (-(k ^ 2 / 2) * y ^ 2) :=
    (integrable_exp_neg_mul_sq (half_pos hk2)).const_mul _
  have h1 : Integrable fun y : ℝ => ((Real.exp (-(k ^ 2) * y ^ 2) : ℝ) : ℂ) • (g y - v) :=
    hi.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall hb)
  have h2 : Integrable fun y : ℝ => ((Real.exp (-(k ^ 2) * y ^ 2) : ℝ) : ℂ) • v :=
    (integrable_exp_neg_mul_sq hk2).ofReal.smul_const v
  have h3 : ∫ y : ℝ, ((Real.exp (-(k ^ 2) * y ^ 2) : ℝ) : ℂ) • g y
      = (∫ y : ℝ, ((Real.exp (-(k ^ 2) * y ^ 2) : ℝ) : ℂ) • (g y - v))
        + ((√(Real.pi / k ^ 2) : ℝ) : ℂ) • v := by
    rw [← integral_gaussian, ← integral_complex_ofReal, ← integral_smul_const, ← integral_add h1 h2]
    congr 1
    funext y
    rw [← smul_add, sub_add_cancel]
  have h4 := norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall hb)
  have h5 : √(Real.pi / (k ^ 2 / 2)) ≤ 2 * √(Real.pi / k ^ 2) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have h6 : 0 < Real.pi / k ^ 2 := div_pos Real.pi_pos hk2
    rw [mul_pow, Real.sq_sqrt h6.le, show Real.pi / (k ^ 2 / 2) = 2 * (Real.pi / k ^ 2) by field_simp]
    linarith
  rw [integral_const_mul, integral_gaussian] at h4
  rw [h3, smul_add, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hG.ne', Complex.ofReal_one,
    one_smul, add_sub_cancel_right, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_pos.mpr hG).le, inv_mul_le_iff₀ hG]
  refine (h4.trans (mul_le_mul_of_nonneg_left h5 (by positivity))).trans_eq ?_
  rw [div_eq_mul_inv (2 * L)]
  ring

theorem entireApproximationStrip_of_shift : Shift_Cut → Par_Cut → EntireApproximationStrip := by
  intro hS hP E _ _ _ s c c' t ε F hs hc ht hε hF
  obtain ⟨hF, C, hC⟩ := hF
  have hx1 : s < c := hs
  have hx2 : c < t := by linarith
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC c (by simpa [OpenVerticalStrip] using And.intro hx1 hx2))
  have hη : 0 < min (c - s) (t - c') := lt_min (by linarith) (by linarith)
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = (C + C) / min (c - s) (t - c') := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = 2 * L / ε + 1 := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; positivity
  have hk2 : 0 < k ^ 2 := by positivity
  refine ⟨fun z : ℂ => (((√(Real.pi / k ^ 2))⁻¹ : ℝ) : ℂ) •
    ∫ y : ℝ, Complex.exp ((k ^ 2 : ℝ) * (c + y * I - z) ^ 2) • F (c + y * I),
    (differentiable_gaussian_line_integral hP hk2 hx1 hx2 hF hC).fun_const_smul _, fun z hz => ?_⟩
  have hz' : z ∈ OpenVerticalStrip s t := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have h1 := norm_gaussian_average_sub_le hk0 hL0 (fun y : ℝ => F (z + y * I)) (F z) (continuous_along_vertical_line hF z hz')
    fun y => by rw [hL]; exact norm_sub_le_lipschitz_vertical hs ht hF hC z hz y
  rw [← gaussian_line_integral_eq_centered hS hk2 hx1 hx2 hF hC z hz'] at h1
  refine h1.trans ?_
  rw [div_le_iff₀ hk0, hk, mul_add, mul_div_cancel₀ _ hε.ne']
  linarith

end AbsoluteGrothendieck.BanachHolomorphicSplitting.EntireApproximation
