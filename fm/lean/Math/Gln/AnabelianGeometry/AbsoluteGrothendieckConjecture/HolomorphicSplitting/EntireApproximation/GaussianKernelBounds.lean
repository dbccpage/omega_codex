import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HolomorphicSplitting.IntermediateStatements

namespace AbsoluteGrothendieck.BanachHolomorphicSplitting.EntireApproximation
open MeasureTheory Complex

theorem isOpen_vertical_strip (s t : ℝ) : IsOpen (OpenVerticalStrip s t) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

theorem norm_gaussian_kernel_le (n : ℝ) (hn : 0 ≤ n) (u z : ℂ) (A B : ℝ) (hA : (u.re - z.re) ^ 2 ≤ A)
    (hB : z.im ^ 2 ≤ B) :
    ‖Complex.exp (n * (u - z) ^ 2)‖ ≤ Real.exp (n * (A + B)) * Real.exp (-(n / 2) * u.im ^ 2) := by
  rw [Complex.norm_exp, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h : ((n : ℂ) * (u - z) ^ 2).re = n * ((u.re - z.re) ^ 2 - (u.im - z.im) ^ 2) := by
    simp [pow_two]
  rw [h]
  have h2 : (u.re - z.re) ^ 2 - (u.im - z.im) ^ 2 ≤ A + B - u.im ^ 2 / 2 := by
    nlinarith [sq_nonneg (u.im - 2 * z.im)]
  nlinarith [mul_le_mul_of_nonneg_left h2 hn]

theorem gaussian_le_div_one_add_sq (a v : ℝ) (ha : 0 < a) :
    Real.exp (-a * v ^ 2) ≤ (1 + a⁻¹) / (1 + v ^ 2) := by
  have hv : 0 < 1 + v ^ 2 := by positivity
  rw [le_div_iff₀ hv]
  have h1 : a * v ^ 2 + 1 ≤ Real.exp (a * v ^ 2) := Real.add_one_le_exp _
  have h2 : Real.exp (-a * v ^ 2) * Real.exp (a * v ^ 2) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 : 1 + v ^ 2 ≤ (1 + a⁻¹) * (a * v ^ 2 + 1) := by
    have h4 : a⁻¹ * a = 1 := inv_mul_cancel₀ ha.ne'
    have h5 : 0 < a⁻¹ := inv_pos.mpr ha
    have h6 : 0 ≤ a * v ^ 2 := by positivity
    have h7 : (1 + a⁻¹) * (a * v ^ 2 + 1) = a * v ^ 2 + 1 + (a⁻¹ * a) * v ^ 2 + a⁻¹ := by ring
    rw [h7, h4]; linarith
  have h8 : 0 < Real.exp (-a * v ^ 2) := Real.exp_pos _
  have h9 : 0 ≤ 1 + a⁻¹ := by positivity
  calc Real.exp (-a * v ^ 2) * (1 + v ^ 2)
      ≤ Real.exp (-a * v ^ 2) * ((1 + a⁻¹) * Real.exp (a * v ^ 2)) :=
        mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h1 h9)) h8.le
    _ = (1 + a⁻¹) * (Real.exp (-a * v ^ 2) * Real.exp (a * v ^ 2)) := by ring
    _ = 1 + a⁻¹ := by rw [h2, mul_one]

theorem gaussian_mul_abs_le (k y : ℝ) (hk : 0 < k) :
    Real.exp (-(k ^ 2) * y ^ 2) * |y| ≤ k⁻¹ * Real.exp (-(k ^ 2 / 2) * y ^ 2) := by
  have h1 : k ^ 2 / 2 * y ^ 2 + 1 ≤ Real.exp (k ^ 2 / 2 * y ^ 2) := Real.add_one_le_exp _
  have h2 : k * |y| ≤ k ^ 2 / 2 * y ^ 2 + 1 := by
    rw [← sq_abs y]
    nlinarith [sq_nonneg (k * |y| - 1)]
  have h3 : Real.exp (-(k ^ 2) * y ^ 2) * Real.exp (k ^ 2 / 2 * y ^ 2)
      = Real.exp (-(k ^ 2 / 2) * y ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have h4 : 0 < Real.exp (-(k ^ 2) * y ^ 2) := Real.exp_pos _
  rw [← h3, le_inv_mul_iff₀ hk]
  calc k * (Real.exp (-(k ^ 2) * y ^ 2) * |y|) = Real.exp (-(k ^ 2) * y ^ 2) * (k * |y|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h2.trans h1) h4.le

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem continuous_along_vertical_line {s t : ℝ} {F : ℂ → E} (hF : DifferentiableOn ℂ F (OpenVerticalStrip s t)) (z : ℂ)
    (hz : z ∈ OpenVerticalStrip s t) : Continuous fun y : ℝ => F (z + y * I) := by
  refine hF.continuousOn.comp_continuous (by fun_prop) fun y => ?_
  simpa [OpenVerticalStrip] using hz

theorem norm_sub_le_lipschitz_vertical {s c c' t C : ℝ} {F : ℂ → E} (hs : s < c) (ht : c' < t)
    (hF : DifferentiableOn ℂ F (OpenVerticalStrip s t)) (hC : ∀ u ∈ OpenVerticalStrip s t, ‖F u‖ ≤ C) (z : ℂ) (hz : z ∈ OpenVerticalStrip c c')
    (y : ℝ) : ‖F (z + y * I) - F z‖ ≤ (C + C) / min (c - s) (t - c') * |y| := by
  have hη : 0 < min (c - s) (t - c') := lt_min (by linarith) (by linarith)
  have h1 := min_le_left (c - s) (t - c')
  have h2 := min_le_right (c - s) (t - c')
  generalize min (c - s) (t - c') = η at hη h1 h2
  have hz' : z ∈ OpenVerticalStrip s t := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hd : ∀ u ∈ OpenVerticalStrip s t, ‖F u - F z‖ ≤ C + C := fun u hu =>
    (norm_sub_le _ _).trans (add_le_add (hC u hu) (hC z hz'))
  have hsub : Metric.ball z η ⊆ OpenVerticalStrip s t := by
    intro u hu
    have h3 : |(u - z).re| < η := (Complex.abs_re_le_norm _).trans_lt (mem_ball_iff_norm.mp hu)
    rw [Complex.sub_re, abs_lt] at h3
    exact ⟨by linarith [hz.1, h3.1], by linarith [hz.2, h3.2]⟩
  have hdist : dist (z + y * I) z = |y| := by simp [dist_eq_norm]
  by_cases hy : |y| < η
  · have h4 := Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := F) (c := z) (R₁ := η) (R₂ := C + C)
      (z := z + y * I) (hF.mono hsub)
      (fun u hu => mem_closedBall_iff_norm.mpr (hd u (hsub hu))) (by rwa [Metric.mem_ball, hdist])
    rwa [hdist, dist_eq_norm] at h4
  · have h5 : z + y * I ∈ OpenVerticalStrip s t := by simpa [OpenVerticalStrip] using hz'
    have h6 : 0 ≤ C := (norm_nonneg _).trans (hC z hz')
    refine (hd _ h5).trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hη]
    exact mul_le_mul_of_nonneg_left (not_lt.mp hy) (by linarith)

end AbsoluteGrothendieck.BanachHolomorphicSplitting.EntireApproximation
