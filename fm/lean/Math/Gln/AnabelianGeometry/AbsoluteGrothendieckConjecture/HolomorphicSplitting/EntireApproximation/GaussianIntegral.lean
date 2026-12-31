import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HolomorphicSplitting.EntireApproximation.GaussianKernelBounds

namespace AbsoluteGrothendieck.BanachHolomorphicSplitting.EntireApproximation
open MeasureTheory Complex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem differentiable_gaussian_line_integral (hP : Par_Cut) {s t C x n : ℝ} {F : ℂ → E} (hn : 0 < n) (hs : s < x) (ht : x < t)
    (hF : DifferentiableOn ℂ F (OpenVerticalStrip s t)) (hC : ∀ u ∈ OpenVerticalStrip s t, ‖F u‖ ≤ C) :
    Differentiable ℂ fun z : ℂ =>
      ∫ y : ℝ, Complex.exp (n * (x + y * I - z) ^ 2) • F (x + y * I) := by
  rw [← differentiableOn_univ]
  have hx : (x : ℂ) ∈ OpenVerticalStrip s t := by simpa [OpenVerticalStrip] using And.intro hs ht
  have hc := continuous_along_vertical_line hF x hx
  refine hP E Set.univ (fun (z : ℂ) (y : ℝ) => Complex.exp (n * (x + y * I - z) ^ 2) • F (x + y * I))
    isOpen_univ (fun y => ?_) (fun z _ => ?_) (fun z0 _ => ?_)
  · apply Differentiable.differentiableOn
    fun_prop
  · exact Continuous.smul (by fun_prop) hc
  · refine ⟨1, fun y : ℝ => (Real.exp (n * ((|x| + (‖z0‖ + 1)) ^ 2 + (‖z0‖ + 1) ^ 2)) * C)
      * Real.exp (-(n / 2) * y ^ 2), one_pos,
      (integrable_exp_neg_mul_sq (half_pos hn)).const_mul _, fun z hz y => ?_⟩
    have h1 : ‖z‖ ≤ ‖z0‖ + 1 := (norm_lt_of_mem_ball hz).le
    have h2 : |z.re| ≤ ‖z0‖ + 1 := (Complex.abs_re_le_norm z).trans h1
    have h3 : |z.im| ≤ ‖z0‖ + 1 := (Complex.abs_im_le_norm z).trans h1
    have h4 : |x - z.re| ≤ |x| + (‖z0‖ + 1) := (abs_sub _ _).trans (by linarith)
    have h5 := norm_gaussian_kernel_le n hn.le (x + y * I) z ((|x| + (‖z0‖ + 1)) ^ 2) ((‖z0‖ + 1) ^ 2)
      (by
        have h6 : ((x : ℂ) + y * I).re = x := by simp
        rw [h6, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h4 2)
      (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2)
    have h7 : ((x : ℂ) + y * I).im = y := by simp
    rw [h7] at h5
    have h8 : (x : ℂ) + y * I ∈ OpenVerticalStrip s t := by simpa [OpenVerticalStrip] using And.intro hs ht
    rw [norm_smul]
    refine (mul_le_mul h5 (hC _ h8) (norm_nonneg _) (by positivity)).trans_eq ?_
    ring

theorem gaussian_line_integral_shift (hS : Shift_Cut) {s t C x x' n : ℝ} {F : ℂ → E} (hn : 0 < n) (hs : s < x)
    (hx : x ≤ x') (ht : x' < t) (hF : DifferentiableOn ℂ F (OpenVerticalStrip s t)) (hC : ∀ u ∈ OpenVerticalStrip s t, ‖F u‖ ≤ C)
    (z : ℂ) (hz : z ∈ OpenVerticalStrip s t) :
    ∫ y : ℝ, Complex.exp (n * (x + y * I - z) ^ 2) • F (x + y * I)
      = ∫ y : ℝ, Complex.exp (n * (x' + y * I - z) ^ 2) • F (x' + y * I) := by
  refine hS E s x x' t (Real.exp (n * ((t - s) ^ 2 + z.im ^ 2)) * (1 + (n / 2)⁻¹) * C)
    (fun u : ℂ => Complex.exp (n * (u - z) ^ 2) • F u) hs hx ht ?_ fun u h1 h2 => ?_
  · exact DifferentiableOn.smul (Differentiable.differentiableOn (by fun_prop)) hF
  · have hu : u ∈ OpenVerticalStrip s t := ⟨by linarith, by linarith⟩
    have h3 := norm_gaussian_kernel_le n hn.le u z ((t - s) ^ 2) (z.im ^ 2)
      (sq_le_sq' (by linarith [hu.1, hz.2]) (by linarith [hu.2, hz.1])) le_rfl
    have h4 := h3.trans (mul_le_mul_of_nonneg_left (gaussian_le_div_one_add_sq (n / 2) u.im (half_pos hn))
      (Real.exp_pos _).le)
    rw [norm_smul]
    refine (mul_le_mul h4 (hC _ hu) (norm_nonneg _) (by positivity)).trans_eq ?_
    ring

theorem gaussian_line_integral_eq_centered (hS : Shift_Cut) {s t C x n : ℝ} {F : ℂ → E} (hn : 0 < n) (hs : s < x)
    (ht : x < t) (hF : DifferentiableOn ℂ F (OpenVerticalStrip s t)) (hC : ∀ u ∈ OpenVerticalStrip s t, ‖F u‖ ≤ C)
    (z : ℂ) (hz : z ∈ OpenVerticalStrip s t) :
    ∫ y : ℝ, Complex.exp (n * (x + y * I - z) ^ 2) • F (x + y * I)
      = ∫ y : ℝ, ((Real.exp (-n * y ^ 2) : ℝ) : ℂ) • F (z + y * I) := by
  have h1 : ∫ y : ℝ, Complex.exp (n * (x + y * I - z) ^ 2) • F (x + y * I)
      = ∫ y : ℝ, Complex.exp (n * (z.re + y * I - z) ^ 2) • F (z.re + y * I) := by
    rcases le_total x z.re with h | h
    · exact gaussian_line_integral_shift hS hn hs h hz.2 hF hC z hz
    · exact (gaussian_line_integral_shift hS hn hz.1 h ht hF hC z hz).symm
  rw [h1, ← integral_add_right_eq_self _ z.im]
  congr 1
  funext y
  have h2 : (z.re : ℂ) + ((y + z.im : ℝ) : ℂ) * I = z + y * I := by
    apply Complex.ext <;> simp [add_comm]
  rw [h2, add_sub_cancel_left, Complex.ofReal_exp, mul_pow, Complex.I_sq]
  congr 2
  push_cast
  ring

end AbsoluteGrothendieck.BanachHolomorphicSplitting.EntireApproximation
