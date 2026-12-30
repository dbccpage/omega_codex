import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HolomorphicSplitting.StripSplitting.LineTransform

namespace AbsoluteGrothendieck.BanachHolomorphicSplitting.StripSplitting
open MeasureTheory
noncomputable section

def VerticalKernelIntegral (M a : ℝ) : ℂ := ∫ y : ℝ, kk M (a + y * Complex.I)

theorem verticalKernelIntegral_eq_of_le (hS : Shift_Cut) (M s t a b : ℝ) (hM : 0 < M) (h1 : s < a) (h2 : a ≤ b) (h3 : b < t)
    (h4 : -M ≤ s) (h5 : 0 ≤ s ∨ t ≤ 0) : VerticalKernelIntegral M a = VerticalKernelIntegral M b := by
  obtain ⟨ρ, hρ, r1, r2⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ a - s ∧ ρ ≤ t - b :=
    ⟨min (a - s) (t - b), lt_min (by linarith) (by linarith), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨C, -, hk⟩ := norm_cauchyKernel_le M ρ hM hρ
  refine hS ℂ s a b t C (kk M) h1 h2 h3 (fun u hu => ?_) (fun u u1 u2 => ?_)
  · obtain ⟨u1, u2⟩ := hu
    refine (differentiableAt_cauchyKernel M u ?_ (by linarith)).differentiableWithinAt
    rcases h5 with h | h
    · linarith
    · linarith
  · rw [div_eq_mul_inv]
    have a1 := Complex.abs_re_le_norm u
    have a2 : u.re + M ≤ ‖u + M‖ := by simpa using Complex.re_le_norm (u + M)
    refine hk u ?_ (by linarith)
    rcases h5 with h | h
    · linarith [le_abs_self u.re]
    · linarith [neg_le_abs u.re]

theorem verticalKernelIntegral_eq_of_mem (hS : Shift_Cut) (M s t a b : ℝ) (hM : 0 < M) (h1 : s < a) (h2 : a < t) (h1' : s < b)
    (h3 : b < t) (h4 : -M ≤ s) (h5 : 0 ≤ s ∨ t ≤ 0) : VerticalKernelIntegral M a = VerticalKernelIntegral M b := by
  rcases le_total a b with h | h
  · exact verticalKernelIntegral_eq_of_le hS M s t a b hM h1 h h3 h4 h5
  · exact (verticalKernelIntegral_eq_of_le hS M s t b a hM h1' h h2 h4 h5).symm

theorem integral_poisson_kernel_line (a : ℝ) (ha : a ≠ 0) : (Integrable fun y : ℝ => a / (a ^ 2 + y ^ 2)) ∧
    ∫ y : ℝ, a / (a ^ 2 + y ^ 2) = a⁻¹ * (|a| * Real.pi) := by
  have e : (fun y : ℝ => a / (a ^ 2 + y ^ 2)) = fun y : ℝ => a⁻¹ * (1 + (y / a) ^ 2)⁻¹ := by
    funext y
    have : a ^ 2 + y ^ 2 ≠ 0 := by positivity
    field_simp
  rw [e]
  refine ⟨(integrable_inv_one_add_sq.comp_div ha).const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_div (fun y : ℝ => (1 + y ^ 2)⁻¹) a,
    integral_univ_inv_one_add_sq, smul_eq_mul]

theorem verticalKernelIntegral_re (M a : ℝ) (hM : 0 < M) (h1 : a ≠ 0) (h2 : 0 < a + M) :
    (VerticalKernelIntegral M a).re = a⁻¹ * (|a| * Real.pi) - Real.pi := by
  have hi : Integrable fun y : ℝ => kk M (a + y * Complex.I) := by
    simpa using integrable_kk_smul_vertical (E := ℂ) M a 1 hM (fun _ : ℝ => 1) continuous_const (by simp) 0 (by simpa using h1)
      (by simpa using h2)
  have e : ∀ y : ℝ, RCLike.re (kk M (a + y * Complex.I)) =
      a / (a ^ 2 + y ^ 2) - (a + M) / ((a + M) ^ 2 + y ^ 2) := by
    intro y
    have a1 : (a : ℂ) + y * Complex.I ≠ 0 := fun h => h1 (by simpa using congrArg Complex.re h)
    have a2 : (a : ℂ) + y * Complex.I + M ≠ 0 := fun h => h2.ne' (by simpa using congrArg Complex.re h)
    have : kk M (a + y * Complex.I) = ((a : ℂ) + y * Complex.I)⁻¹ - ((a : ℂ) + y * Complex.I + M)⁻¹ := by
      unfold kk
      field_simp
      ring
    rw [this]
    simp [Complex.inv_re, Complex.normSq_apply, sq]
  have h := integral_re hi
  simp only [e] at h
  rw [integral_sub (integral_poisson_kernel_line a h1).1 (integral_poisson_kernel_line _ h2.ne').1, (integral_poisson_kernel_line a h1).2, (integral_poisson_kernel_line _ h2.ne').2,
    abs_of_pos h2, inv_mul_cancel_left₀ h2.ne'] at h
  exact h.symm

theorem verticalKernelIntegral_sub_ne_zero (M : ℝ) (hM : 0 < M) : VerticalKernelIntegral M 1 - VerticalKernelIntegral M (-(M / 2)) ≠ 0 := by
  intro h
  have h1 := congrArg Complex.re h
  have hn : -(M / 2) < 0 := by linarith
  rw [Complex.sub_re, verticalKernelIntegral_re M 1 hM one_ne_zero (by linarith), verticalKernelIntegral_re M _ hM hn.ne (by linarith),
    abs_of_neg hn, neg_mul, mul_neg, inv_mul_cancel_left₀ hn.ne] at h1
  simp at h1

theorem integral_cauchyKernel_verticalLine (M x : ℝ) (z : ℂ) : ∫ y : ℝ, kk M (x + y * Complex.I - z) = VerticalKernelIntegral M (x - z.re) := by
  rw [VerticalKernelIntegral, ← integral_sub_right_eq_self (fun y : ℝ => kk M ((x - z.re : ℝ) + y * Complex.I)) z.im]
  congr 1
  funext y
  congr 1
  apply Complex.ext <;> simp

end
end AbsoluteGrothendieck.BanachHolomorphicSplitting.StripSplitting
