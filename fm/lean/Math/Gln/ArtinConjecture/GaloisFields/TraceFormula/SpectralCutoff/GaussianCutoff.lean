import Mathlib
set_option autoImplicit false
open Complex MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.a12_fin5z

theorem gauss_shift (τ : ℝ) : ∫ t : ℝ, Real.exp (-1 * (t - τ) ^ 2) = Real.sqrt Real.pi := by
  rw [integral_sub_right_eq_self (fun t => Real.exp (-1 * t ^ 2)) τ, integral_gaussian]; simp

theorem norm_cexp_sq (s : ℂ) (t : ℝ) :
    ‖exp ((s - t * I) ^ 2)‖ = Real.exp (s.re ^ 2) * Real.exp (-1 * (t - s.im) ^ 2) := by
  rw [Complex.norm_exp, ← Real.exp_add]
  congr 1
  simp [sq, Complex.mul_re, Complex.sub_re, Complex.sub_im]
  ring

theorem chi_norm (a b : ℝ) (hab : a ≤ b) (s : ℂ) :
    ‖(Real.sqrt Real.pi : ℂ)⁻¹ * ∫ t in a..b, exp ((s - t * I) ^ 2)‖ ≤ Real.exp (s.re ^ 2) := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hg : Integrable (fun t : ℝ => Real.exp (-1 * (t - s.im) ^ 2)) :=
    (integrable_exp_neg_mul_sq one_pos).comp_sub_right s.im
  have h1 : ‖∫ t in a..b, exp ((s - t * I) ^ 2)‖ ≤ ∫ t in a..b, ‖exp ((s - t * I) ^ 2)‖ :=
    intervalIntegral.norm_integral_le_integral_norm hab
  have h2 : ∫ t in a..b, ‖exp ((s - t * I) ^ 2)‖ =
      Real.exp (s.re ^ 2) * ∫ t in a..b, Real.exp (-1 * (t - s.im) ^ 2) := by
    simp_rw [norm_cexp_sq]; exact intervalIntegral.integral_const_mul _ _
  have h3 : ∫ t in a..b, Real.exp (-1 * (t - s.im) ^ 2) ≤ Real.sqrt Real.pi := by
    rw [intervalIntegral.integral_of_le hab, ← gauss_shift s.im]
    exact setIntegral_le_integral hg (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi]
  calc (Real.sqrt Real.pi)⁻¹ * ‖∫ t in a..b, exp ((s - t * I) ^ 2)‖ ≤
        (Real.sqrt Real.pi)⁻¹ * (Real.exp (s.re ^ 2) * Real.sqrt Real.pi) := by
        gcongr
        calc _ ≤ _ := h1
          _ = _ := h2
          _ ≤ _ := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    _ = _ := by field_simp

theorem gauss_shift_half (τ : ℝ) : ∫ t : ℝ, Real.exp (-(1 / 2) * (t - τ) ^ 2) = Real.sqrt (Real.pi / (1 / 2)) := by
  rw [integral_sub_right_eq_self (fun t => Real.exp (-(1 / 2) * t ^ 2)) τ, integral_gaussian]

theorem chi_far (H : ℝ) (hH : 0 ≤ H) (s : ℂ) (hs : 3 * H ≤ |s.im|) :
    ‖(Real.sqrt Real.pi : ℂ)⁻¹ * ∫ t in (-2 * H)..(2 * H), exp ((s - t * I) ^ 2)‖ ≤
      Real.exp (s.re ^ 2) * Real.sqrt 2 * Real.exp (-(H ^ 2 / 2)) := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hab : -2 * H ≤ 2 * H := by linarith
  have hg : Integrable (fun t : ℝ => Real.exp (-(1 / 2) * (t - s.im) ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_sub_right s.im
  have h1 : ‖∫ t in (-2 * H)..(2 * H), exp ((s - t * I) ^ 2)‖ ≤
      ∫ t in (-2 * H)..(2 * H), ‖exp ((s - t * I) ^ 2)‖ :=
    intervalIntegral.norm_integral_le_integral_norm hab
  have hcont : Continuous (fun t : ℝ => ‖exp ((s - t * I) ^ 2)‖) := by fun_prop
  have h2 : ∫ t in (-2 * H)..(2 * H), ‖exp ((s - t * I) ^ 2)‖ ≤
      ∫ t in (-2 * H)..(2 * H), Real.exp (s.re ^ 2) * Real.exp (-(H ^ 2 / 2)) *
        Real.exp (-(1 / 2) * (t - s.im) ^ 2) := by
    apply intervalIntegral.integral_mono_on hab (hcont.intervalIntegrable _ _)
      ((hg.const_mul _).intervalIntegrable)
    intro t ht
    rw [norm_cexp_sq, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have hd : H ≤ |t - s.im| := by
      have := ht.1; have := ht.2
      rcases abs_cases s.im with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases abs_cases (t - s.im) with ⟨h', _⟩ | ⟨h', _⟩ <;> linarith
    have : H ^ 2 ≤ (t - s.im) ^ 2 := by
      rw [← sq_abs (t - s.im)]; exact pow_le_pow_left₀ hH hd 2
    nlinarith
  have h3 : ∫ t in (-2 * H)..(2 * H), Real.exp (s.re ^ 2) * Real.exp (-(H ^ 2 / 2)) *
        Real.exp (-(1 / 2) * (t - s.im) ^ 2) ≤
      Real.exp (s.re ^ 2) * Real.exp (-(H ^ 2 / 2)) * Real.sqrt (Real.pi / (1 / 2)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab, ← gauss_shift_half s.im]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact setIntegral_le_integral hg (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
  have h4 : Real.sqrt (Real.pi / (1 / 2)) = Real.sqrt 2 * Real.sqrt Real.pi := by
    rw [show Real.pi / (1 / 2) = 2 * Real.pi by ring, Real.sqrt_mul (by norm_num)]
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi]
  calc (Real.sqrt Real.pi)⁻¹ * ‖∫ t in (-2 * H)..(2 * H), exp ((s - t * I) ^ 2)‖ ≤
        (Real.sqrt Real.pi)⁻¹ * (Real.exp (s.re ^ 2) * Real.exp (-(H ^ 2 / 2)) * (Real.sqrt 2 * Real.sqrt Real.pi)) := by
        gcongr
        rw [← h4]; linarith
    _ = _ := by field_simp

theorem integral_exp_sq_vertical_eq_sqrt_pi (s : ℂ) : ∫ t : ℝ, exp ((s - t * I) ^ 2) = (Real.sqrt Real.pi : ℂ) := by
  have e : ∀ t : ℝ, exp ((s - t * I) ^ 2) = exp (-1 * (((t - s.im : ℝ) : ℂ) + (s.re : ℂ) * I) ^ 2) := by
    intro t; congr 1
    conv_lhs => rw [← Complex.re_add_im s]
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  simp_rw [e]
  rw [integral_sub_right_eq_self (fun x : ℝ => exp (-1 * ((x : ℂ) + (s.re : ℂ) * I) ^ 2)) s.im]
  rw [GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I (by simp) s.re, div_one]
  rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
  norm_num

theorem chi_near (H : ℝ) (hH : 0 ≤ H) (s : ℂ) (hs : |s.im| ≤ H) :
    ‖(Real.sqrt Real.pi : ℂ)⁻¹ * (∫ t in (-2 * H)..(2 * H), exp ((s - t * I) ^ 2)) - 1‖ ≤
      Real.exp (s.re ^ 2) * Real.sqrt 2 * Real.exp (-(H ^ 2 / 2)) := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hab : -2 * H ≤ 2 * H := by linarith
  have hg : Integrable (fun t : ℝ => Real.exp (-(1 / 2) * (t - s.im) ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).comp_sub_right s.im
  have hg1 : Integrable (fun t : ℝ => Real.exp (-1 * (t - s.im) ^ 2)) :=
    (integrable_exp_neg_mul_sq one_pos).comp_sub_right s.im
  have hf : Integrable (fun t : ℝ => exp ((s - t * I) ^ 2)) := by
    refine (hg1.const_mul (Real.exp (s.re ^ 2))).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    exact Filter.Eventually.of_forall fun t => le_of_eq (norm_cexp_sq s t)
  have hS : MeasurableSet (Set.Ioc (-2 * H) (2 * H)) := measurableSet_Ioc
  have hsplit := integral_add_compl hS hf
  rw [integral_exp_sq_vertical_eq_sqrt_pi] at hsplit
  have hd : (Real.sqrt Real.pi : ℂ)⁻¹ * (∫ t in (-2 * H)..(2 * H), exp ((s - t * I) ^ 2)) - 1 =
      -((Real.sqrt Real.pi : ℂ)⁻¹ * ∫ t in (Set.Ioc (-2 * H) (2 * H))ᶜ, exp ((s - t * I) ^ 2)) := by
    rw [intervalIntegral.integral_of_le hab]
    have hne : (Real.sqrt Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    rw [eq_sub_of_add_eq hsplit, mul_sub, inv_mul_cancel₀ hne]
    ring
  rw [hd, norm_neg, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi]
  have h1 : ‖∫ t in (Set.Ioc (-2 * H) (2 * H))ᶜ, exp ((s - t * I) ^ 2)‖ ≤
      ∫ t in (Set.Ioc (-2 * H) (2 * H))ᶜ, ‖exp ((s - t * I) ^ 2)‖ := norm_integral_le_integral_norm _
  have h2 : ∫ t in (Set.Ioc (-2 * H) (2 * H))ᶜ, ‖exp ((s - t * I) ^ 2)‖ ≤
      ∫ t in (Set.Ioc (-2 * H) (2 * H))ᶜ, Real.exp (s.re ^ 2) * Real.exp (-(H ^ 2 / 2)) *
        Real.exp (-(1 / 2) * (t - s.im) ^ 2) := by
    apply setIntegral_mono_on hf.norm.integrableOn (hg.const_mul _).integrableOn hS.compl
    intro t ht
    rw [norm_cexp_sq, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have ht' : t ≤ -2 * H ∨ 2 * H < t := by
      simp only [Set.mem_compl_iff, Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
      rcases ht with h | h
      · left; exact h
      · right; exact h
    have hd : H ≤ |t - s.im| := by
      rcases abs_cases s.im with ⟨h, _⟩ | ⟨h, _⟩ <;> rcases abs_cases (t - s.im) with ⟨h', _⟩ | ⟨h', _⟩ <;>
        rcases ht' with h'' | h'' <;> linarith
    have : H ^ 2 ≤ (t - s.im) ^ 2 := by
      rw [← sq_abs (t - s.im)]; exact pow_le_pow_left₀ hH hd 2
    nlinarith
  have h3 : ∫ t in (Set.Ioc (-2 * H) (2 * H))ᶜ, Real.exp (s.re ^ 2) * Real.exp (-(H ^ 2 / 2)) *
        Real.exp (-(1 / 2) * (t - s.im) ^ 2) ≤
      Real.exp (s.re ^ 2) * Real.exp (-(H ^ 2 / 2)) * Real.sqrt (Real.pi / (1 / 2)) := by
    rw [integral_const_mul, ← gauss_shift_half s.im]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact setIntegral_le_integral hg (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
  have h4 : Real.sqrt (Real.pi / (1 / 2)) = Real.sqrt 2 * Real.sqrt Real.pi := by
    rw [show Real.pi / (1 / 2) = 2 * Real.pi by ring, Real.sqrt_mul (by norm_num)]
  calc (Real.sqrt Real.pi)⁻¹ * ‖∫ t in (Set.Ioc (-2 * H) (2 * H))ᶜ, exp ((s - t * I) ^ 2)‖ ≤
        (Real.sqrt Real.pi)⁻¹ * (Real.exp (s.re ^ 2) * Real.exp (-(H ^ 2 / 2)) * (Real.sqrt 2 * Real.sqrt Real.pi)) := by
        gcongr
        rw [← h4]; linarith
    _ = _ := by field_simp
end ArtinGaloisProofs.a12_fin5z
