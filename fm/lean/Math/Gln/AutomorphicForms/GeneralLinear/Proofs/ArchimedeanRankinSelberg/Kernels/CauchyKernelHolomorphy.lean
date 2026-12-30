import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.Kernels.CauchyKernelBounds

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.GaussianCauchyHolomorphy
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

theorem continuous_mul_gaussianCauchyKernel (x : ℝ) (s : ℂ) (ha : x - s.re ≠ 0) (G : ℝ → ℂ) (hG : Continuous G) :
    Continuous fun y : ℝ => G y * Complex.exp (((x : ℂ) + y * I - s) ^ 2) / ((x : ℂ) + y * I - s) := by
  have h1 : Continuous fun y : ℝ => (x : ℂ) + y * I - s := by fun_prop
  exact (hG.mul ((h1.pow 2).cexp)).div h1 fun y => add_mul_I_sub_ne_zero x y s ha

theorem main : JacquetFunctionals.St_hint → LineIntegralHolomorphicInParameter := by
  intro hint F x C c R hcont hdiff hbd
  refine ⟨fun s hs z₀ hz₀ => ?_, fun z hz => ⟨fun s₀ hs₀ => ?_, fun δ hδ => ?_⟩⟩
  · have ha : x - s.re ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
    have hε : 0 < R - ‖z₀‖ := by have := mem_ball_zero_iff.mp hz₀; linarith
    have hsub : ∀ z ∈ Metric.ball z₀ (R - ‖z₀‖), z ∈ Metric.ball (0 : ℂ) R := by
      intro z hz
      rw [mem_ball_zero_iff]
      have h1 : ‖z - z₀‖ < R - ‖z₀‖ := by simpa [dist_eq_norm] using hz
      have h2 : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by simpa using norm_add_le (z - z₀) z₀
      linarith
    refine (hint ℝ volume (fun y z => F z ((x : ℂ) + y * I) * Complex.exp (((x : ℂ) + y * I - s) ^ 2) / ((x : ℂ) + y * I - s))
      (fun y => |C| * Real.exp (c * |s.im|) * Real.exp ((x - s.re) ^ 2) / |x - s.re| * Real.exp (|c| * |y - s.im| - 1 * (y - s.im) ^ 2)) z₀ _ hε
      ((integrable_exp_mul_abs_sub_mul_sq |c| 1 s.im one_pos).const_mul _) (fun z hz => (continuous_mul_gaussianCauchyKernel x s ha _ (hcont z (hsub z hz))).aestronglyMeasurable)
      (fun y => (((hdiff y).mono hsub).mul_const _).div_const _) (fun y z hz => kb _ C c x y s ha (hbd z (hsub z hz) y))).differentiableWithinAt
  · have hs₀' : s₀.re ≠ x := hs₀
    have ha₀ : x - s₀.re ≠ 0 := sub_ne_zero.mpr (Ne.symm hs₀')
    set ε : ℝ := |x - s₀.re| / 2 with hεd
    have hε : 0 < ε := by have := abs_pos.mpr ha₀; positivity
    have hnear : ∀ s ∈ Metric.ball s₀ ε, |s.re - s₀.re| < ε ∧ |s.im - s₀.im| < ε := by
      intro s hs
      have h1 : ‖s - s₀‖ < ε := by simpa [dist_eq_norm] using hs
      exact ⟨lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (s - s₀)) h1, lt_of_le_of_lt (by simpa using Complex.abs_im_le_norm (s - s₀)) h1⟩
    have hlow : ∀ s ∈ Metric.ball s₀ ε, ε ≤ |x - s.re| ∧ |x - s.re| ≤ |x - s₀.re| + ε := by
      intro s hs
      have h1 := (hnear s hs).1
      have e : x - s.re = (x - s₀.re) - (s.re - s₀.re) := by ring
      constructor
      · have := abs_sub_abs_le_abs_sub (x - s₀.re) (s.re - s₀.re)
        rw [← e] at this
        have h2 : |x - s₀.re| = 2 * ε := by rw [hεd]; ring
        linarith
      · rw [e]; exact le_trans (abs_sub _ _) (by linarith)
    have hane : ∀ s ∈ Metric.ball s₀ ε, x - s.re ≠ 0 := fun s hs => abs_pos.mp (lt_of_lt_of_le hε (hlow s hs).1)
    refine (hint ℝ volume (fun y s => F z ((x : ℂ) + y * I) * Complex.exp (((x : ℂ) + y * I - s) ^ 2) / ((x : ℂ) + y * I - s))
      (fun y => |C| * Real.exp (|c| * (|s₀.im| + ε)) * Real.exp ((|x - s₀.re| + ε) ^ 2) / ε * Real.exp (|c| * ε + ε ^ 2) * Real.exp (|c| * |y - s₀.im| - 1 / 2 * (y - s₀.im) ^ 2)) s₀ ε hε
      ((integrable_exp_mul_abs_sub_mul_sq |c| (1 / 2) s₀.im (by norm_num)).const_mul _) (fun s hs => (continuous_mul_gaussianCauchyKernel x s (hane s hs) _ (hcont z hz)).aestronglyMeasurable) (fun y => ?_) (fun y s hs => ?_)).differentiableWithinAt
    · intro s hs
      have hd : DifferentiableAt ℂ (fun s : ℂ => (x : ℂ) + y * I - s) s := by fun_prop
      exact (((hd.pow 2).cexp.const_mul _).div hd (add_mul_I_sub_ne_zero x y s (hane s hs))).differentiableWithinAt
    · refine le_trans (kb _ C c x y s (hane s hs) (hbd z hz y)) ?_
      obtain ⟨l1, l2⟩ := hlow s hs
      obtain ⟨-, n2⟩ := hnear s hs
      have q1 : Real.exp (c * |s.im|) ≤ Real.exp (|c| * (|s₀.im| + ε)) := by
        apply Real.exp_le_exp.mpr
        have h1 : |s.im| ≤ |s₀.im| + ε := by
          have := abs_add_le s₀.im (s.im - s₀.im); simp at this; linarith
        calc c * |s.im| ≤ |c| * |s.im| := by gcongr; exact le_abs_self c
          _ ≤ _ := by gcongr
      have q2 : Real.exp ((x - s.re) ^ 2) ≤ Real.exp ((|x - s₀.re| + ε) ^ 2) := by
        apply Real.exp_le_exp.mpr
        rw [← sq_abs (x - s.re)]
        exact pow_le_pow_left₀ (abs_nonneg _) l2 2
      have q3 : Real.exp (|c| * |y - s.im| - 1 * (y - s.im) ^ 2) ≤ Real.exp (|c| * ε + ε ^ 2) * Real.exp (|c| * |y - s₀.im| - 1 / 2 * (y - s₀.im) ^ 2) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h1 : |y - s.im| ≤ |y - s₀.im| + ε := by
          have e : y - s.im = (y - s₀.im) - (s.im - s₀.im) := by ring
          rw [e]; exact le_trans (abs_sub _ _) (by linarith)
        have h2 : (s.im - s₀.im) ^ 2 ≤ ε ^ 2 := by
          rw [← sq_abs (s.im - s₀.im)]; exact pow_le_pow_left₀ (abs_nonneg _) n2.le 2
        have h3 : |c| * |y - s.im| ≤ |c| * (|y - s₀.im| + ε) := by gcongr
        nlinarith [sq_nonneg ((y - s.im) - (s.im - s₀.im))]
      calc |C| * Real.exp (c * |s.im|) * Real.exp ((x - s.re) ^ 2) / |x - s.re| * Real.exp (|c| * |y - s.im| - 1 * (y - s.im) ^ 2)
          ≤ |C| * Real.exp (|c| * (|s₀.im| + ε)) * Real.exp ((|x - s₀.re| + ε) ^ 2) / ε * (Real.exp (|c| * ε + ε ^ 2) * Real.exp (|c| * |y - s₀.im| - 1 / 2 * (y - s₀.im) ^ 2)) := by
            gcongr
        _ = _ := by ring
  · refine ⟨|C| * Real.exp (δ⁻¹ ^ 2) / δ * ∫ u : ℝ, Real.exp (|c| * |u| - 1 * u ^ 2), fun s h1 h2 => ?_⟩
    have e0 : |x - s.re| = |s.re - x| := abs_sub_comm _ _
    have ha : x - s.re ≠ 0 := abs_pos.mp (by rw [e0]; linarith)
    have hJ0 : 0 ≤ ∫ u : ℝ, Real.exp (|c| * |u| - 1 * u ^ 2) := integral_nonneg fun u => (Real.exp_pos _).le
    have hb := norm_integral_le_of_norm_le ((integrable_exp_mul_abs_sub_mul_sq |c| 1 s.im one_pos).const_mul (|C| * Real.exp (c * |s.im|) * Real.exp ((x - s.re) ^ 2) / |x - s.re|))
      (Filter.Eventually.of_forall fun y => kb _ C c x y s ha (hbd z hz y))
    unfold ArchimedeanRankinSelberg.GaussianCauchyIntegral
    refine le_trans hb ?_
    rw [integral_const_mul, integral_sub_right_eq_self (fun u : ℝ => Real.exp (|c| * |u| - 1 * u ^ 2)) s.im]
    have q2 : Real.exp ((x - s.re) ^ 2) ≤ Real.exp (δ⁻¹ ^ 2) := by
      apply Real.exp_le_exp.mpr
      rw [← sq_abs (x - s.re), e0]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    calc |C| * Real.exp (c * |s.im|) * Real.exp ((x - s.re) ^ 2) / |x - s.re| * ∫ u : ℝ, Real.exp (|c| * |u| - 1 * u ^ 2)
        ≤ |C| * Real.exp (c * |s.im|) * Real.exp (δ⁻¹ ^ 2) / δ * ∫ u : ℝ, Real.exp (|c| * |u| - 1 * u ^ 2) := by
          rw [e0]; gcongr
      _ = _ := by ring

end GeneralLinearForms.Proofs₂.GaussianCauchyHolomorphy
