import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Continuation

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.GaussianCauchyHolomorphy
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

theorem gb (κ β : ℝ) (hβ : 0 < β) : Integrable fun u : ℝ => Real.exp (κ * |u| - β * u ^ 2) := by
  have h0 := (integrable_exp_neg_mul_sq (b := β / 2) (by positivity)).const_mul (Real.exp (κ ^ 2 / (2 * β)))
  refine Integrable.mono' h0 (by fun_prop) (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have e : β / 2 * u ^ 2 + κ ^ 2 / (2 * β) - κ * |u| = (β * |u| - κ) ^ 2 / (2 * β) := by
    rw [← sq_abs u]; field_simp; ring
  have : 0 ≤ (β * |u| - κ) ^ 2 / (2 * β) := by positivity
  linarith

theorem integrable_exp_mul_abs_sub_mul_sq (κ β τ : ℝ) (hβ : 0 < β) : Integrable fun y : ℝ => Real.exp (κ * |y - τ| - β * (y - τ) ^ 2) :=
  (gb κ β hβ).comp_sub_right τ

theorem nk (x y : ℝ) (s : ℂ) : ‖Complex.exp (((x : ℂ) + y * I - s) ^ 2)‖ = Real.exp ((x - s.re) ^ 2 - (y - s.im) ^ 2) := by
  rw [Complex.norm_exp, sq, Complex.mul_re]
  congr 1
  simp; ring

theorem nw (x y : ℝ) (s : ℂ) : |x - s.re| ≤ ‖(x : ℂ) + y * I - s‖ := by
  have := Complex.abs_re_le_norm ((x : ℂ) + y * I - s)
  simpa using this

theorem cab (c y τ : ℝ) : c * |y| ≤ c * |τ| + |c| * |y - τ| := by
  rcases le_or_gt 0 c with h | h
  · rw [abs_of_nonneg h]
    have : |y| ≤ |τ| + |y - τ| := by
      have := abs_add_le τ (y - τ); simpa using this
    nlinarith
  · rw [abs_of_neg h]
    have : |τ| ≤ |y| + |y - τ| := by
      have := abs_sub_abs_le_abs_sub τ y
      rw [abs_sub_comm τ y] at this; linarith
    nlinarith

theorem kb (v : ℂ) (C c x y : ℝ) (s : ℂ) (ha : x - s.re ≠ 0) (hv : ‖v‖ ≤ C * Real.exp (c * |y|)) :
    ‖v * Complex.exp (((x : ℂ) + y * I - s) ^ 2) / ((x : ℂ) + y * I - s)‖ ≤
      |C| * Real.exp (c * |s.im|) * Real.exp ((x - s.re) ^ 2) / |x - s.re| * Real.exp (|c| * |y - s.im| - 1 * (y - s.im) ^ 2) := by
  have ha' : 0 < |x - s.re| := abs_pos.mpr ha
  rw [norm_div, norm_mul, nk]
  have h1 : ‖v‖ ≤ |C| * (Real.exp (c * |s.im|) * Real.exp (|c| * |y - s.im|)) := by
    refine le_trans hv ?_
    rw [← Real.exp_add]
    calc C * Real.exp (c * |y|) ≤ |C| * Real.exp (c * |y|) := by gcongr; exact le_abs_self C
      _ ≤ _ := by gcongr; exact cab c y s.im
  calc ‖v‖ * Real.exp ((x - s.re) ^ 2 - (y - s.im) ^ 2) / ‖(x : ℂ) + y * I - s‖
      ≤ |C| * (Real.exp (c * |s.im|) * Real.exp (|c| * |y - s.im|)) * Real.exp ((x - s.re) ^ 2 - (y - s.im) ^ 2) / |x - s.re| := by
        gcongr
        exact nw x y s
    _ = _ := by rw [Real.exp_sub, Real.exp_sub]; field_simp

theorem add_mul_I_sub_ne_zero (x y : ℝ) (s : ℂ) (ha : x - s.re ≠ 0) : (x : ℂ) + y * I - s ≠ 0 := by
  intro h
  have := nw x y s
  rw [h, norm_zero] at this
  exact ha (abs_nonpos_iff.mp this)

end GeneralLinearForms.Proofs₂.GaussianCauchyHolomorphy
