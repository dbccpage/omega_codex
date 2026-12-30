import Gln.ArtinConjecture.GaloisFields.LFunctions.ExceptionalZero.GrowthBound
set_option autoImplicit false
open NumberField Complex Filter Topology Metric
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.a4e
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places

theorem isEntireRankinSelbergExtension_unique {B : Base} (W : TowerWithFamilies B) (π π' : B.Form) (g₁ g₂ : ℂ → ℂ)
    (h₁ : ArtinGalois.AsaiFamilyMasses.IsEntireRankinSelbergExtension W π π' g₁) (h₂ : ArtinGalois.AsaiFamilyMasses.IsEntireRankinSelbergExtension W π π' g₂) : g₁ = g₂ := by
  refine AnalyticOnNhd.eq_of_eventuallyEq (fun x _ => h₁.1.analyticAt x) (fun x _ => h₂.1.analyticAt x)
    (z₀ := (1 : ℂ)) ?_
  have : {w : ℂ | 0 < w.re} ∈ 𝓝 (1 : ℂ) := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  filter_upwards [this] with w hw
  rw [h₁.2 w hw, h₂.2 w hw]

theorem rpow_unif (b Q C : ℝ) (hb : 1 ≤ b) (hbQ : b ≤ Q) : b ^ C ≤ Q ^ (max C 0) := by
  rcases le_or_gt 0 C with hC | hC
  · rw [max_eq_left hC]
    exact Real.rpow_le_rpow (by linarith) hbQ hC
  · rw [max_eq_right hC.le, Real.rpow_zero]
    exact Real.rpow_le_one_of_one_le_of_nonpos hb hC.le

theorem log_three (y : ℝ) : Real.log (3 + 2 * Real.exp y) ≤ Real.log 5 + |y| := by
  rw [← Real.log_exp |y|, ← Real.log_mul (by norm_num) (Real.exp_pos _).ne']
  apply Real.log_le_log (by positivity)
  have h1 : Real.exp y ≤ Real.exp |y| := Real.exp_le_exp.2 (le_abs_self y)
  have h2 : 1 ≤ Real.exp |y| := Real.one_le_exp (abs_nonneg y)
  nlinarith

theorem deriv_transfer (F g : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U) (z : ℂ) (hz : z ∈ U) (pole : Prop) [Decidable pole]
    (hF : ∀ w ∈ U, F w = if pole then g w / (w + 1) else g w) (h1 : ∀ w ∈ U, w + 1 ≠ 0)
    (hg : DifferentiableAt ℂ g z) (h0 : g z = 0) (hd : deriv g z ≠ 0) : deriv F z ≠ 0 := by
  have hev : F =ᶠ[𝓝 z] fun w => if pole then g w / (w + 1) else g w := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact hF w hw
  rw [hev.deriv_eq]
  by_cases hp : pole
  · simp only [hp, if_true]
    have hd2 := hg.hasDerivAt.div ((hasDerivAt_id z).add_const 1) (h1 z hz)
    show deriv (g / fun x => id x + 1) z ≠ 0
    rw [hd2.deriv, h0]
    simp only [id, zero_mul, sub_zero, mul_one]
    exact div_ne_zero (mul_ne_zero hd (h1 z hz)) (pow_ne_zero 2 (h1 z hz))
  · simp only [hp, if_false]
    exact hd
end ArtinGaloisProofs.a4e
