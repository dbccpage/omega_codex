import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.CauchyIntegral.GaussianLineIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.Kernels.CauchyKernelBounds

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.CauchyIntegralFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

open Set GeneralLinearForms.Proofs₂.GaussianCauchyHolomorphy

section
variable (F : ℂ → ℂ) (a b C c : ℝ) (hab : a < b) (hF : DifferentiableOn ℂ F {s | a - 1 < s.re ∧ s.re < b + 1})
  (hb : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖F s‖ ≤ C * Real.exp (c * |s.im|)) (s : ℂ) (hs1 : a < s.re) (hs2 : s.re < b)

def GG' (F : ℂ → ℂ) (s w : ℂ) : ℂ := Complex.exp ((w - s) ^ 2) * dslope F s w

theorem isOpen_enlarged_vertical_strip : IsOpen {s : ℂ | a - 1 < s.re ∧ s.re < b + 1} :=
  (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)

include hF hs1 hs2 in
theorem Gd : DifferentiableOn ℂ (GG' F s) {s | a - 1 < s.re ∧ s.re < b + 1} := by
  have hsU : s ∈ {s : ℂ | a - 1 < s.re ∧ s.re < b + 1} := ⟨by linarith, by linarith⟩
  have h1 : DifferentiableOn ℂ (dslope F s) {s | a - 1 < s.re ∧ s.re < b + 1} := (differentiableOn_dslope ((isOpen_enlarged_vertical_strip a b).mem_nhds hsU)).mpr hF
  have h2 : Differentiable ℂ fun w : ℂ => Complex.exp ((w - s) ^ 2) := by fun_prop
  exact h2.differentiableOn.mul h1

theorem Gne (w : ℂ) (hw : w ≠ s) : GG' F s w = (F w - F s) * Complex.exp ((w - s) ^ 2) / (w - s) := by
  unfold GG'
  rw [dslope_of_ne _ hw, slope_def_field]; ring

include hb hs1 hs2 in
theorem norm_sub_le_exp_on_vertical_line (x y : ℝ) (hx1 : a ≤ x) (hx2 : x ≤ b) : ‖F ((x : ℂ) + y * I) - F s‖ ≤ (|C| + ‖F s‖) * Real.exp (|c| * |y|) := by
  have h1 := hb ((x : ℂ) + y * I) (by simpa using hx1) (by simpa using hx2)
  have e : ((x : ℂ) + y * I).im = y := by simp
  rw [e] at h1
  have h2 : (1 : ℝ) ≤ Real.exp (|c| * |y|) := Real.one_le_exp (by positivity)
  have h3 : C * Real.exp (c * |y|) ≤ |C| * Real.exp (|c| * |y|) := by
    have : c * |y| ≤ |c| * |y| := by gcongr; exact le_abs_self c
    calc C * Real.exp (c * |y|) ≤ |C| * Real.exp (c * |y|) := by gcongr; exact le_abs_self C
      _ ≤ _ := by gcongr
  calc _ ≤ ‖F ((x : ℂ) + y * I)‖ + ‖F s‖ := norm_sub_le _ _
    _ ≤ |C| * Real.exp (|c| * |y|) + ‖F s‖ * Real.exp (|c| * |y|) := by nlinarith [norm_nonneg (F s)]
    _ = _ := by ring

include hF in
theorem continuous_on_vertical_line (x : ℝ) (hx1 : a ≤ x) (hx2 : x ≤ b) : Continuous fun y : ℝ => F ((x : ℂ) + y * I) := by
  refine hF.continuousOn.comp_continuous (by fun_prop) fun y => ?_
  constructor <;> simp <;> linarith

include hF hb hs1 hs2 in
theorem integrable_gaussian_cauchy_kernel (x : ℝ) (hx1 : a ≤ x) (hx2 : x ≤ b) (hx : x - s.re ≠ 0) :
    Integrable (fun y : ℝ => (F ((x : ℂ) + y * I) - F s) * Complex.exp (((x : ℂ) + y * I - s) ^ 2) / ((x : ℂ) + y * I - s)) ∧
    Integrable (fun y : ℝ => Complex.exp (((x : ℂ) + y * I - s) ^ 2) / ((x : ℂ) + y * I - s)) := by
  have h1 : Continuous fun y : ℝ => (x : ℂ) + y * I - s := by fun_prop
  constructor
  · refine Integrable.mono' ((integrable_exp_mul_abs_sub_mul_sq |(|c|)| 1 s.im one_pos).const_mul _) ?_ (Filter.Eventually.of_forall fun y => kb _ (|C| + ‖F s‖) |c| x y s hx (norm_sub_le_exp_on_vertical_line F a b C c hb s hs1 hs2 x y hx1 hx2))
    exact ((((continuous_on_vertical_line F a b hF x hx1 hx2).sub continuous_const).mul ((h1.pow 2).cexp)).div h1 fun y => add_mul_I_sub_ne_zero x y s hx).aestronglyMeasurable
  · have hk : ∀ y : ℝ, ‖(1 : ℂ)‖ ≤ 1 * Real.exp (0 * |y|) := fun y => by simp
    refine Integrable.mono' ((integrable_exp_mul_abs_sub_mul_sq |(0 : ℝ)| 1 s.im one_pos).const_mul _) ?_ (Filter.Eventually.of_forall fun y => by
      have := kb 1 1 0 x y s hx (hk y)
      rwa [one_mul] at this)
    exact (((h1.pow 2).cexp).div h1 fun y => add_mul_I_sub_ne_zero x y s hx).aestronglyMeasurable

theorem integral_gaussianCauchy_shift (x : ℝ) : ∫ y : ℝ, Complex.exp (((x : ℂ) + y * I - s) ^ 2) / ((x : ℂ) + y * I - s) = ∫ y : ℝ, Complex.exp ((((x - s.re : ℝ) : ℂ) + y * I) ^ 2) / (((x - s.re : ℝ) : ℂ) + y * I) := by
  rw [← integral_sub_right_eq_self (fun y : ℝ => Complex.exp ((((x - s.re : ℝ) : ℂ) + y * I) ^ 2) / (((x - s.re : ℝ) : ℂ) + y * I)) s.im]
  congr 1; funext y
  have e : (x : ℂ) + y * I - s = ((x - s.re : ℝ) : ℂ) + ((y - s.im : ℝ) : ℂ) * I := by
    conv_lhs => rw [← Complex.re_add_im s]
    push_cast; ring
  rw [e]
end

end GeneralLinearForms.Proofs₂.CauchyIntegralFormula
