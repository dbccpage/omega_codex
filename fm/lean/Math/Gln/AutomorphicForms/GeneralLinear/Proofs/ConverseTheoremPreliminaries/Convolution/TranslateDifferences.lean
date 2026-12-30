import Gln.AutomorphicForms.GeneralLinear.ConverseTheoremPreliminaries.CuspFormCompleteness
import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.SiegelSetDecay

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementConvolutionBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ}

theorem convolution_mul_eq_integral_translate (α : G k m → ℝ) (F : G k m → ℂ) (h z : G k m) :
    cv α F (h * z) = ∫ y, (α (z⁻¹ * y) : ℂ) * F (h * y) ∂Measure.haar := by
  rw [← integral_mul_left_eq_self (fun y => (α (z⁻¹ * y) : ℂ) * F (h * y)) z]
  simp only [cv, inv_mul_cancel_left, mul_assoc]

theorem int_term {α : G k m → ℝ} (ca : Continuous α) (sa : HasCompactSupport α) {F : G k m → ℂ} (cF : Continuous F) (h z : G k m) :
    Integrable (fun y => (α (z⁻¹ * y) : ℂ) * F (h * y)) Measure.haar := by
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · exact (continuous_ofReal.comp' (ca.comp' (continuous_const_mul _))).mul (cF.comp' (continuous_const_mul _))
  · have : HasCompactSupport fun y => (α (z⁻¹ * y) : ℂ) :=
      (sa.comp_homeomorph (Homeomorph.mulLeft z⁻¹)).comp_left (g := fun r : ℝ => (r : ℂ)) ofReal_zero
    exact this.mul_right

theorem sum_eq {α : G k m → ℝ} (ca : Continuous α) (sa : HasCompactSupport α) {F : G k m → ℂ} (cF : Continuous F) (h z : G k m) (P : ℕ) :
    ∑ j ∈ Finset.range (P + 1), (-1) ^ j * (P.choose j : ℂ) * cv α F (h * z ^ j) =
      ∫ y, ((∑ j ∈ Finset.range (P + 1), (-1) ^ j * (P.choose j : ℝ) * α ((z ^ j)⁻¹ * y) : ℝ) : ℂ) * F (h * y) ∂Measure.haar := by
  simp only [convolution_mul_eq_integral_translate, ← integral_const_mul]
  rw [← integral_finsetSum _ fun j _ => (int_term ca sa cF h (z ^ j)).const_mul _]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp only [ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast; ring

theorem core {α : G k m → ℝ} (ca : Continuous α) (sa : HasCompactSupport α) {F : G k m → ℂ} (cF : Continuous F) {K W : Set (G k m)}
    (cK : IsCompact K) (cW : IsCompact W) (t κ z : G k m) (hκ : κ ∈ K) (P : ℕ) (hz : ∀ j ≤ P, z ^ j ∈ W) {c : ℝ}
    (hc : ∀ y, |∑ j ∈ Finset.range (P + 1), (-1) ^ j * (P.choose j : ℝ) * α ((z ^ j)⁻¹ * y)| ≤ c) :
    ‖∑ j ∈ Finset.range (P + 1), (-1) ^ j * (P.choose j : ℂ) * cv α F (t * κ * z ^ j)‖ₑ ≤
      ENNReal.ofReal c * ∫⁻ y in K * (W * tsupport α), ‖F (t * y)‖ₑ ∂Measure.haar := by
  rw [sum_eq ca sa cF]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have mK : MeasurableSet (K * (W * tsupport α)) := (cK.mul (cW.mul sa)).isClosed.measurableSet
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator mK,
    ← lintegral_mul_left_eq_self ((K * (W * tsupport α)).indicator fun a => ENNReal.ofReal c * ‖F (t * a)‖ₑ) κ]
  refine lintegral_mono fun y => ?_
  dsimp only
  by_cases hy : y ∈ W * tsupport α
  · rw [Set.indicator_of_mem (Set.mul_mem_mul hκ hy), enorm_mul, mul_assoc]
    refine mul_le_mul_left ?_ _
    rw [← ofReal_norm_eq_enorm, Complex.norm_real, Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (hc y)
  · have : ∀ j ∈ Finset.range (P + 1), (-1) ^ j * (P.choose j : ℝ) * α ((z ^ j)⁻¹ * y) = 0 := fun j hj => by
      rw [mul_eq_zero]; right
      by_contra e
      exact hy ⟨z ^ j, hz j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)), _, subset_tsupport _ e, mul_inv_cancel_left _ _⟩
    rw [Finset.sum_eq_zero this]; simp

end GeneralLinearForms.Proofs₂.GodementConvolutionBound
