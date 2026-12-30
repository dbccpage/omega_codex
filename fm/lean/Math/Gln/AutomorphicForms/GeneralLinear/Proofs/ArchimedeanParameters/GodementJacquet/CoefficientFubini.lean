import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.GodementJacquet.EmbeddingContinuity
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.IwasawaDecomposition.DeterminantDensity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.GodementJacquetCoefficients
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ArchimedeanParameters

variable {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {n : ℕ} (μ : Measure 𝕜) [SigmaFinite μ]

theorem continuous_modulus₄ : Continuous (md : 𝕜 → ℝ) := by unfold md; exact continuous_norm.pow _

instance (a b : ℕ) : SigmaFinite (muM μ a b) := by unfold muM; infer_instance

theorem group_integral_mul_const (F : GL (Fin n) 𝕜 → ℂ) (c : ℂ) : GeneralLinearIntegral μ (fun x => F x * c) = GeneralLinearIntegral μ F * c := by
  unfold GeneralLinearIntegral
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  beta_reduce
  by_cases h : IsUnit (of X)
  · simp only [ex0, dif_pos h]; ring
  · simp only [ex0, dif_neg h]; ring

theorem fubini_bounded_coefficient {X : Type} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X] (lam : Measure X) [IsFiniteMeasure lam]
    (φ : GL (Fin n) 𝕜 → ℂ) (hφc : Continuous φ) (hφ : IGc μ φ) (V : X × GL (Fin n) 𝕜 → ℂ) (hV : Continuous V) (C : ℝ) (hC : ∀ p, ‖V p‖ ≤ C) :
    GeneralLinearIntegral μ (fun x => φ x * ∫ h, V (h, x) ∂lam) = ∫ h, GeneralLinearIntegral μ (fun x => φ x * V (h, x)) ∂lam := by
  set J : X × Mx n 𝕜 → ℂ := fun p => ex0 (fun u => φ u * V (p.1, u)) p.2 / md (of p.2).det ^ n with hJ
  have hJm : Measurable J := by
    refine (GeneralLinearForms.GodementJacquet.PairingZetaIntegralFubini.measurable_extendByZero_param (fun q : X × GL (Fin n) 𝕜 => φ q.2 * V q) ((hφc.comp continuous_snd).mul hV)).div ?_
    exact ((Complex.continuous_ofReal.comp (continuous_modulus₄.comp (GeneralLinearForms.GodementJacquet.MatrixIwasawaIntegration.cont_det.comp continuous_snd))).pow n).measurable
  have hJi : Integrable J (lam.prod (muM μ n n)) := by
    have hb : Integrable (fun p : X × Mx n 𝕜 => C * ‖ex0 φ p.2 / md (of p.2).det ^ n‖) (lam.prod (muM μ n n)) :=
      ((show Integrable (fun x : Mx n 𝕜 => ex0 φ x / md (of x).det ^ n) (muM μ n n) from hφ).norm.const_mul C).comp_snd lam
    refine hb.mono' hJm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [hJ]; beta_reduce
    by_cases h : IsUnit (of p.2)
    · simp only [ex0, dif_pos h, norm_div, norm_mul]
      rw [show ∀ a b c : ℝ, a * b / c = b * (a / c) from fun a b c => by ring]
      exact mul_le_mul_of_nonneg_right (hC _) (by positivity)
    · simp only [ex0, dif_neg h, zero_div, norm_zero, mul_zero, le_refl]
  have e1 : GeneralLinearIntegral μ (fun x => φ x * ∫ h, V (h, x) ∂lam) = ∫ Y, ∫ h, J (h, Y) ∂lam ∂muM μ n n := by
    unfold GeneralLinearIntegral
    refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
    rw [hJ]; beta_reduce
    by_cases h : IsUnit (of Y)
    · simp only [ex0, dif_pos h]
      rw [integral_div]
      congr 1
      exact (integral_const_mul _ _).symm
    · simp only [ex0, dif_neg h, zero_div, integral_zero]
  rw [e1, integral_integral_swap (f := fun Y h => J (h, Y)) hJi.swap]
  rfl
end GeneralLinearForms.Proofs₂.GodementJacquetCoefficients
