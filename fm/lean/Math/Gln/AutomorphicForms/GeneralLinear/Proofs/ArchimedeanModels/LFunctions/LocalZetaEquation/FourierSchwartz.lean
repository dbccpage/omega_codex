import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.CapelliZetaIntegrals
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.SchwartzIntegrability
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.FourierAnalysis.MatrixTransform
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Gaussians.SchwartzProperty
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Characters.RealOrComplex

open Filter Complex Matrix MeasureTheory Set SchwartzMap
open scoped Classical ComplexConjugate ENNReal Topology Nat

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalZetaEquation
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels GeneralLinearForms.ConverseTheoremPreliminaries

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem gpos (μ : Measure 𝕜) [μ.IsAddHaarMeasure] :
    0 < ∫ x : 𝕜, Real.exp (-Real.pi * dd 𝕜 * ‖x‖ ^ 2) ∂μ := by
  have : FiniteDimensional ℝ 𝕜 := FiniteDimensional.rclike_to_real
  obtain ⟨Φ, hΦ⟩ := GeneralLinearForms.Proofs₂.GaussianTemperateGrowth.main GeneralLinearForms.Proofs₂.RealOrComplexCharacters.main 𝕜 0
  have h1 : Integrable Φ μ := Φ.integrable
  have h2 : Integrable (fun x : 𝕜 => Real.exp (-Real.pi * dd 𝕜 * ‖x‖ ^ 2)) μ := by
    refine h1.re.congr (Filter.Eventually.of_forall fun x => ?_)
    have hw : wt 𝕜 0 = 0 := by simp [wt]
    simp only [hΦ x, gau, hw, pow_zero, one_mul]
    exact Complex.ofReal_re _
  exact integral_exp_pos h2

theorem fmS (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (Ψ : 𝓢(Mx n 𝕜, ℂ)) :
    ∃ Ψ' : 𝓢(Mx n 𝕜, ℂ), ∀ y, Ψ' y = MatrixFourierTransform₂ μ Ψ y := by
  have hc := gpos μ
  set c := ∫ x : 𝕜, Real.exp (-Real.pi * dd 𝕜 * ‖x‖ ^ 2) ∂μ with hcd
  have hH : (ENNReal.ofReal c⁻¹ • μ).IsAddHaarMeasure :=
    Measure.IsAddHaarMeasure.smul μ (by simpa using hc) ENNReal.ofReal_ne_top
  have hSD : IsSelfDualMeasure (ENNReal.ofReal c⁻¹ • μ) := by
    refine ⟨hH, ?_⟩
    rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr hc).le, ← hcd, smul_eq_mul,
      inv_mul_cancel₀ hc.ne']
  obtain ⟨Ψ', hΨ', -⟩ := GeneralLinearForms.Proofs₂.MatrixFourierTransform₃.core (ENNReal.ofReal c⁻¹ • μ) hSD Ψ
  have a1 := GeneralLinearForms.Proofs₂.HaarGroupIntegrability.haar (n := n) μ
  have a2 := GeneralLinearForms.Proofs₂.HaarGroupIntegrability.haar (n := n) (ENNReal.ofReal c⁻¹ • μ)
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  obtain ⟨k, hk⟩ : ∃ k : NNReal, muM μ n n = k • muM (ENNReal.ofReal c⁻¹ • μ) n n :=
    ⟨_, Measure.isAddLeftInvariant_eq_smul _ _⟩
  refine ⟨((k : ℝ) : ℂ) • Ψ', fun y => ?_⟩
  unfold MatrixFourierTransform₂
  rw [hk, integral_smul_nnreal_measure, ← hΨ' y, NNReal.smul_def, Complex.real_smul]
  rfl

end GeneralLinearForms.Proofs₂.LocalZetaEquation
