import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.ClassPreservation.SatakeParameters
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliEigenvalues.KernelExchange
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.ConvolutionOperators.CommutationFinitePlaces

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.AdmissibilityAveraging
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.Proofs₂.SmoothVectorIntegrals (cw IGc_iff_integrable_cw)
open GeneralLinearForms.Proofs₂.SmoothVectorInvariantSpace (cont_uni)
open GeneralLinearForms.Proofs₂.RealClassPreservation

theorem main : AdelicAnalysis.St_cmp → AdelicAnalysis.St_avg → BumpOperatorPreservesCuspidalSpace := by
  intro hcmp hav k _ _ _ _ 𝕜 _ _ _ μ ι _ A n M u i β hμ _ hβ φ hφ
  have hcm := hcmp k n
  have hF : FiniteAndInfiniteElementsCommute := GeneralLinearForms.Proofs₂.ConvolutionCommutationFinitePlaces.main hcmp
  have hIG : IGc μ (fun x : GL (Fin n) 𝕜 => (β x.val : ℂ)) := by
    have h := GeneralLinearForms.Proofs₂.RealCapelliEigenvalues.integrableGL_compactSupport_mul μ (fun x => (β x : ℂ)) hβ.1 (fun _ => 1) continuous_const
    simpa using h
  have hI := (IGc_iff_integrable_cw μ _).1 hIG
  have hC : ∀ g, ‖φ g‖ ≤ ‖φ‖ := φ.norm_coe_le_norm
  have hc : Continuous (φ : G k n → ℂ) := φ.continuous
  obtain ⟨hCu, hL, hz⟩ := hφ
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ (J_cont hcm hI hc hC) _ (J_bd hcm hI hc hC), ⟨⟨fun γ g hγ => ?_, fun j h1 h2 g => ?_⟩, fun y g hy => ?_, fun x g => ?_⟩, rfl⟩
  · have := left μ A i (fun x : GL (Fin n) 𝕜 => (β x.val : ℂ)) φ (rat γ) 1 (fun g => by rw [hCu.1 γ g hγ, one_mul]) g
    rwa [one_mul] at this
  · exact J_avg hcm hI hc hC (hav k _) uni cont_uni g (hCu.2 j h1 h2)
  · have h1 : glInfiniteComponent y = 1 := Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 hy.1))
    show cJ μ A i _ φ (g * y) = cJ μ A i _ φ g
    rw [right μ A i _ hF φ y h1, placeConvolution_eq_integral_groupMeasure]
    simp only [hL y _ hy]
  · exact left μ A i _ φ _ _ (hz x) g

end GeneralLinearForms.Proofs₂.AdmissibilityAveraging
