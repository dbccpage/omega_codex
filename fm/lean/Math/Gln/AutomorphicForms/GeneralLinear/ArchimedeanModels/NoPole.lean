import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.ConvolvedWhittakerFunctions

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

def NoPoleOnRightHalfPlane : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (l : ℕ) (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)) (𝒱 : Submodule ℂ X) (𝔑 : ℕ → X → ℝ → Prop) (ℓ : X →ₗ[ℂ] ℂ) (z : ℂ) p p' σ₀ H, IsEntireMellinContinuation μ R 𝒱 𝔑 ℓ z p p' σ₀ H → ∀ (i : ℤ) (s : ℂ), σ₀ < s.re → ¬ TPo (H i) (fun s => ReciprocalGammaProduct 𝕜 l p p' (i, s)) s

end GeneralLinearForms.ArchimedeanModels
