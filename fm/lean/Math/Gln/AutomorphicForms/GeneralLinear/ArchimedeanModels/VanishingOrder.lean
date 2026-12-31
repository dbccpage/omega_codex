import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.NoPole

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

def MellinVanishingOrderOfNoPole : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (l : ℕ) (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)) (𝒱 : Submodule ℂ X) (𝔑 : ℕ → X → ℝ → Prop) (ℓ : X →ₗ[ℂ] ℂ) (z : ℂ) p p' kL kR σ₀ H, IsSelfDualMeasure μ → 0 < l → WhittakerFunctionalSetting μ R 𝒱 𝔑 ℓ z p p' kL kR → IsEntireMellinContinuation μ R 𝒱 𝔑 ℓ z p p' σ₀ H → (∀ s₁, ¬ TPo (H 0) (fun s => ReciprocalGammaProduct 𝕜 l p p' (0, s)) s₁) →
  ∀ s₀ m, Van (fun s => UnitsMellinTransform μ kL (0, s)) s₀ (m + 1) → iteratedDeriv m (fun s => UnitsMellinTransform μ kR (0, s)) s₀ = 0

end GeneralLinearForms.ArchimedeanModels
