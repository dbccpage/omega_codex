import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.ConvolvedWhittakerFunctions

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

open GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions

def WhittakerMellinAbsoluteBound : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (l : ℕ) (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (R : GL (Fin (1 + l)) 𝕜 →* (X →L[ℂ] X)) (𝒱 : Submodule ℂ X) (𝔑 : ℕ → X → ℝ → Prop) (ℓ : X →ₗ[ℂ] ℂ) (z : ℂ) p p' kL kR, μ.IsAddHaarMeasure → 0 < l → WhittakerFunctionalSetting μ R 𝒱 𝔑 ℓ z p p' kL kR →
  ∃ σ₀ : ℝ, ∀ a b : ℝ, σ₀ < a → ∃ (N : ℕ) (C : ℝ), ∀ v ∈ 𝒱, ∀ B, 𝔑 N v B → ∀ σ : ℝ, a ≤ σ → σ ≤ b → IUc μ (fun t => ((‖TwistedWhittakerCoefficient R ℓ z v (a1 t)‖ * md t.val ^ σ : ℝ) : ℂ)) ∧
    ‖UnitsIntegral μ fun t => ((‖TwistedWhittakerCoefficient R ℓ z v (a1 t)‖ * md t.val ^ σ : ℝ) : ℂ)‖ ≤ C * B

end GeneralLinearForms.ArchimedeanModels
