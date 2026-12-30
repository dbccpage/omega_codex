import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Continuation

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals

def IntegralHolomorphicUnderMajorant : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (r : ℕ) (ν : Measure (GL (Fin r) 𝕜)), NuK ν → ∀ (Φ : ℂ → GL (Fin r) 𝕜 → ℂ) (U : Set ℂ) (G : GL (Fin r) 𝕜 × (Fin r → 𝕜) → ℝ), IsOpen U →
  (∀ s ∈ U, Continuous (Φ s)) → (∀ x, DifferentiableOn ℂ (fun s => Φ s x) U) → Integrable G (ν.prod (Measure.pi fun _ => μ)) → (∀ s ∈ U, ∀ p, IsUnitaryGL p.1 → ‖inI (Φ s) p.1 p.2‖ ≤ G p) →
  (∀ s ∈ U, INi μ ν (Φ s)) ∧ DifferentiableOn ℂ (fun s => UnipotentQuotientIntegral₄ μ ν (Φ s)) U ∧ ∀ s ∈ U, ‖UnipotentQuotientIntegral₄ μ ν (Φ s)‖ ≤ ∫ p, G p ∂ν.prod (Measure.pi fun _ => μ)

end GeneralLinearForms.ArchimedeanRankinSelberg
