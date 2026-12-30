import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.VanishingOrder

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

def CoefficientsModerateGrowth : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (R : GL (Fin n) 𝕜 →* (X →L[ℂ] X)) (𝒱 : Submodule ℂ X) (𝔑 : ℕ → X → ℝ → Prop) (ℓ : X →ₗ[ℂ] ℂ) (z : ℂ), SmoothVectorSpace R 𝒱 𝔑 → Ctv 𝔑 𝒱 ℓ → ∀ v ∈ 𝒱, LG (MonoidHom.id _) (TwistedWhittakerCoefficient R ℓ z v)

end GeneralLinearForms.ArchimedeanModels
