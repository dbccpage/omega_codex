import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.BlockMatrices

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]

def dV (R : GL (Fin n) 𝕜 →* (X →L[ℂ] X)) (ε : ℂ) (a b : Fin n) (v : X) : X := ((dd 𝕜 : ℂ))⁻¹ • (vectorDerivative R (a, b, false) v - (ε * I) • vectorDerivative R (a, b, true) v)
def capelliDetVector (R : GL (Fin n) 𝕜 →* (X →L[ℂ] X)) (ε u : ℂ) (v : X) : X := ∑ σ : Equiv.Perm (Fin n), (σ.sign : ℤ) •
  (List.finRange n).foldr (fun b w => dV R ε (σ b) b w + if σ b = b then (u + ((n : ℂ) - 1) / 2 - b.val) • w else 0) v

def CapelliOperatorOnVectors : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] (R : GL (Fin n) 𝕜 →* (X →L[ℂ] X)) (𝒱 : Submodule ℂ X) (𝔑 : ℕ → X → ℝ → Prop), SmoothVectorSpace R 𝒱 𝔑 → ∀ v ∈ 𝒱, ∀ u : ℂ, capelliDetVector R 1 u v ∈ 𝒱 ∧ capelliDetVector R (-1) u v ∈ 𝒱 ∧
  ∀ (ℓ : X →ₗ[ℂ] ℂ) (z : ℂ), Ctv 𝔑 𝒱 ℓ → ∀ g, capelli (MonoidHom.id _) u (TwistedWhittakerCoefficient R ℓ z v) g = TwistedWhittakerCoefficient R ℓ z (capelliDetVector R 1 (u + z) v) g ∧
    capelli (MonoidHom.id _) u (fun g => conj (TwistedWhittakerCoefficient R ℓ z v g)) g = conj (TwistedWhittakerCoefficient R ℓ z (capelliDetVector R (-1) (conj u + z) v) g)

end GeneralLinearForms.ArchimedeanModels
