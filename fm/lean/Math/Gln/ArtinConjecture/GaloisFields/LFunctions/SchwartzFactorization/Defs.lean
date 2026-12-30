import Gln.ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.GodementJacquet
set_option autoImplicit false
open MeasureTheory Matrix Complex Polynomial LocalCorrespondence ArtinGalois.AutZ ArtinGalois.SchwartzMatrixEquivariantMap ArtinGalois.Z
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGaloisProofs.z6fact2
def IsSchwartzSupportedInGL {x : LF} {n : ℕ} (φ : Fn x n) : Prop := φ ∈ MatrixSchwartzSpace x n ∧ ∀ l, φ l ≠ 0 → IsUnit l.det
def GLPart : Prop := AllL fun L x n σ _ B μ Φ => ∀ (R : Type) [CommRing R] [Algebra ℂ R] (X : Type)
  [AddCommGroup X] [Module R X] [Module ℂ X] [IsScalarTower ℂ R X] (ψ : x.Kˣ →* Rˣ) (T : Rˣ) (ϖ : x.Kˣ)
  (Λ : Fn x n →ₗ[ℂ] σ.V →ₗ[ℂ] σ.V ⊗[ℂ] X) (H : Polynomial ℂ), Gen R X ψ → (∀ u : x.Kˣ, ‖u.val‖ = 1 → ψ u = 1) →
  RamanujanSelberg.Unif x.v ϖ → (T : R) = (x.q : ℂ) ^ (((n : ℂ) - 1) / 2) • (ψ ϖ : R) →
  (∀ s : ℂ, H.eval ((x.q : ℂ) ^ (-s)) = (L.r x n σ).WeilDeligneLFactorInv Φ s) →
  (∀ φ g a, IsSchwartzSupportedInGL φ → Λ (lt g φ) a = act σ ψ g (Λ φ a) ∧ Λ (rt g φ) a = TensorProduct.map .id
    ((LinearMap.lsmul R X ((ψ (GeneralLinearGroup.det g) : Rˣ) : R)).restrictScalars ℂ) (Λ φ (σ.π g a))) →
  ∃ m : X, ∀ φ a b e, IsSchwartzSupportedInGL φ → IsZetaMatrixCoefficient L μ Φ B φ a b e →
    aeval (T : R) H • TensorProduct.lift ((LinearMap.lsmul ℂ X).comp (B.flip b)) (Λ φ a) =
      e.sum fun k r => r • ((T ^ k : Rˣ) : R) • m
def GodementJacquetOperatorVector : Prop := GodementJacquetGeneric → AllL fun L x n σ _ B μ Φ => ∀ a : σ.V, ∃ I : Fn x n →ₗ[ℂ] (ℤ →₀ σ.V),
  ∀ φ b, IsSchwartzVanishingIf false φ → IsZetaMatrixCoefficient L μ Φ B φ a b (Finsupp.mapRange.linearMap (B.flip b) (I φ))
end ArtinGaloisProofs.z6fact2
