import Mathlib

universe u v w

namespace PadicSections.G.HR

def placesConjugateInNormalExtension : Prop :=
  ∀ (F : Type u) (N : Type v) (A : Type w) [Field F] [Field N] [Field A] [Algebra F N]
    [Normal F N] [IsAlgClosed A]
    (O₁ O₂ : ValuationSubring N) (π₁ : O₁ →+* A) (π₂ : O₂ →+* A),
    IsLocalHom π₁ → IsLocalHom π₂ →
    (∀ x : F, algebraMap F N x ∈ O₁ ↔ algebraMap F N x ∈ O₂) →
    (∀ (x : F) (h₁ : algebraMap F N x ∈ O₁) (h₂ : algebraMap F N x ∈ O₂),
      π₁ ⟨algebraMap F N x, h₁⟩ = π₂ ⟨algebraMap F N x, h₂⟩) →
    ∃ σ : N ≃ₐ[F] N, (∀ y : N, y ∈ O₁ ↔ σ y ∈ O₂) ∧
      ∀ (y : N) (h₁ : y ∈ O₁) (h₂ : σ y ∈ O₂), π₂ ⟨σ y, h₂⟩ = π₁ ⟨y, h₁⟩

end PadicSections.G.HR
