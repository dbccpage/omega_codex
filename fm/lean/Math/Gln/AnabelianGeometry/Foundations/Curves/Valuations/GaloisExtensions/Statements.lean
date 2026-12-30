import Mathlib

noncomputable section

namespace PadicSections
namespace K

def ValuationSubringsConjugate₂ : Prop :=
  ∀ (K K' : Type) [Field K] [Field K'] [Algebra K K'], IsGalois K K' →
    ∀ W₁ W₂ : ValuationSubring K',
      (∀ a : K, algebraMap K K' a ∈ W₁ ↔ algebraMap K K' a ∈ W₂) →
      ∃ σ : K' ≃ₐ[K] K', ∀ x : K', σ x ∈ W₂ ↔ x ∈ W₁

def DecompositionFieldValueGroup : Prop :=
  ∀ (K K' : Type) [Field K] [Field K'] [Algebra K K'], IsGalois K K' →
    ∀ (W : ValuationSubring K') (a : K'),
      (∀ σ : K' ≃ₐ[K] K', (∀ x : K', σ x ∈ W ↔ x ∈ W) → σ a = a) →
      ∃ b : K, W.valuation a = W.valuation (algebraMap K K' b)

end K
end PadicSections

end
