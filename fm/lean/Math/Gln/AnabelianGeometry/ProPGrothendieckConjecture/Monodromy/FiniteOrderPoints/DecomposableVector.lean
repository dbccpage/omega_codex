import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart02.StatementPart02

noncomputable section
namespace ProPGrothendieck.MonodromyTensorLemmas.S
open Module Matrix Submodule
open ProPGrothendieck.MonodromyTensorLemmas.D (We IsAlternatingDecomposableInKer)
def DecomposableVectorSpace {R n : Type} [CommRing R] {r : ℕ} (δ : (Fin r → n) → R) : Submodule R (n → R) := span R {w | We δ w}
def DecomposableVectorStatement : Prop := ∀ (k I n : Type) [Field k] [CharZero k] [Fintype n] (r : ℕ) (ω : Matrix n n k) (A : (I → k) →ₗ[k] n → k) (δ : (I → k) →ₗ[k] (Fin (r + 1) → n) → k), ωᵀ = -ω → δ ≠ 0 → (∀ ξ, IsAlternatingDecomposableInKer (δ ξ) (A ξ) (A ξ ᵥ* ω)) →
  (∀ ξ, δ ξ ≠ 0 → finrank k (DecomposableVectorSpace (δ ξ)) = r + 1) ∧ ∀ Z, Z = {ξ | ∃ η, A η ᵥ* ω ⬝ᵥ A ξ ≠ 0} → (∀ ξ ∈ Z, δ ξ ≠ 0) ∧ (∃ S, ((∀ v ∈ S, ∀ η, A η ᵥ* ω ⬝ᵥ v = 0) ∧ ∀ ξ ∈ Z, DecomposableVectorSpace (δ ξ) = S ⊔ k ∙ A ξ) ∨
    A.range ≤ S ∧ ∀ ξ ∈ Z, ∀ w, w ∈ DecomposableVectorSpace (δ ξ) ↔ w ∈ S ∧ A ξ ᵥ* ω ⬝ᵥ w = 0) ∧ ∀ ζ, Z.Nonempty → (∀ ξ ∈ Z, A ζ ∈ DecomposableVectorSpace (δ ξ)) → A.range ≤ DecomposableVectorSpace (δ ζ)
end ProPGrothendieck.MonodromyTensorLemmas.S
