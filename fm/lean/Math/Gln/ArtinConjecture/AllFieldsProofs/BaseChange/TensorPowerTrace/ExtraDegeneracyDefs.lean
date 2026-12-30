import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.DoldKanSimplicialTraces
open CategoryTheory Simplicial SimplexCategory

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

structure ZeroExtraDeg (X : SimplicialObject C) where
  e : ∀ n : ℕ, X _⦋n⦌ ⟶ X _⦋n + 1⦌
  e_δ_zero : ∀ n : ℕ, e n ≫ X.δ 0 = 𝟙 _
  e_zero_δ_one : e 0 ≫ X.δ 1 = 0
  e_δ_succ : ∀ (n : ℕ) (i : Fin (n + 2)), e (n + 1) ≫ X.δ i.succ = X.δ i ≫ e n
  e_σ_zero : ∀ n : ℕ, e n ≫ X.σ 0 = e n ≫ e (n + 1)
  e_σ_succ : ∀ (n : ℕ) (i : Fin (n + 1)), e n ≫ X.σ i.succ = X.σ i ≫ e (n + 1)

end ArtinAllFieldsProofs.DoldKanSimplicialTraces
