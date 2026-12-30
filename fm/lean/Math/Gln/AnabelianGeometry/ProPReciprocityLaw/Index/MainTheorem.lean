import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Steps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Steps

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Index
open Filter Family ProP.Count

def MonodromyExists {p : ℕ} [Fact p.Prime] (ι : ℂ ≃+* ℂ_[p]) : Prop :=
  ∀ (S : Set ℂ) (Ψ : Specialisations ι S) (G : Finset ℂ) (g n l : ℕ) [Fact l.Prime] (Ω : Mat g ℂ)
    (τ : ℂ ≃+* ℂ), p ≠ 2 → l ≠ 2 → ↑G ⊆ algebraicOver S → IsPeriodMatrix Ω → IsInertial ι τ →
    (∀ i ≤ n, ⇑(τ ^ i) '' moduli Ω ⊆ algebraicOver S) →
    ∃ M : Monodromy l Ω n, M.filter = Ψ.filter ∧ M.scale = Ψ.scale ∧
      (∀ᶠ j in Ψ.filter, ∀ γ ∈ M.group j, ∃ σ ∈ decompositionSet G (Ψ.map j),
        ∀ i, (γ i).val = shift τ i (tate l Ω) σ) ∧
      (∀ (a : ℕ) (A : Mat a ℂ) ψ, IsVarietyOver ∅ A → IsHom A Ω ψ → M.IsConstantOn τ A ψ) ∧
      ∀ (a b r e : ℕ) (A : Mat a ℂ) (B : Mat b ℂ) (P : Product Ω A B) (R : Summand B r)
        (κ : ℂ ≃+* ℂ_[l]) (T : Finset ℂ), 2 ≤ r → e ≤ n → IsVarietyOver ∅ A → IsVarietyOver T B →
        (∀ s ∈ T, IsAlgebraic ℚ_[p] (ι s) ∧ τ s = s) →
        S ⊆ algebraicOver (⋃ i ≤ n, ⇑(τ ^ i) '' moduli Ω) → R.IsCyclotomic p →
        R.IsLocallyDense ι τ e → M.IsLargeOn P R κ T.card e

end MainClauses.AnabelianReciprocity.ProP.Index
