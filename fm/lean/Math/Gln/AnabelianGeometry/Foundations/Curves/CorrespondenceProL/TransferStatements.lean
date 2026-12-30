import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceProL.KummerSumStatements

noncomputable section

namespace PadicSections
namespace G

def ExponentActsAsOne : Prop :=
  ∀ (p l : ℕ), p.Prime → l.Prime → p ≠ l → ∀ (F0 A : Type) [Field F0] [Field A] [Algebra F0 A]
    (y : A ≃ₐ[F0] A) (S : Finset A), (∀ α ∈ S, y α ∈ S) → ∀ a : ℕ, (∀ α ∈ S, (y ^ (l ^ a)) α = α) →
    ∀ (d Q e : ℕ), S.card ≤ d → 2 ≤ Q → ¬ p ∣ Q - 1 → HE.IsFactorialSplittingExponent p d Q e →
    ∀ w : A → A, (∀ α ∈ S, y α = α → ∃ ζ : A, ζ ^ (Q - 1) = 1 ∧ y ζ = ζ ∧ y (w α) = ζ * w α) →
    (∀ α ∈ S, (y ^ e) α = α ↔ y α = α) ∧ ∀ α ∈ S, y α = α → (y ^ e) (w α) = y (w α)

def InducedCharacterMulEquivInvariant : Prop :=
  ∀ (G₁ G₂ : Type) [Group G₁] [Group G₂] (φ : G₁ ≃* G₂) (x : G₁)
    (ψ : Subgroup.zpowers x →* ℂˣ), ∃ ψ' : Subgroup.zpowers (φ x) →* ℂˣ,
      (∀ n : ℕ, (∀ u, ψ u ^ n = 1) → ∀ u, ψ' u ^ n = 1) ∧
      ∀ z, inducedCharacterFromCyclic x ψ z = inducedCharacterFromCyclic (φ x) ψ' (φ z)

end G
end PadicSections

end
