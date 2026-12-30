import Mathlib

namespace AbsoluteGrothendieck.FrobeniusInertiaGalois
open NumberField

def isUnramifiedOutside₂ (S : Finset ℕ) (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ Q : Ideal (𝓞 K), Q.IsPrime → Q ≠ ⊥ → (∀ p ∈ S, (p : 𝓞 K) ∉ Q) →
    ∀ σ : K ≃ₐ[ℚ] K, (∀ a : 𝓞 K, σ • a - a ∈ Q) → σ = 1

def HermiteFiniteness : Prop := ∀ (A : Type) [Field A] [CharZero A] (S : Finset ℕ) (n : ℕ), (∀ p ∈ S, p.Prime) →
  {K : {F : IntermediateField ℚ A // FiniteDimensional ℚ F} |
    haveI : NumberField K := @NumberField.mk _ _ inferInstance K.prop
    IsGalois ℚ K ∧ Module.finrank ℚ K ≤ n ∧ isUnramifiedOutside₂ S K}.Finite

end AbsoluteGrothendieck.FrobeniusInertiaGalois
