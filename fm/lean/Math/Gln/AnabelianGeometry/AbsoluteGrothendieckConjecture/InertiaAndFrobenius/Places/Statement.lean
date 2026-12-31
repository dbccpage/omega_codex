import Mathlib

namespace AbsoluteGrothendieck.FrobeniusInertiaGalois
open NumberField

def actsAsResiduePow {A Ω : Type} [Field A] [NormedField Ω] (q : ℕ) (j : A →+* Ω) (σ : A → A) : Prop :=
  ∀ c : A, ‖j c‖ ≤ 1 → ‖j (σ c - c ^ q)‖ < 1

def PlaceRestrictsToPrime : Prop := ∀ (K A Ω : Type) [Field K] [NumberField K] [Field A] [Algebra K A]
  [NormedField Ω] [IsUltrametricDist Ω] (p : ℕ), p.Prime → ‖(p : Ω)‖ < 1 →
  ∀ (j : A →+* Ω) (N : IntermediateField K A), ∃ Q : Ideal (𝓞 N), Q.IsPrime ∧ Q ≠ ⊥ ∧ (p : 𝓞 N) ∈ Q ∧
    (∀ a : 𝓞 N, ‖j ((a : N) : A)‖ ≤ 1) ∧ ∀ a : 𝓞 N, a ∈ Q ↔ ‖j ((a : N) : A)‖ < 1

def FrobeniusPowerExtends : Prop := ∀ (K A Ω : Type) [Field K] [NumberField K] [Field A] [Algebra K A] [IsAlgClosure K A]
  [NormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω] [CharZero Ω] (p : ℕ), p.Prime → ‖(p : Ω)‖ < 1 →
  ∀ (N : IntermediateField K A) [FiniteDimensional K N] [IsGalois K N] (Q : Ideal (𝓞 N)), Q.IsPrime →
    (p : 𝓞 N) ∈ Q → ∀ (i : ℕ) (s : N ≃ₐ[K] N), (∀ a : 𝓞 N, s • a - a ^ p ^ i ∈ Q) →
    ∃ (j : A →+* Ω) (σ : A ≃ₐ[K] A), actsAsResiduePow (p ^ i) j σ ∧ (∀ x : N, σ (x : A) = (s x : A)) ∧
      ∀ a : 𝓞 N, a ∈ Q ↔ ‖j ((a : N) : A)‖ < 1

end AbsoluteGrothendieck.FrobeniusInertiaGalois
