import Mathlib
namespace PadicSections
open Polynomial in
def DiagonalRescalingModIdealPowers : Prop :=
  ∀ (R : Type) [CommRing R] (ι : Type) [Fintype ι] [DecidableEq ι]
    (I : Ideal R) (a : ι → ι → ℕ) (M : Matrix ι ι R), (∀ i j, M i j ∈ I ^ (a i j)) →
    ∀ n : ℕ, (Matrix.charpolyRev M).coeff n ∈
      ⨆ (S : Finset ι) (_ : S.card = n) (σ : Equiv.Perm ι) (_ : ∀ i, i ∉ S → σ i = i),
        I ^ (∑ i ∈ S, a i (σ i))
def RescaledExponentLowerBound : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (a : ι → ι → ℕ) (D : ℕ) (ρ w : ι → ℤ),
    (∀ i j, ρ i + w i - w j ≤ (D : ℤ) * a i j) →
    ∀ (S : Finset ι) (σ : Equiv.Perm ι), (∀ i, i ∉ S → σ i = i) →
      ∑ i ∈ S, ρ i ≤ (D : ℤ) * ∑ i ∈ S, (a i (σ i) : ℤ)
end PadicSections
