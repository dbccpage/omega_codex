import Mathlib
namespace ArtinAllFields.EisensteinContinuation₃
variable {B X : Type} [CommRing B] [CommRing X]

def RegAt (φ : B →+* X) (𝔪 : Ideal X) (𝔤 : Ideal B) (x : X) : Prop :=
  ∀ n : ℕ, ∃ s ∉ 𝔤, ∃ r, φ s * x - φ r ∈ 𝔪 ^ n

def InAt (φ : B →+* X) (𝔪 : Ideal X) (𝔤 I : Ideal B) (x : X) : Prop :=
  ∀ n : ℕ, ∃ s ∉ 𝔤, ∃ r ∈ I, φ s * x - φ r ∈ 𝔪 ^ n

abbrev ideal {ι : Type} (τ : ι → X) : Ideal X := Ideal.span (Set.range τ)

structure IsFrame {ι : Type} (τ : ι → X) : Prop where
  prime : (ideal τ).IsPrime
  coeff : ∀ (n : ℕ) (P : MvPolynomial ι X), P.IsHomogeneous n →
    MvPolynomial.eval τ P ∈ ideal τ ^ (n + 1) → ∀ d, P.coeff d ∈ ideal τ

def IsCoord {ι : Type} [Fintype ι] (τ : ι → X) : Prop :=
  ∃ _ : IsRegularLocalRing X, (∀ i, τ i ∈ IsLocalRing.maximalIdeal X) ∧
    ∀ c : ι → X, ∑ i, c i * τ i ∈ IsLocalRing.maximalIdeal X ^ 2 →
      ∀ i, c i ∈ IsLocalRing.maximalIdeal X

def CoordAt {ι : Type} [Fintype ι] (𝔭 : Ideal B) (τ : ι → B) : Prop :=
  ∃ _ : 𝔭.IsPrime, IsCoord fun i => algebraMap B (Localization.AtPrime 𝔭) (τ i)

def MemAt (𝔶 I : Ideal B) (x : B) : Prop := ∃ s ∉ 𝔶, s * x ∈ I

def PrimeAt (𝔶 I : Ideal B) : Prop :=
  I ≤ 𝔶 ∧ ∀ x y, x * y ∈ I → MemAt 𝔶 I x ∨ MemAt 𝔶 I y

end ArtinAllFields.EisensteinContinuation₃
