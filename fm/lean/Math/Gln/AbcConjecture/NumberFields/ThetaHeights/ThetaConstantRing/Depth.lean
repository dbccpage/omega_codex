module
public import Mathlib

@[expose] public section

namespace AbcNumberFields.ThetaHeights.Ring

def LocalMaximalIdealPrincipal : Prop :=
  ∀ (A : Type) [CommRing A] [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] (a : A), a ≠ 0 →
    IsLocalRing.maximalIdeal A ∈ associatedPrimes A (A ⧸ Ideal.span {a}) →
    (IsLocalRing.maximalIdeal A).IsPrincipal

def AssociatedPrimeHeightOne : Prop :=
  ∀ (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    (a : A) (P : Ideal A), a ≠ 0 → P ∈ associatedPrimes A (A ⧸ Ideal.span {a}) → P.height = 1

def AssociatedPrimeHeightOneOfLocal : Prop :=
  LocalMaximalIdealPrincipal → AssociatedPrimeHeightOne

def RegularOutsideSubspaces : Prop :=
  ∀ (k A M : Type) [Field k] [CommRing A] [Algebra k A] [IsNoetherianRing A] [AddCommGroup M]
    [Module A M] [Module.Finite A M] (V : Submodule k A),
    (∀ P ∈ associatedPrimes A M, ¬ (V : Set A) ⊆ P) →
    ∃ F : Finset (Submodule k A), (∀ U ∈ F, ¬ V ≤ U) ∧
      ∀ c ∈ V, (∀ U ∈ F, c ∉ U) → IsSMulRegular M c

def ExistsOutsideSubspaces : Prop :=
  ∀ (k E : Type) [Field k] [Infinite k] [AddCommGroup E] [Module k E] (V : Submodule k E)
    (F : Finset (Submodule k E)), V ≠ ⊥ → (∀ U ∈ F, ¬ V ≤ U) →
    ∃ c ∈ V, c ≠ 0 ∧ ∀ U ∈ F, c ∉ U

def NormalCodimTwoRegular : Prop :=
  ∀ (k A : Type) [Field k] [Infinite k] [CommRing A] [IsDomain A] [Algebra k A]
    [IsNoetherianRing A] [IsIntegrallyClosed A] {σ : Type} (χ : σ → A),
    (∀ P : Ideal A, P.IsPrime → Ideal.span (Set.range χ) ≤ P → 2 ≤ P.height) →
    ∀ ch₁ ∈ Submodule.span k (Set.range χ), ch₁ ≠ 0 →
    ∃ F : Finset (Submodule k A), (∀ U ∈ F, ¬ Submodule.span k (Set.range χ) ≤ U) ∧
      (∀ ch₂ ∈ Submodule.span k (Set.range χ), (∀ U ∈ F, ch₂ ∉ U) →
        IsSMulRegular (A ⧸ Ideal.span {ch₁}) ch₂) ∧
      ∃ ch₂ ∈ Submodule.span k (Set.range χ), ch₂ ≠ 0 ∧ IsSMulRegular (A ⧸ Ideal.span {ch₁}) ch₂

def RegularPairDvd : Prop :=
  ∀ (A : Type) [CommRing A] (a b : A), IsSMulRegular A a →
    IsSMulRegular (A ⧸ Ideal.span {a}) b →
    ∀ (m n : ℕ) (u v : A), b ^ n * u = a ^ m * v → ∃ t, u = a ^ m * t ∧ v = b ^ n * t

def LocalizationIntersectionOfDvd : Prop :=
  ∀ (A : Type) [CommRing A] (a b : A), IsSMulRegular A a → IsSMulRegular A b →
    (∀ (m n : ℕ) (u v : A), b ^ n * u = a ^ m * v → ∃ t, u = a ^ m * t ∧ v = b ^ n * t) →
    ∀ z : Localization.Away (a * b),
      (∃ (u : A) (m : ℕ), z * algebraMap A _ (a ^ m) = algebraMap A _ u) →
      (∃ (v : A) (n : ℕ), z * algebraMap A _ (b ^ n) = algebraMap A _ v) →
      ∃ t : A, z = algebraMap A _ t

def RegularPairIntersection : Prop :=
  ∀ (A : Type) [CommRing A] (a b : A), IsSMulRegular A a → IsSMulRegular A b →
    IsSMulRegular (A ⧸ Ideal.span {a}) b →
    ∀ z : Localization.Away (a * b),
      (∃ (u : A) (m : ℕ), z * algebraMap A _ (a ^ m) = algebraMap A _ u) →
      (∃ (v : A) (n : ℕ), z * algebraMap A _ (b ^ n) = algebraMap A _ v) →
      ∃ t : A, z = algebraMap A _ t

end AbcNumberFields.ThetaHeights.Ring
