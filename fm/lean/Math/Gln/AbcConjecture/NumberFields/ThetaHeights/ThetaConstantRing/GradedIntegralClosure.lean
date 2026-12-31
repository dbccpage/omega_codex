module
public import Mathlib

@[expose] public section

namespace AbcNumberFields.ThetaHeights.Ring

def IntegralComponentsOfGraded : Prop :=
  ∀ (k A : Type) [Field k] [Infinite k] [CommRing A] [Algebra k A] (𝒜 : ℤ → Submodule k A)
    [GradedAlgebra 𝒜] (S : Subalgebra k A),
    (∀ x ∈ S, ∀ i, (DirectSum.decompose 𝒜 x i : A) ∈ S) →
    ∀ x : A, IsIntegral S x → ∀ i, IsIntegral S (DirectSum.decompose 𝒜 x i : A)

def GradedUnitsIntegrallyClosed : Prop :=
  ∀ (k A : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A] (𝒜 : ℤ → Submodule k A)
    [GradedAlgebra 𝒜], (∀ i, ∀ x ∈ 𝒜 i, x ≠ 0 → IsUnit x) → (∃ u ∈ 𝒜 1, u ≠ 0) →
    IsIntegrallyClosed A

def GradedIntegralClosure : Prop :=
  ∀ (k A : Type) [Field k] [Infinite k] [CommRing A] [IsDomain A] [Algebra k A]
    (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜], (∀ i, ∀ x ∈ 𝒜 i, x ≠ 0 → IsUnit x) →
    (∃ u ∈ 𝒜 1, u ≠ 0) →
    IsIntegrallyClosed A ∧ ∀ S : Subalgebra k A,
      (∀ x ∈ S, ∀ i, (DirectSum.decompose 𝒜 x i : A) ∈ S) →
        ∀ x : A, IsIntegral S x → ∀ i, IsIntegral S (DirectSum.decompose 𝒜 x i : A)

theorem gradedIntegralClosure_of (h₁ : IntegralComponentsOfGraded)
    (h₂ : GradedUnitsIntegrallyClosed) : GradedIntegralClosure := by
  intro k A _ _ _ _ _ 𝒜 _ hu h1
  exact ⟨h₂ k A 𝒜 hu h1, fun S hS => h₁ k A 𝒜 S hS⟩

end AbcNumberFields.ThetaHeights.Ring
