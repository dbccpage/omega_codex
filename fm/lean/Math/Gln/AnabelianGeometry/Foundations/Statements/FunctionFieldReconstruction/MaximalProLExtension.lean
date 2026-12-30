import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldReconstruction.MaximalProLExtensionDefs

noncomputable section

namespace PadicSections
namespace G

def liesOverGaloisIso {ka₁ ka₂ K₁ K₂ : Type} [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂] [Field K₁]
    [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂] {l : ℕ} {S₁ : Finset (B.HPlace ka₁ K₁)}
    {S₂ : Finset (B.HPlace ka₂ K₂)} (al : hcGal ka₂ K₂ l S₂ ≃ₜ* hcGal ka₁ K₁ l S₁)
    (al' : proLGeometricGroup ka₂ K₂ l ≃ₜ* proLGeometricGroup ka₁ K₁ l) : Prop :=
  ∀ (g' : proLGeometricGroup ka₂ K₂ l) (g : hcGal ka₂ K₂ l S₂),
    (∀ (y : AlgebraicClosure K₂) (h' : y ∈ proL ka₂ K₂ l) (h : y ∈ hcM ka₂ K₂ l S₂),
      ((g' ⟨y, h'⟩ : proL ka₂ K₂ l) : AlgebraicClosure K₂) = g ⟨y, h⟩) →
    ∀ (y : AlgebraicClosure K₁) (h' : y ∈ proL ka₁ K₁ l) (h : y ∈ hcM ka₁ K₁ l S₁),
      ((al' g' ⟨y, h'⟩ : proL ka₁ K₁ l) : AlgebraicClosure K₁) = al g ⟨y, h⟩

def restrictedRamificationHypotheses (p l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (S₁ : Finset (B.HPlace ka₁ K₁)) (S₂ : Finset (B.HPlace ka₂ K₂)) (g₁ g₂ : ℤ)
    (al : hcGal ka₂ K₂ l S₂ ≃ₜ* hcGal ka₁ K₁ l S₁) : Prop :=
  p.Prime ∧ l.Prime ∧ l ≠ p ∧ CharP ka₁ p ∧ CharP ka₂ p ∧
    Nat.card ka₁ = Nat.card ka₂ ∧ B.IsFunField ka₁ K₁ ∧ B.IsFunField ka₂ K₂ ∧
    B.IsGenus ka₁ K₁ g₁ ∧ B.IsGenus ka₂ K₂ g₂ ∧
    0 < 2 * g₁ - 2 + hcDegS S₁ ∧ 0 < 2 * g₂ - 2 + hcDegS S₂ ∧
    (∀ (g : hcGal ka₂ K₂ l S₂) (j : ℕ), j ≤ 1 →
        (hcActsAs ka₂ K₂ l S₂ g j ↔ hcActsAs ka₁ K₁ l S₁ (al g) j)) ∧
    (∀ I : Set (hcGal ka₂ K₂ l S₂), I ∈ inertiaGroupsOver ka₂ K₂ l S₂ ↔ al '' I ∈ inertiaGroupsOver ka₁ K₁ l S₁)

def backAndForthExtension : Prop :=
  ∀ (p l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (S₁ : Finset (B.HPlace ka₁ K₁)) (S₂ : Finset (B.HPlace ka₂ K₂)) (g₁ g₂ : ℤ)
    (al : hcGal ka₂ K₂ l S₂ ≃ₜ* hcGal ka₁ K₁ l S₁),
    restrictedRamificationHypotheses p l ka₁ ka₂ K₁ K₂ S₁ S₂ g₁ g₂ al →
    ∃ al' : proLGeometricGroup ka₂ K₂ l ≃ₜ* proLGeometricGroup ka₁ K₁ l,
      liesOverGaloisIso al al' ∧ proLPreservesInertia al' ∧ proLPreservesGenusTorsion p al'

def geometricProLReconstruction : Prop :=
  ∀ (p l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂],
    p.Prime → l.Prime → l ≠ p → CharP ka₁ p → CharP ka₂ p →
    B.IsFunField ka₁ K₁ → B.IsFunField ka₂ K₂ →
    ∀ al' : proLGeometricGroup ka₂ K₂ l ≃ₜ* proLGeometricGroup ka₁ K₁ l, proLPreservesInertia al' → proLPreservesGenusTorsion p al' →
      ∃ th : proL ka₂ K₂ l ≃+* proL ka₁ K₁ l,
        ∀ (g : proLGeometricGroup ka₂ K₂ l) (x : proL ka₂ K₂ l), al' g (th x) = th (g x)

def UnramifiedOutsideFieldIsoDescent : Prop :=
  ∀ (p l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (S₁ : Finset (B.HPlace ka₁ K₁)) (S₂ : Finset (B.HPlace ka₂ K₂)) (g₁ g₂ : ℤ)
    (al : hcGal ka₂ K₂ l S₂ ≃ₜ* hcGal ka₁ K₁ l S₁),
    restrictedRamificationHypotheses p l ka₁ ka₂ K₁ K₂ S₁ S₂ g₁ g₂ al →
    ∀ al' : proLGeometricGroup ka₂ K₂ l ≃ₜ* proLGeometricGroup ka₁ K₁ l, liesOverGaloisIso al al' → proLPreservesInertia al' →
    ∀ th' : proL ka₂ K₂ l ≃+* proL ka₁ K₁ l,
      (∀ (g : proLGeometricGroup ka₂ K₂ l) (x : proL ka₂ K₂ l), al' g (th' x) = th' (g x)) →
      ∃ th : hcM ka₂ K₂ l S₂ ≃+* hcM ka₁ K₁ l S₁,
        ∀ (g : hcGal ka₂ K₂ l S₂) (x : hcM ka₂ K₂ l S₂), al g (th x) = th (g x)

end G
end PadicSections

end
