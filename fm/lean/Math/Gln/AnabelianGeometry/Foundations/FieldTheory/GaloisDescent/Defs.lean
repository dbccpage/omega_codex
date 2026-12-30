import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldReconstruction.MaximalProLExtension

noncomputable section

namespace PadicSections
namespace G

def UnramifiedSubextensionImage : Prop :=
  ∀ (p l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (S₁ : Finset (B.HPlace ka₁ K₁)) (S₂ : Finset (B.HPlace ka₂ K₂)) (g₁ g₂ : ℤ)
    (al : hcGal ka₂ K₂ l S₂ ≃ₜ* hcGal ka₁ K₁ l S₁),
    restrictedRamificationHypotheses p l ka₁ ka₂ K₁ K₂ S₁ S₂ g₁ g₂ al →
    ∀ al' : proLGeometricGroup ka₂ K₂ l ≃ₜ* proLGeometricGroup ka₁ K₁ l, liesOverGaloisIso al al' → proLPreservesInertia al' →
    ∀ th' : proL ka₂ K₂ l ≃+* proL ka₁ K₁ l,
      (∀ (g : proLGeometricGroup ka₂ K₂ l) (x : proL ka₂ K₂ l), al' g (th' x) = th' (g x)) →
      (∀ y : AlgebraicClosure K₂, y ∈ hcM ka₂ K₂ l S₂ → y ∈ proL ka₂ K₂ l) ∧
      (∀ y : AlgebraicClosure K₁, y ∈ hcM ka₁ K₁ l S₁ → y ∈ proL ka₁ K₁ l) ∧
      ∀ x : proL ka₂ K₂ l, ((x : AlgebraicClosure K₂) ∈ hcM ka₂ K₂ l S₂ ↔
        ((th' x : proL ka₁ K₁ l) : AlgebraicClosure K₁) ∈ hcM ka₁ K₁ l S₁)

def UnramifiedIsoCommutesWithGroupIso : Prop :=
  ∀ (p l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (S₁ : Finset (B.HPlace ka₁ K₁)) (S₂ : Finset (B.HPlace ka₂ K₂)) (g₁ g₂ : ℤ)
    (al : hcGal ka₂ K₂ l S₂ ≃ₜ* hcGal ka₁ K₁ l S₁),
    restrictedRamificationHypotheses p l ka₁ ka₂ K₁ K₂ S₁ S₂ g₁ g₂ al →
    ∀ al' : proLGeometricGroup ka₂ K₂ l ≃ₜ* proLGeometricGroup ka₁ K₁ l, liesOverGaloisIso al al' → proLPreservesInertia al' →
    ∀ th' : proL ka₂ K₂ l ≃+* proL ka₁ K₁ l,
      (∀ (g : proLGeometricGroup ka₂ K₂ l) (x : proL ka₂ K₂ l), al' g (th' x) = th' (g x)) →
    ∀ th : hcM ka₂ K₂ l S₂ ≃+* hcM ka₁ K₁ l S₁,
      (∀ (x : hcM ka₂ K₂ l S₂) (hx : (x : AlgebraicClosure K₂) ∈ proL ka₂ K₂ l),
        ((th x : hcM ka₁ K₁ l S₁) : AlgebraicClosure K₁) =
          ((th' ⟨x, hx⟩ : proL ka₁ K₁ l) : AlgebraicClosure K₁)) →
      ∀ (g : hcGal ka₂ K₂ l S₂) (x : hcM ka₂ K₂ l S₂), al g (th x) = th (g x)

def subfieldRingEquivRestrict {A₁ A₂ : Type} [Field A₁] [Field A₂] {P₁ M₁ : Subfield A₁} {P₂ M₂ : Subfield A₂}
    (t : P₂ ≃+* P₁) (h₂ : ∀ y ∈ M₂, y ∈ P₂) (h₁ : ∀ y ∈ M₁, y ∈ P₁)
    (hi : ∀ x : P₂, (x : A₂) ∈ M₂ ↔ ((t x : P₁) : A₁) ∈ M₁) : M₂ ≃+* M₁ where
  toFun x := ⟨t ⟨x, h₂ x x.2⟩, (hi _).1 x.2⟩
  invFun z := ⟨t.symm ⟨z, h₁ z z.2⟩, (hi _).2 (by simp)⟩
  left_inv x := by ext; simp
  right_inv z := by ext; simp
  map_mul' x y := by
    ext
    have e : (⟨(x : A₂) * y, h₂ _ (x * y).2⟩ : P₂) = ⟨x, h₂ x x.2⟩ * ⟨y, h₂ y y.2⟩ := rfl
    simp only [MulMemClass.coe_mul, e, map_mul]
  map_add' x y := by
    ext
    have e : (⟨(x : A₂) + y, h₂ _ (x + y).2⟩ : P₂) = ⟨x, h₂ x x.2⟩ + ⟨y, h₂ y y.2⟩ := rfl
    simp only [AddMemClass.coe_add, e, map_add]

end G
end PadicSections

end
