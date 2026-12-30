import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaloisDescent.Defs

noncomputable section

namespace PadicSections
namespace G

def restrictIntermediateRingEquiv {A₁ A₂ B₁ B₂ C₁ C₂ : Type} [Field A₁] [Field A₂] [Field B₁] [Field B₂] [Field C₁]
    [Field C₂] [Algebra B₁ A₁] [Algebra B₂ A₂] [Algebra C₁ A₁] [Algebra C₂ A₂]
    {P₁ : IntermediateField B₁ A₁} {P₂ : IntermediateField B₂ A₂}
    {M₁ : IntermediateField C₁ A₁} {M₂ : IntermediateField C₂ A₂}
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

theorem restrictIntermediateRingEquiv_coe {A₁ A₂ B₁ B₂ C₁ C₂ : Type} [Field A₁] [Field A₂] [Field B₁] [Field B₂]
    [Field C₁] [Field C₂] [Algebra B₁ A₁] [Algebra B₂ A₂] [Algebra C₁ A₁] [Algebra C₂ A₂]
    {P₁ : IntermediateField B₁ A₁} {P₂ : IntermediateField B₂ A₂}
    {M₁ : IntermediateField C₁ A₁} {M₂ : IntermediateField C₂ A₂}
    (t : P₂ ≃+* P₁) (h₂ : ∀ y ∈ M₂, y ∈ P₂) (h₁ : ∀ y ∈ M₁, y ∈ P₁)
    (hi : ∀ x : P₂, (x : A₂) ∈ M₂ ↔ ((t x : P₁) : A₁) ∈ M₁) (x : M₂) (hx : (x : A₂) ∈ P₂) :
    ((restrictIntermediateRingEquiv t h₂ h₁ hi x : M₁) : A₁) = ((t ⟨x, hx⟩ : P₁) : A₁) := rfl

theorem unramifiedFieldIsoDescent_of_image_of_commutes (hI : UnramifiedSubextensionImage) (hC : UnramifiedIsoCommutesWithGroupIso) : UnramifiedOutsideFieldIsoDescent := by
  intro p l ka₁ ka₂ K₁ K₂ _ _ _ _ _ _ _ _ S₁ S₂ g₁ g₂ al hh al' hov hki th' hth
  obtain ⟨h₂, h₁, hi⟩ := hI p l ka₁ ka₂ K₁ K₂ S₁ S₂ g₁ g₂ al hh al' hov hki th' hth
  exact ⟨restrictIntermediateRingEquiv th' h₂ h₁ hi, hC p l ka₁ ka₂ K₁ K₂ S₁ S₂ g₁ g₂ al hh al' hov hki th' hth
    (restrictIntermediateRingEquiv th' h₂ h₁ hi) (restrictIntermediateRingEquiv_coe th' h₂ h₁ hi)⟩

end G
end PadicSections

end
