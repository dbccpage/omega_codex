import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.OpenSubgroup.RestrictionStatement

noncomputable section

namespace PadicSections
namespace G

open B

section SubfieldAutomorphismRestriction

variable {A K₁ K₂ : Type*} [Field A] [Field K₁] [Field K₂] [Algebra K₁ A] [Algebra K₂ A]
  {E₁ : IntermediateField K₁ A} {E₂ : IntermediateField K₂ A}

def restrictRingEquivSubfield (inc : ∀ y, y ∈ E₁ → y ∈ E₂) (F : E₂ ≃+* E₂)
    (h1 : ∀ (y : A) (hy : y ∈ E₁), ((F ⟨y, inc y hy⟩ : E₂) : A) ∈ E₁)
    (h2 : ∀ (y : A) (hy : y ∈ E₁), ((F.symm ⟨y, inc y hy⟩ : E₂) : A) ∈ E₁) : E₁ ≃+* E₁ where
  toFun x := ⟨F ⟨x, inc x x.2⟩, h1 x x.2⟩
  invFun x := ⟨F.symm ⟨x, inc x x.2⟩, h2 x x.2⟩
  left_inv x := by
    apply Subtype.ext
    show ((F.symm ⟨((F ⟨x, inc x x.2⟩ : E₂) : A), _⟩ : E₂) : A) = x
    rw [Subtype.coe_eta, RingEquiv.symm_apply_apply]
  right_inv x := by
    apply Subtype.ext
    show ((F ⟨((F.symm ⟨x, inc x x.2⟩ : E₂) : A), _⟩ : E₂) : A) = x
    rw [Subtype.coe_eta, RingEquiv.apply_symm_apply]
  map_mul' x y := by
    apply Subtype.ext
    show ((F ⟨((x * y : E₁) : A), _⟩ : E₂) : A) =
      ((F ⟨x, inc x x.2⟩ : E₂) : A) * ((F ⟨y, inc y y.2⟩ : E₂) : A)
    have e : (⟨((x * y : E₁) : A), inc _ (x * y).2⟩ : E₂) = ⟨x, inc x x.2⟩ * ⟨y, inc y y.2⟩ :=
      Subtype.ext rfl
    rw [e, map_mul]
    rfl
  map_add' x y := by
    apply Subtype.ext
    show ((F ⟨((x + y : E₁) : A), _⟩ : E₂) : A) =
      ((F ⟨x, inc x x.2⟩ : E₂) : A) + ((F ⟨y, inc y y.2⟩ : E₂) : A)
    have e : (⟨((x + y : E₁) : A), inc _ (x + y).2⟩ : E₂) = ⟨x, inc x x.2⟩ + ⟨y, inc y y.2⟩ :=
      Subtype.ext rfl
    rw [e, map_add]
    rfl

theorem restrictRingEquivSubfield_apply (inc : ∀ y, y ∈ E₁ → y ∈ E₂) (F : E₂ ≃+* E₂)
    (h1 : ∀ (y : A) (hy : y ∈ E₁), ((F ⟨y, inc y hy⟩ : E₂) : A) ∈ E₁)
    (h2 : ∀ (y : A) (hy : y ∈ E₁), ((F.symm ⟨y, inc y hy⟩ : E₂) : A) ∈ E₁) (x : E₁) :
    ((restrictRingEquivSubfield inc F h1 h2 x : E₁) : A) = F ⟨x, inc x x.2⟩ := rfl

theorem restrictRingEquivSubfield_symm_apply (inc : ∀ y, y ∈ E₁ → y ∈ E₂) (F : E₂ ≃+* E₂)
    (h1 : ∀ (y : A) (hy : y ∈ E₁), ((F ⟨y, inc y hy⟩ : E₂) : A) ∈ E₁)
    (h2 : ∀ (y : A) (hy : y ∈ E₁), ((F.symm ⟨y, inc y hy⟩ : E₂) : A) ∈ E₁) (x : E₁) :
    (((restrictRingEquivSubfield inc F h1 h2).symm x : E₁) : A) = F.symm ⟨x, inc x x.2⟩ := rfl

end SubfieldAutomorphismRestriction

end G
end PadicSections

end
