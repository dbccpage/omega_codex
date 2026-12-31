import Mathlib

namespace PadicSections
namespace G

variable {L A : Type} [Field L] [Field A] [Algebra L A]

def intermediateFieldPreimage₂ (f : A ≃+* A) (hf : ∀ y : L, ∃ y' : L, f (algebraMap L A y) = algebraMap L A y')
    (F : IntermediateField L A) : IntermediateField L A :=
  { Subfield.comap f.toRingHom F.toSubfield with
    algebraMap_mem' := fun y => by
      obtain ⟨y', h⟩ := hf y
      show f (algebraMap L A y) ∈ F
      rw [h]; exact F.algebraMap_mem y' }

theorem intermediateFieldPreimage₂_mem (f : A ≃+* A) (hf : ∀ y : L, ∃ y' : L, f (algebraMap L A y) = algebraMap L A y')
    (F : IntermediateField L A) (x : A) : x ∈ intermediateFieldPreimage₂ f hf F ↔ f x ∈ F := Iff.rfl

noncomputable def inducedBaseAut (f : A ≃+* A)
    (hf : ∀ y : L, ∃ y' : L, f (algebraMap L A y) = algebraMap L A y')
    (hfs : ∀ y : L, ∃ y' : L, f.symm (algebraMap L A y) = algebraMap L A y') : L ≃+* L where
  toFun y := (hf y).choose
  invFun y := (hfs y).choose
  left_inv y := by
    apply (algebraMap L A).injective
    rw [← (hfs _).choose_spec, ← (hf y).choose_spec, RingEquiv.symm_apply_apply]
  right_inv y := by
    apply (algebraMap L A).injective
    rw [← (hf _).choose_spec, ← (hfs y).choose_spec, RingEquiv.apply_symm_apply]
  map_mul' x y := by
    apply (algebraMap L A).injective
    rw [← (hf _).choose_spec, map_mul, map_mul, map_mul, ← (hf x).choose_spec, ← (hf y).choose_spec]
  map_add' x y := by
    apply (algebraMap L A).injective
    rw [← (hf _).choose_spec, map_add, map_add, map_add, ← (hf x).choose_spec, ← (hf y).choose_spec]

theorem inducedBaseAut_spec (f : A ≃+* A)
    (hf : ∀ y : L, ∃ y' : L, f (algebraMap L A y) = algebraMap L A y')
    (hfs : ∀ y : L, ∃ y' : L, f.symm (algebraMap L A y) = algebraMap L A y') (y : L) :
    algebraMap L A (inducedBaseAut f hf hfs y) = f (algebraMap L A y) :=
  (hf y).choose_spec.symm

theorem inducedBaseAut_symm_spec (f : A ≃+* A)
    (hf : ∀ y : L, ∃ y' : L, f (algebraMap L A y) = algebraMap L A y')
    (hfs : ∀ y : L, ∃ y' : L, f.symm (algebraMap L A y) = algebraMap L A y') (y : L) :
    algebraMap L A ((inducedBaseAut f hf hfs).symm y) = f.symm (algebraMap L A y) :=
  (hfs y).choose_spec.symm

def equivIntermediateFieldImage (f : A ≃+* A)
    (hfs : ∀ y : L, ∃ y' : L, f.symm (algebraMap L A y) = algebraMap L A y')
    (F : IntermediateField L A) : F ≃+* intermediateFieldPreimage₂ f.symm hfs F where
  toFun x := ⟨f x, by rw [intermediateFieldPreimage₂_mem, RingEquiv.symm_apply_apply]; exact x.2⟩
  invFun y := ⟨f.symm y, y.2⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  map_mul' x y := by ext; simp
  map_add' x y := by ext; simp

theorem equivIntermediateFieldImage_coe (f : A ≃+* A)
    (hfs : ∀ y : L, ∃ y' : L, f.symm (algebraMap L A y) = algebraMap L A y')
    (F : IntermediateField L A) (x : F) : ((equivIntermediateFieldImage f hfs F x : intermediateFieldPreimage₂ f.symm hfs F) : A) = f x :=
  rfl

theorem equivIntermediateFieldImage_symm_coe (f : A ≃+* A)
    (hfs : ∀ y : L, ∃ y' : L, f.symm (algebraMap L A y) = algebraMap L A y')
    (F : IntermediateField L A) (x : intermediateFieldPreimage₂ f.symm hfs F) :
    (((equivIntermediateFieldImage f hfs F).symm x : F) : A) = f.symm x :=
  rfl

end G
end PadicSections
