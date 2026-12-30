import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace ProSigmaTower

variable {L A LN AN : Type} [Field L] [Field A] [Algebra L A] [Field LN] [Field AN] [Algebra LN AN]

def intermediateFieldImageRingEquiv₂ (thL : L ≃+* LN) (Φ : A ≃+* AN)
    (hΦ : ∀ y, Φ (algebraMap L A y) = algebraMap LN AN (thL y)) (E : IntermediateField L A) :
    IntermediateField LN AN :=
  (E.toSubfield.map Φ.toRingHom).toIntermediateField fun y =>
    Subfield.mem_map.2 ⟨algebraMap L A (thL.symm y), E.algebraMap_mem _, by
      change Φ _ = _
      rw [hΦ, RingEquiv.apply_symm_apply]⟩

theorem mem_intermediateFieldImage_iff (thL : L ≃+* LN) (Φ : A ≃+* AN)
    (hΦ : ∀ y, Φ (algebraMap L A y) = algebraMap LN AN (thL y)) (E : IntermediateField L A) (b : AN) :
    b ∈ intermediateFieldImageRingEquiv₂ thL Φ hΦ E ↔ Φ.symm b ∈ E := by
  change b ∈ E.toSubfield.map Φ.toRingHom ↔ _
  rw [Subfield.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    change Φ.symm (Φ x) ∈ E
    rw [RingEquiv.symm_apply_apply]
    exact hx
  · intro h
    exact ⟨_, h, Φ.apply_symm_apply b⟩

def ringEquivRestrictIntermediateField₂ (thL : L ≃+* LN) (Φ : A ≃+* AN)
    (hΦ : ∀ y, Φ (algebraMap L A y) = algebraMap LN AN (thL y)) (E : IntermediateField L A) :
    E ≃+* intermediateFieldImageRingEquiv₂ thL Φ hΦ E where
  toFun a := ⟨Φ a, (mem_intermediateFieldImage_iff thL Φ hΦ E _).2 (by rw [RingEquiv.symm_apply_apply]; exact a.2)⟩
  invFun b := ⟨Φ.symm b, (mem_intermediateFieldImage_iff thL Φ hΦ E _).1 b.2⟩
  left_inv a := Subtype.ext (Φ.symm_apply_apply a.1)
  right_inv b := Subtype.ext (Φ.apply_symm_apply b.1)
  map_mul' a b := Subtype.ext (map_mul Φ a.1 b.1)
  map_add' a b := Subtype.ext (map_add Φ a.1 b.1)

theorem ringEquivRestrictIntermediateField₂_alg (thL : L ≃+* LN) (Φ : A ≃+* AN)
    (hΦ : ∀ y, Φ (algebraMap L A y) = algebraMap LN AN (thL y)) (E : IntermediateField L A) (y : L) :
    ringEquivRestrictIntermediateField₂ thL Φ hΦ E (algebraMap L E y) = algebraMap LN _ (thL y) :=
  Subtype.ext (hΦ y)

theorem ringEquivRestrictIntermediateField₂_coe (thL : L ≃+* LN) (Φ : A ≃+* AN)
    (hΦ : ∀ y, Φ (algebraMap L A y) = algebraMap LN AN (thL y)) (E : IntermediateField L A) (a : E) :
    ((ringEquivRestrictIntermediateField₂ thL Φ hΦ E a : intermediateFieldImageRingEquiv₂ thL Φ hΦ E) : AN) = Φ a := rfl

end ProSigmaTower
end G
end PadicSections
