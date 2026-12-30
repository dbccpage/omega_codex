import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace NormalSubfieldRestriction

variable {L A : Type} [Field L] [Field A] [Algebra L A] {E F : IntermediateField L A}

theorem keeps (hle : F ≤ E) [IsGalois L E] [Normal L F] (σ : E ≃ₐ[L] E) {y : A} (hy : y ∈ F) :
    ((σ ⟨y, hle hy⟩ : E) : A) ∈ F := by
  have hn : Normal L (IntermediateField.restrict hle) :=
    Normal.of_algEquiv (IntermediateField.restrictAlgEquiv hle)
  have hm := (IntermediateField.normal_iff_forall_map_le'.1 hn) σ
  have h1 : (⟨y, hle hy⟩ : E) ∈ IntermediateField.restrict hle :=
    (IntermediateField.mem_restrict hle _).2 hy
  exact (IntermediateField.mem_restrict hle _).1 (hm ((IntermediateField.mem_map _).2 ⟨_, h1, rfl⟩))

variable (hle : F ≤ E) [IsGalois L E] [Normal L F]

def resHom (σ : E ≃ₐ[L] E) : F →ₐ[L] F :=
  ((E.val.comp (σ : E →ₐ[L] E)).comp (IntermediateField.inclusion hle)).codRestrict F.toSubalgebra
    (fun y => keeps hle σ y.2)

def res : (E ≃ₐ[L] E) →* (F ≃ₐ[L] F) where
  toFun σ := AlgEquiv.ofAlgHom (resHom hle σ) (resHom hle σ.symm)
    (AlgHom.ext fun y => Subtype.ext (by
      show ((σ (σ.symm ⟨(y : A), hle y.2⟩) : E) : A) = y
      rw [AlgEquiv.apply_symm_apply]))
    (AlgHom.ext fun y => Subtype.ext (by
      show ((σ.symm (σ ⟨(y : A), hle y.2⟩) : E) : A) = y
      rw [AlgEquiv.symm_apply_apply]))
  map_one' := AlgEquiv.ext fun y => Subtype.ext rfl
  map_mul' σ τ := AlgEquiv.ext fun y => Subtype.ext rfl

theorem res_apply (σ : E ≃ₐ[L] E) (y : F) :
    ((res hle σ y : F) : A) = ((σ ⟨y, hle y.2⟩ : E) : A) := rfl

theorem fix_iff (H : Subgroup (E ≃ₐ[L] E))
    (hker : ∀ σ : E ≃ₐ[L] E, (∀ y : F, σ ⟨y, hle y.2⟩ = ⟨y, hle y.2⟩) → σ ∈ H) (x : A) :
    (∃ h : x ∈ E, (⟨x, h⟩ : E) ∈ IntermediateField.fixedField H) ↔
      (∃ h : x ∈ F, (⟨x, h⟩ : F) ∈ IntermediateField.fixedField (H.map (res hle))) := by
  constructor
  · rintro ⟨hx, hfix⟩
    have hsub : (IntermediateField.restrict hle).fixingSubgroup ≤ H := by
      intro σ hσ
      rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
      exact hker σ fun y => hσ _ ((IntermediateField.mem_restrict hle _).2 y.2)
    have h2 : (⟨x, hx⟩ : E) ∈ IntermediateField.fixedField
        (IntermediateField.restrict hle).fixingSubgroup := by
      rw [IntermediateField.mem_fixedField_iff]
      intro σ hσ
      exact (IntermediateField.mem_fixedField_iff _ _).1 hfix σ (hsub hσ)
    rw [InfiniteGalois.fixedField_fixingSubgroup] at h2
    have hxF : x ∈ F := (IntermediateField.mem_restrict hle _).1 h2
    refine ⟨hxF, ?_⟩
    rw [IntermediateField.mem_fixedField_iff]
    rintro τ ⟨σ, hσ, rfl⟩
    apply Subtype.ext
    rw [res_apply]
    exact congrArg Subtype.val ((IntermediateField.mem_fixedField_iff _ _).1 hfix σ hσ)
  · rintro ⟨hx, hfix⟩
    refine ⟨hle hx, ?_⟩
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    apply Subtype.ext
    have := congrArg Subtype.val
      ((IntermediateField.mem_fixedField_iff _ _).1 hfix (res hle σ) ⟨σ, hσ, rfl⟩)
    rw [res_apply] at this
    exact this

end NormalSubfieldRestriction
end G
end PadicSections

end
