import Mathlib

noncomputable section

namespace PadicSections
namespace G
namespace RestrictionFixedFieldEquiv

variable {L A : Type} [Field L] [Field A] [Algebra L A] {T₀ T₁ : IntermediateField L A}

theorem fix_eq (h : T₀ ≤ T₁) [IsGalois L T₁] (f : (T₁ ≃ₐ[L] T₁) →* (T₀ ≃ₐ[L] T₀))
    (hf : ∀ (σ : T₁ ≃ₐ[L] T₁) (y : T₀) (y' : T₁), (y' : A) = (y : A) →
      ((f σ y : T₀) : A) = ((σ y' : T₁) : A))
    (hs : Function.Surjective f) (N : Subgroup (T₀ ≃ₐ[L] T₀)) :
    (IntermediateField.fixedField N).map (IntermediateField.inclusion h) =
      IntermediateField.fixedField (N.comap f) := by
  set ι := IntermediateField.inclusion h
  have key : ∀ (σ : T₁ ≃ₐ[L] T₁) (y : T₀), ((f σ y : T₀) : A) = ((σ (ι y) : T₁) : A) :=
    fun σ y => hf σ y (ι y) rfl
  ext x
  rw [IntermediateField.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [IntermediateField.mem_fixedField_iff] at hy ⊢
    intro σ hσ
    apply Subtype.ext
    rw [← key]
    exact (congrArg Subtype.val (hy (f σ) hσ)).trans rfl
  · intro hx
    rw [IntermediateField.mem_fixedField_iff] at hx
    have hx0 : x ∈ ι.fieldRange := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup ι.fieldRange,
        IntermediateField.mem_fixedField_iff]
      intro σ hσ
      apply hx σ
      have h1 : f σ = 1 := by
        ext y
        rw [key]
        have := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ (ι y) ⟨y, rfl⟩
        rw [this]
        rfl
      show f σ ∈ N
      rw [h1]; exact N.one_mem
    obtain ⟨y, rfl⟩ := hx0
    refine ⟨y, ?_, rfl⟩
    rw [IntermediateField.mem_fixedField_iff]
    intro τ hτ
    obtain ⟨σ, rfl⟩ := hs τ
    apply Subtype.ext
    rw [key]
    exact (congrArg Subtype.val (hx σ hτ)).trans rfl

def fixEquiv (h : T₀ ≤ T₁) [IsGalois L T₁] (f : (T₁ ≃ₐ[L] T₁) →* (T₀ ≃ₐ[L] T₀))
    (hf : ∀ (σ : T₁ ≃ₐ[L] T₁) (y : T₀) (y' : T₁), (y' : A) = (y : A) →
      ((f σ y : T₀) : A) = ((σ y' : T₁) : A))
    (hs : Function.Surjective f) (N : Subgroup (T₀ ≃ₐ[L] T₀)) :
    IntermediateField.fixedField (N.comap f) ≃ₐ[L] IntermediateField.fixedField N :=
  (((IntermediateField.fixedField N).equivMap (IntermediateField.inclusion h)).trans
    (IntermediateField.equivOfEq (fix_eq h f hf hs N))).symm

end RestrictionFixedFieldEquiv
end G
end PadicSections

end
