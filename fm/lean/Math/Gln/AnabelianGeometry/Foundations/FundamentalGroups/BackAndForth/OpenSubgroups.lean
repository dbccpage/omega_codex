import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.BackAndForth.GaloisRestriction

noncomputable section

namespace PadicSections
namespace G
namespace OpenSubgroupFixedField

open NormalSubfieldRestriction

variable {L A : Type} [Field L] [Field A] [Algebra L A]

def eqv {E F : IntermediateField L A} (X : IntermediateField L E) (Y : IntermediateField L F)
    (hXY : ∀ x : A, (∃ h : x ∈ E, (⟨x, h⟩ : E) ∈ X) ↔ (∃ h : x ∈ F, (⟨x, h⟩ : F) ∈ Y)) :
    X ≃ₐ[L] Y where
  toFun a := ⟨⟨a.1.1, ((hXY a.1.1).1 ⟨a.1.2, a.2⟩).1⟩, ((hXY a.1.1).1 ⟨a.1.2, a.2⟩).2⟩
  invFun b := ⟨⟨b.1.1, ((hXY b.1.1).2 ⟨b.1.2, b.2⟩).1⟩, ((hXY b.1.1).2 ⟨b.1.2, b.2⟩).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

variable {E F : IntermediateField L A} (hle : F ≤ E) [IsGalois L E] [Normal L F]

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem stage (hsurj : ∀ τ : F ≃ₐ[L] F, ∃ σ, res hle σ = τ)
    (H : Subgroup (E ≃ₐ[L] E)) (hH : IsOpen (H : Set (E ≃ₐ[L] E)))
    (hsub : ∀ x : E, x ∈ IntermediateField.fixedField H → (x : A) ∈ F) :
    (∀ σ : E ≃ₐ[L] E, (∀ y : F, σ ⟨y, hle y.2⟩ = ⟨y, hle y.2⟩) → σ ∈ H) ∧
      IsOpen ((H.map (res hle) : Subgroup (F ≃ₐ[L] F)) : Set (F ≃ₐ[L] F)) := by
  have hcl : IsClosed (H : Set (E ≃ₐ[L] E)) := H.isClosed_of_isOpen hH
  have hfs : (IntermediateField.fixedField H).fixingSubgroup = H :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H, hcl⟩
  have memH : ∀ σ : E ≃ₐ[L] E, (∀ x ∈ IntermediateField.fixedField H, σ x = x) → σ ∈ H := by
    intro σ h
    rw [← hfs]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 h
  have hker : ∀ σ : E ≃ₐ[L] E, (∀ y : F, σ ⟨y, hle y.2⟩ = ⟨y, hle y.2⟩) → σ ∈ H :=
    fun σ hσ => memH σ fun x hx => hσ ⟨(x : A), hsub x hx⟩
  refine ⟨hker, ?_⟩
  obtain ⟨E₀, hfin, hE₀⟩ := (krullTopology_mem_nhds_one_iff L E _).1 (hH.mem_nhds H.one_mem)
  have hXE : IntermediateField.fixedField H ≤ E₀ := by
    intro x hx
    rw [← InfiniteGalois.fixedField_fixingSubgroup E₀, IntermediateField.mem_fixedField_iff]
    intro σ hσ
    exact (IntermediateField.mem_fixedField_iff _ _).1 hx σ (hE₀ hσ)
  have : FiniteDimensional L (IntermediateField.fixedField H) :=
    Module.Finite.of_injective (IntermediateField.inclusion hXE).toLinearMap
      (IntermediateField.inclusion hXE).injective
  have hXY := fix_iff hle H hker
  have : FiniteDimensional L (IntermediateField.fixedField (H.map (res hle))) :=
    (eqv _ _ hXY).toLinearEquiv.finiteDimensional
  refine Subgroup.isOpen_mono ?_
    (IntermediateField.fixingSubgroup_isOpen (IntermediateField.fixedField (H.map (res hle))))
  intro τ hτ
  obtain ⟨σ, rfl⟩ := hsurj τ
  refine ⟨σ, memH σ ?_, rfl⟩
  intro x hx
  obtain ⟨h1, hy⟩ := (hXY x).1 ⟨x.2, hx⟩
  have := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hτ _ hy
  have h2 := congrArg Subtype.val this
  rw [res_apply] at h2
  exact Subtype.ext h2

end OpenSubgroupFixedField
end G
end PadicSections

end
