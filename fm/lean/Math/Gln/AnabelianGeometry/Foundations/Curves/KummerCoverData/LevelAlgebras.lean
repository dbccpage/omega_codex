import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerCoverData.Statement

noncomputable section

set_option warn.classDefReducibility false
set_option linter.style.haveILetI false

namespace PadicSections
namespace G

open PadicSections.B PadicSections.O

section Alg
variable {ka K : Type} [Finite ka] [Field K] {l : ℕ}

def inclusionAlgebra {F E : IntermediateField K (M ka K l)} (hle : F ≤ E) : Algebra F E :=
  (IntermediateField.inclusion hle).toRingHom.toAlgebra

def lowerConstantsAlgebra {F E : IntermediateField K (M ka K l)} (hle : F ≤ E) : Algebra (towerFieldConstants F) E :=
  ((IntermediateField.inclusion hle).toRingHom.comp (algebraMap (towerFieldConstants F) F)).toAlgebra

theorem isScalarTower_lowerConstants_inclusion {F E : IntermediateField K (M ka K l)} (hle : F ≤ E) :
    @IsScalarTower (towerFieldConstants F) F E _ (inclusionAlgebra hle).toSMul (lowerConstantsAlgebra hle).toSMul :=
  @IsScalarTower.of_algebraMap_eq (towerFieldConstants F) F E _ _ _ _ (inclusionAlgebra hle) (lowerConstantsAlgebra hle)
    (fun _ => rfl)

theorem isScalarTower_base_inclusion {F E : IntermediateField K (M ka K l)} (hle : F ≤ E) :
    @IsScalarTower K F E _ (inclusionAlgebra hle).toSMul _ :=
  @IsScalarTower.of_algebraMap_eq K F E _ _ _ _ (inclusionAlgebra hle) _ (fun _ => rfl)

theorem adjoin_singleton_eq_top_of_eq_adjoin_union {F E : IntermediateField K (M ka K l)} (hle : F ≤ E) (y : M ka K l) (hy : y ∈ E)
    (hE : E = IntermediateField.adjoin K ((F : Set (M ka K l)) ∪ {y})) :
    @IntermediateField.adjoin F _ E _ (inclusionAlgebra hle) {(⟨y, hy⟩ : E)} = ⊤ := by
  letI := inclusionAlgebra hle
  haveI := isScalarTower_base_inclusion hle
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  have hle2 : IntermediateField.adjoin K ((F : Set (M ka K l)) ∪ {y}) ≤
      ((IntermediateField.adjoin F {(⟨y, hy⟩ : E)}).restrictScalars K).map E.val := by
    rw [IntermediateField.adjoin_le_iff]
    rintro s (hs | hs)
    · refine (IntermediateField.mem_map _).2 ⟨algebraMap F E ⟨s, hs⟩, ?_, rfl⟩
      exact IntermediateField.algebraMap_mem (IntermediateField.adjoin F {(⟨y, hy⟩ : E)}) (⟨s, hs⟩ : F)
    · rw [Set.mem_singleton_iff] at hs
      subst hs
      exact (IntermediateField.mem_map _).2 ⟨⟨s, hy⟩, IntermediateField.mem_adjoin_simple_self F _, rfl⟩
  obtain ⟨t, ht, hxt⟩ := (IntermediateField.mem_map _).1 (hle2 (hE ▸ hx))
  have : t = ⟨x, hx⟩ := Subtype.ext hxt
  subst this
  exact ht

end Alg

end G
end PadicSections

end
