import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.Layer

noncomputable section

namespace PadicSections
namespace G

section Fin

variable {L M : Type} [Field L] [Field M] [Algebra L M] [IsGalois L M] (N : IntermediateField L M)
  (U : Subgroup (M ≃ₐ[L] M)) (hUo : IsOpen (U : Set (M ≃ₐ[L] M))) (hU : U ≤ N.fixingSubgroup)
  (hn : ∀ h ∈ N.fixingSubgroup, ∀ u ∈ U, h * u * h⁻¹ ∈ U)

include hUo in
theorem finiteDimensional_fixedField_over_base : FiniteDimensional L (IntermediateField.fixedField U) := by
  let Uc : ClosedSubgroup (M ≃ₐ[L] M) := ⟨U, Subgroup.isClosed_of_isOpen U hUo⟩
  have e : (IntermediateField.fixedField Uc.toSubgroup).fixingSubgroup = Uc.toSubgroup :=
    InfiniteGalois.fixingSubgroup_fixedField Uc
  have hop : IsOpen (IntermediateField.fixedField Uc.toSubgroup).fixingSubgroup.carrier := by
    rw [e]
    exact hUo
  exact (InfiniteGalois.isOpen_iff_finite _).1 hop

include hUo in
theorem finiteDimensional_fixedField_over_intermediate :
    letI : Algebra N (IntermediateField.fixedField U) := (IntermediateField.inclusion (le_fixedField_of_le_fixingSubgroup N U hU)).toRingHom.toAlgebra
    FiniteDimensional N (IntermediateField.fixedField U) := by
  letI : Algebra N (IntermediateField.fixedField U) := (IntermediateField.inclusion (le_fixedField_of_le_fixingSubgroup N U hU)).toRingHom.toAlgebra
  haveI : IsScalarTower L N (IntermediateField.fixedField U) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI := finiteDimensional_fixedField_over_base U hUo
  exact Module.Finite.of_restrictScalars_finite L N (IntermediateField.fixedField U)

include hUo hn in
theorem isGalois_fixedField_over_intermediate :
    letI : Algebra N (IntermediateField.fixedField U) := (IntermediateField.inclusion (le_fixedField_of_le_fixingSubgroup N U hU)).toRingHom.toAlgebra
    IsGalois N (IntermediateField.fixedField U) := by
  letI : Algebra N (IntermediateField.fixedField U) := (IntermediateField.inclusion (le_fixedField_of_le_fixingSubgroup N U hU)).toRingHom.toAlgebra
  haveI := finiteDimensional_fixedField_over_intermediate N U hUo hU
  apply IsGalois.of_fixedField_eq_bot
  rw [eq_bot_iff]
  intro x hx
  have hxN : (x : M) ∈ N := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup N, IntermediateField.mem_fixedField_iff]
    intro σ hσ
    have := (IntermediateField.mem_fixedField_iff _ _).1 hx (restrictToFixedFieldLayer N U hU hn σ hσ) (Subgroup.mem_top _)
    exact congrArg Subtype.val this
  rw [IntermediateField.mem_bot]
  exact ⟨⟨x, hxN⟩, Subtype.ext rfl⟩

end Fin

end G
end PadicSections
