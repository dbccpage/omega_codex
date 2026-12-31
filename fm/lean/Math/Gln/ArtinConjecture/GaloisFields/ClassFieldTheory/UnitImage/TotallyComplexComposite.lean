import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.UnitImage.ClosedSubgroupIndex
set_option autoImplicit false
open NumberField
noncomputable section
namespace ArtinGaloisProofs.InertiaFiniteIndex
open ArtinGalois.Fam
open DworkFamily.St (Qb Zb AbsGaloisRat Gal Fld)

section fields
variable {B : Base} {D : Datum B} (A : F0 D)

theorem field_le_extendedField : A.M ≤ A.Mt := by
  intro x hx
  rw [← InfiniteGalois.fixedField_fixingSubgroup A.Mt, IntermediateField.mem_fixedField_iff]
  intro g hg
  obtain ⟨hF, hcc, -⟩ := (A.hMt g).1 hg
  have hgM : g ∈ Gal A.M := (A.hM g).2 ⟨hF, hcc⟩
  exact (mem_fixingSubgroup_iff _).1 hgM x hx

theorem fd_M : FiniteDimensional ℚ A.M := by
  have := A.finiteDimensional_Mt
  exact FiniteDimensional.of_injective (IntermediateField.inclusion (field_le_extendedField A)).toLinearMap
    (IntermediateField.inclusion (field_le_extendedField A)).injective

theorem fd_G : FiniteDimensional ℚ ↥(D.kF ⊔ A.M : Fld) := by
  have := fd_M A
  unfold Datum.kF
  infer_instance

theorem nf_G : NumberField ↥(D.kF ⊔ A.M : Fld) := by
  have := fd_G A
  exact ⟨⟩

theorem isTotallyComplex_sup : IsTotallyComplex ↥(D.kF ⊔ A.M : Fld) := by
  have h : B.E ≤ (D.kF ⊔ A.M : Fld) := le_trans (by unfold Datum.kF; exact le_sup_left) le_sup_left
  let _ : Algebra B.E ↥(D.kF ⊔ A.M : Fld) := (IntermediateField.inclusion h).toRingHom.toAlgebra
  exact isTotallyComplex_of_algebra B.E ↥(D.kF ⊔ A.M : Fld)
end fields

end ArtinGaloisProofs.InertiaFiniteIndex
