import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalInduction.RelativeIndex
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.LocalInductionOfCharacter
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob Rep Ine)
open ArtinGalois.Fam
open LocalCorrespondence (lf)

theorem finrank_rel {K L : Fld} [NumberField K] (h : K ≤ L) :
    letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
    Module.finrank K L = (Gal L).relIndex (Gal K) := by
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq (fun x => by
    apply Subtype.ext
    simp [RingHom.algebraMap_toAlgebra])
  have h1 := Module.finrank_mul_finrank ℚ K L
  have hK : Module.finrank ℚ K = (Gal K).index := IntermediateField.finrank_eq_fixingSubgroup_index (L := K)
  have hL : Module.finrank ℚ L = (Gal L).index := IntermediateField.finrank_eq_fixingSubgroup_index (L := L)
  have h2 := Subgroup.relIndex_mul_index (gal_anti h)
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  rw [hK, hL, ← h2, mul_comm] at h1
  rw [hK] at hpos
  exact Nat.eq_of_mul_eq_mul_right hpos h1

end ArtinGaloisProofs.LocalInductionOfCharacter
