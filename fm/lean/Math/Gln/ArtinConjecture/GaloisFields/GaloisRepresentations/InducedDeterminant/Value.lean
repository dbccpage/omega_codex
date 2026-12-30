import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedDeterminant.Statement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.InducedDetHeckeCharacter
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Ine IsFrob Rep)
open ArtinGalois.Fam
open ArtinGalois.Fam.InducedDetHeckeCharacter (rd)

theorem rd_val_eq_det_indRep {B : Base} {D : Datum B} (A : F0 D) (η : A.Wax →* (Ql B.p)ˣ) (g : AbsGaloisRat) :
    (rd A η g).val 0 0 = (ArtinGalois.Data.IndRep A.t (D.kF ⊔ A.M) (A.psiEta η) g).val.det := by
  simp [rd, Matrix.scalar_apply]

theorem gal_anti' {k L : Fld} (h : k ≤ L) : Gal L ≤ Gal k := IntermediateField.fixingSubgroup_le h

theorem numberField_kF {B : Base} (D : Datum B) : NumberField D.kF := by
  have : FiniteDimensional ℚ D.K := D.nK.to_finiteDimensional
  have le : D.kF ≤ D.K := sup_le D.hEK D.hFK
  exact { to_charZero := inferInstance,
          to_finiteDimensional := FiniteDimensional.of_injective (IntermediateField.inclusion le).toLinearMap
            (IntermediateField.inclusion le).injective }

end ArtinGaloisProofs.InducedDetHeckeCharacter
