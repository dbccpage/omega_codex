import Gln.ArtinConjecture.GaloisFields.Families.ArithmeticPoints.Statement
import Gln.ArtinConjecture.GaloisFields.Families.DihedralFamily.QuadraticDatum
set_option autoImplicit false
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal IsFrob)
noncomputable section

namespace ArtinGaloisProofs.DescentFrobenius

theorem eq_of_isCharFieldExtension {B : Base} {D : Datum B} (A : F0 D) (K2 : Fld) (h : A.IsCharFieldExtension K2) : K2 = ArtinGaloisProofs.DescentQuadraticField.K2 A := by
  have e : K2.fixingSubgroup = (ArtinGaloisProofs.DescentQuadraticField.K2 A).fixingSubgroup := by
    ext g
    exact (h g).trans (ArtinGaloisProofs.DescentQuadraticField.gal_K2 A g).symm
  rw [← InfiniteGalois.fixedField_fixingSubgroup K2, e, InfiniteGalois.fixedField_fixingSubgroup]

end ArtinGaloisProofs.DescentFrobenius

theorem ArtinGalois.Fam.HeckePointsOverArithmetic.pFrob_holds : ArtinGalois.Fam.HeckePointsOverArithmetic.FrobeniusInQuadraticExtension := by
  unfold ArtinGalois.Fam.HeckePointsOverArithmetic.FrobeniusInQuadraticExtension
  intro B D A K2 _ _ hKw
  obtain rfl := ArtinGaloisProofs.DescentFrobenius.eq_of_isCharFieldExtension A K2 hKw
  refine Filter.Eventually.of_forall fun w P g hl hf => ?_
  obtain ⟨w', hl', _, h1, h2⟩ := ArtinGaloisProofs.DescentQuadraticField.frob_K2 A w P g hl hf
  exact ⟨w', hl', h1, h2⟩
