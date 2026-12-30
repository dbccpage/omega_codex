import Gln.ArtinConjecture.GaloisFields.Families.RestrictionCorestriction.MapsOnFunctions
set_option autoImplicit false
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ResCorCochainOperators
open ArtinGalois.Fam
open DworkFamily.St (Ql)

variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)} {cc : ℕ}
variable (H0 : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c 0 ⧸ 𝔞) (fun u : LevelSubgroup D 0 cc => pPart D u.1) (fun u => inverseNebentypus D c 0 𝔞 u.1))
  (Hn : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ bI D c n 𝔞) (fun u : LevelSubgroup D n cc => pPart D u.1)
    (fun u => inverseNebentypus D c n (bI D c n 𝔞) u.1))
  (Y : Finset (FiniteAdelicGL₁₁ D)) (hY : IsLeftCosetRepresentatives (LevelSubgroup D 0 cc) (LevelSubgroup D n cc) Y)

lemma eM_symm_smul (r : LevelWeightDiamondAlgebra D c n ⧸ bI D c n 𝔞) (y : LatticeCoefficientModule D c W0 0 𝔞) :
    (eM D c W0 n 𝔞).symm (quotientToLevelZeroQuotient D c n 𝔞 r • y) = r • (eM D c W0 n 𝔞).symm y := by
  apply (eM D c W0 n 𝔞).injective
  rw [LinearEquiv.apply_symm_apply, eM_smul, LinearEquiv.apply_symm_apply]

def restrictionSemilinear : SemilinearUp (quotientToLevelZeroQuotient D c n 𝔞) (FuR D (LevelSubgroup D 0 cc) (coefficientModuleRep D c W0 0 𝔞 cc))
    (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc)) where
  f := { toFun := fun f => restrictionOnFunctions H0 Hn f
         map_zero' := Subtype.ext (funext fun g => map_zero _)
         map_add' := fun f f' => Subtype.ext (funext fun g => map_add _ _ _) }
  sm r f := Subtype.ext (funext fun g => eM_symm_smul _ _)
  eq γ f := rfl

def corestrictionSemilinear : SemilinearDown (quotientToLevelZeroQuotient D c n 𝔞) (FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc))
    (FuR D (LevelSubgroup D 0 cc) (coefficientModuleRep D c W0 0 𝔞 cc)) where
  f := { toFun := fun f => corestrictionOnFunctions H0 Hn Y hY f
         map_zero' := Subtype.ext (funext fun g => by
           show ∑ y ∈ Y, corestrictionSummand _ g y = 0
           exact Finset.sum_eq_zero fun y _ => by simp [corestrictionSummand])
         map_add' := fun f f' => Subtype.ext (funext fun g => by
           show ∑ y ∈ Y, corestrictionSummand _ g y = ∑ y ∈ Y, corestrictionSummand f g y + ∑ y ∈ Y, corestrictionSummand f' g y
           rw [← Finset.sum_add_distrib]
           exact Finset.sum_congr rfl fun y _ => by simp [corestrictionSummand]) }
  sm r f := Subtype.ext (funext fun g => by
    show ∑ y ∈ Y, corestrictionSummand _ g y = quotientToLevelZeroQuotient D c n 𝔞 r • ∑ y ∈ Y, corestrictionSummand f g y
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun y _ => by
      show r0 W0 𝔞 cc y (eM D c W0 n 𝔞 (r • f.1 (g * y))) = _
      rw [eM_smul, map_smul]; rfl)
  eq γ f := Subtype.ext (funext fun g => by
    show ∑ y ∈ Y, corestrictionSummand _ g y = ∑ y ∈ Y, corestrictionSummand f _ y
    exact Finset.sum_congr rfl fun y _ => by simp only [corestrictionSummand, mul_assoc]; rfl)

end ArtinGaloisProofs.ResCorCochainOperators
