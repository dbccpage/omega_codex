import Gln.ArtinConjecture.GaloisFields.Families.RestrictionCorestriction.SemilinearMaps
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

def resCorLinearMap : Fu D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc) →ₗ[LevelWeightDiamondAlgebra D c n ⧸ bI D c n 𝔞]
    Fu D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc) where
  toFun f := (restrictionSemilinear H0 Hn).f ((corestrictionSemilinear H0 Hn Y hY).f f)
  map_add' f f' := by simp only [map_add]
  map_smul' r f := by
    show (restrictionSemilinear H0 Hn).f ((corestrictionSemilinear H0 Hn Y hY).f (r • f)) = r • (restrictionSemilinear H0 Hn).f ((corestrictionSemilinear H0 Hn Y hY).f f)
    rw [(corestrictionSemilinear H0 Hn Y hY).sm, (restrictionSemilinear H0 Hn).sm]

def resCorRepHom : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc) :=
  Rep.ofHom ⟨resCorLinearMap H0 Hn Y hY, fun γ => LinearMap.ext fun f => by
    show (restrictionSemilinear H0 Hn).f ((corestrictionSemilinear H0 Hn Y hY).f _) = _
    rw [(corestrictionSemilinear H0 Hn Y hY).eq, (restrictionSemilinear H0 Hn).eq]; rfl⟩

include H0 in
lemma positiveMonoidAction_eq_eM_symm_corT (f : Fu D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc)) (g x : FiniteAdelicGL₁₁ D) (hx : x ∈ LevelSubgroup D 0 cc) :
    positiveMonoidAction D c W0 n (bI D c n 𝔞) x (f.1 (g * x)) = (eM D c W0 n 𝔞).symm (corestrictionSummand f g x) := by
  apply (eM D c W0 n 𝔞).injective
  rw [LinearEquiv.apply_symm_apply, eM_positiveMonoidAction H0 (m := f.1 (g * x)) ⟨x, hx⟩, corestrictionSummand, r0_of ⟨x, hx⟩]

lemma isResCorOperator_resCorRepHom : IsResCorOperator D c W0 n (bI D c n 𝔞) cc (resCorRepHom H0 Hn Y hY) := by
  intro Rs h1 h2 f g
  show (eM D c W0 n 𝔞).symm (∑ y ∈ Y, corestrictionSummand f g y) = _
  rw [map_sum]
  have hF : ∀ x ∈ LevelSubgroup D 0 cc, ∀ h ∈ LevelSubgroup D n cc, positiveMonoidAction D c W0 n (bI D c n 𝔞) (x * h) (f.1 (g * (x * h))) =
      positiveMonoidAction D c W0 n (bI D c n 𝔞) x (f.1 (g * x)) := fun x hx h hh => by
    rw [positiveMonoidAction_eq_eM_symm_corT H0 f g _ ((LevelSubgroup D 0 cc).mul_mem hx (levelSubgroup_le₂ hh)), positiveMonoidAction_eq_eM_symm_corT H0 f g x hx, corestrictionSummand_mul H0 Hn f g x hx h hh]
  rw [← sum_reps levelSubgroup_le₂ hY ⟨h1, h2⟩ _ hF]
  exact Finset.sum_congr rfl fun y hy => (positiveMonoidAction_eq_eM_symm_corT H0 f g y (hY.1 y hy)).symm

lemma cor_res : chD (corestrictionSemilinear H0 Hn Y hY) ≫ chU (restrictionSemilinear H0 Hn) = cochainMapOfHom D (resCorRepHom H0 Hn Y hY) :=
  cochainDown_comp_cochainUp _ _ _ fun _ => rfl

end ArtinGaloisProofs.ResCorCochainOperators
