import Gln.ArtinConjecture.GaloisFields.Families.RestrictionCorestriction.SemilinearCochains
import Gln.ArtinConjecture.GaloisFields.Families.RestrictionCorestriction.CoefficientComparison
import Gln.ArtinConjecture.GaloisFields.Families.RestrictionCorestriction.CosetRepresentatives
set_option autoImplicit false
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ResCorCochainOperators
open ArtinGalois.Fam
open DworkFamily.St (Ql)

variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)} {cc : ℕ}

lemma rn0 : D.AuxiliaryPlaceSet₂ 0 = ∅ := by simp [Datum.AuxiliaryPlaceSet₂]

lemma not_in_empty (w : RamanujanSelberg.Pl D.K) : ¬ D.LiesAbovePlaceSet₂ ∅ w := fun ⟨_, h, _⟩ => h

lemma levelSubgroupConditions_subset_zero : LevelSubgroupConditions D n cc ⊆ LevelSubgroupConditions D 0 cc := fun g hg w => by
  obtain ⟨h1, h2, h3, h4⟩ := hg w
  refine ⟨h1, h2, fun h => absurd h (by rw [rn0]; exact not_in_empty w), fun h => ?_⟩
  by_cases hr : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w
  · exact (h3 hr).1
  · refine h4 fun ⟨v, hv, hov⟩ => h ⟨v, ?_, hov⟩
    rcases hv with (hv | hv) | hv
    · exact Or.inl (Or.inl hv)
    · exact Or.inl (Or.inr hv)
    · exact absurd ⟨v, hv, hov⟩ hr

lemma levelSubgroup_le₂ : LevelSubgroup D n cc ≤ LevelSubgroup D 0 cc := Subgroup.closure_mono levelSubgroupConditions_subset_zero

abbrev up (u : LevelSubgroup D n cc) : LevelSubgroup D 0 cc := ⟨u.1, levelSubgroup_le₂ u.2⟩

lemma up_inv (u : LevelSubgroup D n cc) : up (u⁻¹) = (up u)⁻¹ := rfl

lemma scAct_one {A : Type} [CommRing A] [Algebra c.O A] (g : PadicGeneralLinearProduct D) (h : ∀ y ∈ DescendedBasicLattice c W0, WeylModulePadicRepresentation (WFb W0) g y ∈ DescendedBasicLattice c W0) :
    scAct D (DescendedBasicLattice c W0) A 1 g = LinearMap.baseChange A (((WeylModulePadicRepresentation (WFb W0) g).restrictScalars c.O).restrict h) := by
  have h' : ∀ y ∈ DescendedBasicLattice c W0, ((1 : Ql B.p) • WeylModulePadicRepresentation (WFb W0) g) y ∈ DescendedBasicLattice c W0 := fun y hy => by simpa using h y hy
  unfold scAct
  rw [dif_pos h']
  congr 2
  ext y
  simp

section act
variable (H0 : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c 0 ⧸ 𝔞) (fun u : LevelSubgroup D 0 cc => pPart D u.1) (fun u => inverseNebentypus D c 0 𝔞 u.1))
  (Hn : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ bI D c n 𝔞) (fun u : LevelSubgroup D n cc => pPart D u.1)
    (fun u => inverseNebentypus D c n (bI D c n 𝔞) u.1))
include H0 Hn

lemma act_c (u : LevelSubgroup D n cc) (x : LatticeCoefficientModule D c W0 n (bI D c n 𝔞)) :
    eM D c W0 n 𝔞 (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc u x) = coefficientModuleRep D c W0 0 𝔞 cc (up u) (eM D c W0 n 𝔞 x) := by
  rw [ArtinGaloisProofs.LocalLevelHeckeOperator.coefficientModuleRep_eq D c W0 n _ cc Hn, ArtinGaloisProofs.LocalLevelHeckeOperator.coefficientModuleRep_eq D c W0 0 _ cc H0]
  simp only [LinearMap.smul_apply]
  rw [eM_smul, phiB_inverseNebentypus, coefficientComparison_baseChange]

lemma act_c' (u : LevelSubgroup D n cc) (y : LatticeCoefficientModule D c W0 0 𝔞) :
    (eM D c W0 n 𝔞).symm (coefficientModuleRep D c W0 0 𝔞 cc (up u) y) = coefficientModuleRep D c W0 n (bI D c n 𝔞) cc u ((eM D c W0 n 𝔞).symm y) := by
  apply (eM D c W0 n 𝔞).injective
  rw [LinearEquiv.apply_symm_apply, act_c H0 Hn, LinearEquiv.apply_symm_apply]

end act

lemma eM_positiveMonoidAction (H0 : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c 0 ⧸ 𝔞) (fun u : LevelSubgroup D 0 cc => pPart D u.1) (fun u => inverseNebentypus D c 0 𝔞 u.1))
    (x : LevelSubgroup D 0 cc) (m : LatticeCoefficientModule D c W0 n (bI D c n 𝔞)) :
    eM D c W0 n 𝔞 (positiveMonoidAction D c W0 n (bI D c n 𝔞) x.1 m) = coefficientModuleRep D c W0 0 𝔞 cc x (eM D c W0 n 𝔞 m) := by
  rw [ArtinGaloisProofs.LocalLevelHeckeOperator.coefficientModuleRep_eq D c W0 0 _ cc H0, positiveMonoidAction, LinearMap.smul_apply, eM_smul, scAct_one _ (H0.1 x), coefficientComparison_baseChange]
  simp only [LinearMap.smul_apply]
  rw [phiB_mk_algebraMap_iwasawa]

end ArtinGaloisProofs.ResCorCochainOperators
