import Gln.ArtinConjecture.GaloisFields.Families.RestrictionCorestriction.LevelAction
set_option autoImplicit false
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ResCorCochainOperators
open ArtinGalois.Fam
open DworkFamily.St (Ql)

variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)} {cc : ℕ}

variable (W0 n 𝔞 cc) in
def r0 (y : FiniteAdelicGL₁₁ D) : LatticeCoefficientModule D c W0 0 𝔞 →ₗ[LevelWeightDiamondAlgebra D c 0 ⧸ 𝔞] LatticeCoefficientModule D c W0 0 𝔞 :=
  if h : y ∈ LevelSubgroup D 0 cc then coefficientModuleRep D c W0 0 𝔞 cc ⟨y, h⟩ else 0

lemma r0_of (y : LevelSubgroup D 0 cc) : r0 W0 𝔞 cc y.1 = coefficientModuleRep D c W0 0 𝔞 cc y := by
  rw [r0, dif_pos y.2]

lemma r0_mul (u : LevelSubgroup D 0 cc) {y : FiniteAdelicGL₁₁ D} (hy : y ∈ LevelSubgroup D 0 cc) (m : LatticeCoefficientModule D c W0 0 𝔞) :
    r0 W0 𝔞 cc (u.1 * y) m = coefficientModuleRep D c W0 0 𝔞 cc u (r0 W0 𝔞 cc y m) := by
  rw [show u.1 * y = (u * ⟨y, hy⟩ : LevelSubgroup D 0 cc).1 from rfl, r0_of, r0_of ⟨y, hy⟩, map_mul, Module.End.mul_apply]

lemma rep_inv_cancel (u : LevelSubgroup D 0 cc) (m : LatticeCoefficientModule D c W0 0 𝔞) :
    coefficientModuleRep D c W0 0 𝔞 cc u⁻¹ (coefficientModuleRep D c W0 0 𝔞 cc u m) = m := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

lemma rep_cancel_inv (u : LevelSubgroup D 0 cc) (m : LatticeCoefficientModule D c W0 0 𝔞) :
    coefficientModuleRep D c W0 0 𝔞 cc u (coefficientModuleRep D c W0 0 𝔞 cc u⁻¹ m) = m := by
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

section maps
variable (H0 : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c 0 ⧸ 𝔞) (fun u : LevelSubgroup D 0 cc => pPart D u.1) (fun u => inverseNebentypus D c 0 𝔞 u.1))
  (Hn : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ bI D c n 𝔞) (fun u : LevelSubgroup D n cc => pPart D u.1)
    (fun u => inverseNebentypus D c n (bI D c n 𝔞) u.1))

def restrictionOnFunctions (f : Fu D (LevelSubgroup D 0 cc) (coefficientModuleRep D c W0 0 𝔞 cc)) : Fu D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc) :=
  ⟨fun g => (eM D c W0 n 𝔞).symm (f.1 g), fun u g => by
    show (eM D c W0 n 𝔞).symm (f.1 (g * (up u).1)) = _
    rw [f.2 (up u) g, ← up_inv, act_c' H0 Hn]⟩

def corestrictionSummand (f : Fu D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc)) (g x : FiniteAdelicGL₁₁ D) : LatticeCoefficientModule D c W0 0 𝔞 :=
  r0 W0 𝔞 cc x (eM D c W0 n 𝔞 (f.1 (g * x)))

include H0 Hn in
lemma corestrictionSummand_mul (f : Fu D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc)) (g : FiniteAdelicGL₁₁ D) :
    ∀ x ∈ LevelSubgroup D 0 cc, ∀ h ∈ LevelSubgroup D n cc, corestrictionSummand f g (x * h) = corestrictionSummand f g x := fun x hx h hh => by
  unfold corestrictionSummand
  have e1 : f.1 (g * (x * h)) = coefficientModuleRep D c W0 n (bI D c n 𝔞) cc (⟨h, hh⟩ : LevelSubgroup D n cc)⁻¹ (f.1 (g * x)) := by
    rw [← mul_assoc]; exact f.2 ⟨h, hh⟩ (g * x)
  rw [e1, act_c H0 Hn, r0_mul ⟨x, hx⟩ (levelSubgroup_le₂ hh), r0_of (up ⟨h, hh⟩), up_inv, rep_cancel_inv, ← r0_of ⟨x, hx⟩]

def corestrictionOnFunctions (Y : Finset (FiniteAdelicGL₁₁ D)) (hY : IsLeftCosetRepresentatives (LevelSubgroup D 0 cc) (LevelSubgroup D n cc) Y)
    (f : Fu D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc)) : Fu D (LevelSubgroup D 0 cc) (coefficientModuleRep D c W0 0 𝔞 cc) :=
  ⟨fun g => ∑ y ∈ Y, corestrictionSummand f g y, fun u g => by
    have key := sum_mul_reps levelSubgroup_le₂ hY (corestrictionSummand f g) (corestrictionSummand_mul H0 Hn f g) u.2
    show ∑ y ∈ Y, corestrictionSummand f (g * u.1) y = coefficientModuleRep D c W0 0 𝔞 cc u⁻¹ (∑ y ∈ Y, corestrictionSummand f g y)
    rw [← key, map_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    unfold corestrictionSummand
    rw [r0_mul u (hY.1 y hy), rep_inv_cancel, mul_assoc]⟩

end maps
end ArtinGaloisProofs.ResCorCochainOperators
