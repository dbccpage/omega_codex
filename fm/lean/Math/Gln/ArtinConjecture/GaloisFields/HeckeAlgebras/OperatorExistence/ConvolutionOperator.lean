import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.SupportRepresentatives
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalLevelHeckeOperator
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
open CategoryTheory
variable {B : Base} (D : Datum B)

theorem maskG_mem_tameLevelSet {n cc : ℕ} {u : FiniteAdelicGL₁₁ D} (hu : u ∈ LevelSubgroup D n cc) : adelicRestrictToPlaces D (IsPlaceOutsideP D) u ∈ LocalLevelProductSet D := fun w =>
  ⟨fun hw => by rw [localComponent_adelicRestrictToPlaces, if_pos (show IsPlaceOutsideP D w from hw)]; exact localComponent_mem_congruenceSubgroup_outsideP D hu w hw,
    fun hw => by rw [localComponent_adelicRestrictToPlaces, if_neg (show ¬ IsPlaceOutsideP D w from hw)]⟩

theorem adelicRestrictToPlaces_outsideP_one : adelicRestrictToPlaces D (IsPlaceOutsideP D) 1 = 1 := adelicGroup_eq_of_localComponent_eq D fun w => by rw [localComponent_adelicRestrictToPlaces, map_one]; split_ifs <;> rfl

section main
variable (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ)

theorem compat (H : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => inverseNebentypus D c n 𝔞 u.1))
    (hh : RamifiedHeckeFunction D c W0) (f : Fu D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) (g : FiniteAdelicGL₁₁ D) (u : LevelSubgroup D n cc) (x x' : FiniteAdelicGL₁₁ D)
    (hx : hh.h x ≠ 0) (hx' : hh.h x' ≠ 0) (hm : x'⁻¹ * (adelicRestrictToPlaces D (IsPlaceOutsideP D) u.1 * x) ∈ LocalLevelProductSet D) :
    scAct D (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ((hh.h x : c.O) : Ql B.p) (pPart D x) (f.1 (g * u.1 * x)) =
      coefficientModuleRep D c W0 n 𝔞 cc u⁻¹ (scAct D (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ((hh.h x' : c.O) : Ql B.p) (pPart D x') (f.1 (g * x'))) := by
  have huS := maskG_mem_tameLevelSet D u.2
  have huo : adelicRestrictToPlaces D (fun w => ¬ IsPlaceOutsideP D w) u.1 ∈ LevelSubgroup D n cc := by
    have e : adelicRestrictToPlaces D (fun w => ¬ IsPlaceOutsideP D w) u.1 = (adelicRestrictToPlaces D (IsPlaceOutsideP D) u.1)⁻¹ * u.1 := adelicGroup_eq_of_localComponent_eq D fun w => by
      rw [map_mul, map_inv, localComponent_adelicRestrictToPlaces, localComponent_adelicRestrictToPlaces]
      by_cases hw : IsPlaceOutsideP D w
      · rw [if_neg (not_not.mpr hw), if_pos hw, inv_mul_cancel]
      · rw [if_pos hw, if_neg hw, inv_one, one_mul]
    rw [e]
    exact (LevelSubgroup D n cc).mul_mem ((LevelSubgroup D n cc).inv_mem (mem_levelSubgroup_of_mem_tameLevelSet D huS)) u.2
  have hv : x'⁻¹ * (adelicRestrictToPlaces D (IsPlaceOutsideP D) u.1 * x) * adelicRestrictToPlaces D (fun w => ¬ IsPlaceOutsideP D w) u.1 ∈ LevelSubgroup D n cc :=
    (LevelSubgroup D n cc).mul_mem (mem_levelSubgroup_of_mem_tameLevelSet D hm) huo
  have key1 : g * u.1 * x = g * x' * (x'⁻¹ * (adelicRestrictToPlaces D (IsPlaceOutsideP D) u.1 * x) * adelicRestrictToPlaces D (fun w => ¬ IsPlaceOutsideP D w) u.1) :=
    adelicGroup_eq_of_localComponent_eq D fun w => by
      simp only [map_mul, map_inv, localComponent_adelicRestrictToPlaces]
      by_cases hw : IsPlaceOutsideP D w
      · rw [if_pos hw, if_neg (not_not.mpr hw)]
        group
      · rw [if_neg hw, if_pos hw, hh.supp x hx w hw, hh.supp x' hx' w hw]
        group
  rw [key1, f.2 ⟨_, hv⟩ (g * x'), coefficientModuleRep_eq D c W0 n 𝔞 cc H, LinearMap.smul_apply, map_smul,
    scaledAction_baseChange_apply D _ _ _ _ _ (hh.integ x), coefficientModuleRep_eq D c W0 n 𝔞 cc H, LinearMap.smul_apply,
    baseChange_scaledAction_apply D _ _ _ _ _ (hh.integ x')]
  have e_neb : inverseNebentypus D c n 𝔞 ((⟨_, hv⟩ : LevelSubgroup D n cc)⁻¹ : LevelSubgroup D n cc).1 = inverseNebentypus D c n 𝔞 (u⁻¹ : LevelSubgroup D n cc).1 := by
    apply inverseNebentypus_congr
    intro w hw
    have hc : ¬ IsPlaceOutsideP D w := fun h => hw.elim (not_in_P_of_isPlaceOutsideP D h) (not_in_auxiliary_of_isPlaceOutsideP D h)
    simp only [InvMemClass.coe_inv, map_inv, map_mul, localComponent_adelicRestrictToPlaces, if_neg hc, if_pos hc, hh.supp x hx w hc,
      hh.supp x' hx' w hc]
    group
  have e_h : hh.h x = hh.h x' := by
    have := hh.binv x' (adelicRestrictToPlaces D (IsPlaceOutsideP D) u.1)⁻¹ (x'⁻¹ * (adelicRestrictToPlaces D (IsPlaceOutsideP D) u.1 * x)) ((TameLocalLevelSubgroup D).inv_mem huS) hm
    rw [← this]
    congr 1
    group
  have e_p : pPart D x * pPart D ((⟨_, hv⟩ : LevelSubgroup D n cc)⁻¹ : LevelSubgroup D n cc).1 = pPart D (u⁻¹ : LevelSubgroup D n cc).1 * pPart D x' := by
    rw [← pPart_mul, ← pPart_mul]
    congr 1
    apply adelicGroup_eq_of_localComponent_eq D
    intro w
    simp only [InvMemClass.coe_inv, map_inv, map_mul, localComponent_adelicRestrictToPlaces]
    by_cases hw : IsPlaceOutsideP D w
    · rw [if_pos hw, if_neg (not_not.mpr hw)]
      group
    · rw [if_neg hw, if_pos hw, hh.supp x hx w hw, hh.supp x' hx' w hw]
      group
  rw [e_neb, e_h, e_p]
end main

section build
variable (c : Coef B) (W0 : BasicWeightData D) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (cc : ℕ)
  (H : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => inverseNebentypus D c n 𝔞 u.1))
  (hh : RamifiedHeckeFunction D c W0) (Rs0 : Finset (FiniteAdelicGL₁₁ D)) (hR : Valid D hh Rs0)

def psiL : Fu D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) →ₗ[LevelWeightDiamondAlgebra D c n ⧸ 𝔞] Fu D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) where
  toFun f := ⟨fun g => ∑ x ∈ Rs0, scAct D (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ((hh.h x : c.O) : Ql B.p) (pPart D x) (f.1 (g * x)),
    fun u g => by
      rw [map_sum]
      exact sum_reindex D hh hR hR (maskG_mem_tameLevelSet D u.2) _ _ fun x hx x' hx' hm =>
        compat D c W0 n 𝔞 cc H hh f g u x x' (hR.1 x hx) (hR.1 x' hx') hm⟩
  map_add' f f' := Subtype.ext (funext fun g => by
    simp only [Submodule.coe_add, Pi.add_apply, map_add, Finset.sum_add_distrib])
  map_smul' r f := Subtype.ext (funext fun g => by
    simp only [Submodule.coe_smul, Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply])

def convolutionOperatorRepHom : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) :=
  Rep.ofHom ⟨psiL D c W0 n 𝔞 cc H hh Rs0 hR, fun γ => LinearMap.ext fun f => Subtype.ext (funext fun g => by
    show ∑ x ∈ Rs0, _ = ∑ x ∈ Rs0, _
    simp only [mul_assoc]
    rfl)⟩

theorem convolutionOperatorRepHom_isHeckeAlgebraOperator : IsHeckeAlgebraOperator D c W0 n 𝔞 cc hh (convolutionOperatorRepHom D c W0 n 𝔞 cc H hh Rs0 hR) := by
  intro Rs h1 h2 f g
  show ∑ x ∈ Rs0, _ = _
  refine (sum_reindex D hh ⟨h1, h2⟩ hR (TameLocalLevelSubgroup D).one_mem _ _ fun x hx x' hx' hm => ?_).symm
  have := compat D c W0 n 𝔞 cc H hh f g 1 x x' (h1 x hx) (hR.1 x' hx') (by rw [OneMemClass.coe_one, adelicRestrictToPlaces_outsideP_one]; exact hm)
  rw [OneMemClass.coe_one, mul_one, inv_one, map_one] at this
  exact this
end build

end ArtinGaloisProofs.LocalLevelHeckeOperator
