import Gln.ArtinConjecture.GaloisFields.Families.RestrictionCorestriction.GaloisEquivariance
set_option autoImplicit false
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ResCorCochainOperators
open ArtinGalois.Fam ArtinGaloisProofs.OperatorSupportExpansion
open DworkFamily.St (Ql AbsGaloisRat)

variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)} {cc : ℕ}
variable (H0 : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c 0 ⧸ 𝔞) (fun u : LevelSubgroup D 0 cc => pPart D u.1) (fun u => inverseNebentypus D c 0 𝔞 u.1))
  (Hn : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ bI D c n 𝔞) (fun u : LevelSubgroup D n cc => pPart D u.1)
    (fun u => inverseNebentypus D c n (bI D c n 𝔞) u.1))
  (Y : Finset (FiniteAdelicGL₁₁ D)) (hY : IsLeftCosetRepresentatives (LevelSubgroup D 0 cc) (LevelSubgroup D n cc) Y) (hcc : 1 ≤ cc)
include hcc

lemma cl_G (hGS : GalStabIn) (hPE : PermUniqEx) (γ : AbsGaloisRat) (hγ : GalK D γ) (hγ' : GalK D γ⁻¹) φn φ0
    (hn : IsGalOpI D c W0 n (bI D c n 𝔞) cc γ hγ hγ' φn) (h0 : IsGalOpI D c W0 0 𝔞 cc γ hγ hγ' φ0) :
    ResCorHomotopyCommute (chU (restrictionSemilinear H0 Hn)) (chD (corestrictionSemilinear H0 Hn Y hY)) ((rsF D c n 𝔞).map (galMapI D c W0 0 𝔞 cc γ hγ' φ0))
      (galMapI D c W0 n (bI D c n 𝔞) cc γ hγ' φn) := by
  obtain ⟨a, ha⟩ := (ArtinGalois.Fam.adUniqEx_holds B D γ hγ).1
  obtain ⟨⟨P, hPV, hP⟩, -⟩ := hPE B D c W0 γ hγ
  set Tn := LinearMap.baseChange (LevelWeightDiamondAlgebra D c n ⧸ bI D c n 𝔞) ((P.restrictScalars c.O).restrict hP) with hTn
  set T0 := LinearMap.baseChange (LevelWeightDiamondAlgebra D c 0 ⧸ 𝔞) ((P.restrictScalars c.O).restrict hP) with hT0
  have fn : ∀ f g, (φn.hom.toLinearMap f).1 (gA D a γ g) = Tn (f.1 g) := hn a P hP ha.1 ha.2 hPV
  have f0 : ∀ f g, (φ0.hom.toLinearMap f).1 (gA D a γ g) = T0 (f.1 g) := h0 a P hP ha.1 ha.2 hPV
  have s0 := ArtinGalois.Fam.galStab_holds B D 0 cc γ hγ a ha (fun u hu => hGS B D 0 cc γ hγ hcc u hu a ha.1)
  have sn := ArtinGalois.Fam.galStab_holds B D n cc γ hγ a ha (fun u hu => hGS B D n cc γ hγ hcc u hu a ha.1)
  have hTc : ∀ m, eM D c W0 n 𝔞 (Tn m) = T0 (eM D c W0 n 𝔞 m) := fun m => coefficientComparison_baseChange _ _
  have hsurj : ∀ g, gA D a γ (gA D a.symm γ g) = g := fun g => ArtinGaloisProofs.GaloisOperatorOnForms.gA_gA_symm_apply a γ g
  have hres : ∀ x, φn.hom.toLinearMap ((restrictionSemilinear H0 Hn).f x) = (restrictionSemilinear H0 Hn).f (φ0.hom.toLinearMap x) := fun x => by
    apply Subtype.ext; funext g'
    rw [← hsurj g']
    show (φn.hom.toLinearMap ((restrictionSemilinear H0 Hn).f x)).1 (gA D a γ _) =
      (eM D c W0 n 𝔞).symm ((φ0.hom.toLinearMap x).1 (gA D a γ _))
    rw [fn, f0]
    apply (eM D c W0 n 𝔞).injective
    rw [LinearEquiv.apply_symm_apply, hTc]
    exact congrArg T0 (LinearEquiv.apply_symm_apply _ _)
  have hcor : ∀ x, φ0.hom.toLinearMap ((corestrictionSemilinear H0 Hn Y hY).f x) = (corestrictionSemilinear H0 Hn Y hY).f (φn.hom.toLinearMap x) := fun x => by
    apply Subtype.ext; funext g'
    rw [← hsurj g']
    show (φ0.hom.toLinearMap ((corestrictionSemilinear H0 Hn Y hY).f x)).1 (gA D a γ (gA D a.symm γ g')) =
      ∑ y ∈ Y, corestrictionSummand (φn.hom.toLinearMap x) (gA D a γ (gA D a.symm γ g')) y
    rw [f0]
    show T0 (∑ y ∈ Y, corestrictionSummand x (gA D a.symm γ g') y) = _
    rw [sum_reps levelSubgroup_le₂ hY (isRp_image_galoisAction a γ s0 sn hY) (corestrictionSummand (φn.hom.toLinearMap x) (gA D a γ (gA D a.symm γ g')))
      (corestrictionSummand_mul H0 Hn _ _), Finset.sum_image fun u _ v _ h => (by
        rw [← ArtinGaloisProofs.GaloisOperatorOnForms.gA_symm_gA_apply a γ u, h, ArtinGaloisProofs.GaloisOperatorOnForms.gA_symm_gA_apply]), map_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    unfold corestrictionSummand
    rw [← map_mul, fn, hTc, P_equiv a γ hγ' s0 T0 φ0 f0 (hY.1 y hy)]
  exact ⟨⟨Homotopy.ofEq (semilinearDownCochains_comm_cochainsMap (corestrictionSemilinear H0 Hn Y hY) (corestrictionSemilinear H0 Hn Y hY) (gK D γ⁻¹ hγ') φ0 φn hcor)⟩,
    ⟨Homotopy.ofEq (semilinearUpCochains_comm_cochainsMap (restrictionSemilinear H0 Hn) (restrictionSemilinear H0 Hn) (gK D γ⁻¹ hγ') φ0 φn hres)⟩⟩

end ArtinGaloisProofs.ResCorCochainOperators
