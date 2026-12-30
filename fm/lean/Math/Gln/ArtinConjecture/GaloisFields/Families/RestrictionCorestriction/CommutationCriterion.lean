import Gln.ArtinConjecture.GaloisFields.Families.RestrictionCorestriction.LocalRepresentatives
set_option autoImplicit false
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ResCorCochainOperators
open ArtinGalois.Fam ArtinGaloisProofs.OperatorSupportExpansion
open DworkFamily.St (Ql)

variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0)} {cc : ℕ}
variable (H0 : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c 0 ⧸ 𝔞) (fun u : LevelSubgroup D 0 cc => pPart D u.1) (fun u => inverseNebentypus D c 0 𝔞 u.1))
  (Hn : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ bI D c n 𝔞) (fun u : LevelSubgroup D n cc => pPart D u.1)
    (fun u => inverseNebentypus D c n (bI D c n 𝔞) u.1))
  (Y : Finset (FiniteAdelicGL₁₁ D)) (hY : IsLeftCosetRepresentatives (LevelSubgroup D 0 cc) (LevelSubgroup D n cc) Y)

lemma rel_res (ψn : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc))
    (ψ0 : FuR D (LevelSubgroup D 0 cc) (coefficientModuleRep D c W0 0 𝔞 cc) ⟶ FuR D (LevelSubgroup D 0 cc) (coefficientModuleRep D c W0 0 𝔞 cc))
    (Rs : Finset (FiniteAdelicGL₁₁ D)) (an : FiniteAdelicGL₁₁ D → LatticeCoefficientModule D c W0 n (bI D c n 𝔞) →ₗ[LevelWeightDiamondAlgebra D c n ⧸ bI D c n 𝔞] LatticeCoefficientModule D c W0 n (bI D c n 𝔞))
    (a0 : FiniteAdelicGL₁₁ D → LatticeCoefficientModule D c W0 0 𝔞 →ₗ[LevelWeightDiamondAlgebra D c 0 ⧸ 𝔞] LatticeCoefficientModule D c W0 0 𝔞)
    (hc : ∀ x ∈ Rs, ∀ m, eM D c W0 n 𝔞 (an x m) = a0 x (eM D c W0 n 𝔞 m))
    (hn : ∀ f g, (Rep.fn D ψn f).1 g = ∑ x ∈ Rs, an x (f.1 (g * x)))
    (h0 : ∀ f g, (Rep.fn D ψ0 f).1 g = ∑ x ∈ Rs, a0 x (f.1 (g * x))) :
    ∀ f, ψn.hom.toLinearMap ((restrictionSemilinear H0 Hn).f f) = (restrictionSemilinear H0 Hn).f (ψ0.hom.toLinearMap f) := fun f => by
  apply Subtype.ext; funext g
  have e1 := hn ((restrictionSemilinear H0 Hn).f f) g
  have e2 := h0 f g
  unfold Rep.fn at e1 e2
  rw [e1]
  show _ = (eM D c W0 n 𝔞).symm ((ψ0.hom.toLinearMap f).1 g)
  rw [e2, map_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  apply (eM D c W0 n 𝔞).injective
  rw [LinearEquiv.apply_symm_apply, hc x hx]
  exact congrArg (a0 x) (LinearEquiv.apply_symm_apply (eM D c W0 n 𝔞) (f.1 (g * x)))

include H0 in
lemma rel_cor (hY2 : ∀ y ∈ Y, IsSupportedOnPlaces (IsAuxiliaryLevelPlace D n) y)
    (ψn : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc))
    (ψ0 : FuR D (LevelSubgroup D 0 cc) (coefficientModuleRep D c W0 0 𝔞 cc) ⟶ FuR D (LevelSubgroup D 0 cc) (coefficientModuleRep D c W0 0 𝔞 cc))
    (Rs : Finset (FiniteAdelicGL₁₁ D)) (an : FiniteAdelicGL₁₁ D → LatticeCoefficientModule D c W0 n (bI D c n 𝔞) →ₗ[LevelWeightDiamondAlgebra D c n ⧸ bI D c n 𝔞] LatticeCoefficientModule D c W0 n (bI D c n 𝔞))
    (a0 : FiniteAdelicGL₁₁ D → LatticeCoefficientModule D c W0 0 𝔞 →ₗ[LevelWeightDiamondAlgebra D c 0 ⧸ 𝔞] LatticeCoefficientModule D c W0 0 𝔞)
    (hc : ∀ x ∈ Rs, ∀ m, eM D c W0 n 𝔞 (an x m) = a0 x (eM D c W0 n 𝔞 m))
    (hcm : ∀ x ∈ Rs, ∀ y ∈ Y, x * y = y * x)
    (hn : ∀ f g, (Rep.fn D ψn f).1 g = ∑ x ∈ Rs, an x (f.1 (g * x)))
    (h0 : ∀ f g, (Rep.fn D ψ0 f).1 g = ∑ x ∈ Rs, a0 x (f.1 (g * x))) :
    ∀ f, ψ0.hom.toLinearMap ((corestrictionSemilinear H0 Hn Y hY).f f) = (corestrictionSemilinear H0 Hn Y hY).f (ψn.hom.toLinearMap f) := fun f => by
  apply Subtype.ext; funext g
  have e2 := h0 ((corestrictionSemilinear H0 Hn Y hY).f f) g
  unfold Rep.fn at e2
  rw [e2]
  show _ = ∑ y ∈ Y, corestrictionSummand (ψn.hom.toLinearMap f) g y
  have e3 : ∀ y ∈ Y, corestrictionSummand (ψn.hom.toLinearMap f) g y = ∑ x ∈ Rs, a0 x (eM D c W0 n 𝔞 (f.1 (g * y * x))) := by
    intro y hy
    unfold corestrictionSummand
    rw [r0_Y H0 (hY.1 y hy) (hY2 y hy)]
    have e1 := hn f (g * y)
    unfold Rep.fn at e1
    rw [e1, map_sum]
    exact Finset.sum_congr rfl fun x hx => hc x hx _
  rw [Finset.sum_congr rfl e3, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  show a0 x (∑ y ∈ Y, corestrictionSummand f (g * x) y) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  unfold corestrictionSummand
  rw [r0_Y H0 (hY.1 y hy) (hY2 y hy), mul_assoc, mul_assoc, hcm x hx y hy]

lemma rc_of (ψn : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc))
    (ψ0 : FuR D (LevelSubgroup D 0 cc) (coefficientModuleRep D c W0 0 𝔞 cc) ⟶ FuR D (LevelSubgroup D 0 cc) (coefficientModuleRep D c W0 0 𝔞 cc))
    (hres : ∀ f, ψn.hom.toLinearMap ((restrictionSemilinear H0 Hn).f f) = (restrictionSemilinear H0 Hn).f (ψ0.hom.toLinearMap f))
    (hcor : ∀ f, ψ0.hom.toLinearMap ((corestrictionSemilinear H0 Hn Y hY).f f) = (corestrictionSemilinear H0 Hn Y hY).f (ψn.hom.toLinearMap f)) :
    ResCorHomotopyCommute (chU (restrictionSemilinear H0 Hn)) (chD (corestrictionSemilinear H0 Hn Y hY)) ((rsF D c n 𝔞).map (cochainMapOfHom D ψ0)) (cochainMapOfHom D ψn) :=
  ⟨⟨Homotopy.ofEq (semilinearDownCochains_comm_cochainsMap (corestrictionSemilinear H0 Hn Y hY) (corestrictionSemilinear H0 Hn Y hY) (MonoidHom.id _) ψ0 ψn hcor)⟩,
    ⟨Homotopy.ofEq (semilinearUpCochains_comm_cochainsMap (restrictionSemilinear H0 Hn) (restrictionSemilinear H0 Hn) (MonoidHom.id _) ψ0 ψn hres)⟩⟩

end ArtinGaloisProofs.ResCorCochainOperators
