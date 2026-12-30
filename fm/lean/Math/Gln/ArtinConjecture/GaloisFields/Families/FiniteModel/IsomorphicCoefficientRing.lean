import Gln.ArtinConjecture.GaloisFields.Families.FiniteModel.RestrictionAlongIsomorphism
import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.UniformLevel
import Gln.ArtinConjecture.GaloisFields.Families.FiniteModel.OperatorNaturality
import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.MatrixComplexRingChange
import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.UniformLevel
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MatchesRestrictScalars
open ArtinGalois.Fam ArtinGalois.Fam.UniformLevelHeckeOperators
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} (W0 : BasicWeightData D) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n))
  {R : Type} [CommRing R] [Algebra c.O R] (σ : (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ≃ₐ[c.O] R) (cc : ℕ)

abbrev Over (φ : LevelWeightDiamondAlgebra D c n →+* R) : Prop := ∀ s, φ s = σ (Ideal.Quotient.mk 𝔞 s)

theorem jR_bijective : Function.Bijective (jR W0 (σ : (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) →ₐ[c.O] R)) :=
  (TensorProduct.congr σ.toLinearEquiv (LinearEquiv.refl c.O (DescendedBasicLattice c W0))).bijective

variable {W0 𝔞 σ cc} {φ : LevelWeightDiamondAlgebra D c n →+* R}

theorem rho_j (hφ : Over 𝔞 σ φ)
    (H : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (fun u : LevelSubgroup D n cc => pPart D u.1) fun u => inverseNebentypus D c n 𝔞 u.1)
    (u : LevelSubgroup D n cc) (x : LatticeCoefficientModule D c W0 n 𝔞) :
    jR W0 (σ : (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) →ₐ[c.O] R) (coefficientModuleRep D c W0 n 𝔞 cc u x) =
      baseChangeTwistedRep W0 φ cc u (jR W0 (σ : (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) →ₐ[c.O] R) x) :=
  ArtinGaloisProofs.CochainReductionModIdeal.coefficientAction_ringChange W0 (σ : (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) →ₐ[c.O] R) (φ := Ideal.Quotient.mk 𝔞) hφ H u x

def slD (hφ : Over 𝔞 σ φ)
    (H : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (fun u : LevelSubgroup D n cc => pPart D u.1) fun u => inverseNebentypus D c n 𝔞 u.1) :
    ArtinGaloisProofs.ResCorCochainOperators.SemilinearDown ((σ.toRingEquiv : (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ≃+* R) : (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) →+* R) (CoefficientModuleCochains W0 n 𝔞 cc) (LevelFunctionRep W0 φ cc) where
  f :=
    { toFun := fun x => (⟨fun g => jR W0 (σ : (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) →ₐ[c.O] R) (x.1 g), fun u g => by
        show jR W0 _ (x.1 _) = _
        rw [x.2 u g]; exact rho_j hφ H u⁻¹ (x.1 g)⟩ : Fu D (LevelSubgroup D n cc) (baseChangeTwistedRep W0 φ cc))
      map_zero' := Subtype.ext (funext fun g => map_zero _)
      map_add' := fun x y => Subtype.ext (funext fun g => map_add _ _ _) }
  sm r x := Subtype.ext (funext fun g => ArtinGaloisProofs.CochainReductionModIdeal.latticeReduction_smul W0 _ r (x.1 g))
  eq γ x := rfl

theorem semilinearComparison_bijective (hφ : Over 𝔞 σ φ)
    (H : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (fun u : LevelSubgroup D n cc => pPart D u.1) fun u => inverseNebentypus D c n 𝔞 u.1) :
    Function.Bijective (slD hφ H).f := by
  have hb := jR_bijective W0 𝔞 σ
  refine ⟨fun x y h => Subtype.ext (funext fun g => hb.1 (congrFun (congrArg Subtype.val h) g)), fun y => ?_⟩
  refine ⟨⟨fun g => Function.surjInv hb.2 (y.1 g), fun u g => hb.1 ?_⟩, Subtype.ext (funext fun g => ?_)⟩
  · rw [Function.surjInv_eq hb.2, y.2 u g, rho_j hφ H, Function.surjInv_eq hb.2]
  · exact Function.surjInv_eq hb.2 _

def xIso (hφ : Over 𝔞 σ φ)
    (H : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (fun u : LevelSubgroup D n cc => pPart D u.1) fun u => inverseNebentypus D c n 𝔞 u.1) :
    LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ≅ (RestrictScalarsComplexes σ.toRingEquiv).obj (LevelCochainComplex₂ W0 φ cc) :=
  chIso (slD hφ H) (semilinearComparison_bijective hφ H)

theorem x_nat (hφ : Over 𝔞 σ φ)
    (H : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (fun u : LevelSubgroup D n cc => pPart D u.1) fun u => inverseNebentypus D c n 𝔞 u.1)
    {ψ0 : CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc} {ψ : LevelFunctionRep W0 φ cc ⟶ LevelFunctionRep W0 φ cc}
    (h : InterR W0 (φ := Ideal.Quotient.mk 𝔞) (σ : (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) →ₐ[c.O] R) ψ0 ψ) :
    cochainMapOfHom D ψ0 ≫ (xIso hφ H).hom = (xIso hφ H).hom ≫ (RestrictScalarsComplexes σ.toRingEquiv).map (cochainMapOfHom D ψ) := by
  ext i x
  funext g
  exact Subtype.ext (funext fun a => (h _ ((slD hφ H).f ((x : (Fin i → GL (Fin D.N) D.K) → CoefficientModuleCochains W0 n 𝔞 cc) g))
    (fun _ => rfl) a).symm)

theorem comp_eq (hφ : Over 𝔞 σ φ) :
    φ = (σ.toRingEquiv : (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) →+* R).comp (Ideal.Quotient.mk 𝔞) :=
  RingHom.ext hφ

theorem match_R (C : Cx D c (RamifiedHeckeFunction D c W0)) (hφ : Over 𝔞 σ φ)
    (H : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (fun u : LevelSubgroup D n cc => pPart D u.1) fun u => inverseNebentypus D c n 𝔞 u.1)
    {ι κ τ : Type} {U0 : ι → _} {N0 : κ → _} {U : ι → (LevelCochainComplex₂ W0 φ cc ⟶ LevelCochainComplex₂ W0 φ cc)} {N : κ → (LevelCochainComplex₂ W0 φ cc ⟶ LevelCochainComplex₂ W0 φ cc)}
    (t : τ → ∀ i, Matrix (Fin (C.rk n i)) (Fin (C.rk n i)) (LevelWeightDiamondAlgebra D c n)) (ht : ∀ w, IsChain (C.d n) (t w))
    {opX0 : τ → _} {opX : τ → (LevelCochainComplex₂ W0 φ cc ⟶ LevelCochainComplex₂ W0 φ cc)}
    (hU : ∀ j, U0 j ≫ (xIso hφ H).hom = (xIso hφ H).hom ≫ (RestrictScalarsComplexes σ.toRingEquiv).map (U j))
    (hN : ∀ j, N0 j ≫ (xIso hφ H).hom = (xIso hφ H).hom ≫ (RestrictScalarsComplexes σ.toRingEquiv).map (N j))
    (hX : ∀ w, opX0 w ≫ (xIso hφ H).hom = (xIso hφ H).hom ≫ (RestrictScalarsComplexes σ.toRingEquiv).map (opX w))
    (hM : Matches (C.base n (Ideal.Quotient.mk 𝔞)) (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) ι κ U0 N0 τ
      (fun w => C.opA n 𝔞 (t w) (ht w)) opX0) :
    Matches (C.base n φ) (LevelCochainComplex₂ W0 φ cc) ι κ U N τ (fun w => baseHom C φ (t w) (ht w)) opX := by
  obtain rfl := comp_eq hφ
  have hb : Function.Bijective (σ.toRingEquiv : (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) →+* R) := σ.bijective
  let aP : C.base n (Ideal.Quotient.mk 𝔞) ≅ (RestrictScalarsComplexes σ.toRingEquiv).obj
      (C.base n ((σ.toRingEquiv : (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) →+* R).comp (Ideal.Quotient.mk 𝔞))) :=
    ⟨ArtinGaloisProofs.ResCorHomologicalComparison.ringChangeForward (Ideal.Quotient.mk 𝔞) _ (C.rk n) (C.d n) _ _, ArtinGaloisProofs.ResCorHomologicalComparison.ringChangeInverse (Ideal.Quotient.mk 𝔞) (C.rk n) (C.d n) _ _ hb,
      ArtinGaloisProofs.ResCorHomologicalComparison.ringChangeForward_comp_inverse _ _ _ _ _ hb, ArtinGaloisProofs.ResCorHomologicalComparison.ringChangeInverse_comp_forward _ _ _ _ _ hb⟩
  exact matches_restrictScalars aP (xIso hφ H) hU hN (fun w => ArtinGaloisProofs.ResCorHomologicalComparison.matrixHom_comp_ringChangeForward _ _ _ _ _ _ (t w) _ _) hX hM

end ArtinGaloisProofs.MatchesRestrictScalars
