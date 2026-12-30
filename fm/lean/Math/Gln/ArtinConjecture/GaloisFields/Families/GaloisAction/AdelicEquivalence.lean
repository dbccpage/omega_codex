import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.RationalPoints
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GaloisOperatorOnForms
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
open CategoryTheory
variable {B : Base} {D : Datum B}

def adelicGaloisMulEquiv (a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K) (γ : AbsGaloisRat) : FiniteAdelicGL₁₁ D ≃* FiniteAdelicGL₁₁ D where
  toFun := gA D a γ
  invFun := gA D a.symm γ
  left_inv := gA_symm_gA_apply a γ
  right_inv := gA_gA_symm_apply a γ
  map_mul' := (gA D a γ).map_mul

theorem baseChange_comm_coefficientModuleRep {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)} {cc : ℕ} {γ : AbsGaloisRat}
    {a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K} {P : AmbientWeightTensorSpace (WFb W0) →ₗ[Ql B.p] AmbientWeightTensorSpace (WFb W0)}
    (hP : ∀ x ∈ DescendedBasicLattice c W0, P x ∈ DescendedBasicLattice c W0)
    (H : TwIsAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (fun u : LevelSubgroup D n cc => pPart D u.1) (fun u => inverseNebentypus D c n 𝔞 u.1))
    (hneb : ∀ v ∈ LevelSubgroup D n cc, inverseNebentypus D c n 𝔞 (gA D a γ v) = inverseNebentypus D c n 𝔞 v)
    (hV : ∀ v ∈ LevelSubgroup D n cc, ∀ x ∈ DescendedBasicLattice c W0, P (WeylModulePadicRepresentation (WFb W0) (pPart D v) x) = WeylModulePadicRepresentation (WFb W0) (pPart D (gA D a γ v)) (P x))
    (v u : LevelSubgroup D n cc) (huv : gA D a γ v.1 = u.1) (x : LatticeCoefficientModule D c W0 n 𝔞) :
    LinearMap.baseChange (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ((P.restrictScalars c.O).restrict hP) (coefficientModuleRep D c W0 n 𝔞 cc v x) =
      coefficientModuleRep D c W0 n 𝔞 cc u (LinearMap.baseChange (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ((P.restrictScalars c.O).restrict hP) x) := by
  rw [ArtinGaloisProofs.LocalLevelHeckeOperator.coefficientModuleRep_eq D c W0 n 𝔞 cc H v, ArtinGaloisProofs.LocalLevelHeckeOperator.coefficientModuleRep_eq D c W0 n 𝔞 cc H u]
  have hcomp : ((P.restrictScalars c.O).restrict hP) ∘ₗ (((WeylModulePadicRepresentation (WFb W0) (pPart D v.1)).restrictScalars c.O).restrict (H.1 v)) =
      (((WeylModulePadicRepresentation (WFb W0) (pPart D u.1)).restrictScalars c.O).restrict (H.1 u)) ∘ₗ ((P.restrictScalars c.O).restrict hP) :=
    LinearMap.ext fun y => Subtype.ext (by
      show P (WeylModulePadicRepresentation (WFb W0) (pPart D v.1) y.1) = WeylModulePadicRepresentation (WFb W0) (pPart D u.1) (P y.1)
      rw [hV v.1 v.2 y.1 y.2, huv])
  have hn : inverseNebentypus D c n 𝔞 u.1 = inverseNebentypus D c n 𝔞 v.1 := by rw [← huv]; exact hneb v.1 v.2
  rw [LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.map_smul, hn, ← LinearMap.comp_apply,
    ← LinearMap.baseChange_comp, hcomp, LinearMap.baseChange_comp, LinearMap.comp_apply]

end ArtinGaloisProofs.GaloisOperatorOnForms

namespace ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat)
open CategoryTheory

theorem galCore_holds : GalCore := by
  intro B D c W0 n 𝔞 cc γ hγ hγ' a P hP hOp hA _ hU hneb hV
  have hUs : ∀ u ∈ LevelSubgroup D n cc, (ArtinGaloisProofs.GaloisOperatorOnForms.adelicGaloisMulEquiv a γ).symm u ∈ LevelSubgroup D n cc := fun u hu =>
    (hU _).2 (by
      show gA D a γ (gA D a.symm γ u) ∈ LevelSubgroup D n cc
      rw [ArtinGaloisProofs.GaloisOperatorOnForms.gA_gA_symm_apply]; exact hu)
  refine ⟨ArtinGaloisProofs.GaloisOperatorOnForms.phiHom D (ArtinGaloisProofs.GaloisOperatorOnForms.adelicGaloisMulEquiv a γ) (gK D γ⁻¹ hγ')
    (LinearMap.baseChange (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) ((P.restrictScalars c.O).restrict hP)) hUs
    (fun v u huv x => ArtinGaloisProofs.GaloisOperatorOnForms.baseChange_comm_coefficientModuleRep hP hOp.2.2 hneb hV v u huv x)
    (ArtinGaloisProofs.GaloisOperatorOnForms.adelicGalois_rationalEmbedding_galois_inv a γ hγ hγ' hA.1), fun f g => ?_⟩
  exact ArtinGaloisProofs.GaloisOperatorOnForms.phiHom_apply D _ _ _ _ _ _ f g

end ArtinGalois.Fam
