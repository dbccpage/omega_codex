import Gln.ArtinConjecture.GaloisFields.Families.CochainModel.Differentials
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory
open scoped Classical
namespace ArtinGaloisProofs.CochainModelStabilisers
open ArtinGalois.Fam IntegralDuality IntegralDuality.FreeResolutionFromExactness IntegralDuality.IntegralCochainIdentification ArtinGaloisProofs.HomComplexBarResolution ArtinGaloisProofs.ShapiroCochainLevel

section fin
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n j cc : ℕ}
variable {r : ℕ} {g : Fin r → FiniteAdelicGL₁₁ D} (Fr : ∀ i, FiniteFreeGroupRingResolution (arithmeticStabiliser D (LevelSubgroup D n cc) (g i)) PUnit)
  (hT0 : TwAt D c W0 n (aFree D c n j) cc)

def matIso (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (h𝔞 : aFree D c n j ≤ 𝔞) :
    K3 (W0 := W0) Fr 𝔞 ≅ matrixComplexBaseChange (cochainModelRank c W0 Fr) (cochainModelDifferentialMatrix (W0 := W0) Fr (aFree D c n j)) (differentialMatrix_mul_eq_zero Fr (aFree D c n j))
      (Ideal.Quotient.factor h𝔞) :=
  HomologicalComplex.Hom.isoOfComponents (fun q => (cochainModelCoords Fr 𝔞 q).toModuleIso) (by
    rintro p q (rfl : p + 1 = q)
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    have hd : (matrixComplexBaseChange (cochainModelRank c W0 Fr) (cochainModelDifferentialMatrix (W0 := W0) Fr (aFree D c n j)) (differentialMatrix_mul_eq_zero Fr (aFree D c n j))
        (Ideal.Quotient.factor h𝔞)).d p (p + 1) =
        ModuleCat.ofHom ((cochainModelDifferentialMatrix (W0 := W0) Fr (aFree D c n j) p).map (Ideal.Quotient.factor h𝔞)).mulVecLin := by
      simp only [matrixComplexBaseChange, toCC, CochainComplex.of_d]
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, hd, LinearMap.comp_apply, LinearMap.comp_apply]
    change ((cochainModelDifferentialMatrix (W0 := W0) Fr (aFree D c n j) p).map (Ideal.Quotient.factor h𝔞)).mulVec (cochainModelCoords Fr 𝔞 p x) =
      cochainModelCoords Fr 𝔞 (p + 1) (((K3 (W0 := W0) Fr 𝔞).d p (p + 1)).hom x)
    rw [differentialMatrix_map_factor Fr hT0 h𝔞]
    simp only [fL, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearEquiv.symm_apply_apply])

end fin

section fm
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n j cc : ℕ}
variable {r : ℕ} {g : Fin r → FiniteAdelicGL₁₁ D}
  (hcov : ∀ x : FiniteAdelicGL₁₁ D, ∃ i γ, ∃ u ∈ LevelSubgroup D n cc, x = iK D γ * g i * u)
  (hdis : ∀ i i' γ, ∀ u ∈ LevelSubgroup D n cc, g i' = iK D γ * g i * u → i = i')
  (Fr : ∀ i, FiniteFreeGroupRingResolution (arithmeticStabiliser D (LevelSubgroup D n cc) (g i)) PUnit)
  (hT0 : TwAt D c W0 n (aFree D c n j) cc)

def heM (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (h𝔞 : aFree D c n j ≤ 𝔞) :
    HomotopyEquiv (LevelCochainComplex₃ D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc))
      (matrixComplexBaseChange (cochainModelRank c W0 Fr) (cochainModelDifferentialMatrix (W0 := W0) Fr (aFree D c n j)) (differentialMatrix_mul_eq_zero Fr (aFree D c n j)) (Ideal.Quotient.factor h𝔞)) :=
  (cochainStabiliserHomotopyEquiv (coefficientModuleRep D c W0 n 𝔞 cc) g hcov hdis Fr).trans (HomotopyEquiv.ofIso (matIso Fr hT0 𝔞 h𝔞))

def finMod : FinMod D c W0 n j cc where
  rk := cochainModelRank c W0 Fr
  d := cochainModelDifferentialMatrix (W0 := W0) Fr (aFree D c n j)
  dd := differentialMatrix_mul_eq_zero Fr (aFree D c n j)
  a 𝔞 h := (heM hcov hdis Fr hT0 𝔞 h).inv
  b 𝔞 h := (heM hcov hdis Fr hT0 𝔞 h).hom
  ab 𝔞 h := ⟨(heM hcov hdis Fr hT0 𝔞 h).homotopyInvHomId⟩
  ba 𝔞 h := ⟨(heM hcov hdis Fr hT0 𝔞 h).homotopyHomInvId⟩
  ra 𝔞 𝔟 h𝔞 h q x' x hx := by
    have hT : TwAt D c W0 n 𝔞 cc := twAt_mono h𝔞 hT0
    have hx' : x' = fun k => Ideal.Quotient.factor h (x k) := funext hx
    intro σ z
    change ((((cochainStabiliserHomotopyEquiv (coefficientModuleRep D c W0 n 𝔟 cc) g hcov hdis Fr).inv.f q).hom ((cochainModelCoords Fr 𝔟 q).symm x') :
        (Fin q → GL (Fin D.N) D.K) → Fu D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔟 cc)) σ).1 z =
      coefficientModuleReduction W0 h (((((cochainStabiliserHomotopyEquiv (coefficientModuleRep D c W0 n 𝔞 cc) g hcov hdis Fr).inv.f q).hom ((cochainModelCoords Fr 𝔞 q).symm x) :
        (Fin q → GL (Fin D.N) D.K) → Fu D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)) σ).1 z)
    have e2 : (cochainModelCoords Fr 𝔟 q).symm x' = qK3 Fr hT h q ((cochainModelCoords Fr 𝔞 q).symm x) :=
      (congrArg (cochainModelCoords Fr 𝔟 q).symm hx').trans (cochainModelCoords_symm_factor Fr hT h q x)
    rw [e2]
    exact cochainStabiliserHomotopyEquiv_inv_nat (coefficientModuleRep D c W0 n 𝔞 cc) (coefficientModuleRep D c W0 n 𝔟 cc) (coefficientModuleReduction W0 h).toAddMonoidHom
      (fun u m => qM_coefficientModuleRep₂ hT h u m) g hcov hdis Fr q _ _ (fun i => rfl) σ z
  rb 𝔞 𝔟 h𝔞 h q y' y hy := by
    have hT : TwAt D c W0 n 𝔞 cc := twAt_mono h𝔞 hT0
    have e : ((cochainStabiliserHomotopyEquiv (coefficientModuleRep D c W0 n 𝔟 cc) g hcov hdis Fr).hom.f q).hom y' =
        qK3 Fr hT h q (((cochainStabiliserHomotopyEquiv (coefficientModuleRep D c W0 n 𝔞 cc) g hcov hdis Fr).hom.f q).hom y) :=
      funext fun i => cochainStabiliserHomotopyEquiv_hom_nat (coefficientModuleRep D c W0 n 𝔞 cc) (coefficientModuleRep D c W0 n 𝔟 cc) (coefficientModuleReduction W0 h).toAddMonoidHom
        (fun u m => qM_coefficientModuleRep₂ hT h u m) g hcov hdis Fr q y y' hy i
    intro k
    change cochainModelCoords Fr 𝔟 q (((cochainStabiliserHomotopyEquiv (coefficientModuleRep D c W0 n 𝔟 cc) g hcov hdis Fr).hom.f q).hom y') k =
      levelQuotientReduction₂ h (cochainModelCoords Fr 𝔞 q (((cochainStabiliserHomotopyEquiv (coefficientModuleRep D c W0 n 𝔞 cc) g hcov hdis Fr).hom.f q).hom y) k)
    rw [e, cochainModelCoords_factor]
    rfl

end fm

end ArtinGaloisProofs.CochainModelStabilisers
