import Gln.ArtinConjecture.GaloisFields.Families.CochainModel.LatticeBasis
import Gln.ArtinConjecture.GaloisFields.Families.CochainModel.Reduction
set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 400000
noncomputable section
open CategoryTheory
open scoped Classical
namespace ArtinGaloisProofs.CochainModelStabilisers
open ArtinGalois.Fam IntegralDuality IntegralDuality.FreeResolutionFromExactness IntegralDuality.IntegralCochainIdentification ArtinGaloisProofs.HomComplexBarResolution ArtinGaloisProofs.ShapiroCochainLevel

section model
variable {B : Base} {D : Datum B} (c : Coef B) (W0 : BasicWeightData D) {n cc : ℕ}
variable {r : ℕ} {g : Fin r → FiniteAdelicGL₁₁ D} (Fr : ∀ i, FiniteFreeGroupRingResolution (arithmeticStabiliser D (LevelSubgroup D n cc) (g i)) PUnit)

def cochainModelRank (q : ℕ) : ℕ := ∑ i, (Fr i).m q * Module.finrank c.O (DescendedBasicLattice c W0)

def eI (q : ℕ) : Fin (cochainModelRank c W0 Fr q) ≃ Σ i : Fin r, Fin ((Fr i).m q) × Fin (Module.finrank c.O (DescendedBasicLattice c W0)) :=
  finSigmaFinEquiv.symm.trans (Equiv.sigmaCongrRight fun _ => finProdFinEquiv.symm)

variable {c W0}
abbrev sig (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (i : Fin r) :=
  stabRep D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) (g i)

abbrev K3 (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) : CochainComplex (ModuleCat (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)) ℕ :=
  piCochainComplex₂ (fun i => cx (sig (W0 := W0) (cc := cc) (g := g) 𝔞 i) (freeResolutionComplex (Fr i)))

def cochainModelCoords (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (q : ℕ) :
    (K3 (W0 := W0) Fr 𝔞).X q ≃ₗ[LevelWeightDiamondAlgebra D c n ⧸ 𝔞] (Fin (cochainModelRank c W0 Fr q) → LevelWeightDiamondAlgebra D c n ⧸ 𝔞) :=
  ((((LinearEquiv.piCongrRight fun i => eqv (sig (W0 := W0) (cc := cc) (g := g) 𝔞 i) (Fin ((Fr i).m q))).trans
    (LinearEquiv.piCongrRight fun i => LinearEquiv.piCongrRight fun _ => (bA W0 𝔞).equivFun)).trans
    (LinearEquiv.piCongrRight fun i =>
      (LinearEquiv.curry (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (Fin ((Fr i).m q)) (Fin (Module.finrank c.O (DescendedBasicLattice c W0)))).symm)).trans
    (LinearEquiv.piCurry (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)
      (fun (i : Fin r) (_ : Fin ((Fr i).m q) × Fin (Module.finrank c.O (DescendedBasicLattice c W0))) => LevelWeightDiamondAlgebra D c n ⧸ 𝔞)).symm).trans
    (LinearEquiv.funCongrLeft (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (eI c W0 Fr q))

theorem cochainModelCoords_apply (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (q : ℕ) (x : (K3 (W0 := W0) Fr 𝔞).X q) (k : Fin (cochainModelRank c W0 Fr q)) :
    cochainModelCoords Fr 𝔞 q x k = (bA W0 𝔞).repr
      (((x (eI c W0 Fr q k).1 : (freeResolutionComplex (Fr (eI c W0 Fr q k).1)).X q ⟶ intRep₂ (sig (W0 := W0) (cc := cc) (g := g) 𝔞 _)).hom
        (Finsupp.single (eI c W0 Fr q k).2.1 (MonoidAlgebra.single 1 1)))) (eI c W0 Fr q k).2.2 := rfl

end model

section nat2
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n cc : ℕ}
variable {r : ℕ} {g : Fin r → FiniteAdelicGL₁₁ D} (Fr : ∀ i, FiniteFreeGroupRingResolution (arithmeticStabiliser D (LevelSubgroup D n cc) (g i)) PUnit)

def qK3 {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} (hT : TwAt D c W0 n 𝔞 cc) (h : 𝔞 ≤ 𝔟) (q : ℕ)
    (x : (K3 (W0 := W0) Fr 𝔞).X q) : (K3 (W0 := W0) Fr 𝔟).X q :=
  fun i => (x i : (freeResolutionComplex (Fr i)).X q ⟶ intRep₂ (sig (W0 := W0) (cc := cc) (g := g) 𝔞 i)) ≫
    qS (coefficientModuleRep D c W0 n 𝔞 cc) (coefficientModuleRep D c W0 n 𝔟 cc) (coefficientModuleReduction W0 h).toAddMonoidHom (fun u m => qM_coefficientModuleRep₂ hT h u m) g i

theorem cochainModelCoords_factor {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} (hT : TwAt D c W0 n 𝔞 cc) (h : 𝔞 ≤ 𝔟) (q : ℕ)
    (x : (K3 (W0 := W0) Fr 𝔞).X q) :
    cochainModelCoords Fr 𝔟 q (qK3 Fr hT h q x) = fun k => Ideal.Quotient.factor h (cochainModelCoords Fr 𝔞 q x k) := by
  funext k
  exact repr_latticeQuotientMap (W0 := W0) h (((x (eI c W0 Fr q k).1 : (freeResolutionComplex (Fr (eI c W0 Fr q k).1)).X q ⟶
    intRep₂ (sig (W0 := W0) (cc := cc) (g := g) 𝔞 _)).hom
    (Finsupp.single (eI c W0 Fr q k).2.1 (MonoidAlgebra.single 1 1)))) (eI c W0 Fr q k).2.2

theorem cochainModelCoords_symm_factor {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} (hT : TwAt D c W0 n 𝔞 cc) (h : 𝔞 ≤ 𝔟) (q : ℕ)
    (y : Fin (cochainModelRank c W0 Fr q) → LevelWeightDiamondAlgebra D c n ⧸ 𝔞) :
    (cochainModelCoords Fr 𝔟 q).symm (fun k => Ideal.Quotient.factor h (y k)) = qK3 Fr hT h q ((cochainModelCoords Fr 𝔞 q).symm y) := by
  apply (cochainModelCoords Fr 𝔟 q).injective
  rw [LinearEquiv.apply_symm_apply, cochainModelCoords_factor, LinearEquiv.apply_symm_apply]

theorem d_comm_cochainReduction {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} (hT : TwAt D c W0 n 𝔞 cc) (h : 𝔞 ≤ 𝔟) (p q : ℕ)
    (x : (K3 (W0 := W0) Fr 𝔞).X p) :
    ((K3 (W0 := W0) Fr 𝔟).d p q).hom (qK3 Fr hT h p x) = qK3 Fr hT h q (((K3 (W0 := W0) Fr 𝔞).d p q).hom x) :=
  funext fun i => rfl

def fL (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (q : ℕ) :
    (Fin (cochainModelRank c W0 Fr q) → LevelWeightDiamondAlgebra D c n ⧸ 𝔞) →ₗ[LevelWeightDiamondAlgebra D c n ⧸ 𝔞] (Fin (cochainModelRank c W0 Fr (q + 1)) → LevelWeightDiamondAlgebra D c n ⧸ 𝔞) :=
  (cochainModelCoords Fr 𝔞 (q + 1)).toLinearMap ∘ₗ ((K3 (W0 := W0) Fr 𝔞).d q (q + 1)).hom ∘ₗ (cochainModelCoords Fr 𝔞 q).symm.toLinearMap

theorem fL_comm_quotient_factor {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} (hT : TwAt D c W0 n 𝔞 cc) (h : 𝔞 ≤ 𝔟) (q : ℕ)
    (y : Fin (cochainModelRank c W0 Fr q) → LevelWeightDiamondAlgebra D c n ⧸ 𝔞) :
    fL Fr 𝔟 q (fun k => Ideal.Quotient.factor h (y k)) = fun k => Ideal.Quotient.factor h (fL Fr 𝔞 q y k) := by
  simp only [fL, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
  rw [cochainModelCoords_symm_factor Fr hT h, d_comm_cochainReduction, cochainModelCoords_factor]

def cochainModelDifferentialMatrix (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (q : ℕ) : Matrix (Fin (cochainModelRank c W0 Fr (q + 1))) (Fin (cochainModelRank c W0 Fr q)) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) :=
  LinearMap.toMatrix' (fL Fr 𝔞 q)

theorem differentialMatrix_mul_eq_zero (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) (q : ℕ) : cochainModelDifferentialMatrix (W0 := W0) Fr 𝔞 (q + 1) * cochainModelDifferentialMatrix (W0 := W0) Fr 𝔞 q = 0 := by
  rw [cochainModelDifferentialMatrix, cochainModelDifferentialMatrix, ← LinearMap.toMatrix'_comp]
  have : fL (W0 := W0) Fr 𝔞 (q + 1) ∘ₗ fL (W0 := W0) Fr 𝔞 q = 0 := by
    refine LinearMap.ext fun y => ?_
    simp only [fL, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearEquiv.symm_apply_apply,
      LinearMap.zero_apply]
    rw [← LinearMap.comp_apply (((K3 (W0 := W0) Fr 𝔞).d (q + 1) (q + 1 + 1)).hom), ← ModuleCat.hom_comp,
      HomologicalComplex.d_comp_d]
    simp
  rw [this, map_zero]

theorem differentialMatrix_map_factor {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} (hT : TwAt D c W0 n 𝔞 cc) (h : 𝔞 ≤ 𝔟) (q : ℕ)
    (v : Fin (cochainModelRank c W0 Fr q) → LevelWeightDiamondAlgebra D c n ⧸ 𝔟) :
    ((cochainModelDifferentialMatrix (W0 := W0) Fr 𝔞 q).map (Ideal.Quotient.factor h)).mulVec v = fL (W0 := W0) Fr 𝔟 q v := by
  have e : (cochainModelDifferentialMatrix (W0 := W0) Fr 𝔞 q).map (Ideal.Quotient.factor h) = LinearMap.toMatrix' (fL (W0 := W0) Fr 𝔟 q) := by
    ext k l
    rw [Matrix.map_apply, cochainModelDifferentialMatrix, LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply]
    have e1 : (Pi.single l 1 : Fin (cochainModelRank c W0 Fr q) → LevelWeightDiamondAlgebra D c n ⧸ 𝔟) =
        fun j' => Ideal.Quotient.factor h ((Pi.single l 1 : Fin (cochainModelRank c W0 Fr q) → LevelWeightDiamondAlgebra D c n ⧸ 𝔞) j') := by
      funext j'
      by_cases hj : j' = l
      · subst hj; simp
      · simp [Pi.single_apply, hj]
    rw [e1, fL_comm_quotient_factor Fr hT h]
  rw [e, ← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']

end nat2

end ArtinGaloisProofs.CochainModelStabilisers
