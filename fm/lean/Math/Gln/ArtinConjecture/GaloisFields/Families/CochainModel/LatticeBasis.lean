import Gln.ArtinConjecture.GaloisFields.Statements.FreeQuotients.FiniteModel
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.FinitelyGenerated
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.FiniteType.TensorResolution
set_option autoImplicit false
noncomputable section
open CategoryTheory
open scoped Classical
namespace ArtinGaloisProofs.CochainModelStabilisers
open ArtinGalois.Fam IntegralDuality IntegralDuality.GroupRingExtSplitting IntegralDuality.IntegralCochainIdentification

section coef
variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n cc : ℕ}

theorem inverseNebentypus_factor {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} (h : 𝔞 ≤ 𝔟) (u : FiniteAdelicGL₁₁ D) :
    ((inverseNebentypus D c n 𝔟 u : (LevelWeightDiamondAlgebra D c n ⧸ 𝔟)ˣ) : LevelWeightDiamondAlgebra D c n ⧸ 𝔟) =
      Ideal.Quotient.factor h ((inverseNebentypus D c n 𝔞 u : (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)ˣ) : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) := by
  simp only [inverseNebentypus, Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe]
  rw [Ideal.Quotient.factor_mk]

theorem latticeQuotientMap_tmul {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} (h : 𝔞 ≤ 𝔟) (s : LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (v : DescendedBasicLattice c W0) :
    coefficientModuleReduction W0 h (s ⊗ₜ[c.O] v) = (Ideal.Quotient.factor h s) ⊗ₜ[c.O] v := rfl

theorem qM_comm_twistedAction {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} (h : 𝔞 ≤ 𝔟) (u : LevelSubgroup D n cc) (x : LatticeCoefficientModule D c W0 n 𝔞) :
    coefficientModuleReduction W0 h (twAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (fun u : LevelSubgroup D n cc => pPart D u.1)
      (fun u => inverseNebentypus D c n 𝔞 u.1) u x) =
    twAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔟) (fun u : LevelSubgroup D n cc => pPart D u.1)
      (fun u => inverseNebentypus D c n 𝔟 u.1) u (coefficientModuleReduction W0 h x) := by
  unfold twAct
  split_ifs with hh
  · induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul s v =>
      rw [LinearMap.smul_apply, LinearMap.smul_apply, latticeQuotientMap_tmul, LinearMap.baseChange_tmul,
        LinearMap.baseChange_tmul, TensorProduct.smul_tmul', TensorProduct.smul_tmul', latticeQuotientMap_tmul, smul_eq_mul,
        smul_eq_mul, map_mul, inverseNebentypus_factor h]
    | add x y hx hy => simp only [map_add, hx, hy]
  · simp

theorem latticeQuotientMap_surjective₂ {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} (h : 𝔞 ≤ 𝔟) : Function.Surjective (coefficientModuleReduction W0 h) :=
  LinearMap.rTensor_surjective _ (Ideal.Quotient.factor_surjective h)

theorem twAt_mono {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} (h : 𝔞 ≤ 𝔟) (h0 : TwAt D c W0 n 𝔞 cc) :
    TwAt D c W0 n 𝔟 cc := by
  refine ⟨h0.1, ?_, ?_⟩
  · refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := latticeQuotientMap_surjective₂ (W0 := W0) h y
    rw [← qM_comm_twistedAction, h0.2.1]; rfl
  · intro u v
    refine LinearMap.ext fun y => ?_
    obtain ⟨x, rfl⟩ := latticeQuotientMap_surjective₂ (W0 := W0) h y
    rw [← qM_comm_twistedAction, h0.2.2, Module.End.mul_apply, Module.End.mul_apply, qM_comm_twistedAction, qM_comm_twistedAction]

theorem coefficientModuleRep_eq {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)} (hT : TwAt D c W0 n 𝔞 cc) (u : LevelSubgroup D n cc) :
    coefficientModuleRep D c W0 n 𝔞 cc u = twAct (DescendedBasicLattice c W0) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (fun u : LevelSubgroup D n cc => pPart D u.1)
      (fun u => inverseNebentypus D c n 𝔞 u.1) u := by
  unfold coefficientModuleRep twRep
  rw [dif_pos ⟨hT.2.1, hT.2.2⟩]
  rfl

theorem qM_coefficientModuleRep₂ {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} (hT : TwAt D c W0 n 𝔞 cc) (h : 𝔞 ≤ 𝔟) (u : LevelSubgroup D n cc)
    (x : LatticeCoefficientModule D c W0 n 𝔞) : coefficientModuleReduction W0 h (coefficientModuleRep D c W0 n 𝔞 cc u x) = coefficientModuleRep D c W0 n 𝔟 cc u (coefficientModuleReduction W0 h x) := by
  rw [coefficientModuleRep_eq hT, coefficientModuleRep_eq (twAt_mono h hT), qM_comm_twistedAction]

def bV (c : Coef B) (W0 : BasicWeightData D) : Module.Basis (Fin (Module.finrank c.O (DescendedBasicLattice c W0))) c.O (DescendedBasicLattice c W0) :=
  haveI := (descendedLatticeFreeSpanning_holds D c W0).1
  haveI := (descendedLatticeFreeSpanning_holds D c W0).2.1
  Module.finBasis c.O (DescendedBasicLattice c W0)

def bA (W0 : BasicWeightData D) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)) :
    Module.Basis (Fin (Module.finrank c.O (DescendedBasicLattice c W0))) (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (LatticeCoefficientModule D c W0 n 𝔞) :=
  Algebra.TensorProduct.basis (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) (bV c W0)

theorem qM_bA_eq_bA {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} (h : 𝔞 ≤ 𝔟) (t : Fin (Module.finrank c.O (DescendedBasicLattice c W0))) :
    coefficientModuleReduction W0 h (bA W0 𝔞 t) = bA W0 𝔟 t := by
  simp only [bA, Algebra.TensorProduct.basis_apply, latticeQuotientMap_tmul, map_one]

theorem repr_latticeQuotientMap {𝔞 𝔟 : Ideal (LevelWeightDiamondAlgebra D c n)} (h : 𝔞 ≤ 𝔟) (x : LatticeCoefficientModule D c W0 n 𝔞)
    (t : Fin (Module.finrank c.O (DescendedBasicLattice c W0))) :
    (bA W0 𝔟).repr (coefficientModuleReduction W0 h x) t = Ideal.Quotient.factor h ((bA W0 𝔞).repr x t) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul s v =>
    rw [latticeQuotientMap_tmul]
    simp only [bA, Algebra.TensorProduct.basis_repr_tmul, Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul,
      map_mul]
    congr 1
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]

end coef
end ArtinGaloisProofs.CochainModelStabilisers
