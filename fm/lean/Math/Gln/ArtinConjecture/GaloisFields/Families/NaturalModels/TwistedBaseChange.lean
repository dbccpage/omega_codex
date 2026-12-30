import Gln.ArtinConjecture.GaloisFields.Families.NaturalModels.OperatorStatements
import Gln.ArtinConjecture.GaloisFields.Families.NaturalModels.TwistMultiplicative
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.TwistedAction
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.FiniteCosets
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalCommutativity.RightInvariance
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.OpenCompact
set_option autoImplicit false
open CategoryTheory Matrix NumberField TensorProduct
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeightModuleCoefficientChange
open ArtinGalois.Fam
open DworkFamily.St (Ql)

variable {B : Base} {D : Datum B} {c : Coef B}

section bc
variable {lam : RegularWeightTuple D} (W : LowestWeightDataChoice D lam) (f0 : LevelWeightDiamondAlgebra D c 0 →+* Ql B.p) {R : Type} [CommRing R] [Algebra c.O R]
  (φR : f0.range →+* R)
  (hφ : ∀ o : c.O, φR (f0.rangeRestrict (algebraMap c.O (LevelWeightDiamondAlgebra D c 0) o)) = algebraMap c.O R o)

theorem latticeBaseChange_tmul (a : f0.range) (v : WeylModuleLattice (CoeffIntegerSubring c) W) :
    bcW W f0 φR hφ (@TensorProduct.tmul c.O _ f0.range (WeylModuleLattice (CoeffIntegerSubring c) W) _ _ (@Algebra.toModule _ _ _ _ (rangeCoefficientAlgebra f0)) _
      a v) = φR a ⊗ₜ[c.O] v := rfl

theorem latticeBaseChange_map_add (X Y : @MaW B D c _ _ (WeylModuleLattice (CoeffIntegerSubring c) W) f0.range _ (rangeCoefficientAlgebra f0)) :
    bcW W f0 φR hφ (X + Y) = bcW W f0 φR hφ X + bcW W f0 φR hφ Y := by
  letI := rangeCoefficientAlgebra f0
  exact map_add (LinearMap.rTensor (WeylModuleLattice (CoeffIntegerSubring c) W) (bcO f0 φR hφ)) X Y

theorem latticeBaseChange_zero : bcW W f0 φR hφ (letI := rangeCoefficientAlgebra f0; (0 : MaW D c (WeylModuleLattice (CoeffIntegerSubring c) W) f0.range)) = 0 := by
  letI := rangeCoefficientAlgebra f0
  exact map_zero (LinearMap.rTensor (WeylModuleLattice (CoeffIntegerSubring c) W) (bcO f0 φR hφ))

theorem latticeBaseChange_sum {ι : Type} (s : Finset ι) (X : ι → @MaW B D c _ _ (WeylModuleLattice (CoeffIntegerSubring c) W) f0.range _ (rangeCoefficientAlgebra f0)) :
    bcW W f0 φR hφ (letI := rangeCoefficientAlgebra f0; ∑ i ∈ s, X i) = ∑ i ∈ s, bcW W f0 φR hφ (X i) := by
  letI := rangeCoefficientAlgebra f0
  exact map_sum (LinearMap.rTensor (WeylModuleLattice (CoeffIntegerSubring c) W) (bcO f0 φR hφ)) X s

theorem latticeBaseChange_smul (a : f0.range) (X : @MaW B D c _ _ (WeylModuleLattice (CoeffIntegerSubring c) W) f0.range _ (rangeCoefficientAlgebra f0)) :
    bcW W f0 φR hφ (letI := rangeCoefficientAlgebra f0; a • X) = φR a • bcW W f0 φR hφ X := by
  letI := rangeCoefficientAlgebra f0
  induction X using TensorProduct.induction_on with
  | zero => rw [smul_zero, latticeBaseChange_zero, smul_zero]
  | tmul b v =>
    rw [TensorProduct.smul_tmul', latticeBaseChange_tmul, latticeBaseChange_tmul, TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, map_mul]
  | add x y hx hy => rw [smul_add, latticeBaseChange_map_add, hx, hy, latticeBaseChange_map_add, smul_add]

theorem latticeBaseChange_baseChange (T : WeylModuleLattice (CoeffIntegerSubring c) W →ₗ[c.O] WeylModuleLattice (CoeffIntegerSubring c) W)
    (X : @MaW B D c _ _ (WeylModuleLattice (CoeffIntegerSubring c) W) f0.range _ (rangeCoefficientAlgebra f0)) :
    bcW W f0 φR hφ (letI := rangeCoefficientAlgebra f0; LinearMap.baseChange f0.range T X) =
      LinearMap.baseChange R T (bcW W f0 φR hφ X) := by
  letI := rangeCoefficientAlgebra f0
  induction X using TensorProduct.induction_on with
  | zero => rw [map_zero, latticeBaseChange_zero, map_zero]
  | tmul b v => rw [LinearMap.baseChange_tmul, latticeBaseChange_tmul, latticeBaseChange_tmul, LinearMap.baseChange_tmul]
  | add x y hx hy => rw [map_add, latticeBaseChange_map_add, hx, hy, latticeBaseChange_map_add, map_add]

theorem latticeBaseChange_scaledAction (r : Ql B.p) (g : PadicGeneralLinearProduct D) (X : @MaW B D c _ _ (WeylModuleLattice (CoeffIntegerSubring c) W) f0.range _ (rangeCoefficientAlgebra f0)) :
    bcW W f0 φR hφ (letI := rangeCoefficientAlgebra f0; scAct D (WeylModuleLattice (CoeffIntegerSubring c) W) f0.range r g X) =
      scAct D (WeylModuleLattice (CoeffIntegerSubring c) W) R r g (bcW W f0 φR hφ X) := by
  letI := rangeCoefficientAlgebra f0
  unfold scAct
  split_ifs with h
  · exact latticeBaseChange_baseChange W f0 φR hφ _ X
  · rw [LinearMap.zero_apply, LinearMap.zero_apply, latticeBaseChange_zero]

theorem latticeBaseChange_weightDiagonalAction (w : RamanujanSelberg.Pl D.K) (π : w.adicCompletion D.K)
    (X : @MaW B D c _ _ (WeylModuleLattice (CoeffIntegerSubring c) W) f0.range _ (rangeCoefficientAlgebra f0)) :
    bcW W f0 φR hφ (letI := rangeCoefficientAlgebra f0; weightDiagonalAction W f0.range w π X) = weightDiagonalAction W R w π (bcW W f0 φR hφ X) := by
  letI := rangeCoefficientAlgebra f0
  unfold weightDiagonalAction
  split_ifs with h
  · exact latticeBaseChange_scaledAction W f0 φR hφ _ _ X
  · rw [LinearMap.zero_apply, LinearMap.zero_apply, latticeBaseChange_zero]

theorem latticeBaseChange_twistedAction {U : Type} (act : U → PadicGeneralLinearProduct D) (εA : U → (f0.range)ˣ) (εR : U → Rˣ)
    (hε : ∀ u, φR (εA u : f0.range) = (εR u : R)) (u : U)
    (X : @MaW B D c _ _ (WeylModuleLattice (CoeffIntegerSubring c) W) f0.range _ (rangeCoefficientAlgebra f0)) :
    bcW W f0 φR hφ (letI := rangeCoefficientAlgebra f0; twAct (WeylModuleLattice (CoeffIntegerSubring c) W) f0.range act εA u X) =
      twAct (WeylModuleLattice (CoeffIntegerSubring c) W) R act εR u (bcW W f0 φR hφ X) := by
  letI := rangeCoefficientAlgebra f0
  unfold twAct
  split_ifs with h
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, latticeBaseChange_smul, latticeBaseChange_baseChange, hε]
  · rw [LinearMap.zero_apply, LinearMap.zero_apply, latticeBaseChange_zero]

theorem linearMap_ext_latticeBaseChange (F G : MaW D c (WeylModuleLattice (CoeffIntegerSubring c) W) R →ₗ[R] MaW D c (WeylModuleLattice (CoeffIntegerSubring c) W) R)
    (h : ∀ X, F (bcW W f0 φR hφ X) = G (bcW W f0 φR hφ X)) : F = G := by
  letI := rangeCoefficientAlgebra f0
  apply LinearMap.ext
  intro Y
  induction Y using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | tmul r v =>
    have e : r ⊗ₜ[c.O] v = r • bcW W f0 φR hφ ((1 : f0.range) ⊗ₜ[c.O] v) := by
      rw [latticeBaseChange_tmul, map_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [e, map_smul, map_smul, h]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem twistedRep_latticeBaseChange {U : Type} [Monoid U] (act : U → PadicGeneralLinearProduct D) (εA : U → (f0.range)ˣ) (εR : U → Rˣ)
    (hε : ∀ u, φR (εA u : f0.range) = (εR u : R))
    (hA : (letI := rangeCoefficientAlgebra f0; twAct (WeylModuleLattice (CoeffIntegerSubring c) W) f0.range act εA 1 = 1 ∧ ∀ u v,
      twAct (WeylModuleLattice (CoeffIntegerSubring c) W) f0.range act εA (u * v) =
        twAct (WeylModuleLattice (CoeffIntegerSubring c) W) f0.range act εA u * twAct (WeylModuleLattice (CoeffIntegerSubring c) W) f0.range act εA v)) :
    ∀ u X, bcW W f0 φR hφ (letI := rangeCoefficientAlgebra f0; twRep (WeylModuleLattice (CoeffIntegerSubring c) W) f0.range act εA u X) =
      twRep (WeylModuleLattice (CoeffIntegerSubring c) W) R act εR u (bcW W f0 φR hφ X) := by
  letI := rangeCoefficientAlgebra f0
  have hR : twAct (WeylModuleLattice (CoeffIntegerSubring c) W) R act εR 1 = 1 ∧ ∀ u v, twAct (WeylModuleLattice (CoeffIntegerSubring c) W) R act εR (u * v) =
      twAct (WeylModuleLattice (CoeffIntegerSubring c) W) R act εR u * twAct (WeylModuleLattice (CoeffIntegerSubring c) W) R act εR v := by
    refine ⟨linearMap_ext_latticeBaseChange W f0 φR hφ _ _ fun X => ?_, fun u v => linearMap_ext_latticeBaseChange W f0 φR hφ _ _ fun X => ?_⟩
    · rw [← latticeBaseChange_twistedAction W f0 φR hφ act εA εR hε, hA.1]; rfl
    · rw [Module.End.mul_apply, ← latticeBaseChange_twistedAction W f0 φR hφ act εA εR hε, ← latticeBaseChange_twistedAction W f0 φR hφ act εA εR hε,
        ← latticeBaseChange_twistedAction W f0 φR hφ act εA εR hε, hA.2, Module.End.mul_apply]
  intro u X
  unfold twRep
  rw [dif_pos hA, dif_pos hR]
  exact latticeBaseChange_twistedAction W f0 φR hφ act εA εR hε u X

end bc

end ArtinGaloisProofs.WeightModuleCoefficientChange
