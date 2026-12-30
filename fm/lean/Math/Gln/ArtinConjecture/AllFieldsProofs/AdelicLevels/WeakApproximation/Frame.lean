import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.UnitaryWeakApproximation.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FiniteAdeles
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.WeakApproximation.CayleyTransform
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open scoped NumberField TensorProduct Matrix Topology
open NumberField
open scoped UnitaryBaseChange
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedSectionVars false
noncomputable section
namespace ThetaMeasures.WeakApproximationDensity
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra
variable {k : Type} [Field k] [NumberField k] [IsCMField k] {n : ℕ}

variable (n) in
def TensorMatrixAlgEquiv₄ (A : Type) [CommRing A] [Algebra k A] : A ⊗[k] UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k ≃ₐ[A] Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) A :=
  AlgEquiv.ofRingEquiv (f := (matrixEquivTensor (UnitaryLift.OddUnitaryIndex n) k A).symm.toRingEquiv) fun a => by
    show (matrixEquivTensor (UnitaryLift.OddUnitaryIndex n) k A).symm (a ⊗ₜ 1) = _
    rw [matrixEquivTensor_apply_symm, Matrix.map_one _ (map_zero _) (map_one _), Algebra.algebraMap_eq_smul_one]

theorem tensorMatrixAlgEquiv_tmul₄ (A : Type) [CommRing A] [Algebra k A] (a : A) (m : UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) :
    TensorMatrixAlgEquiv₄ n A (a ⊗ₜ m) = a • m.m.map (algebraMap k A) := rfl

abbrev thA : UnitaryBaseChange.FiniteAdelicAlgebra k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) ≃ₐ[AutomorphicRepresentationsGL.FiniteAdeles₄ k] Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) (AutomorphicRepresentationsGL.FiniteAdeles₄ k) := TensorMatrixAlgEquiv₄ n (AutomorphicRepresentationsGL.FiniteAdeles₄ k)

theorem adelicMatrixMap_one_tmul (b : UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) :
    thA ((1 : AutomorphicRepresentationsGL.FiniteAdeles₄ k) ⊗ₜ[k] b) = (b : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) k).map (algebraMap k (AutomorphicRepresentationsGL.FiniteAdeles₄ k)) := by
  rw [thA, tensorMatrixAlgEquiv_tmul₄, one_smul]

theorem alg_star (a : k) : algebraMap k (AutomorphicRepresentationsGL.FiniteAdeles₄ k) (star a) = star (algebraMap k (AutomorphicRepresentationsGL.FiniteAdeles₄ k) a) :=
  ((UnitaryLift.cA k).ext a).symm

theorem adelicMatrixMap_star (x : UnitaryBaseChange.FiniteAdelicAlgebra k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) :
    thA (star x) = HermitianFormMatrix₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ k) * (thA x)ᴴ * HermitianFormMatrix₂ n (AutomorphicRepresentationsGL.FiniteAdeles₄ k) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    rw [star_add, map_add, map_add, hx, hy, Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul]
  | tmul a m =>
    rw [TensorProduct.star_tmul, thA, tensorMatrixAlgEquiv_tmul₄, tensorMatrixAlgEquiv_tmul₄]
    show star a • (m.mᴴ).map (algebraMap k (AutomorphicRepresentationsGL.FiniteAdeles₄ k)) =
      HermitianFormMatrix₂ n _ * (a • m.m.map (algebraMap k (AutomorphicRepresentationsGL.FiniteAdeles₄ k)))ᴴ * HermitianFormMatrix₂ n _
    rw [HermitianFormMatrix₂, Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_smul, Matrix.conjTranspose_map _ alg_star]

abbrev psW (w : Pl k) : UnitaryBaseChange.LocalisedAlgebra (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) w ≃ₐ[Fv k w] Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) (Fv k w) := TensorMatrixAlgEquiv₄ n (Fv k w)

instance isModuleTopology_localisedAlgebra (w : Pl k) : IsModuleTopology (Fv k w) (UnitaryBaseChange.LocalisedAlgebra (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) w) := ⟨rfl⟩
instance imM (A : Type) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] :
    IsModuleTopology A (Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) A) :=
  inferInstanceAs (IsModuleTopology A (UnitaryLift.OddUnitaryIndex n → UnitaryLift.OddUnitaryIndex n → A))

theorem continuous_localMatrixEquiv_symm (w : Pl k) : Continuous (psW (n := n) w).symm := by
  have := IsModuleTopology.toContinuousAdd (Fv k w) (UnitaryBaseChange.LocalisedAlgebra (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) w)
  exact IsModuleTopology.continuous_of_linearMap (psW (n := n) w).symm.toLinearMap

theorem continuous_localMatrixEquiv (w : Pl k) : Continuous (psW (n := n) w) := by
  have := IsModuleTopology.toContinuousAdd (Fv k w) (Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) (Fv k w))
  exact IsModuleTopology.continuous_of_linearMap (psW (n := n) w).toLinearMap

theorem localMatrixEquiv_map_ev (w : Pl k) (x : UnitaryBaseChange.FiniteAdelicAlgebra k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) :
    psW w (Algebra.TensorProduct.map (DefiniteUnitaryGroup.ev w) (AlgHom.id k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) x) = (thA x).map (AutomorphicRepresentationsGL.ev w) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]; rfl
  | tmul a m =>
    rw [Algebra.TensorProduct.map_tmul, psW, thA, tensorMatrixAlgEquiv_tmul₄, tensorMatrixAlgEquiv_tmul₄, AlgHom.id_apply]
    ext i j
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul]
    rw [AutomorphicRepresentationsGL.ev_alg]
    rfl

theorem localComponent_val (w : Pl k) (x : UnitaryBaseChange.FiniteAdelicUnits₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) :
    (UnitaryBaseChange.prW w x).val = Algebra.TensorProduct.map (DefiniteUnitaryGroup.ev w) (AlgHom.id k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) x.val := rfl

theorem localMatrixEquiv_rationalPoint (w : Pl k) (γ : UnitaryBaseChange.UnitarySubgroupOfUnits (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) :
    psW w (UnitaryBaseChange.prW w (UnitaryBaseChange.rationalUnitaryInclusion (E := k) γ).1).val = (γ.1.val : Matrix (UnitaryLift.OddUnitaryIndex n) (UnitaryLift.OddUnitaryIndex n) k).map (algebraMap k (Fv k w)) := by
  rw [localComponent_val]
  show psW w (Algebra.TensorProduct.map (DefiniteUnitaryGroup.ev w) (AlgHom.id k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) ((1 : AutomorphicRepresentationsGL.FiniteAdeles₄ k) ⊗ₜ[k] γ.1.val)) = _
  rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply, psW, tensorMatrixAlgEquiv_tmul₄, one_smul]

end ThetaMeasures.WeakApproximationDensity
