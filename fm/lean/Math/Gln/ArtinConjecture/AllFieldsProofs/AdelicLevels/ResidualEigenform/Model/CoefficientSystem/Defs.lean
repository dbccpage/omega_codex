import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Count.UnitaryStatements
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CoefficientLattice.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.ResidualEigenfunction.ModelCoefficientSystem
open NumberField IsDedekindDomain
open AutomorphyLiftingStatement (Ql)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (Rp GLv)
open UnitaryLift (cP)
open UnitaryBaseChange
open scoped TensorProduct Matrix Classical
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

variable {k : Type} [Field k] [NumberField k] [IsCMField k] {n : ℕ} {p : ℕ} [Fact p.Prime]

def modelCompletionExtension (τ : k →+* Ql p) : Fv k (DefiniteUnitaryGroup.placeOfEmbedding₄ τ) →+* Ql p := Classical.choose (DefiniteUnitaryGroup.ex_ext τ)

theorem continuous_modelCompletionExtension (τ : k →+* Ql p) : Continuous (modelCompletionExtension τ) := (Classical.choose_spec (DefiniteUnitaryGroup.ex_ext τ)).1
theorem modelCompletionExtension_algebraMap (τ : k →+* Ql p) (x : k) : modelCompletionExtension τ (algebraMap k (Fv k (DefiniteUnitaryGroup.placeOfEmbedding₄ τ)) x) = τ x :=
  (Classical.choose_spec (DefiniteUnitaryGroup.ex_ext τ)).2.1 x
theorem valued_le_one_iff_norm_modelCompletionExtension_le_one (τ : k →+* Ql p) (x : Fv k (DefiniteUnitaryGroup.placeOfEmbedding₄ τ)) : Valued.v x ≤ 1 ↔ ‖modelCompletionExtension τ x‖ ≤ 1 :=
  (Classical.choose_spec (DefiniteUnitaryGroup.ex_ext τ)).2.2 x

def modelFiniteAdeleEmbeddingHom (τ : k →+* Ql p) : AutomorphicRepresentationsGL.FiniteAdeles₄ k →+* Ql p := (modelCompletionExtension τ).comp (AutomorphicRepresentationsGL.ev (DefiniteUnitaryGroup.placeOfEmbedding₄ τ))

def modelAdelicMatrixCoordinates (k : Type) [Field k] [NumberField k] (n : ℕ) :
    FiniteAdelicAlgebra k (MatrixAlgebraWithInvolution₂ n k) →+* Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (AutomorphicRepresentationsGL.FiniteAdeles₄ k) :=
  (UnitaryBaseChange.MatrixAlgebraFrames.MatrixBaseChangeEquiv n (AutomorphicRepresentationsGL.FiniteAdeles₄ k)).toRingEquiv.toRingHom

def ModelMatrixAtEmbedding (τ : k →+* Ql p) : FiniteAdelicUnitaryGroup₃ k (MatrixAlgebraWithInvolution₂ n k) →* GL (Fin (2 * n + 1)) (Ql p) :=
  (Units.map ((modelFiniteAdeleEmbeddingHom τ).mapMatrix.comp (modelAdelicMatrixCoordinates k n)).toMonoidHom).comp (UnitarySubgroupOfUnits (FiniteAdelicAlgebra k (MatrixAlgebraWithInvolution₂ n k))).subtype

def modelPadicEmbeddingOfComplex (ι : Ql p ≃+* ℂ) (φ : k →+* ℂ) : k →+* Ql p := ι.symm.toRingHom.comp φ

def xiC (ι : Ql p ≃+* ℂ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (X : ∀ j, GL (Fin (l.d j)) ℂ) :
    FiniteAdelicUnitaryGroup₃ k (MatrixAlgebraWithInvolution₂ n k) →* Matrix (∀ j, Fin (l.d j)) (∀ j, Fin (l.d j)) ℂ :=
  DefiniteUnitaryGroup.piHom fun j => (TameTaylorWilesSystems.UnitaryDatumConstruction₂.cjH (X j)).comp ((l.ξ j).comp
    ((Matrix.GeneralLinearGroup.map ι.toRingHom).comp (ModelMatrixAtEmbedding (modelPadicEmbeddingOfComplex ι ((UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).φ j)))))

def eIdx (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) : Fin (Fintype.card (∀ j, Fin (l.d j))) ≃ (∀ j, Fin (l.d j)) :=
  (Fintype.equivFin _).symm

def xiP (ι : Ql p ≃+* ℂ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (X : ∀ j, GL (Fin (l.d j)) ℂ) :
    FiniteAdelicUnitaryGroup₃ k (MatrixAlgebraWithInvolution₂ n k) →* Matrix (Fin (Fintype.card (∀ j, Fin (l.d j)))) (Fin (Fintype.card (∀ j, Fin (l.d j)))) (Ql p) :=
  (TameTaylorWilesSystems.UnitaryDatumConstruction₂.trM ι (eIdx l)).comp (xiC ι l X)

theorem modelPadicCoefficientRep_apply (ι : Ql p ≃+* ℂ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n)) (X : ∀ j, GL (Fin (l.d j)) ℂ) (g : FiniteAdelicUnitaryGroup₃ k (MatrixAlgebraWithInvolution₂ n k))
    (r s : Fin (Fintype.card (∀ j, Fin (l.d j)))) :
    xiP ι l X g r s = ∏ j, ArtinGaloisProofs.CoefficientPlaceEmbedding.mu ι (l.ξ j) (X j) (ModelMatrixAtEmbedding (modelPadicEmbeddingOfComplex ι ((UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).φ j)) g)
      (eIdx l r j) (eIdx l s j) := by
  show ι.symm (∏ j, _) = _
  rw [map_prod]
  rfl

theorem modelAdelicMatrixCoordinates_tmul (a : AutomorphicRepresentationsGL.FiniteAdeles₄ k) (m : MatrixAlgebraWithInvolution₂ n k) :
    modelAdelicMatrixCoordinates k n (a ⊗ₜ[k] m) = a • ((Matrix.reindex (UnitaryLift.ixE n) (UnitaryLift.ixE n) m).map (algebraMap k (AutomorphicRepresentationsGL.FiniteAdeles₄ k))) := rfl

theorem modelAdelicMatrixCoordinates_map_ev (w : Pl k) (x : FiniteAdelicAlgebra k (MatrixAlgebraWithInvolution₂ n k)) :
    (UnitaryBaseChange.MatrixAlgebraFrames.ψw n w) (Algebra.TensorProduct.map (DefiniteUnitaryGroup.ev w) (AlgHom.id k (MatrixAlgebraWithInvolution₂ n k)) x) = (modelAdelicMatrixCoordinates k n x).map (AutomorphicRepresentationsGL.ev w) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a m =>
    refine Matrix.ext fun r s => ?_
    rw [modelAdelicMatrixCoordinates_tmul]
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
    show (DefiniteUnitaryGroup.ev w a) * algebraMap k (Fv k w) (Matrix.reindex (UnitaryLift.ixE n) (UnitaryLift.ixE n) m r s) = _
    rfl
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, Matrix.map_add _ (map_add _)]

theorem Gm_eq (τ : k →+* Ql p) (g : FiniteAdelicUnitaryGroup₃ k (MatrixAlgebraWithInvolution₂ n k)) :
    ModelMatrixAtEmbedding τ g = Matrix.GeneralLinearGroup.map (modelCompletionExtension τ) (UnitaryBaseChange.MatrixAlgebraFrames.localUnitsEquivGL n (DefiniteUnitaryGroup.placeOfEmbedding₄ τ) (prW (DefiniteUnitaryGroup.placeOfEmbedding₄ τ) g.1)) := by
  apply Units.ext
  show (modelAdelicMatrixCoordinates k n (g.1 : FiniteAdelicAlgebra k (MatrixAlgebraWithInvolution₂ n k))).map (modelFiniteAdeleEmbeddingHom τ) = ((UnitaryBaseChange.MatrixAlgebraFrames.ψw n (DefiniteUnitaryGroup.placeOfEmbedding₄ τ))
    (Algebra.TensorProduct.map (DefiniteUnitaryGroup.ev (DefiniteUnitaryGroup.placeOfEmbedding₄ τ)) (AlgHom.id k (MatrixAlgebraWithInvolution₂ n k)) (g.1 : FiniteAdelicAlgebra k (MatrixAlgebraWithInvolution₂ n k)))).map (modelCompletionExtension τ)
  rw [modelAdelicMatrixCoordinates_map_ev, Matrix.map_map]
  rfl

theorem Gm_rat (ι : Ql p ≃+* ℂ) (j : (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).I) (γ : UnitarySubgroupOfUnits (MatrixAlgebraWithInvolution₂ n k)) :
    Matrix.GeneralLinearGroup.map ι.toRingHom (ModelMatrixAtEmbedding (modelPadicEmbeddingOfComplex ι ((UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).φ j)) (rationalUnitaryInclusion γ)) =
      (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).gl j γ.1 := by
  apply Units.ext
  show ((modelAdelicMatrixCoordinates k n ((1 : AutomorphicRepresentationsGL.FiniteAdeles₄ k) ⊗ₜ[k] (γ.1 : MatrixAlgebraWithInvolution₂ n k))).map (modelFiniteAdeleEmbeddingHom (modelPadicEmbeddingOfComplex ι ((UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).φ j)))).map ι.toRingHom =
    (Matrix.reindex (UnitaryLift.ixE n) (UnitaryLift.ixE n) (γ.1 : MatrixAlgebraWithInvolution₂ n k)).map ((UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n).φ j)
  ext r s
  rw [modelAdelicMatrixCoordinates_tmul]
  simp only [one_smul, Matrix.map_apply]
  show ι (modelCompletionExtension _ (algebraMap k _ _)) = _
  rw [modelCompletionExtension_algebraMap]
  exact ι.apply_symm_apply _

end ArtinAllFieldsProofs.ResidualEigenfunction.ModelCoefficientSystem
