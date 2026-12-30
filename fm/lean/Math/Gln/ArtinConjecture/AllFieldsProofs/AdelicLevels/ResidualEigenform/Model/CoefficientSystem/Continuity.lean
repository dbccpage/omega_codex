import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.Model.CoefficientSystem.ConjugateEmbedding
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
open scoped Matrix Classical
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n : ℕ} {p : ℕ} [hp : Fact p.Prime]

theorem Gm_cont (so : SimpleTraceFormula.Soft k (2 * n + 1)) (τ : k →+* Ql p) (r s : Fin (2 * n + 1)) :
    Continuous fun g : FiniteAdelicUnitaryGroup₃ k (MatrixAlgebraWithInvolution₂ n k) => (ModelMatrixAtEmbedding τ g).val r s := by
  have h1 : Continuous fun g : FiniteAdelicUnitaryGroup₃ k (MatrixAlgebraWithInvolution₂ n k) =>
      ((UnitaryBaseChange.MatrixAlgebraFrames.localUnitsEquivGL n (DefiniteUnitaryGroup.placeOfEmbedding₄ τ)) (prW (DefiniteUnitaryGroup.placeOfEmbedding₄ τ) g.1)).val r s :=
    (Units.continuous_val.comp ((UnitaryBaseChange.MatrixAlgebraFrames.localUnitsEquivGL n (DefiniteUnitaryGroup.placeOfEmbedding₄ τ)).continuous_toFun.comp
      ((UnitaryBaseChange.MatrixAlgebraFrames.cont' so (DefiniteUnitaryGroup.placeOfEmbedding₄ τ)).comp continuous_subtype_val))).matrix_elem r s
  have e : (fun g : FiniteAdelicUnitaryGroup₃ k (MatrixAlgebraWithInvolution₂ n k) => (ModelMatrixAtEmbedding τ g).val r s) = fun g =>
      modelCompletionExtension τ (((UnitaryBaseChange.MatrixAlgebraFrames.localUnitsEquivGL n (DefiniteUnitaryGroup.placeOfEmbedding₄ τ)) (prW (DefiniteUnitaryGroup.placeOfEmbedding₄ τ) g.1)).val r s) := by
    funext g
    rw [Gm_eq]
    rfl
  rw [e]
  exact (continuous_modelCompletionExtension τ).comp h1

theorem mu_cont (ι : Ql p ≃+* ℂ) {N d : ℕ} {a : Fin N → ℤ} {ξ : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ} (hξ : DefiniteUnitaryGroup.IsHighestWeightRep a ξ)
    (X : GL (Fin d) ℂ) {T : Type} [TopologicalSpace T] (G : T → GL (Fin N) (Ql p))
    (hG : ∀ r s, Continuous fun t => (G t).val r s) (i j : Fin d) :
    Continuous fun t => ArtinGaloisProofs.CoefficientPlaceEmbedding.mu ι ξ X (G t) i j := by
  obtain ⟨⟨M, P, hP⟩, -⟩ := hξ
  have hent : ∀ a b, Continuous fun t => ι.symm (ξ (Matrix.GeneralLinearGroup.map ι.toRingHom (G t)) a b) := by
    intro a b
    have e : ∀ t, ι.symm (ξ (Matrix.GeneralLinearGroup.map ι.toRingHom (G t)) a b) =
        MvPolynomial.eval (fun q : Fin N × Fin N => (G t).val q.1 q.2) ((P a b).map ι.symm.toRingHom) /
          (G t).val.det ^ M := by
      intro t
      rw [eq_div_iff (pow_ne_zero _ ((Matrix.isUnit_iff_isUnit_det _).1 (G t).isUnit).ne_zero)]
      have h := congrArg ι.symm (hP (Matrix.GeneralLinearGroup.map ι.toRingHom (G t)) a b)
      rw [map_mul, map_pow] at h
      have hd : ι.symm ((Matrix.GeneralLinearGroup.map ι.toRingHom (G t)).val.det) = (G t).val.det := by
        show ι.symm (((G t).val.map ι.toRingHom).det) = _
        rw [show ((G t).val.map ι.toRingHom).det = ι.toRingHom (G t).val.det from
          (RingHom.map_det ι.toRingHom _).symm]
        exact ι.symm_apply_apply _
      rw [hd] at h
      rw [h, MvPolynomial.eval_map]
      show ι.symm.toRingHom _ = _
      rw [← MvPolynomial.eval₂_id, MvPolynomial.eval₂_comp_left, RingHom.comp_id]
      congr 1
      funext q
      exact ι.symm_apply_apply _
    simp only [e]
    have c0 : Continuous fun t => fun q : Fin N × Fin N => (G t).val q.1 q.2 := continuous_pi fun q => hG q.1 q.2
    have cQ : ∀ Q : MvPolynomial (Fin N × Fin N) (Ql p),
        Continuous fun x : Fin N × Fin N → Ql p => MvPolynomial.eval x Q := fun Q => MvPolynomial.continuous_eval Q
    have c1 : ∀ Q : MvPolynomial (Fin N × Fin N) (Ql p),
        Continuous fun t => MvPolynomial.eval (fun q : Fin N × Fin N => (G t).val q.1 q.2) Q := fun Q => (cQ Q).comp c0
    have c2 : Continuous fun t => (G t).val.det ^ M := ((continuous_matrix hG).matrix_det).pow M
    exact (c1 _).div₀ c2 (fun t => pow_ne_zero _ ((Matrix.isUnit_iff_isUnit_det _).1 (G t).isUnit).ne_zero)
  simp only [ArtinGaloisProofs.CoefficientPlaceEmbedding.mu_apply, Matrix.mul_apply, Finset.sum_mul, map_sum, map_mul]
  exact continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun c _ =>
    (continuous_const.mul (hent c b)).mul continuous_const

theorem continuous_modelPadicCoefficientRep (so : SimpleTraceFormula.Soft k (2 * n + 1)) (ι : Ql p ≃+* ℂ) (l : AlgebraicWeight (UnitaryBaseChange.DefiniteFrameBoxes.definiteArchimedeanDatum k n))
    (X : ∀ j, GL (Fin (l.d j)) ℂ) : Continuous fun g : FiniteAdelicUnitaryGroup₃ k (MatrixAlgebraWithInvolution₂ n k) => xiP ι l X g := by
  refine continuous_matrix fun r s => ?_
  simp only [modelPadicCoefficientRep_apply]
  exact continuous_finsetProd _ fun j _ => mu_cont ι (l.hw j) (X j) _ (fun a b => Gm_cont so _ a b) _ _

end ArtinAllFieldsProofs.ResidualEigenfunction.ModelCoefficientSystem
