import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.ConjugateEmbeddings
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker
open NumberField Matrix
open ArithmeticGroupCohomology (GLq)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.TotallyComplexHighestWeight
open AutomorphicCohomology.HighestWeightReduction AutomorphicCohomology.RationalRepDecomposition₂ AutomorphicCohomology.TensorUniformDenominator ArtinGalois.RCt
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E] {N : ℕ}
def pt (γ : GLq E N) : AutomorphicRepresentationsGL.CP E ⊕ AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ := fun t => Matrix.GeneralLinearGroup.map (eT E t) γ
theorem pt_r (γ : GLq E N) (i : AutomorphicRepresentationsGL.CP E) : pt γ (.inr i) = Matrix.GeneralLinearGroup.map (starRingEnd ℂ) (pt γ (.inl i)) :=
  (generalLinearGroup_map_conjugate (AutomorphicRepresentationsGL.coE i) γ).symm
theorem piece {δ : Type} [Fintype δ] [DecidableEq δ] {d : ℕ} (ν : δ ≃ Fin d) (W : GLq E N →* Matrix δ δ ℂ)
    (Rf : (AutomorphicRepresentationsGL.CP E ⊕ AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ) →* WeilDeligneTheory.Mat d ℂ) (hW : ∀ γ, W γ = (Rf (pt γ)).submatrix ν ν) {M : WeilDeligneTheory.Mat d ℂ} (hM : FactorsThroughTensorProduct Rf M) :
    ∃ (l : WeightWithModels E N) (p : Matrix l.δ δ ℂ) (s : Matrix δ l.δ ℂ), s * p = M.submatrix ν ν ∧ ∀ γ,
      p * W γ = Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ) * p ∧
      W γ * s = s * Matrix.of (l.ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ) := by
  obtain ⟨ι, fi, X, ε, p, s, hp, hs, rfl⟩ := hM
  let ε' : ι ≃ (wOf X).δ := ε.trans (eta X)
  have te : ∀ γ : GLq E N, Matrix.of ((wOf X).ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ) =
      (tt X ε (pt γ)).submatrix ε'.symm ε'.symm := fun γ => by
    ext a b
    have := tt_ent X ε (pt γ) (pt_r γ) (ε'.symm a) (ε'.symm b)
    simp only [submatrix_apply, this]
    have ea : ∀ c, eta X (ε (ε'.symm c)) = c := fun c => ε'.apply_symm_apply c
    rw [ea, ea]
    rfl
  refine ⟨wOf X, p.submatrix ε'.symm ν, s.submatrix ν ε'.symm, Matrix.submatrix_mul_equiv _ _ _ _ _, fun γ => ⟨?_, ?_⟩⟩
  · rw [hW, te, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hp]
  · rw [hW, te, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hs]
theorem part1 {δ : Type} [Fintype δ] [DecidableEq δ] (W : GLq E N →* Matrix δ δ ℂ) (h : IsAlgebraicRepresentationGL W) :
    ∃ (r : ℕ) (l : Fin r → WeightWithModels E N) (p : ∀ j, Matrix (l j).δ δ ℂ) (s : ∀ j, Matrix δ (l j).δ ℂ), ∑ j, s j * p j = 1 ∧ ∀ j γ,
      p j * W γ = Matrix.of ((l j).ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ) * p j ∧
      W γ * s j = s j * Matrix.of ((l j).ent fun i => Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.coE i) γ) := by
  obtain ⟨R0, m, P, hP, hW⟩ := h
  let ν := Fintype.equivFin δ
  let pl : (AutomorphicRepresentationsGL.CP E ⊕ AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ) →* ((E →+* ℂ) → GL (Fin N) ℂ) :=
    { toFun := fun x τ => x ((eT E).symm τ), map_one' := rfl, map_mul' := fun _ _ => rfl }
  let Rf : (AutomorphicRepresentationsGL.CP E ⊕ AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ) →* WeilDeligneTheory.Mat (Fintype.card δ) ℂ :=
    { toFun := fun x => (R0 (pl x)).submatrix ν.symm ν.symm
      map_one' := by rw [map_one, map_one, Matrix.submatrix_one_equiv]
      map_mul' := fun x y => by rw [map_mul, map_mul, Matrix.submatrix_mul_equiv] }
  have pR : IsRationalProductRep Rf := ⟨m, fun p q => MvPolynomial.rename (fun z => ((eT E).symm z.1, z.2)) (P (ν.symm p) (ν.symm q)), fun x p q => by
    have := hP (pl x) (ν.symm p) (ν.symm q)
    rw [MvPolynomial.eval_rename]
    rw [show ∏ τ, (pl x τ).val.det = ∏ t, (x t).val.det from Equiv.prod_comp (eT E).symm fun t => (x t).val.det] at this
    exact this⟩
  have hW' : ∀ γ, W γ = (Rf (pt γ)).submatrix ν ν := fun γ => by
    have : pl (pt γ) = fun τ => Matrix.GeneralLinearGroup.map τ γ := by
      funext τ
      show Matrix.GeneralLinearGroup.map (eT E ((eT E).symm τ)) γ = _
      rw [Equiv.apply_symm_apply]
    ext a b
    simp [Rf, this, hW]
  obtain ⟨L, hL, hsum⟩ := AddSubmonoid.exists_list_of_mem_closure (dec_poly pR)
  have hj : ∀ j : Fin L.length, FactorsThroughTensorProduct Rf (L.get j) := fun j => hL _ (List.get_mem _ _)
  choose l p s h1 h2 using fun j => piece ν W Rf hW' (hj j)
  refine ⟨L.length, l, p, s, ?_, h2⟩
  have e1 : ∑ j, L.get j = 1 := by rw [← List.sum_ofFn, List.ofFn_get, hsum]
  simp only [h1]
  ext a b
  have := congrFun (congrFun e1 (ν a)) (ν b)
  rw [Matrix.sum_apply] at this ⊢
  simpa [Matrix.one_apply] using this
end ArtinGaloisProofs.TotallyComplexHighestWeight
theorem ArtinGalois.RCt.hWD_holds : ArtinGalois.RCt.HighestWeightDataExist := fun E _ _ N =>
  ⟨fun δ _ _ W h => ArtinGaloisProofs.TotallyComplexHighestWeight.part1 W h, fun l => ⟨ArtinGaloisProofs.TotallyComplexHighestWeight.first l, ArtinGaloisProofs.TotallyComplexHighestWeight.second l⟩⟩
