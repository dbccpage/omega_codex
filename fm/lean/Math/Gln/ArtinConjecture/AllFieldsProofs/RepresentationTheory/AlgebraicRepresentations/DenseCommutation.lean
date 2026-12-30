import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.HighestWeight
import Gln.ArtinConjecture.AllFieldsProofs.RepresentationTheory.AlgebraicRepresentations.ZariskiDensity
set_option autoImplicit false
open scoped NumberField Matrix Topology Classical Kronecker
open NumberField Matrix
open ArithmeticGroupCohomology (GLq)
open AutomorphicCohomology.HighestWeightReduction AutomorphicCohomology.RationalRepDecomposition₂ AutomorphicCohomology.DecompositionBaseCase
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFieldsLemmas.ProductGLRepDecomposition
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ]

def emb (γ : GLq E N) : (E →+* ℂ) → GL (Fin N) ℂ := fun τ => Matrix.GeneralLinearGroup.map τ γ

theorem vanish_gl (f : MvPolynomial ((E →+* ℂ) × Fin N × Fin N) ℂ)
    (h : ∀ γ : GLq E N, MvPolynomial.eval (fun z => (emb γ z.1).val z.2.1 z.2.2) f = 0) : f = 0 := by
  let D : MvPolynomial ((E →+* ℂ) × Fin N × Fin N) ℂ :=
    ∏ τ, Matrix.det (Matrix.of fun a b => MvPolynomial.X (τ, a, b))
  have eD : ∀ v : (E →+* ℂ) × Fin N × Fin N → ℂ,
      MvPolynomial.eval v D = ∏ τ, (Matrix.of fun a b => v (τ, a, b)).det := fun v => by
    simp only [D, map_prod, RingHom.map_det]
    refine Finset.prod_congr rfl fun τ _ => congrArg Matrix.det ?_
    ext a b
    simp
  have hD : D ≠ 0 := fun z => by
    have t := eD fun z => (1 : Matrix (Fin N) (Fin N) ℂ) z.2.1 z.2.2
    rw [z, map_zero] at t
    have e : (Matrix.of fun a b : Fin N => (1 : Matrix (Fin N) (Fin N) ℂ) a b) = 1 := rfl
    simp [e] at t
  have fD : f * D = 0 := ArtinAllFieldsLemmas.ZariskiDensityVanishing.vanish_all E (Fin N × Fin N) _ fun x => by
    rw [map_mul]
    let M : Matrix (Fin N) (Fin N) E := Matrix.of fun a b => x (a, b)
    by_cases hM : M.det = 0
    · have τ0 : Nonempty (E →+* ℂ) := inferInstance
      obtain ⟨τ⟩ := τ0
      refine mul_eq_zero_of_right _ ?_
      rw [eD]
      refine Finset.prod_eq_zero (Finset.mem_univ τ) ?_
      have t := congrArg τ hM
      rw [RingHom.map_det, map_zero] at t
      exact t
    · refine mul_eq_zero_of_left ?_ _
      exact h (Matrix.GeneralLinearGroup.mkOfDetNeZero M hM)
  exact (mul_eq_zero.1 fD).resolve_right hD

theorem comm_all (R : ((E →+* ℂ) → GL (Fin N) ℂ) →* Matrix δ δ ℂ) (m : ℕ)
    (P : δ → δ → MvPolynomial ((E →+* ℂ) × Fin N × Fin N) ℂ)
    (hP : ∀ x p q, R x p q * (∏ τ, (x τ).val.det) ^ m = MvPolynomial.eval (fun z => (x z.1).val z.2.1 z.2.2) (P p q))
    (M : Matrix δ δ ℂ) (h : ∀ γ, R (emb γ) * M = M * R (emb γ)) (x) : R x * M = M * R x := by
  ext p q
  let F : MvPolynomial ((E →+* ℂ) × Fin N × Fin N) ℂ :=
    ∑ c, MvPolynomial.C (M c q) * P p c - ∑ c, MvPolynomial.C (M p c) * P c q
  have ev : ∀ x : (E →+* ℂ) → GL (Fin N) ℂ, MvPolynomial.eval (fun z => (x z.1).val z.2.1 z.2.2) F =
      ((R x * M) p q - (M * R x) p q) * (∏ τ, (x τ).val.det) ^ m := fun x => by
    simp only [F, map_sub, map_sum, map_mul, MvPolynomial.eval_C, ← hP, Matrix.mul_apply, sub_mul, Finset.sum_mul]
    congr 1 <;> exact Finset.sum_congr rfl fun c _ => by ring
  have F0 : F = 0 := vanish_gl F fun γ => by
    rw [ev, h γ, sub_self, zero_mul]
  have t := ev x
  rw [F0, map_zero, eq_comm, mul_eq_zero] at t
  exact sub_eq_zero.1 (t.resolve_right
    (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun τ _ => (Matrix.GeneralLinearGroup.det (x τ)).ne_zero)))

theorem pol [IsTotallyComplex E] {W : GLq E N →* Matrix δ δ ℂ} {d : ℕ} (ν : δ ≃ Fin d)
    (R0 : ((E →+* ℂ) → GL (Fin N) ℂ) →* Matrix δ δ ℂ) (m : ℕ)
    (P : δ → δ → MvPolynomial ((E →+* ℂ) × Fin N × Fin N) ℂ)
    (hP : ∀ x p q, R0 x p q * (∏ τ, (x τ).val.det) ^ m = MvPolynomial.eval (fun z => (x z.1).val z.2.1 z.2.2) (P p q))
    (hW : ∀ γ, W γ = R0 (emb γ)) :
    ∃ Rf : (AutomorphicRepresentationsGL.CP E ⊕ AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ) →* WeilDeligneTheory.Mat d ℂ, IsRationalProductRep Rf ∧
      (∀ x, Rf x = (R0 fun τ => x ((ArtinGaloisProofs.TotallyComplexHighestWeight.eT E).symm τ)).submatrix ν.symm ν.symm) ∧
      ∀ γ, W γ = (Rf (ArtinGaloisProofs.TotallyComplexHighestWeight.pt γ)).submatrix ν ν := by
  let pl : (AutomorphicRepresentationsGL.CP E ⊕ AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ) →* ((E →+* ℂ) → GL (Fin N) ℂ) :=
    { toFun := fun x τ => x ((ArtinGaloisProofs.TotallyComplexHighestWeight.eT E).symm τ), map_one' := rfl, map_mul' := fun _ _ => rfl }
  let Rf : (AutomorphicRepresentationsGL.CP E ⊕ AutomorphicRepresentationsGL.CP E → GL (Fin N) ℂ) →* WeilDeligneTheory.Mat d ℂ :=
    { toFun := fun x => (R0 (pl x)).submatrix ν.symm ν.symm
      map_one' := by rw [map_one, map_one, Matrix.submatrix_one_equiv]
      map_mul' := fun x y => by rw [map_mul, map_mul, Matrix.submatrix_mul_equiv] }
  refine ⟨Rf, ⟨m, fun p q => MvPolynomial.rename (fun z => ((ArtinGaloisProofs.TotallyComplexHighestWeight.eT E).symm z.1, z.2)) (P (ν.symm p) (ν.symm q)),
    fun x p q => ?_⟩, fun x => rfl, fun γ => ?_⟩
  · have := hP (pl x) (ν.symm p) (ν.symm q)
    rw [MvPolynomial.eval_rename]
    rw [show ∏ τ, (pl x τ).val.det = ∏ t, (x t).val.det from
      Equiv.prod_comp (ArtinGaloisProofs.TotallyComplexHighestWeight.eT E).symm fun t => (x t).val.det] at this
    exact this
  · have : pl (ArtinGaloisProofs.TotallyComplexHighestWeight.pt γ) = emb γ := by
      funext τ
      show Matrix.GeneralLinearGroup.map (ArtinGaloisProofs.TotallyComplexHighestWeight.eT E ((ArtinGaloisProofs.TotallyComplexHighestWeight.eT E).symm τ)) γ = _
      rw [Equiv.apply_symm_apply]
      rfl
    ext a b
    simp [Rf, this, hW]

end ArtinAllFieldsLemmas.ProductGLRepDecomposition
