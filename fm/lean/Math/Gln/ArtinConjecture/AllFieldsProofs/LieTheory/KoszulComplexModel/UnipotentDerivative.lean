import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KoszulComplexModel.Defs
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedParabolicStep.ModelAlgebraicity
set_option autoImplicit false
noncomputable section
open scoped Classical Matrix
open AutomorphicCohomology AutomorphicCohomology.UnipotentRadicalStructureProof AutomorphicCohomology.BlockMatrixDecomposition AutomorphicCohomology.UnipotentCoordinateConjugation ArtinAllFieldsProofs.P3_11
namespace ArtinAllFieldsLemmas.ElementaryUnipotentDerivative

theorem line_deriv_at {σ : Type} [Fintype σ] [DecidableEq σ] (Q : MvPolynomial σ ℂ) (v w : σ → ℂ) :
    HasDerivAt (fun t : ℂ => MvPolynomial.eval (v + t • w) Q)
      (∑ l, w l * MvPolynomial.eval v (MvPolynomial.pderiv l Q)) 0 := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const (0 : ℂ) a
  | add p q hp hq =>
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h := hp.mul (((hasDerivAt_id (0 : ℂ)).mul_const (w i)).const_add (v i))
    refine h.congr_deriv ?_
    simp [MvPolynomial.pderiv_X, Pi.single_apply, apply_ite, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    rw [add_comm, mul_comm]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem gE_val {n : ℕ} {k k' : Fin n} (h : k ≠ k') (s : ℂ) :
    (KosD.gE k k' s).val = 1 + s • Matrix.single k k' (1 : ℂ) := by
  have e : (1 + s • Matrix.single k k' (1 : ℂ)).det = 1 := by
    have := Matrix.det_transvection_of_ne k k' h s
    simpa [Matrix.transvection] using this
  have hu : IsUnit (1 + s • Matrix.single k k' (1 : ℂ)).det := by rw [e]; exact isUnit_one
  rw [KosD.gE, dif_pos hu]
  rfl

theorem gE_det {n : ℕ} {k k' : Fin n} (h : k ≠ k') (s : ℂ) : (KosD.gE k k' s).val.det = 1 := by
  rw [gE_val h]
  have := Matrix.det_transvection_of_ne k k' h s
  simpa [Matrix.transvection] using this

end ArtinAllFieldsLemmas.ElementaryUnipotentDerivative

open ArtinAllFieldsLemmas.ElementaryUnipotentDerivative in
theorem ArtinAllFieldsProofs.P3_11.unipotentTranslationDerivs_holds : ArtinAllFieldsProofs.P3_11.UnipotentTranslationDerivs := by
  unfold ArtinAllFieldsProofs.P3_11.UnipotentTranslationDerivs
  intro E _ a b l κ _ _ Pn U hU j
  obtain ⟨m, P, hP⟩ := ArtinAllFieldsLemmas.ParabolicMatrixModel.lR_alg l
  set e1 : (E →+* ℂ) × Fin (a + b) × Fin (a + b) → ℂ := fun z => (1 : Matrix (Fin (a + b)) (Fin (a + b)) ℂ) z.2.1 z.2.2 with he1
  set ix : (Fin a × Fin b) × (E →+* ℂ) → (E →+* ℂ) × Fin (a + b) × Fin (a + b) :=
    fun c => (c.2, Fin.castAdd b c.1.1, Fin.natAdd a c.1.2) with hix
  have hne : ∀ (x : Fin a) (y : Fin b), Fin.castAdd b x ≠ Fin.natAdd a y := fun x y e => by
    have := congrArg Fin.val e
    simp at this
    omega
  ext p q
  have hE : ∀ c, KosG.Ebm l c.2 (Fin.castAdd b c.1.1) (Fin.natAdd a c.1.2) p q =
      MvPolynomial.eval e1 (MvPolynomial.pderiv (ix c) (P p q)) := by
    intro c
    have e : (fun s : ℂ => lR l (Pi.mulSingle c.2 (KosD.gE (Fin.castAdd b c.1.1) (Fin.natAdd a c.1.2) s)) p q) =
        fun s : ℂ => MvPolynomial.eval (e1 + s • Pi.single (ix c) (1 : ℂ)) (P p q) := by
      funext s
      have h := hP (Pi.mulSingle c.2 (KosD.gE (Fin.castAdd b c.1.1) (Fin.natAdd a c.1.2) s)) p q
      have hd : ∀ τ, ((Pi.mulSingle c.2 (KosD.gE (Fin.castAdd b c.1.1) (Fin.natAdd a c.1.2) s) :
          (E →+* ℂ) → GL (Fin (a + b)) ℂ) τ).val.det = 1 := by
        intro τ
        by_cases hτ : τ = c.2
        · subst hτ; rw [Pi.mulSingle_eq_same]; exact gE_det (hne _ _) s
        · simp [hτ]
      simp only [hd, Finset.prod_const_one, one_pow, mul_one] at h
      rw [h]
      congr 2
      funext z
      obtain ⟨τ, r, r'⟩ := z
      by_cases hτ : τ = c.2
      · subst hτ
        simp [he1, hix, gE_val (hne _ _), Pi.single_apply, Matrix.single_apply, eq_comm]
      · simp [he1, hix, hτ]
    simp only [KosG.Ebm, Matrix.of_apply]
    rw [e, (line_deriv_at (P p q) e1 (Pi.single (ix c) 1)).deriv]
    simp [Pi.single_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hE]
  set D : (E →+* ℂ) × Fin (a + b) × Fin (a + b) → ℂ := ∑ c, Pn c j • Pi.single (ix c) (1 : ℂ) with hD
  have e : (fun s : ℝ => U (Pi.single j s) p q) = fun s : ℝ => MvPolynomial.eval (e1 + (s : ℂ) • D) (P p q) := by
    funext s
    rw [hU]
    have h := hP (fun τ => nG (Matrix.of fun i i' => (Pn *ᵥ fun k => ((Pi.single j s : κ → ℝ) k : ℂ)) ((i, i'), τ))) p q
    simp only [AutomorphicCohomology.UnipotentPolynomialAction.det_nG_eq_one, Finset.prod_const_one, one_pow, mul_one] at h
    rw [h]
    congr 2
    funext z
    obtain ⟨τ, r, r'⟩ := z
    have hv : (fun k => ((Pi.single j s : κ → ℝ) k : ℂ)) = Pi.single j (s : ℂ) := by
      funext k
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk]
    rw [hv]
    obtain ⟨r, rfl⟩ := finSumFinEquiv.surjective r
    obtain ⟨r', rfl⟩ := finSumFinEquiv.surjective r'
    rcases r with i | i <;> rcases r' with i' | i'
    all_goals
      rw [unipotentBlock_val, rx_finSumFinEquiv]
      simp [he1, hix, hD, Matrix.mulVec_single, Finset.sum_apply, Pi.single_apply, Matrix.one_apply,
        Prod.ext_iff, Fintype.sum_prod_type, mul_comm, hne, Ne.symm (hne _ _), ite_and, Finset.sum_ite_eq]
  simp only [KosQ.CoordinateDerivativeAtZero, Matrix.of_apply]
  rw [e, ((line_deriv_at (P p q) e1 D).comp_ofReal (z := (0 : ℝ))).deriv]
  simp only [hD, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [Pi.single_apply]
