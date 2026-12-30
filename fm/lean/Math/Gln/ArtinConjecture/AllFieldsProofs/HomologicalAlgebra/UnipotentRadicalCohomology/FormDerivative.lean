import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.UnipotentRadicalCohomology.ResolutionStatements
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArtinAllFieldsLemmas.InvariantPolynomialForms
open AutomorphicCohomology AutomorphicCohomology.PolynomialRealEvaluation AutomorphicCohomology.DegreePartKroneckerTwist AutomorphicCohomology.TwistedActionValues ArtinAllFieldsProofs.P3_11.KosQ
variable {κ δ : Type} [Fintype κ] [LinearOrder κ] [Fintype δ] [DecidableEq δ]

theorem hasDeriv_ev (y : κ → ℝ) (i : κ) (P : MvPolynomial κ ℂ) :
    HasDerivAt (fun s : ℝ => ev (y + Pi.single i s) P) (ev y (MvPolynomial.pderiv i P)) 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa [ev] using hasDerivAt_const (0 : ℝ) a
  | add p q hp hq => simpa [ev, Pi.add_def] using hp.add hq
  | mul_X p k hp =>
    have hX : HasDerivAt (fun s : ℝ => ((((y + Pi.single i s : κ → ℝ)) k : ℝ) : ℂ)) (if k = i then 1 else 0) 0 := by
      by_cases h : k = i
      · subst h
        simpa using ((hasDerivAt_id (0 : ℝ)).const_add (y k)).ofReal_comp
      · simpa [h] using hasDerivAt_const (0 : ℝ) ((y k : ℝ) : ℂ)
    have hm := hp.mul hX
    simp only [ev, MvPolynomial.pderiv_mul, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.pderiv_X,
      Pi.single_zero, add_zero] at hm ⊢
    convert hm using 1
    all_goals first
      | rfl
      | (by_cases h : k = i
         · subst h; simp
         · simp [h])

variable {U : (κ → ℝ) → Matrix δ δ ℂ} {Pm : δ → δ → MvPolynomial κ ℂ}

theorem hasDerivAt_entry_single_DU (hP : ∀ y a b, U y a b = ev y (Pm a b)) (i : κ) (r c : δ) :
    HasDerivAt (fun s : ℝ => U (Pi.single i s) r c) (CoordinateDerivativeAtZero U i r c) 0 := by
  have h := hasDeriv_ev (0 : κ → ℝ) i (Pm r c)
  simp only [zero_add, ← hP] at h
  simpa [CoordinateDerivativeAtZero, h.deriv] using h

theorem ev_pderiv (hP : ∀ y a b, U y a b = ev y (Pm a b)) (hom : ∀ y y', U (y + y') = U y * U y')
    (y : κ → ℝ) (i : κ) (a c : δ) : ev y (MvPolynomial.pderiv i (Pm a c)) = (U y * CoordinateDerivativeAtZero U i) a c := by
  have h1 := hasDeriv_ev y i (Pm a c)
  simp only [← hP, hom, Matrix.mul_apply] at h1
  have h2 : HasDerivAt (fun s : ℝ => ∑ b, U y a b * U (Pi.single i s) b c) (∑ b, U y a b * CoordinateDerivativeAtZero U i b c) 0 :=
    HasDerivAt.fun_sum fun b _ => (hasDerivAt_entry_single_DU hP i b c).const_mul _
  exact h1.unique h2

theorem dP_Phi (hP : ∀ y a b, U y a b = ev y (Pm a b)) (hom : ∀ y y', U (y + y') = U y * U y') (j : ℕ)
    (d : Finset κ × δ → ℂ) : PolynomialFormStatements.dP j (ff Pm j d) = ff Pm (j + 1) ((koszulDifferentialMatrix U).mulVec d) := by
  funext ⟨⟨S, hS⟩, a⟩
  apply real_ext
  intro y
  show ev y (∑ i, ∑ T : Finset κ, UnitaryBaseChange.eps ℂ i S T • MvPolynomial.pderiv i (PolynomialFormStatements.ext j (ff Pm j d) T a))
    = ev y (Phi Pm (j + 1) (DegreePartKroneckerTwist.res (j + 1) ((koszulDifferentialMatrix U).mulVec d)) (⟨S, hS⟩, a))
  rw [ev_Phi hP]
  have hL : ∀ i, ev y (∑ T : Finset κ, UnitaryBaseChange.eps ℂ i S T • MvPolynomial.pderiv i (PolynomialFormStatements.ext j (ff Pm j d) T a))
      = if i ∈ S then koszulIndexSign i S * (U y).mulVec ((CoordinateDerivativeAtZero U i).mulVec fun b => d (S.erase i, b)) a else 0 := by
    intro i
    by_cases hi : i ∈ S
    · rw [if_pos hi, Finset.sum_eq_single (S.erase i)]
      · have hT : (S.erase i).card = j := by rw [Finset.card_erase_of_mem hi, hS]; rfl
        have he : UnitaryBaseChange.eps ℂ i S (S.erase i) = koszulIndexSign i S := by
          show (if _ then _ else _) = _
          rw [if_pos ⟨Finset.notMem_erase i S, (Finset.insert_erase hi).symm⟩, Finset.filter_erase,
            Finset.erase_eq_of_notMem (by simp)]
          rfl
        show MvPolynomial.eval _ _ = _
        rw [MvPolynomial.smul_eval, he]
        congr 1
        simp only [PolynomialFormStatements.ext, dif_pos hT]
        show ev y (MvPolynomial.pderiv i (∑ b, Pm a b * MvPolynomial.C (d (S.erase i, b)))) = _
        rw [Matrix.mulVec_mulVec, mv]
        simp only [map_sum, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, mul_zero, add_zero]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [map_mul, MvPolynomial.eval_C]
        exact congrArg (· * _) (ev_pderiv hP hom y i a b)
      · intro T _ hT
        have : UnitaryBaseChange.eps ℂ i S T = 0 := if_neg fun h => hT (by rw [h.2, Finset.erase_insert h.1])
        simp [this]
      · simp
    · rw [if_neg hi, Finset.sum_eq_zero]
      · simp [ev]
      · intro T _
        have : UnitaryBaseChange.eps ℂ i S T = 0 := if_neg fun h => hi (by rw [h.2]; exact Finset.mem_insert_self i T)
        simp [this]
  have hR : (fun b => DegreePartKroneckerTwist.res (j + 1) ((koszulDifferentialMatrix U).mulVec d) (⟨S, hS⟩, b))
      = ∑ i ∈ S, koszulIndexSign i S • (CoordinateDerivativeAtZero U i).mulVec fun b => d (S.erase i, b) := by
    funext b
    show (koszulDifferentialMatrix U).mulVec d (S, b) = _
    rw [Finset.sum_apply, mv]
    simp only [koszulDifferentialMatrix, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (S.erase i)]
    · simp [mv, Finset.mul_sum, mul_assoc]
    · intro T _ hT; simp [hT]
    · simp
  rw [hR, Matrix.mulVec_sum, Finset.sum_apply]
  refine (map_sum (MvPolynomial.eval _) _ _).trans ?_
  simp only [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
  have e0 : ∀ i, ev y (∑ T : Finset κ, UnitaryBaseChange.eps ℂ i S T • MvPolynomial.pderiv i (PolynomialFormStatements.ext j (ff Pm j d) T a)) = _ := hL
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun i => ¬ i ∈ S) fun i hi => (e0 i).trans (if_neg (by simpa using hi)),
    add_zero, Finset.filter_univ_mem]
  exact Finset.sum_congr rfl fun i hi => (e0 i).trans (if_pos hi)

end ArtinAllFieldsLemmas.InvariantPolynomialForms
