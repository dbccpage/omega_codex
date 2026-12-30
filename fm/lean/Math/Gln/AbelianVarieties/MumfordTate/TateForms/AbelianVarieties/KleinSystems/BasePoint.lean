import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.KleinSystems.AlgebraicRelations
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.KleinSystems.Twist
import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.EntireFunctions.DenseNonvanishing

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {n g : ℕ} {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] {X : GalRep K n}
  {Rel : (ℂ ≃+* ℂ) → ℕ → Matrix (Fin n) (Fin n) ℤ → Prop}

section
open MvPolynomial

theorem analyticAt_theta_ratio (Θ : Klein K n g ι Rel) (i) {z} (hz : Θ.θ Θ.o z ≠ 0) :
    AnalyticAt ℂ (fun z => Θ.θ i z / Θ.θ Θ.o z) z :=
  (Θ.an i z trivial).div (Θ.an Θ.o z trivial) hz

noncomputable def ratioJacobianMatrix (Θ : Klein K n g ι Rel) (t : Fin g → ι) (z : Fin g → ℂ) :
    Matrix (Fin g) (Fin g) ℂ := Matrix.of fun j k => pd k (fun z => Θ.θ (t j) z / Θ.θ Θ.o z) z

theorem exists_open_ratioJacobianMatrix_det_ne_zero (Θ : Klein K n g ι Rel) : ∃ (t : Fin g → ι) (O : Set (Fin g → ℂ)), IsOpen O ∧
    O.Nonempty ∧ ∀ z ∈ O, Θ.θ Θ.o z ≠ 0 ∧ (ratioJacobianMatrix Θ t z).det ≠ 0 := by
  obtain ⟨z, hz⟩ := Θ.ne
  have ho : ∀ᶠ w in nhds z, Θ.θ Θ.o w ≠ 0 := (Θ.an Θ.o z trivial).continuousAt.eventually_ne hz
  obtain ⟨t, ht⟩ := exists_rows_det_ne_zero₂ (fun i k => pd k (fun z => Θ.θ i z / Θ.θ Θ.o z) z) fun v hv => by
    refine Θ.imm z v (fderiv ℂ (Θ.θ Θ.o) z v / Θ.θ Θ.o z) fun i => ?_
    have e : Θ.θ i =ᶠ[nhds z] fun w => Θ.θ i w / Θ.θ Θ.o w * Θ.θ Θ.o w :=
      ho.mono fun w hw => by simp [hw]
    have h := hv i
    rw [← fderiv_eq_partialDeriv_dotProduct] at h
    rw [e.fderiv_eq, fderiv_fun_mul (analyticAt_theta_ratio Θ i hz).differentiableAt
      (Θ.an Θ.o z trivial).differentiableAt]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, h, smul_eq_mul]
    ring
  have hc : ContinuousAt (fun w => (ratioJacobianMatrix Θ t w).det) z := by
    refine (continuous_id.matrix_det).continuousAt.comp (f := ratioJacobianMatrix Θ t) ?_
    refine continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => ?_
    exact (analyticAt_theta_ratio Θ (t j) hz).fderiv.continuousAt.clm_apply continuousAt_const
  obtain ⟨O, h1, h2, h3⟩ := eventually_nhds_iff.1 (ho.and (hc.eventually_ne ht))
  exact ⟨t, O, h2, ⟨z, h3⟩, h1⟩

theorem deriv_polynomial_relation_theta_ratio (Θ : Klein K n g ι Rel) (t : Fin g → ι) (i : ι) {Q : MvPolynomial (Option (Fin g)) ℂ}
    (h : ∀ z, Θ.θ Θ.o z ≠ 0 → eval (fun s => Θ.θ (s.elim i t) z / Θ.θ Θ.o z) Q = 0) {z}
    (hz : Θ.θ Θ.o z ≠ 0) (hJ : (ratioJacobianMatrix Θ t z).det ≠ 0) (k) :
    eval (fun s => Θ.θ (s.elim i t) z / Θ.θ Θ.o z) (pderiv none Q) *
      fderiv ℂ (fun z => Θ.θ i z / Θ.θ Θ.o z) z ((ratioJacobianMatrix Θ t z)⁻¹ *ᵥ Pi.single k 1)
      + eval (fun s => Θ.θ (s.elim i t) z / Θ.θ Θ.o z) (pderiv (some k) Q) = 0 := by
  have ho : ∀ᶠ w in nhds z, Θ.θ Θ.o w ≠ 0 := (Θ.an Θ.o z trivial).continuousAt.eventually_ne hz
  have h1 := hasFDerivAt_eval_mvPolynomial (x := fun (s : Option (Fin g)) z => Θ.θ (s.elim i t) z / Θ.θ Θ.o z)
    (fun s => (analyticAt_theta_ratio Θ _ hz).differentiableAt) Q
  have h2 := h1.unique ((hasFDerivAt_const (0 : ℂ) z).congr_of_eventuallyEq (ho.mono h))
  have h3 := congrArg (fun L => L ((ratioJacobianMatrix Θ t z)⁻¹ *ᵥ Pi.single k 1)) h2
  have h4 : ∀ j, fderiv ℂ (fun z => Θ.θ (t j) z / Θ.θ Θ.o z) z ((ratioJacobianMatrix Θ t z)⁻¹ *ᵥ Pi.single k 1)
      = (Pi.single k 1 : Fin g → ℂ) j := fun j => by
    rw [fderiv_eq_partialDeriv_dotProduct]
    change (ratioJacobianMatrix Θ t z *ᵥ _) j = _
    rw [mulVec_mulVec, mul_nonsing_inv _ (Ne.isUnit hJ), one_mulVec]
  simp only [Fintype.sum_option, ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.zero_apply, smul_eq_mul, Option.elim_none,
    Option.elim_some, h4] at h3
  rw [← h3, Finset.sum_eq_single k] <;> simp +contextual [Pi.single_apply]

theorem exists_relation_theta_ratio_pderiv_ne_zero (Θ : Klein K n g ι Rel) (t : Fin g → ι) {O : Set (Fin g → ℂ)} (hO : IsOpen O)
    (hne : O.Nonempty) (hJ : ∀ z ∈ O, Θ.θ Θ.o z ≠ 0 ∧ (ratioJacobianMatrix Θ t z).det ≠ 0) (i : ι) :
    ∃ (Q : MvPolynomial (Option (Fin g)) ℂ) (U : Set (Fin g → ℂ)), IsOpen U ∧ Dense U ∧
      (∀ z, Θ.θ Θ.o z ≠ 0 → eval (fun s => Θ.θ (s.elim i t) z / Θ.θ Θ.o z) Q = 0) ∧
      ∀ z ∈ U, eval (fun s => Θ.θ (s.elim i t) z / Θ.θ Θ.o z) (pderiv none Q) ≠ 0 := by
  refine Classical.byContradiction fun hc => ?_
  obtain ⟨Q, hQ, hr⟩ := Θ.dep fun s => s.elim i t
  beta_reduce at hr
  have dp := exists_open_dense_eval_ratio_ne_zero (f := fun s : Option (Fin g) => Θ.θ (s.elim i t))
    (fun s => Θ.an _) (Θ.an Θ.o)
  beta_reduce at dp
  refine hQ (eq_zero_of_pderiv_stable_via_taylor
    (fun Q : MvPolynomial (Option (Fin g)) ℂ => ∀ z, Θ.θ Θ.o z ≠ 0 → eval (fun s : Option (Fin g) => Θ.θ (s.elim i t) z / Θ.θ Θ.o z) Q = 0)
    (fun c h => ?_) (fun Q h s => ?_) Q hr)
  · obtain ⟨z, hz⟩ := Θ.ne
    exact (eval_C c).symm.trans (h z hz)
  · beta_reduce at h ⊢
    have h0 : ∀ z, Θ.θ Θ.o z ≠ 0 →
        eval (fun s : Option (Fin g) => Θ.θ (s.elim i t) z / Θ.θ Θ.o z) (pderiv none Q) = 0 := by
      refine Classical.byContradiction fun h0 => ?_
      obtain ⟨U, h1, h2, h3⟩ := dp (pderiv none Q) h0
      exact hc ⟨Q, U, h1, h2, h, h3⟩
    rcases s with _ | k
    · exact h0
    · refine Classical.byContradiction fun h1 => ?_
      obtain ⟨U, -, h2, h3⟩ := dp (pderiv (some k) Q) h1
      obtain ⟨z, hzO, hzU⟩ := h2.inter_open_nonempty O hO hne
      have := deriv_polynomial_relation_theta_ratio Θ t i (Q := Q) h (hJ z hzO).1 (hJ z hzO).2 k
      rw [h0 z (hJ z hzO).1, zero_mul, zero_add] at this
      exact h3 z hzU this

theorem eval_map_eq_of_fixed {J : Type} (σ : ℂ ≃+* ℂ) {x : J → ℂ} (h : ∀ s, σ (x s) = x s)
    (Q : MvPolynomial J ℂ) : eval x (MvPolynomial.map (σ : ℂ →+* ℂ) Q) = σ (eval x Q) := by
  induction Q using MvPolynomial.induction_on <;> simp_all

end

theorem Klein.exists_base [NumberField K] (Θ : Klein K n g ι Rel) :
    ∃ (K' : IntermediateField ℚ ℂ) (_ : NumberField K') (Θ' : Klein K' n g ι Rel) (a : Fin g → ℂ),
      K ≤ K' ∧ Θ'.θ Θ'.o a ≠ 0 ∧ (∀ i, Θ'.θ i 0 ≠ 0 → Θ'.θ i a ≠ 0) ∧
      ∀ i, Θ'.θ i a / Θ'.θ Θ'.o a ∈ K' ∧
        ∀ k, pd k (fun z => Θ'.θ i z / Θ'.θ Θ'.o z) a ∈ K' := by
  obtain ⟨t, O, hO, hne, hJ⟩ := exists_open_ratioJacobianMatrix_det_ne_zero Θ
  choose Q U Uo Ud hQ hU using exists_relation_theta_ratio_pderiv_ne_zero Θ t hO hne hJ
  have hW : ∀ i, ∃ W : Set (Fin g → ℂ), IsOpen W ∧ Dense W ∧ ∀ z ∈ W, Θ.θ i 0 ≠ 0 → Θ.θ i z ≠ 0 := by
    intro i
    by_cases h : Θ.θ i 0 = 0
    · exact ⟨Set.univ, isOpen_univ, dense_univ, fun _ _ h' => absurd h h'⟩
    · have := isOpen_dense_ne_zero_of_analytic (Θ.an i) ⟨0, h⟩
      exact ⟨_, this.1, this.2, fun _ h _ => h⟩
  choose W Wo Wd hW using hW
  have o1 : ∀ i, IsOpen (U i ∩ W i) := fun i => (Uo i).inter (Wo i)
  obtain ⟨N, m, hN, haO, ha⟩ := Θ.exists_rat (hO.inter (isOpen_iInter_of_finite o1))
    ((dense_iInter_of_isOpen o1 fun i => (Ud i).inter_of_isOpen_left (Wd i) (Uo i)).inter_open_nonempty
      O hO hne)
  have alg := fun i => Θ.ratio_algebraic hN m i
  generalize Θ.P *ᵥ rq N m = a at haO ha alg
  rw [Set.mem_iInter] at ha
  obtain ⟨h0, hd⟩ := hJ a haO
  let F := IntermediateField.adjoin ℚ (Set.range fun i => Θ.θ i a / Θ.θ Θ.o a)
  haveI : FiniteDimensional ℚ F := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i, rfl⟩; exact (alg i).isIntegral)
  haveI : FiniteDimensional ℚ (K ⊔ F : IntermediateField ℚ ℂ) :=
    IntermediateField.finiteDimensional_sup K F
  have mem : ∀ i, Θ.θ i a / Θ.θ Θ.o a ∈ K ⊔ F := fun i =>
    (le_sup_right : F ≤ K ⊔ F) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  obtain ⟨Θ₁, e1, e2, -⟩ := Θ.extend (le_sup_left : K ≤ K ⊔ F)
  obtain ⟨Θ₂, e3, e4, -⟩ := Θ₁.linear (ratioJacobianMatrix Θ t a)⁻¹
    (isUnit_nonsing_inv_iff.2 ((isUnit_iff_isUnit_det _).2 (Ne.isUnit hd)))
  have ea : (ratioJacobianMatrix Θ t a)⁻¹ *ᵥ (ratioJacobianMatrix Θ t a *ᵥ a) = a := by
    rw [mulVec_mulVec, nonsing_inv_mul _ (Ne.isUnit hd), one_mulVec]
  refine ⟨K ⊔ F, {}, Θ₂, ratioJacobianMatrix Θ t a *ᵥ a, le_sup_left, ?_⟩
  simp only [e3, e4, e1, e2, ea, mulVec_zero]
  refine ⟨h0, fun i => hW i a (ha i).2, fun i => ⟨mem i, fun k => ?_⟩⟩
  have e : pd k (fun z => Θ.θ i ((ratioJacobianMatrix Θ t a)⁻¹ *ᵥ z) / Θ.θ Θ.o ((ratioJacobianMatrix Θ t a)⁻¹ *ᵥ z))
      (ratioJacobianMatrix Θ t a *ᵥ a)
      = fderiv ℂ (fun z => Θ.θ i z / Θ.θ Θ.o z) a ((ratioJacobianMatrix Θ t a)⁻¹ *ᵥ Pi.single k 1) := by
    let L := LinearMap.toContinuousLinearMap (Matrix.toLin' (ratioJacobianMatrix Θ t a)⁻¹)
    have h1 : HasFDerivAt (fun z => Θ.θ i z / Θ.θ Θ.o z)
        (fderiv ℂ (fun z => Θ.θ i z / Θ.θ Θ.o z) a) (L (ratioJacobianMatrix Θ t a *ᵥ a)) := by
      rw [show L (ratioJacobianMatrix Θ t a *ᵥ a) = a from ea]
      exact (analyticAt_theta_ratio Θ i h0).differentiableAt.hasFDerivAt
    exact congrArg (fun M => M (Pi.single k 1)) (h1.comp _ L.hasFDerivAt).fderiv
  rw [e]
  refine fixed_mem_int _ fun σ hσ => ?_
  have h1 := congrArg σ (deriv_polynomial_relation_theta_ratio Θ t i (hQ i) h0 hd k)
  have h2 := deriv_polynomial_relation_theta_ratio Θ t i (Θ.relation_map σ (fun z hz => hσ z ((le_sup_left : K ≤ K ⊔ F) hz))
    (fun s : Option (Fin g) => s.elim i t) (hQ i)) h0 hd k
  rw [MvPolynomial.pderiv_map, MvPolynomial.pderiv_map, eval_map_eq_of_fixed σ fun s => hσ _ (mem _),
    eval_map_eq_of_fixed σ fun s => hσ _ (mem _)] at h2
  rw [map_add, map_mul, map_zero, ← h2] at h1
  exact mul_left_cancel₀ ((map_ne_zero σ).2 (hU i a (ha i).1)) (add_right_cancel h1)

end MumfordTateTateForms
