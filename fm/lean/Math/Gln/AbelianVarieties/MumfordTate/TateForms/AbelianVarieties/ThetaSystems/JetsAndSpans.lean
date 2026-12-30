import Gln.AbelianVarieties.MumfordTate.TateForms.PadicHodgeTheory.HodgeTate.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.KleinSystems.Jets
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSystems.QuadraticTwist
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSystems.GaloisRepresentation

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι]
  {Rel : (ℂ ≃+* ℂ) → ℕ → Matrix (Fin n) (Fin n) ℤ → Prop}

theorem spans_of_klein_linear_change {K' : IntermediateField ℚ ℂ} {Θ : Klein K n g ι Rel} {Θ' : Klein K' n g ι Rel}
    (sp : Spans Θ.o (normalisedThetaFunction Θ)) {V : Matrix (Fin g) (Fin g) ℂ}
    (h : ∀ i z, Θ'.θ i z = Θ.θ i (V *ᵥ z)) (ho : Θ'.o = Θ.o) (hP : V * Θ'.P = Θ.P)
    (hη : Θ'.η = Vᵀ * Θ.η) : Spans Θ'.o (normalisedThetaFunction Θ') := by
  have hdot : ∀ a w : Fin g → ℂ, (Vᵀ *ᵥ a) ⬝ᵥ w = a ⬝ᵥ (V *ᵥ w) := fun a w => by
    rw [mulVec_transpose, ← dotProduct_mulVec]
  have e : ∀ i x b, normalisedThetaFunction Θ' i x b = normalisedThetaFunction Θ i x (V *ᵥ b) := fun i x b => by
    simp only [normalisedThetaFunction, normalisingExponent, h, hη, ← hP, ← mulVec_mulVec, hdot, mulVec_add]
  intro N i k hN
  obtain ⟨M, s, c, hM, hc⟩ := sp N i k hN
  exact ⟨M, s, c, hM, fun w => by simp only [e, ho, mulVec_smul]; exact hc _⟩

theorem spans_of_klein_quadratic_twist {Θ Θ' : Klein K n g ι Rel} (sp : Spans Θ.o (normalisedThetaFunction Θ))
    {Q : Matrix (Fin g) (Fin g) ℂ} (hQ : Q.IsSymm)
    (h : ∀ i z, Θ'.θ i z = exp (z ⬝ᵥ Q *ᵥ z) * Θ.θ i z) (ho : Θ'.o = Θ.o) (hP : Θ'.P = Θ.P)
    (hη : Θ'.η = Θ.η + (2 : ℂ) • (Q * Θ.P)) : Spans Θ'.o (normalisedThetaFunction Θ') := by
  have hsym : ∀ a b : Fin g → ℂ, a ⬝ᵥ Q *ᵥ b = b ⬝ᵥ Q *ᵥ a := fun a b => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hQ.eq, dotProduct_comm]
  have hQd : ∀ a b : Fin g → ℂ, (Q *ᵥ a) ⬝ᵥ b = a ⬝ᵥ Q *ᵥ b := fun a b => by
    rw [dotProduct_comm, hsym]
  have e : ∀ i x b, normalisedThetaFunction Θ' i x b = exp (b ⬝ᵥ Q *ᵥ b) * normalisedThetaFunction Θ i x b := fun i x b => by
    simp only [normalisedThetaFunction, h, hP, hη, ← mul_assoc, ← exp_add]
    congr 2
    simp only [normalisingExponent, add_mulVec, smul_mulVec, ← mulVec_mulVec, mulVec_add, add_dotProduct,
      dotProduct_add, smul_dotProduct, smul_eq_mul]
    linear_combination hsym b (Θ.P *ᵥ x) - 2 * hQd (Θ.P *ᵥ x) b - hQd (Θ.P *ᵥ x) (Θ.P *ᵥ x)
  intro N i k hN
  obtain ⟨M, s, c, hM, hc⟩ := sp N i k hN
  refine ⟨M, s, c, hM, fun w => ?_⟩
  have h1 : exp (((N : ℂ) • w) ⬝ᵥ Q *ᵥ ((N : ℂ) • w))
      = exp (w ⬝ᵥ Q *ᵥ w) * exp (w ⬝ᵥ Q *ᵥ w) ^ (N ^ 2 - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (pow_ne_zero 2 hN)),
      ← Complex.exp_nat_mul, mulVec_smul, smul_dotProduct, dotProduct_smul]
    congr 1
    simp only [smul_eq_mul]
    push_cast
    ring
  simp only [e, ho, h1]
  rw [mul_pow, mul_mul_mul_comm, hc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

theorem exists_klein_base_point_ratios_mem [NumberField K] (Θ : Klein K n g ι Rel) (sp : Spans Θ.o (normalisedThetaFunction Θ)) :
    ∃ (K' : IntermediateField ℚ ℂ) (_ : NumberField K') (Θ' : Klein K' n g ι Rel) (a : Fin g → ℂ),
      K ≤ K' ∧ Spans Θ'.o (normalisedThetaFunction Θ') ∧ Θ'.θ Θ'.o a ≠ 0 ∧ (∀ i, Θ'.θ i 0 ≠ 0 → Θ'.θ i a ≠ 0) ∧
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
  obtain ⟨Θ₁, e1, e2, eP, eη, -⟩ := Θ.extend (le_sup_left : K ≤ K ⊔ F)
  obtain ⟨Θ₂, e3, e4, e5, e6⟩ := exists_klein_linear_change Θ₁ (ratioJacobianMatrix Θ t a)⁻¹
    (isUnit_nonsing_inv_iff.2 ((isUnit_iff_isUnit_det _).2 (Ne.isUnit hd)))
  have ea : (ratioJacobianMatrix Θ t a)⁻¹ *ᵥ (ratioJacobianMatrix Θ t a *ᵥ a) = a := by
    rw [mulVec_mulVec, nonsing_inv_mul _ (Ne.isUnit hd), one_mulVec]
  refine ⟨K ⊔ F, {}, Θ₂, ratioJacobianMatrix Θ t a *ᵥ a, le_sup_left,
    spans_of_klein_linear_change sp (fun i z => by rw [e3, e1]) (e4.trans e2) (e5.trans eP) (by rw [e6, eη]), ?_⟩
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

theorem exists_klein_spans_and_jets [NumberField K] (Θ : Klein K n g ι Rel) (sp : Spans Θ.o (normalisedThetaFunction Θ)) :
    ∃ (K' : IntermediateField ℚ ℂ) (_ : NumberField K') (Θ' : Klein K' n g ι Rel),
      K ≤ K' ∧ Spans Θ'.o (normalisedThetaFunction Θ') ∧ Θ'.Jets := by
  obtain ⟨K', nf, T, a, le, sp', ho, hz, h⟩ := exists_klein_base_point_ratios_mem Θ sp
  let Q : Matrix (Fin g) (Fin g) ℂ := Matrix.of fun l k =>
    (pd k (T.θ T.o) a * pd l (T.θ T.o) a - T.θ T.o a * pd k (pd l (T.θ T.o)) a)
      / (2 * T.θ T.o a ^ 2)
  have hQ : Q.IsSymm := Matrix.IsSymm.ext fun i j => by
    simp only [Q, Matrix.of_apply]
    rw [partialDeriv_comm₂ (T.analyticEverywhere_klein_theta _) i j, mul_comm (pd i _ a)]
  obtain ⟨S, hS, oS, pS, ηS⟩ := exists_klein_exp_quadratic_twist T Q hQ
  have rat : ∀ i z, S.θ i z / S.θ S.o z = T.θ i z / T.θ T.o z := fun i z => by
    rw [hS, hS, oS, mul_div_mul_left _ _ (exp_ne_zero _)]
  refine ⟨K', nf, S, le, spans_of_klein_quadratic_twist sp' hQ hS oS pS ηS, S.jets_of (a := a) ?_ ?_ ?_ ?_⟩
  · rw [hS, oS]; exact mul_ne_zero (exp_ne_zero _) ho
  · intro i hi
    rw [hS] at hi ⊢
    exact mul_ne_zero (exp_ne_zero _) (hz i (right_ne_zero_of_mul hi))
  · simpa only [rat] using h
  · intro k l
    refine jets_twist (T.analyticEverywhere_klein_theta T.o) hQ k l a (funext fun z => by rw [hS, oS]) ?_
    simp only [Q, Matrix.of_apply]
    field_simp

theorem exists_thetaSystem_spans_of_klein_spans [NumberField K] (Θ : Klein K n g ι Rel) (hn : n ≠ 0)
    (sp : Spans Θ.o (normalisedThetaFunction Θ)) : ∃ (K' : IntermediateField ℚ ℂ) (_ : NumberField K')
      (X : GalRep K' n) (T : ThetaSystem₂ X g ι), K ≤ K' ∧ Spans T.o T.Y ∧ T.Imm ∧
      ∀ (γ : ℂ ≃ₐ[K'] ℂ) (N : ℕ), N ≠ 0 →
        ∃ U, Rel γ.toRingEquiv N U ∧ U.map (Int.cast : ℤ → ZMod N) = X.r N γ := by
  obtain ⟨K', nf, Θ', le, sp', hJ⟩ := exists_klein_spans_and_jets Θ sp
  obtain ⟨X, T, ho, hY, h⟩ := exists_thetaSystem_normalisedThetaFunction Θ' hn hJ
  refine ⟨K', nf, X, T, le, by rw [ho, hY]; exact sp', fun v c hv => Θ'.imm 0 v c fun i => ?_, h⟩
  have e : T.Y i 0 = Θ'.θ i := by
    funext b
    simp [hY, normalisedThetaFunction, normalisingExponent]
  simpa only [e] using hv i

end MumfordTateTateForms
