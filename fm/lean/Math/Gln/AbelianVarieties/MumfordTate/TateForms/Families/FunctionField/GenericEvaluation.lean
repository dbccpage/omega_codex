import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.PeriodDeterminant

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
variable {n : ℕ}

theorem sum_primitiveRoot_pow_orthogonality₂ {N : ℕ} {ω : ℂ} (hω : IsPrimitiveRoot ω N) {a b : ℕ} (ha : a < N) (hb : b < N) :
    ∑ t : Fin N, ω ^ ((t : ℕ) * a) * ω⁻¹ ^ (b * (t : ℕ)) = if a = b then (N : ℂ) else 0 := by
  have hN : 0 < N := by omega
  have hω0 : ω ≠ 0 := hω.ne_zero hN.ne'
  have e : ∀ t : ℕ, ω ^ (t * a) * ω⁻¹ ^ (b * t) = (ω ^ a * ω⁻¹ ^ b) ^ t := fun t => by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm t a]
  simp_rw [e]
  rw [Fin.sum_univ_eq_sum_range (fun t => (ω ^ a * ω⁻¹ ^ b) ^ t)]
  split_ifs with h
  · subst h
    rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hω0)]; simp
  · have hζN : (ω ^ a * ω⁻¹ ^ b) ^ N = 1 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm a, mul_comm b, pow_mul, pow_mul, hω.pow_eq_one,
        inv_pow, hω.pow_eq_one]
      simp
    have hζ1 : ω ^ a * ω⁻¹ ^ b ≠ 1 := by
      intro h1
      rw [inv_pow, mul_inv_eq_one₀ (pow_ne_zero _ hω0)] at h1
      exact h (hω.pow_inj ha hb h1)
    rw [geom_sum_eq hζ1, hζN, sub_self, zero_div]

theorem sum_rootsOfUnity_eval_eq_coeff (P : MvPolynomial (Fin n) ℂ) {N : ℕ} {ω : ℂ} (hω : IsPrimitiveRoot ω N)
    (hP : ∀ ν ∈ P.support, ∀ i, ν i < N) (μ : Fin n →₀ ℕ) (hμ : ∀ i, μ i < N) (R : ℂ) :
    ∑ j : Fin n → Fin N, (∏ i, ω⁻¹ ^ (μ i * (j i : ℕ))) * MvPolynomial.eval (fun i => R * ω ^ (j i : ℕ)) P
      = (N : ℂ) ^ n * P.coeff μ * R ^ μ.degree := by
  simp_rw [MvPolynomial.eval_eq', Finset.mul_sum]
  rw [Finset.sum_comm]
  have key : ∀ ν ∈ P.support, ∑ j : Fin n → Fin N,
      (∏ i, ω⁻¹ ^ (μ i * (j i : ℕ))) * (P.coeff ν * ∏ i, (R * ω ^ (j i : ℕ)) ^ ν i)
      = P.coeff ν * (∏ i, R ^ ν i) * ∏ i : Fin n, ∑ t : Fin N, ω ^ ((t : ℕ) * ν i) * ω⁻¹ ^ (μ i * (t : ℕ)) := by
    intro ν _
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mul_pow, ← pow_mul, Finset.prod_mul_distrib]
    ring
  rw [Finset.sum_congr rfl key]
  have hprod : ∀ ν ∈ P.support, (∏ i : Fin n, ∑ t : Fin N, ω ^ ((t : ℕ) * ν i) * ω⁻¹ ^ (μ i * (t : ℕ)))
      = if ν = μ then (N : ℂ) ^ n else 0 := by
    intro ν hν
    simp_rw [sum_primitiveRoot_pow_orthogonality₂ hω (hP ν hν _) (hμ _)]
    split_ifs with h
    · subst h; simp
    · obtain ⟨i, hi⟩ : ∃ i, ν i ≠ μ i := by
        by_contra hc; push_neg at hc; exact h (Finsupp.ext hc)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  rw [Finset.sum_congr rfl fun ν hν => by rw [hprod ν hν]]
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum]; ring
  · rw [MvPolynomial.notMem_support_iff.1 h]; ring

theorem mvPolynomial_cauchy_estimate (P : MvPolynomial (Fin n) ℂ) {R C : ℝ} (hR : 0 ≤ R)
    (hC : ∀ y : Fin n → ℂ, (∀ i, ‖y i‖ = R) → ‖MvPolynomial.eval y P‖ ≤ C) (μ : Fin n →₀ ℕ) :
    ‖P.coeff μ‖ * R ^ μ.degree ≤ C := by
  set N := P.totalDegree + μ.degree + 1 with hNdef
  have hN : 0 < N := by omega
  have hω := Complex.isPrimitiveRoot_exp N hN.ne'
  set ω := Complex.exp (2 * Real.pi * Complex.I / N)
  have hω1 : ‖ω‖ = 1 := hω.norm'_eq_one hN.ne'
  have hP : ∀ ν ∈ P.support, ∀ i, ν i < N := fun ν hν i => by
    have h1 := Finsupp.le_degree i ν
    have h2 : ν.degree ≤ P.totalDegree := MvPolynomial.le_totalDegree hν
    omega
  have hμ : ∀ i, μ i < N := fun i => by have := Finsupp.le_degree i μ; omega
  have e := sum_rootsOfUnity_eval_eq_coeff P hω hP μ hμ (R : ℂ)
  have hterm : ∀ j : Fin n → Fin N, ‖(∏ i, ω⁻¹ ^ (μ i * (j i : ℕ))) *
      MvPolynomial.eval (fun i => (R : ℂ) * ω ^ (j i : ℕ)) P‖ ≤ C := by
    intro j
    rw [norm_mul, norm_prod]
    simp only [norm_pow, norm_inv, hω1, inv_one, one_pow, Finset.prod_const_one, one_mul]
    apply hC
    intro i
    rw [norm_mul, norm_pow, hω1, one_pow, mul_one, Complex.norm_real, Real.norm_of_nonneg hR]
  have hb := (norm_sum_le _ _).trans (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j)
  rw [e, Finset.sum_const, Finset.card_univ, Fintype.card_pi, nsmul_eq_mul] at hb
  simp only [Fintype.card_fin, Finset.prod_const, Finset.card_univ] at hb
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg hR, mul_assoc] at hb
  have hNn : (0 : ℝ) < (N : ℝ) ^ n := by positivity
  push_cast at hb
  exact le_of_mul_le_mul_left hb hNn

theorem dense_mvPolynomial_eval_ne_zero (Q : MvPolynomial (Fin n) ℂ) (hQ : Q ≠ 0) :
    Dense {y : Fin n → ℂ | MvPolynomial.eval y Q ≠ 0} := by
  have h : interior {y : Fin n → ℂ | MvPolynomial.eval y Q = 0} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro z hz
    have hev : (fun y => MvPolynomial.eval y Q) =ᶠ[nhds z] 0 := by
      filter_upwards [mem_interior_iff_mem_nhds.1 hz] with y hy
      simpa using hy
    have hz0 := (AnalyticOnNhd.eval_mvPolynomial Q).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ z) hev
    apply hQ
    apply MvPolynomial.funext
    intro x
    simpa using hz0 (Set.mem_univ x)
  have := interior_eq_empty_iff_dense_compl.1 h
  simpa [Set.compl_setOf] using this

theorem gen_dense : Dense {y : Fin n → ℂ | AlgebraicIndependent ℚ y} := by
  have hset : {y : Fin n → ℂ | AlgebraicIndependent ℚ y} =
      ⋂ Q ∈ {Q : MvPolynomial (Fin n) ℚ | Q ≠ 0},
        {y : Fin n → ℂ | MvPolynomial.eval y (MvPolynomial.map (algebraMap ℚ ℂ) Q) ≠ 0} := by
    ext y
    simp only [Set.mem_setOf_eq, Set.mem_iInter, algebraicIndependent_iff, MvPolynomial.eval_map,
      ← MvPolynomial.aeval_def]
    constructor
    · intro h Q hQ hz; exact hQ (h Q hz)
    · intro h Q hz; by_contra hQ; exact h Q hQ hz
  rw [hset]
  have hc : Countable (MvPolynomial (Fin n) ℚ) := by infer_instance
  refine dense_biInter_of_isOpen (fun Q _ => isOpen_ne_fun (MvPolynomial.continuous_eval _)
    continuous_const) (Set.to_countable _) fun Q hQ => dense_mvPolynomial_eval_ne_zero _ ?_
  intro h0
  apply hQ
  exact MvPolynomial.map_injective _ (algebraMap ℚ ℂ).injective (by rw [h0, map_zero])

theorem norm_eval_le_of_algebraicIndependent {P : MvPolynomial (Fin n) ℂ} {B : ℝ} {M : ℕ}
    (h : ∀ y, AlgebraicIndependent ℚ y → ‖MvPolynomial.eval y P‖ ≤ B * (2 + ‖y‖) ^ M) (y : Fin n → ℂ) :
    ‖MvPolynomial.eval y P‖ ≤ B * (2 + ‖y‖) ^ M := by
  have hc : IsClosed {y : Fin n → ℂ | ‖MvPolynomial.eval y P‖ ≤ B * (2 + ‖y‖) ^ M} :=
    isClosed_le (MvPolynomial.continuous_eval P).norm
      (continuous_const.mul ((continuous_const.add continuous_norm).pow M))
  have hsub : closure {y : Fin n → ℂ | AlgebraicIndependent ℚ y} ⊆
      {y : Fin n → ℂ | ‖MvPolynomial.eval y P‖ ≤ B * (2 + ‖y‖) ^ M} :=
    closure_minimal (fun y hy => h y hy) hc
  rw [gen_dense.closure_eq] at hsub
  exact hsub (Set.mem_univ y)

theorem mv_growth (P : MvPolynomial (Fin n) ℂ) (B : ℝ) (M : ℕ)
    (h : ∀ y, AlgebraicIndependent ℚ y → ‖MvPolynomial.eval y P‖ ≤ B * (2 + ‖y‖) ^ M) :
    P.totalDegree ≤ M ∧ ∀ μ, ‖P.coeff μ‖ ≤ B * 3 ^ M := by
  have hall := norm_eval_le_of_algebraicIndependent h
  have hB : 0 ≤ B := by
    have h0 := (norm_nonneg _).trans (hall 0)
    exact nonneg_of_mul_nonneg_left h0 (by positivity)
  have hcoef : ∀ R : ℝ, 0 ≤ R → ∀ μ, ‖P.coeff μ‖ * R ^ μ.degree ≤ B * (2 + R) ^ M := by
    intro R hR μ
    refine mvPolynomial_cauchy_estimate P hR (fun y hy => (hall y).trans ?_) μ
    have hyR : ‖y‖ ≤ R := (pi_norm_le_iff_of_nonneg hR).2 fun i => (hy i).le
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) M) hB
  refine ⟨?_, fun μ => by
    have := hcoef 1 zero_le_one μ
    norm_num at this
    exact this⟩
  unfold MvPolynomial.totalDegree
  refine Finset.sup_le fun μ hμ => ?_
  change μ.degree ≤ M
  by_contra hlt
  push_neg at hlt
  have hc : 0 < ‖P.coeff μ‖ := norm_pos_iff.2 (MvPolynomial.mem_support_iff.1 hμ)
  set c := ‖P.coeff μ‖
  set R : ℝ := B * 3 ^ M / c + 1 with hRdef
  have hR0 : 0 ≤ B * 3 ^ M / c := by positivity
  have hR1 : 1 ≤ R := by linarith
  have h1 := hcoef R (by linarith) μ
  have h2 : (2 + R) ^ M ≤ 3 ^ M * R ^ M := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) M
  have h3 : R ^ M * R ≤ R ^ μ.degree := by
    rw [← pow_succ]; exact pow_le_pow_right₀ hR1 (Nat.succ_le_of_lt hlt)
  have h4 : (c * R) * R ^ M ≤ (B * 3 ^ M) * R ^ M := by
    have := (mul_le_mul_of_nonneg_left h3 hc.le).trans (h1.trans (mul_le_mul_of_nonneg_left h2 hB))
    linarith [this]
  have hRM : 0 < R ^ M := by positivity
  have h5 := le_of_mul_le_mul_right h4 hRM
  have h6 : c * R = B * 3 ^ M + c := by
    rw [hRdef, mul_add, mul_one, mul_div_cancel₀ _ hc.ne']
  linarith

theorem poly_growth (P : Polynomial ℤ) (B : ℝ) (M : ℕ) (h : ∀ t : ℂ, Transcendental ℚ t → ‖Polynomial.aeval t P‖ ≤ B * (2 + ‖t‖) ^ M) :
    P.natDegree ≤ M ∧ ∀ k, (|P.coeff k| : ℝ) ≤ B * 3 ^ M := by
  set Q : MvPolynomial (Fin 1) ℂ := (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm (P.map (Int.castRingHom ℂ))
  have hev : ∀ y : Fin 1 → ℂ, MvPolynomial.eval y Q = Polynomial.aeval (y 0) P := by
    intro y
    rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_uniqueAlgEquiv_symm,
      Polynomial.aeval_def, Polynomial.eval₂_map]
    rfl
  have hco : ∀ k, Q.coeff (Finsupp.single 0 k) = (P.coeff k : ℂ) := by
    intro k
    rw [MvPolynomial.coeff_uniqueAlgEquiv_symm]
    simp
  have hy : ∀ y : Fin 1 → ℂ, ‖y‖ = ‖y 0‖ := fun y => by
    calc ‖y‖ = ‖(fun _ : Fin 1 => y 0)‖ := by
          congr 1; funext i; rw [Subsingleton.elim i 0]
      _ = ‖y 0‖ := pi_norm_const _
  obtain ⟨hd, hc⟩ := mv_growth Q B M (fun y hy' => by
    rw [hev, hy]
    exact h _ (algebraicIndependent_unique_type_iff.1 hy'))
  refine ⟨?_, fun k => ?_⟩
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    by_contra hne
    have hmem : Finsupp.single (0 : Fin 1) N ∈ Q.support := by
      rw [MvPolynomial.mem_support_iff, hco]; exact_mod_cast hne
    have := MvPolynomial.le_totalDegree hmem
    simp at this
    omega
  · have := hc (Finsupp.single 0 k)
    rw [hco] at this
    simpa [Complex.norm_intCast] using this

theorem isAlgebraic_of_mem_integers {K : IntermediateField ℚ ℂ} {x : ℂ} (hx : x ∈ IntegersAwayFrom₂ K 1) : IsAlgebraic ℚ x := by
  have hle : IntegersAwayFrom₂ K 1 ≤ (algebraicClosure ℚ ℂ).toSubfield.toSubring := by
    unfold IntegersAwayFrom₂
    refine Subring.closure_le.2 ?_
    rintro z (rfl | ⟨_, hz⟩)
    · simp
    · exact mem_algebraicClosure_iff.2 (hz.tower_top (A := ℚ)).isAlgebraic
  exact mem_algebraicClosure_iff.1 (hle hx)

theorem gen_inj (K : IntermediateField ℚ ℂ) (σ : ℂ →+* ℂ) {y : Fin n → ℂ} (hy : AlgebraicIndependent ℚ y) :
    Function.Injective (MvPolynomial.eval₂Hom (σ.comp (IntegersAwayFrom₂ K 1).subtype) y) := by
  have hA := hy.extendScalars (algebraicClosure ℚ ℂ)
  have hmem : ∀ x : IntegersAwayFrom₂ K 1, σ.comp (IntegersAwayFrom₂ K 1).subtype x ∈ algebraicClosure ℚ ℂ := by
    intro x
    rw [mem_algebraicClosure_iff]
    exact (isAlgebraic_of_mem_integers x.2).algHom σ.toRatAlgHom
  let f : IntegersAwayFrom₂ K 1 →+* algebraicClosure ℚ ℂ := RingHom.codRestrict (σ.comp (IntegersAwayFrom₂ K 1).subtype) _ hmem
  have hf : Function.Injective f := fun a b hab => by
    have : σ a = σ b := congrArg Subtype.val hab
    exact Subtype.ext (σ.injective this)
  have key : ∀ p, MvPolynomial.eval₂Hom (σ.comp (IntegersAwayFrom₂ K 1).subtype) y p =
      MvPolynomial.aeval y (MvPolynomial.map f p) := fun p => by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]; rfl
  intro p q hpq
  rw [key, key] at hpq
  exact MvPolynomial.map_injective f hf (algebraicIndependent_iff_injective_aeval.1 hA hpq)

end MumfordTateTateForms.LG
