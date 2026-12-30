import Gln.Functoriality.SmallRank.LFunctions.LocalFactors.GammaBounds
import Gln.Functoriality.SmallRank.Analysis.ExponentialPolynomials.MellinStrips
import Gln.Functoriality.SmallRank.LFunctions.LocalFactors.Statement
section
open Complex MeasureTheory Set
namespace LocalFactorsTheory

lemma per_bdd {f : ℂ → ℂ} (hf : Continuous f) {T : ℝ} (hT : 0 < T) (h : ∀ s, f (s + T * I) = f s) :
    BddStrips f := fun a b => by
  obtain ⟨M, -, hM⟩ := box_bd hf a b T
  refine ⟨M, fun s h1 h2 => ?_⟩
  have hp : Function.Periodic f (T * I) := h
  rw [← hp.sub_int_mul_eq ⌊s.im / T⌋]
  refine hM _ (by simpa) (by simpa) ?_
  have e : (s - (⌊s.im / T⌋ : ℂ) * (T * I)).im = s.im - ⌊s.im / T⌋ * T := by simp
  rw [e, abs_of_nonneg (Int.sub_floor_div_mul_nonneg _ hT)]
  exact (Int.sub_floor_div_mul_lt _ hT).le

lemma gauss_bd (C y : ℝ) (hy : 0 ≤ y) :
    Real.exp (-y ^ 2 / 2) * Real.exp (C * y) * (1 + y) ^ 2 ≤ Real.exp ((C + 2) ^ 2 / 2) := by
  have h1 : (1 + y) ^ 2 ≤ Real.exp (2 * y) := by
    rw [show 2 * y = y + y by ring, Real.exp_add, sq]
    have := Real.add_one_le_exp y
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.2; nlinarith [sq_nonneg (y - (C + 2))]

lemma LocalLFactorData.inv_ne (F : LocalLFactorData) {x : ℝ} (h : F.Reg x) {s : ℂ} (hs : s.re = x) : F.inv s ≠ 0 := by
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => inv_ne_zero ?_)
    (Finset.prod_ne_zero_iff.2 fun j _ h0 => ?_)
  · exact Gammaℝ_ne_zero_of_re_pos (by simpa [hs] using h.1 j)
  · have hq : 0 < F.q j := zero_lt_one.trans (h.2 j).1
    have e := congrArg norm (sub_eq_zero.1 h0)
    rw [norm_one, norm_mul, norm_cpow_eq_rpow_re_of_pos hq, neg_re, hs, Real.rpow_neg hq.le,
      ← div_eq_mul_inv, eq_div_iff (Real.rpow_pos_of_pos hq _).ne'] at e
    linarith [(h.2 j).2]

lemma ae_line {A : Set ℂ} (hA : A.Countable) (x : ℂ) : ∀ᵐ t : ℝ, x + t * I ∉ A := by
  refine (hA.preimage_of_injOn (f := fun t : ℝ => x + t * I) fun a _ b _ h => ?_).ae_notMem _
  simpa using h

variable {ι : Type} {ς : ℝ} {S : Finset ι} {P Pd ε R Z Zs : ι → ℂ → ℂ}
  {c : ι → ℂ} {F Fd : LocalLFactorData} {eR Λ E Ed h H : ℂ → ℂ}

lemma ContourShiftHypotheses.strip (d : ContourShiftHypotheses ι ς S P Pd ε R Z Zs c F Fd eR Λ E Ed h H) :
    ∃ K, CellEstimates.ExpPolynomialsAndLatticeHeights.Strip H (-ς) ς K := by
  have hq : ∀ j, 1 < F.q j := fun j => (d.reg.2 j).1
  have e1 : ExpStrips fun s => Λ (s + 1 / 2) * F.inv (s + 1 / 2) * ∏ v ∈ S, R v s :=
    ((d.bdd.exp.mul (F.inv_exp hq)).shift (1 / 2)).mul (ExpStrips.prod S fun v => by
      obtain ⟨T, hT, hp⟩ := d.R_periodic v
      exact (per_bdd (d.RemainderEntire v).continuous hT hp).exp)
  obtain ⟨K, C, hK, hC, hb⟩ := e1 (-ς) ς
  obtain ⟨C', T, hh⟩ := d.hbd
  obtain ⟨Pol, hP⟩ := d.defH
  obtain ⟨T', hT'⟩ := (Pol.image fun s => |s.im|).bddAbove
  obtain ⟨M, hM, hm⟩ := box_bd (f := fun s => H s * (1 + |s.im| : ℝ) ^ 2)
    (d.H_entire.continuous.mul (by fun_prop)) (-ς) ς (max T T')
  refine ⟨M + |C'| * K * Real.exp ((C + 2) ^ 2 / 2), d.H_entire.continuous.continuousOn,
    d.H_entire.differentiableOn, fun s h1 h2 => ?_⟩
  rcases le_or_gt |s.im| (max T T') with h3 | h3
  · have := hm s h1 h2 h3
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)] at this
    exact this.trans (le_add_of_nonneg_right (by positivity))
  · have hs : s ∉ Pol := fun hs => by
      have := hT' (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hs))
      linarith [le_max_right T T']
    have b1 := (hh s (abs_le.2 ⟨h1, h2⟩) ((le_max_left _ _).trans h3.le)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C') (by positivity))
    have b2 := hb s h1 h2
    have b3 := gauss_bd C |s.im| (abs_nonneg _)
    rw [sq_abs] at b3
    rw [hP s hs, mul_assoc, norm_mul]
    refine le_trans ?_ (le_add_of_nonneg_left hM)
    calc _ ≤ (|C'| * Real.exp (-s.im ^ 2 / 2)) * (K * Real.exp (C * |s.im|)) * (1 + |s.im|) ^ 2 := by
          gcongr
      _ = |C'| * K * (Real.exp (-s.im ^ 2 / 2) * Real.exp (C * |s.im|) * (1 + |s.im|) ^ 2) := by ring
      _ ≤ _ := by gcongr

theorem contourShiftIdentity_holds : ContourShiftIdentity := by
  intro ι _ ς S P Pd ε R Z Zs c F Fd eR Λ E Ed h H d
  obtain ⟨K, hK⟩ := d.strip
  obtain ⟨Pol, hP⟩ := d.defH
  have hς : -ς ≤ ς := by linarith [d.pos]
  have hR : ∀ s, HasProd (fun v => R v s) (∏ v ∈ S, R v s) := fun s =>
    hasProd_prod_of_ne_finset_one fun v hv => by rw [(d.off v hv).2.2]; rfl
  have hε : ∀ s, HasProd (fun v => ε v s) (∏ v ∈ S, ε v s) := fun s =>
    hasProd_prod_of_ne_finset_one fun v hv => by rw [(d.off v hv).1]; rfl
  have hc : HasProd c 1 := d.cprod ▸ hasProd_prod_of_ne_finset_one fun v hv => (d.off v hv).2.1
  have A : ∀ᵐ t : ℝ, Multipliable (fun v => Z v (ς + t * I)) ∧
      h (ς + t * I) * ∏' v, Z v (ς + t * I) = H (ς + t * I) := by
    filter_upwards [ae_line Pol.countable_toSet ς, ae_all_iff.2 fun v => ae_line (d.defR v) ς]
      with t h1 h2
    set s : ℂ := ς + t * I with hs
    have hre : (s + 1 / 2).re = ς + 1 / 2 := by simp [hs]
    obtain ⟨hn, he⟩ := d.euler _ hre
    have hz : (fun v => Z v s) = fun v => (P v (s + 1 / 2))⁻¹ * R v s := funext fun v => by
      have e := not_not.1 (h2 v); have := hn v
      rw [e, div_inv_eq_mul, mul_comm (Z v s), inv_mul_cancel_left₀ this]
    have hp := hz ▸ he.mul (hR s)
    refine ⟨hp.multipliable, ?_⟩
    rw [hp.tprod_eq, hP s h1, d.defΛ _ hre, inv_mul_cancel_right₀ (F.inv_ne d.reg hre), mul_assoc]
  have B : ∀ᵐ t : ℝ, Multipliable (fun v => Zs v (-ς + t * I)) ∧
      h (-ς + t * I) * localGammaFactorProduct F Fd eR (-ς + t * I + 1 / 2) * ∏' v, Zs v (-ς + t * I)
        = H (-ς + t * I) := by
    filter_upwards [ae_line Pol.countable_toSet (-ς), ae_all_iff.2 fun v => ae_line (d.defR v) (-ς),
      ae_all_iff.2 fun v => ae_line (d.zetaIdentity v) (-ς)] with t h1 h2 h3
    set s : ℂ := -ς + t * I with hs
    have hre : (s + 1 / 2).re = 1 / 2 - ς := by simp [hs]; ring
    have hre' : (1 - (s + 1 / 2)).re = ς + 1 / 2 := by rw [sub_re, hre]; simp; ring
    have hz : (fun v => Zs v s) = fun v =>
        c v * ε v (s + 1 / 2) * (Pd v (1 - (s + 1 / 2)))⁻¹ * R v s := funext fun v => by
      rw [not_not.1 (h3 v), not_not.1 (h2 v), div_inv_eq_mul, div_inv_eq_mul]; ring
    have hp := hz ▸ ((hc.mul (hε (s + 1 / 2))).mul (d.euler_product_dual _ hre')).mul (hR s)
    refine ⟨hp.multipliable, ?_⟩
    rw [hp.tprod_eq, hP s h1, d.fe _ hre, localGammaFactorProduct, div_inv_eq_mul]; ring
  refine ⟨A, B, hK.line_int hς le_rfl, by simpa using hK.line_int le_rfl hς, ?_⟩
  rw [integral_congr_ae (A.mono fun t ht => ht.2), integral_congr_ae (B.mono fun t ht => ht.2)]
  simpa using (hK.shift hς).symm

end LocalFactorsTheory
end
section
open Complex Set Filter Topology
namespace LocalFactorsTheory

lemma cpow_add_real_injective {q : ℝ} (hq : 1 < q) (z : ℂ) : Function.Injective fun t : ℝ => (q : ℂ) ^ (z + t) := by
  intro a b h
  have h' := congrArg norm h
  simp only [norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hq), add_re, ofReal_re] at h'
  simpa using (Real.strictMono_rpow_of_base_gt_one hq).injective h'

lemma q_ne {q : ℝ} (hq : 1 < q) (z : ℂ) : (q : ℂ) ^ z ≠ 0 := by
  have : (q : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hq).ne'
  simp [this]

lemma q_surj {q : ℝ} (hq : 1 < q) {a : ℂ} (ha : a ≠ 0) : ∃ z : ℂ, (q : ℂ) ^ z = a := by
  have h0 : (q : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hq).ne'
  have hl : log (q : ℂ) ≠ 0 := by
    rw [← ofReal_log (zero_le_one.trans hq.le)]; exact_mod_cast (Real.log_pos hq).ne'
  exact ⟨log a / log q, by rw [cpow_def_of_ne_zero h0, mul_div_cancel₀ _ hl, exp_log ha]⟩

lemma q_cont {q : ℝ} (hq : 1 < q) : Continuous fun z : ℂ => (q : ℂ) ^ z :=
  continuous_id.const_cpow (Or.inl (by exact_mod_cast (zero_lt_one.trans hq).ne'))

lemma continuous_qp {σ : Type} {q : ℝ} (hq : 1 < q) : Continuous (powerPoint (σ := σ) q) :=
  continuous_pi fun i => (q_cont hq).comp (continuous_apply i)

lemma continuous_eval_powerPoint {σ : Type} {q : ℝ} (hq : 1 < q) (P : MvPolynomial σ ℂ) :
    Continuous fun z => MvPolynomial.eval (powerPoint q z) P := P.continuous_eval.comp (continuous_qp hq)

lemma poly_zero {σ : Type} [Fintype σ] {q : ℝ} (hq : 1 < q) {P : MvPolynomial σ ℂ} {z₀ : σ → ℂ}
    (h : ∀ᶠ z in 𝓝 z₀, MvPolynomial.eval (powerPoint q z) P = 0) : P = 0 := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.1 h
  refine MvPolynomial.funext_set (fun i => (fun t : ℝ => (q : ℂ) ^ (z₀ i + t)) '' Ioo 0 r)
    (fun i => (Ioo_infinite hr).image (cpow_add_real_injective hq _).injOn) fun x hx => ?_
  choose t ht hx using fun i => hx i (mem_univ i)
  have : x = powerPoint q fun i => z₀ i + t i := funext fun i => (hx i).symm
  rw [this, map_zero]
  refine hb ((dist_pi_lt_iff hr).2 fun i => ?_)
  simpa [abs_of_pos (ht i).1] using (ht i).2

lemma eq_of_gen {σ : Type} [Fintype σ] {q : ℝ} (hq : 1 < q) {P : MvPolynomial σ ℂ} (hP : P ≠ 0)
    {z₀ : σ → ℂ} {f g : (σ → ℂ) → ℂ} (hf : ContinuousAt f z₀) (hg : ContinuousAt g z₀)
    (h : ∀ᶠ z in 𝓝 z₀, MvPolynomial.eval (powerPoint q z) P ≠ 0 → f z = g z) : f z₀ = g z₀ := by
  have : ∃ᶠ z in 𝓝 z₀, MvPolynomial.eval (powerPoint q z) P ≠ 0 := fun h' =>
    hP (poly_zero hq (h'.mono fun z hz => not_not.1 hz))
  exact tendsto_nhds_unique_of_frequently_eq hf hg ((this.and_eventually h).mono fun z hz => hz.2 hz.1)

open Polynomial in
lemma one_var {q : ℝ} (hq : 1 < q) (N : ℕ) : ∀ (Q P : ℂ[X]) (f : ℂ → ℂ), Q ≠ 0 → Q.natDegree ≤ N →
    Continuous f → (∀ z : ℂ, f z * Q.eval ((q : ℂ) ^ z) = P.eval ((q : ℂ) ^ z)) → Q ∣ X ^ N * P := by
  induction N with
  | zero =>
    intro Q P f hQ hN _ _
    rw [eq_C_of_natDegree_le_zero hN] at hQ ⊢
    exact (isUnit_C.2 (IsUnit.mk0 _ (C_ne_zero.1 hQ))).dvd
  | succ N ih =>
    intro Q P f hQ hN hf h
    by_cases h0 : Q.natDegree ≤ N
    · rw [pow_succ', mul_assoc]; exact (ih Q P f hQ h0 hf h).mul_left _
    obtain ⟨a, ha⟩ := Complex.exists_root (f := Q) (natDegree_pos_iff_degree_pos.1 (by omega))
    obtain ⟨Q', rfl⟩ := dvd_iff_isRoot.2 ha
    have hQ' : Q' ≠ 0 := right_ne_zero_of_mul hQ
    have hd : Q'.natDegree ≤ N := by
      rw [natDegree_mul (X_sub_C_ne_zero a) hQ', natDegree_X_sub_C] at hN; omega
    by_cases a0 : a = 0
    · subst a0
      have := ih Q' P (fun z => f z * (q : ℂ) ^ z) hQ' hd (hf.mul (q_cont hq)) fun z => by
        simpa [mul_assoc] using h z
      rw [pow_succ', mul_assoc, C_0, sub_zero]; exact mul_dvd_mul_left _ this
    · obtain ⟨z₀, hz⟩ := q_surj hq a0
      obtain ⟨P', rfl⟩ : X - C a ∣ P := dvd_iff_isRoot.2 (by simpa [hz] using (h z₀).symm)
      have := ih Q' P' f hQ' hd hf fun z => by
        have hc : {t : ℝ | (q : ℂ) ^ (z + t) = a}.Countable :=
          (Set.Subsingleton.finite fun x hx y hy => cpow_add_real_injective hq z (hx.trans hy.symm)).countable
        have c1 : Continuous fun t : ℝ => (q : ℂ) ^ (z + t) := (q_cont hq).comp (by fun_prop)
        have := Continuous.ext_on (hc.dense_compl ℝ)
          (f := fun t : ℝ => f (z + t) * Q'.eval ((q : ℂ) ^ (z + t)))
          (g := fun t : ℝ => P'.eval ((q : ℂ) ^ (z + t)))
          ((hf.comp (by fun_prop)).mul (Q'.continuous.comp c1)) (P'.continuous.comp c1)
          fun t ht => by
            have e := h (z + t)
            simp only [eval_mul, eval_sub, eval_X, eval_C] at e
            exact mul_left_cancel₀ (sub_ne_zero.2 ht) (by linear_combination e)
        simpa using congrFun this 0
      rw [pow_succ', mul_assoc, mul_left_comm (X ^ N), mul_left_comm]
      exact mul_dvd_mul_left _ (this.mul_left _)

open Polynomial in
lemma pseudo_div {A : Type} [CommRing A] [IsDomain A] (P Q : A[X]) (hQ : Q ≠ 0) :
    ∃ (b : A) (G R : A[X]), b ≠ 0 ∧ C b * P = Q * G + R ∧ R.degree < Q.degree := by
  let K := FractionRing A
  have inj : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  set P' := P.map (algebraMap A K)
  set Q' := Q.map (algebraMap A K)
  have hQ' : Q' ≠ 0 := (Polynomial.map_ne_zero_iff inj).2 hQ
  obtain ⟨b, hb, e⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) (P' / Q')
  set G := IsLocalization.integerNormalization (nonZeroDivisors A) (P' / Q')
  refine ⟨b, G, C b * P - Q * G, nonZeroDivisors.ne_zero hb, by ring, ?_⟩
  rw [← degree_map_eq_of_injective inj, ← degree_map_eq_of_injective inj Q]
  have : (C b * P - Q * G).map (algebraMap A K) = C (algebraMap A K b) * (P' % Q') := by
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, e, map_C,
      EuclideanDomain.mod_eq_sub_mul_div, ← algebraMap_smul K, smul_eq_C_mul]
    ring
  rw [this, ← smul_eq_C_mul]
  exact (degree_smul_le _ _).trans_lt (degree_mod_lt _ hQ')

lemma ufd_step {R : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] (m Q : R) :
    Q ≠ 0 → ∀ P, (∀ p, Prime p → ¬ p ∣ m → ∃ c, ¬ p ∣ c ∧ Q ∣ c * P) → ∃ M : ℕ, Q ∣ m ^ M * P := by
  induction Q using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun h => absurd rfl h
  | h₂ x hx => exact fun _ P _ => ⟨0, hx.dvd⟩
  | h₃ a p ha hp ih =>
    intro _ P h
    by_cases hm : p ∣ m
    · obtain ⟨M, hM⟩ := ih ha P fun p' h1 h2 => by
        obtain ⟨c, h3, h4⟩ := h p' h1 h2
        exact ⟨c, h3, (dvd_mul_left _ _).trans h4⟩
      exact ⟨M + 1, by rw [pow_succ', mul_assoc]; exact mul_dvd_mul hm hM⟩
    · obtain ⟨c, h3, h4⟩ := h p hp hm
      obtain ⟨P', rfl⟩ := (hp.dvd_or_dvd ((dvd_mul_right _ _).trans h4)).resolve_left h3
      obtain ⟨M, hM⟩ := ih ha P' fun p' h1 h2 => by
        obtain ⟨c, h3, h4⟩ := h p' h1 h2
        rw [mul_left_comm] at h4
        exact ⟨c, h3, (mul_dvd_mul_iff_left hp.ne_zero).1 h4⟩
      exact ⟨M, by rw [mul_left_comm]; exact mul_dvd_mul_left _ hM⟩

end LocalFactorsTheory
end
section
open Complex Set Filter Topology MvPolynomial
namespace LocalFactorsTheory
variable {σ : Type} [DecidableEq σ]

noncomputable def pe (i : σ) : MvPolynomial σ ℂ ≃ₐ[ℂ] Polynomial (MvPolynomial {j // j ≠ i} ℂ) :=
  (renameEquiv ℂ (Equiv.optionSubtypeNe i).symm).trans (optionEquivLeft ℂ _)

lemma eval_eq_eval_map_pe (i : σ) (x : σ → ℂ) (P : MvPolynomial σ ℂ) :
    eval x P = ((pe i P).map (eval fun j => x j.1)).eval (x i) := by
  simp only [pe, AlgEquiv.trans_apply, renameEquiv_apply]
  rw [← optionEquivLeft_elim_eval, eval_rename]
  congr 2; ext j
  by_cases h : j = i
  · subst h; simp
  · simp [Equiv.optionSubtypeNe_symm_of_ne h]

lemma toPolynomial_X_self (i : σ) : pe i (X i) = Polynomial.X := by simp [pe]

lemma degreeOf_eq_natDegree_pe (i : σ) (P : MvPolynomial σ ℂ) : degreeOf i P = (pe i P).natDegree :=
  degreeOf_eq_natDegree i P

lemma var_step [Fintype σ] {q δ : ℝ} (hq : 1 < q) (hδ : 0 < δ) {P Q : MvPolynomial σ ℂ} (hQ : Q ≠ 0)
    {F : (σ → ℂ) → ℂ} (i : σ) {U : Set (σ → ℂ)} (hU : ∀ z, (∀ j ≠ i, |(z j).re| < δ) → z ∈ U)
    (hF : ContinuousOn F U) (h : ∀ z ∈ U, F z * eval (powerPoint q z) Q = eval (powerPoint q z) P) :
    ∃ (b : MvPolynomial σ ℂ) (N : ℕ), b ≠ 0 ∧ degreeOf i b = 0 ∧ Q ∣ (X i ^ N * b) * P := by
  have hQ' : pe i Q ≠ 0 := by simpa using hQ
  set N := (pe i Q).natDegree
  obtain ⟨b, G, R, hb, e, hR⟩ := pseudo_div (Polynomial.X ^ N * pe i P) (pe i Q) hQ'
  have R0 : R = 0 := by
    refine Polynomial.ext fun k => ?_
    have hl := Polynomial.leadingCoeff_ne_zero.2 hQ'
    refine (mul_eq_zero.1 (poly_zero hq (z₀ := 0) (P := (pe i Q).leadingCoeff * R.coeff k) ?_)).resolve_left hl
    filter_upwards [Metric.ball_mem_nhds 0 hδ] with z' hz'
    rw [map_mul]
    by_cases h0 : eval (powerPoint q z') (pe i Q).leadingCoeff = 0
    · rw [h0, zero_mul]
    let z : ℂ → σ → ℂ := fun w j => if h : j = i then w else z' ⟨j, h⟩
    have zc : Continuous z := continuous_pi fun j => by
      by_cases h : j = i <;> simp only [z, h, dif_pos, dif_neg, not_false_iff] <;> fun_prop
    have zU : ∀ w, z w ∈ U := fun w => hU _ fun j hj => by
      have := (norm_le_pi_norm z' ⟨j, hj⟩).trans_lt (mem_ball_zero_iff.1 hz')
      simpa [z, hj] using (abs_re_le_norm _).trans_lt this
    have ez : ∀ w (T : MvPolynomial σ ℂ), eval (powerPoint q (z w)) T =
        ((pe i T).map (eval (powerPoint q z'))).eval ((q : ℂ) ^ w) := fun w T => by
      rw [eval_eq_eval_map_pe i]
      have : (fun j : {j // j ≠ i} => powerPoint q (z w) j.1) = powerPoint q z' := funext fun j => by
        simp [powerPoint, z, j.2]
      rw [this]; simp [powerPoint, z]
    have hd := Polynomial.degree_map_eq_of_leadingCoeff_ne_zero _ h0
    have hm : (pe i Q).map (eval (powerPoint q z')) ≠ 0 := fun h => by
      rw [h, Polynomial.degree_zero, eq_comm, Polynomial.degree_eq_bot] at hd; exact hQ' hd
    have d1 := one_var hq N _ ((pe i P).map (eval (powerPoint q z'))) (fun w => F (z w)) hm
      Polynomial.natDegree_map_le (hF.comp_continuous zc zU) fun w => by
        rw [← ez, ← ez]; exact h _ (zU w)
    have e' := congrArg (Polynomial.map (eval (powerPoint q z'))) e
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X] at e'
    have d2 : (pe i Q).map (eval (powerPoint q z')) ∣ R.map (eval (powerPoint q z')) :=
      (dvd_add_right (dvd_mul_right _ _)).1 (e' ▸ d1.mul_left _)
    have := Polynomial.eq_zero_of_dvd_of_degree_lt d2
      (Polynomial.degree_map_le.trans_lt (hd ▸ hR))
    rw [← Polynomial.coeff_map, this, Polynomial.coeff_zero, mul_zero]
  refine ⟨(pe i).symm (Polynomial.C b), N, by simpa using hb, by simp [degreeOf_eq_natDegree_pe], (pe i).symm G, ?_⟩
  apply (pe i).injective
  simp only [map_mul, map_pow, toPolynomial_X_self, AlgEquiv.apply_symm_apply]
  rw [R0] at e; linear_combination e

lemma cross [Fintype σ] {q δ : ℝ} (hq : 1 < q) (hδ : 0 < δ) {P Q : MvPolynomial σ ℂ} (hQ : Q ≠ 0)
    {F : (σ → ℂ) → ℂ} {U : Set (σ → ℂ)} (hU : ∀ i z, (∀ j ≠ i, |(z j).re| < δ) → z ∈ U)
    (hF : ContinuousOn F U) (h : ∀ z ∈ U, F z * eval (powerPoint q z) Q = eval (powerPoint q z) P) :
    ∃ M : ℕ, Q ∣ (∏ i, X i) ^ M * P := by
  refine ufd_step _ Q hQ P fun p hp hm => ?_
  obtain ⟨i, hi⟩ : ∃ i, degreeOf i p ≠ 0 := by
    by_contra hc
    push Not at hc
    have : p.totalDegree = 0 := (totalDegree_eq_zero_iff σ p).2 fun m hm x =>
      Nat.le_zero.1 ((monomial_le_degreeOf x hm).trans (hc x).le)
    rw [totalDegree_eq_zero_iff_eq_C] at this
    refine hp.not_isUnit (this ▸ (IsUnit.mk0 _ fun h0 => hp.ne_zero ?_).map C)
    rw [this, h0, C_0]
  obtain ⟨b, N, hb, hd, hdv⟩ := var_step hq hδ hQ i (hU i) hF h
  refine ⟨_, fun hc => ?_, hdv⟩
  rcases hp.dvd_or_dvd hc with h1 | ⟨c, rfl⟩
  · exact hm ((hp.dvd_of_dvd_pow h1).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
  · rw [degreeOf_mul_eq hp.ne_zero (right_ne_zero_of_mul hb)] at hd; omega

omit [DecidableEq σ] in
lemma tube_open [Fintype σ] (θ : ℝ) : IsOpen (shiftedOrthantTubeDomain σ θ) := by
  have : shiftedOrthantTubeDomain σ θ = ⋂ i, {z | -1 / 2 + θ < (z i).re} := by ext; simp [shiftedOrthantTubeDomain]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop)

omit [DecidableEq σ] in
lemma prod_ne [Fintype σ] {q : ℝ} (hq : 1 < q) (z : σ → ℂ) (N : ℕ) : (∏ i, powerPoint q z i) ^ N ≠ 0 :=
  pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun _ _ => q_ne hq _)

theorem tubeRat : TubeRat := by
  intro σ _ q θ hq hθ Fp Fm cp cm ⟨P₁, Q₁, hQ₁, h₁⟩ ⟨P₂, Q₂, hQ₂, h₂⟩ hpm
  classical
  have op := tube_open (σ := σ) θ
  have om : IsOpen (-shiftedOrthantTubeDomain σ θ) := op.neg
  have z0 : (0 : σ → ℂ) ∈ shiftedOrthantTubeDomain σ θ ∩ -shiftedOrthantTubeDomain σ θ := by
    constructor <;> intro i <;> simp <;> linarith
  have e : P₁ * Q₂ - P₂ * Q₁ = 0 := poly_zero hq (z₀ := 0) <| by
    filter_upwards [(op.inter om).mem_nhds z0] with z hz
    rw [map_sub, map_mul, map_mul, ← h₁ z hz.1, ← h₂ z hz.2, hpm z hz]; ring
  let F : (σ → ℂ) → ℂ := fun z => if z ∈ shiftedOrthantTubeDomain σ θ then Fp z else Fm z
  have F1 : ∀ z ∈ shiftedOrthantTubeDomain σ θ, F z = Fp z := fun z hz => if_pos hz
  have F2 : ∀ z ∈ -shiftedOrthantTubeDomain σ θ, F z = Fm z := fun z hz => by
    by_cases h : z ∈ shiftedOrthantTubeDomain σ θ
    · rw [F1 z h, hpm z ⟨h, hz⟩]
    · exact if_neg h
  have cF : ∀ z ∈ shiftedOrthantTubeDomain σ θ ∪ -shiftedOrthantTubeDomain σ θ, ContinuousAt F z := by
    rintro z (hz | hz)
    · exact (cp.congr F1).continuousAt (op.mem_nhds hz)
    · exact (cm.congr F2).continuousAt (om.mem_nhds hz)
  have hF : ∀ z ∈ shiftedOrthantTubeDomain σ θ ∪ -shiftedOrthantTubeDomain σ θ,
      F z * eval (powerPoint q z) (Q₁ * Q₂) = eval (powerPoint q z) (P₁ * Q₂) := by
    rintro z (hz | hz)
    · rw [F1 z hz, map_mul, map_mul, ← h₁ z hz]; ring
    · rw [F2 z hz, sub_eq_zero.1 e, map_mul, map_mul, ← h₂ z hz]; ring
  obtain ⟨M, G, hG⟩ := cross (δ := 1 / 2 - θ) hq (by linarith) (mul_ne_zero hQ₁ hQ₂)
    (U := shiftedOrthantTubeDomain σ θ ∪ -shiftedOrthantTubeDomain σ θ) (fun i z hz => by
      rcases le_total 0 (z i).re with h | h
      · refine Or.inl fun j => ?_
        by_cases hj : j = i
        · subst hj; linarith
        · linarith [(abs_lt.1 (hz j hj)).1]
      · refine Or.inr fun j => ?_
        simp only [Pi.neg_apply, neg_re]
        by_cases hj : j = i
        · subst hj; linarith
        · linarith [(abs_lt.1 (hz j hj)).2])
    (fun z hz => (cF z hz).continuousWithinAt) hF
  have key : ∀ z ∈ shiftedOrthantTubeDomain σ θ ∪ -shiftedOrthantTubeDomain σ θ,
      F z = eval (powerPoint q z) G / (∏ i, powerPoint q z i) ^ M := fun z hz => by
    rw [eq_div_iff (prod_ne hq z M)]
    refine eq_of_gen hq (mul_ne_zero hQ₁ hQ₂) (f := fun z => F z * (∏ i, powerPoint q z i) ^ M)
      (g := fun z => eval (powerPoint q z) G) ((cF z hz).mul (Continuous.continuousAt ?_))
      (continuous_eval_powerPoint hq G).continuousAt ?_
    · exact (continuous_finsetProd _ fun i _ => (continuous_apply i).comp (continuous_qp hq)).pow M
    · filter_upwards [(op.union om).mem_nhds hz] with w hw h0
      have := congrArg (eval (powerPoint q w)) hG
      rw [map_mul (eval _) _ (P₁ * Q₂), map_mul (eval _) _ G, ← hF w hw] at this
      simp only [map_pow, map_prod, eval_X] at this
      exact mul_left_cancel₀ h0 (by linear_combination this)
  exact ⟨fun z => eval (powerPoint q z) G / (∏ i, powerPoint q z i) ^ M,
    ⟨G, M, fun z => div_mul_cancel₀ _ (prod_ne hq z M)⟩,
    fun z hz => (F1 z hz).symm.trans (key z (Or.inl hz)),
    fun z hz => (F2 z hz).symm.trans (key z (Or.inr hz))⟩

end LocalFactorsTheory
end
