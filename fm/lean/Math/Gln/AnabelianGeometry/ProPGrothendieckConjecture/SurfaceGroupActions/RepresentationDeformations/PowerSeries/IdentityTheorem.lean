import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.EvaluationContinuity
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B
open Filter Topology Polynomial
variable {p : ℕ} [Fact p.Prime]

theorem norm_le_of_hasSum_ultrametric {ι : Type} {u : ι → ℂ_[p]} {a : ℂ_[p]} {C : ℝ} (h : HasSum u a) (hC : 0 ≤ C) (hu : ∀ i, ‖u i‖ ≤ C) : ‖a‖ ≤ C :=
  h.tsum_eq ▸ IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hC hu

theorem coeff_eq_zero_of_hasSum_zero_one_var (c : ℕ → ℂ_[p]) {M δ : ℝ} (hδ : 0 < δ) (hc : ∀ k, ‖c k‖ ≤ M)
    (h : ∀ x : ℂ_[p], ‖x‖ ≤ δ → ‖x‖ ≤ 1 → HasSum (fun k => c k * x ^ k) 0) (n : ℕ) : c n = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hM : 0 ≤ M := (norm_nonneg _).trans (hc 0)
  by_contra h0
  have h1 := norm_pos_iff.2 h0
  obtain ⟨x, x0, hx⟩ := NormedField.exists_norm_lt ℂ_[p] (r := min (min δ 1) (‖c n‖ / (M + 1))) (by positivity)
  simp only [lt_min_iff] at hx
  have := norm_le_of_hasSum_ultrametric (hasSum_ite_sub_hasSum (h x hx.1.1.le hx.1.2.le) n) (C := M * ‖x‖ ^ (n + 1)) (by positivity) fun k => by
    split_ifs with hk
    · simp only [norm_zero]; positivity
    · rcases lt_or_gt_of_ne hk with hk | hk
      · simp only [ih k hk, zero_mul, norm_zero]; positivity
      · rw [norm_mul, norm_pow]
        exact mul_le_mul (hc k) (pow_le_pow_of_le_one x0.le hx.1.2.le hk) (by positivity) hM
  rw [zero_sub, norm_neg, norm_mul, norm_pow, pow_succ', ← mul_assoc] at this
  have h2 := le_of_mul_le_mul_right this (pow_pos x0 n)
  have h3 := hx.2
  rw [lt_div_iff₀ (by positivity)] at h3
  nlinarith

theorem hasSum_coeff_zero_of_hasSum_eval_zero {σ : Type} [Finite σ] (P : (σ →₀ ℕ) → ℂ_[p][X]) {M q δ : ℝ} (hM : 0 ≤ M) (q0 : 0 ≤ q) (q1 : q < 1) (hδ : 0 < δ)
    (hP : ∀ I, (∀ k, ‖(P I).coeff k‖ ≤ M * q ^ I.degree) ∧ (P I).natDegree ≤ I.degree)
    (h : ∀ x : ℂ_[p], ‖x‖ ≤ δ → ‖x‖ ≤ 1 → HasSum (fun I => (P I).eval x) 0) :
    (∀ k, HasSum (fun I => (P I).coeff k) 0) ∧ HasSum (fun I => (P I).eval 1) 0 := by
  have s1 : ∀ k, Summable fun I => (P I).coeff k := fun k =>
    summable_of_norm_le_geometric_height _ (fun I => I.degree) Finsupp.finite_of_degree_lt hM q0 q1 fun I => (hP I).1 k
  have key : ∀ x : ℂ_[p], ‖x‖ ≤ 1 → ∃ S, HasSum (fun I => (P I).eval x) S ∧ HasSum (fun k => (∑' I, (P I).coeff k) * x ^ k) S := by
    intro x hx
    have s2 : Summable fun y : (σ →₀ ℕ) × ℕ => (P y.1).coeff y.2 * x ^ y.2 := by
      refine summable_of_norm_le_geometric_height _ (fun y => max y.1.degree y.2) (fun N => ?_) hM q0 q1 fun y => ?_
      · refine ((Finsupp.finite_of_degree_lt N).prod (Set.finite_lt_nat N)).subset fun y hy => ?_
        exact max_lt_iff.1 (show max y.1.degree y.2 < N from hy)
      · rcases le_or_gt y.2 y.1.degree with hy | hy
        · rw [norm_mul, norm_pow, max_eq_left hy]
          exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans ((hP _).1 _)
        · rw [coeff_eq_zero_of_natDegree_lt ((hP _).2.trans_lt hy), zero_mul, norm_zero]; positivity
    refine ⟨_, s2.hasSum.prod_fiberwise fun I => ?_, ((Equiv.prodComm _ _).hasSum_iff.2 s2.hasSum).prod_fiberwise
      fun k => (s1 k).hasSum.mul_right (x ^ k)⟩
    rw [eval_eq_sum, Polynomial.sum_def]
    exact hasSum_sum_of_ne_finset_zero fun k hk => by rw [notMem_support_iff.1 hk, zero_mul]
  have z : ∀ k, (∑' I, (P I).coeff k) = 0 := coeff_eq_zero_of_hasSum_zero_one_var _ (M := M) hδ
    (fun k => norm_le_of_hasSum_ultrametric (s1 k).hasSum hM fun I => ((hP I).1 k).trans (mul_le_of_le_one_right hM (pow_le_one₀ q0 q1.le)))
    fun x a b => by
      obtain ⟨S, c, d⟩ := key x b
      exact c.unique (h x a b) ▸ d
  refine ⟨fun k => z k ▸ (s1 k).hasSum, ?_⟩
  obtain ⟨S, c, d⟩ := key 1 (by simp)
  simp only [z, zero_mul] at d
  exact d.unique hasSum_zero ▸ c

def coeffNormDegreeBound (r : ℝ) (n : ℕ) (P : ℂ_[p][X]) : Prop := (∀ k, ‖P.coeff k‖ ≤ r ^ n) ∧ P.natDegree ≤ n

theorem coeffNormDegreeBound_one (r : ℝ) : coeffNormDegreeBound r 0 (1 : ℂ_[p][X]) := ⟨fun k => by
  rw [coeff_one]; split_ifs <;> simp, by simp⟩

theorem coeffNormDegreeBound_mul {r : ℝ} (hr : 0 ≤ r) {m n : ℕ} {P Q : ℂ_[p][X]} (a : coeffNormDegreeBound r m P) (b : coeffNormDegreeBound r n Q) : coeffNormDegreeBound r (m + n) (P * Q) := by
  refine ⟨fun k => ?_, natDegree_mul_le.trans (add_le_add a.2 b.2)⟩
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun x _ => ?_
  rw [norm_mul, pow_add]
  exact mul_le_mul (a.1 _) (b.1 _) (norm_nonneg _) (by positivity)

theorem coeffNormDegreeBound_prod_pow {σ : Type} {r : ℝ} (hr : 0 ≤ r) {L : σ → ℂ_[p][X]} (a : ∀ i, coeffNormDegreeBound r 1 (L i)) (I : σ → ℕ) (S : Finset σ) :
    coeffNormDegreeBound r (∑ i ∈ S, I i) (∏ i ∈ S, L i ^ I i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact coeffNormDegreeBound_one r
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    refine coeffNormDegreeBound_mul hr ?_ ih
    induction I i with
    | zero => exact coeffNormDegreeBound_one r
    | succ m ih => rw [pow_succ]; exact coeffNormDegreeBound_mul hr ih (a i)

theorem polydiscEval_add_eq_zero_of_vanishing_near {σ : Type} [Finite σ] {f : PS p σ} (hf : ConvergesOnOpenPolydisc₄ f) {t d : σ → ℂ_[p]} (ht : ∀ i, ‖t i‖ < 1) (hd : ∀ i, ‖d i‖ < 1)
    {ε : ℝ} (hε : 0 < ε) (h : ∀ s : σ → ℂ_[p], (∀ i, ‖s i - t i‖ ≤ ε ∧ ‖s i‖ < 1) → polydiscEval₂ f s = 0) :
    (∀ k, HasSum (fun I => f I * (∏ i ∈ I.support, (C (d i) * X + C (t i)) ^ I i).coeff k) 0) ∧ polydiscEval₂ f (d + t) = 0 := by
  obtain ⟨r, r0, r1, hr⟩ := exists_radius_lt_one_of_finite (fun i => max ‖t i‖ ‖d i‖) fun i => max_lt (ht i) (hd i)
  obtain ⟨M, hM⟩ := hf ((r + 1) / 2) (by linarith) (by linarith)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans ((hM 0).trans (by simp))
  have e : ∀ (x : ℂ_[p]) (I : σ →₀ ℕ), (C (f I) * ∏ i ∈ I.support, (C (d i) * X + C (t i)) ^ I i).eval x =
      f I * monomialValue₂ (fun i => d i * x + t i) I := fun x I => by simp [monomialValue₂, Finsupp.prod, eval_prod]
  have := hasSum_coeff_zero_of_hasSum_eval_zero (fun I => C (f I) * ∏ i ∈ I.support, (C (d i) * X + C (t i)) ^ I i) (q := ((r + 1) / 2)⁻¹ * r) hM0
    (by positivity) (by rw [inv_mul_lt_one₀ (by linarith)]; linarith) hε (fun I => ?_) fun x a b => ?_
  · simp only [coeff_C_mul, e, mul_one] at this
    exact ⟨this.1, this.2.tsum_eq⟩
  · have := coeffNormDegreeBound_prod_pow r0.le (L := fun i => C (d i) * X + C (t i)) (fun i => ⟨fun k => ?_, natDegree_linear_le⟩) I I.support
    · refine ⟨fun k => ?_, (natDegree_C_mul_le _ _).trans this.2⟩
      rw [coeff_C_mul, norm_mul, mul_pow, ← mul_assoc]
      exact mul_le_mul (hM I) (this.1 k) (norm_nonneg _) (by positivity)
    · have := max_lt_iff.1 (hr i)
      rcases k with _ | _ | k <;> simp [coeff_X, coeff_C, this.1.le, this.2.le, r0.le]
  · have hs : ∀ i, ‖d i * x + t i - t i‖ ≤ ε ∧ ‖d i * x + t i‖ < 1 := fun i => by
      rw [add_sub_cancel_right]
      refine ⟨?_, (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ (ht i))⟩ <;> rw [norm_mul]
      · exact (mul_le_of_le_one_left (norm_nonneg _) (hd i).le).trans a
      · exact (mul_le_of_le_one_right (norm_nonneg _) b).trans_lt (hd i)
    simp only [e]
    exact h _ hs ▸ hasSum_polydiscEval hf fun i => (hs i).2

theorem eq_zero_of_polydiscEval_eq_zero_near {σ : Type} [Finite σ] {f : PS p σ} (hf : ConvergesOnOpenPolydisc₄ f) {t : σ → ℂ_[p]} (ht : ∀ i, ‖t i‖ < 1)
    {ε : ℝ} (hε : 0 < ε) (h : ∀ s : σ → ℂ_[p], (∀ i, ‖s i - t i‖ ≤ ε ∧ ‖s i‖ < 1) → polydiscEval₂ f s = 0) : f = 0 := by
  classical
  have h1 : ∀ s : σ → ℂ_[p], (∀ i, ‖s i‖ < 1) → polydiscEval₂ f s = 0 := fun s hs => by
    have := (polydiscEval_add_eq_zero_of_vanishing_near hf ht (d := s - t) (fun i => ?_) hε h).2
    · rwa [sub_add_cancel] at this
    · rw [Pi.sub_apply, sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hs i) (by rw [norm_neg]; exact ht i))
  funext J
  let S := (Finsupp.finite_of_degree_eq (σ := σ) J.degree).toFinset
  have h2 : (∑ I ∈ S, MvPolynomial.monomial I (f I)) = 0 := by
    refine MvPolynomial.funext_set (fun _ => Metric.ball 0 1) (fun _ => infinite_of_mem_nhds 0 (Metric.ball_mem_nhds 0 one_pos))
      fun s hs => ?_
    have := (polydiscEval_add_eq_zero_of_vanishing_near hf (t := 0) (d := s) (by simp) (fun i => by simpa using hs i trivial) one_pos
      fun s hs => h1 s fun i => (hs i).2).1 J.degree
    simp only [Pi.zero_apply, map_zero, add_zero, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← C_pow,
      ← map_prod, coeff_C_mul_X_pow, ← finsupp_degree_eq_sum_support] at this
    rw [map_zero, map_sum, this.unique (hasSum_sum_of_ne_finset_zero (s := S) fun I hI => ?_)]
    · refine Finset.sum_congr rfl fun I hI => ?_
      rw [if_pos (by simpa [S, eq_comm] using hI), MvPolynomial.eval_monomial]; rfl
    · rw [if_neg (by simpa [S, eq_comm] using hI), mul_zero]
  have := congrArg (MvPolynomial.coeff J) h2
  rw [CompatibilityTheory.MvPolynomial.coeff_sum, Finset.sum_eq_single_of_mem J (by simp [S])
    fun I _ hI => by rw [CompatibilityTheory.MvPolynomial.coeff_monomial, if_neg hI], CompatibilityTheory.MvPolynomial.coeff_monomial, if_pos rfl] at this
  exact this

end ProPGrothendieck.SurfaceGroupOuterActions.B
