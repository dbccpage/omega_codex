import Gln.GaussianModel.AllRanks.Limit.BoundedFamilies
import Mathlib.Analysis.PSeries

namespace Grand.Limit

open Filter Topology

variable {ι κ J J' E : Type*} [SeminormedAddCommGroup E] {R : ι → ℝ}

theorem exists_negligible {Q : ι → ℝ → Prop} (mono : ∀ i a b, a ≤ b → Q i a → Q i b) (h : ∀ K : ℕ, ∃ M, ∀ i, Q i (M / big (R i) ^ K)) :
    ∃ ε : ι → ℝ, Negligible R ε ∧ (∀ i, 0 < ε i) ∧ ∀ i, Q i (ε i) := by
  choose M hM using h
  have pos (i K) : 0 ≤ |M K| / big (R i) ^ K := div_nonneg (abs_nonneg _) (pow_pos (big_pos _) K).le
  have a : Negligible R fun i => ⨅ K, |M K| / big (R i) ^ K := fun K => ⟨|M K|, fun i => by
    rw [Real.norm_of_nonneg (le_ciInf (pos i)), ← le_div_iff₀' (pow_pos (big_pos _) K)]
    exact ciInf_le ⟨0, Set.forall_mem_range.2 (pos i)⟩ K⟩
  have b := negligible_exp_neg (R := R) (T := fun i => big (R i)) ⟨1, fun i => by simpa using abs_le_big _⟩ (fun _ => (big_pos _).le) one_pos
  refine ⟨_, a.add b, fun i => add_pos_of_nonneg_of_pos (le_ciInf (pos i)) (Real.exp_pos _), fun i => ?_⟩
  obtain ⟨K, hK⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ K, |M K| / big (R i) ^ K) (Real.exp_pos (-(1 * big (R i)))))
  exact mono _ _ _ ((div_le_div_of_nonneg_right (le_abs_self _) (pow_pos (big_pos _) K).le).trans hK.le) (hM K i)

theorem Negligible.exists_uniform (e : κ → ι) {f : κ → E} (h : Negligible (fun k => R (e k)) f) :
    ∃ ε : ι → ℝ, Negligible R ε ∧ (∀ i, 0 < ε i) ∧ ∀ k, ‖f k‖ ≤ ε (e k) := by
  obtain ⟨ε, a, b, c⟩ := exists_negligible (R := R) (Q := fun i ε => ∀ k, e k = i → ‖f k‖ ≤ ε) (fun _ _ _ l h k hk => (h k hk).trans l)
    fun K => (h K).imp fun M hM i k hk => hk ▸ (le_div_iff₀' (pow_pos (big_pos _) K)).2 (hM k)
  exact ⟨ε, a, b, fun k => c _ k rfl⟩

theorem Bounded.exists_uniform (e : κ → ι) {f : κ → E} (h : Bounded (fun k => R (e k)) f) :
    ∃ M : ι → ℝ, Bounded R M ∧ (∀ i, 1 ≤ M i) ∧ ∀ k, ‖f k‖ ≤ M (e k) :=
  let ⟨C, hC⟩ := h; ⟨_, Bounded.self.big.pow C, fun _ => one_le_pow₀ (one_le_big _), hC⟩

theorem Negligible.exists_scale {f : ι → E} (h : Negligible R f) {ε : ℝ} (hε : 0 < ε) : ∃ T, ∀ i, T ≤ big (R i) → ‖f i‖ ≤ ε := by
  obtain ⟨M, hM⟩ := h 1
  refine ⟨M / ε, fun i hi => le_of_mul_le_mul_left ?_ (big_pos (R i))⟩
  simpa using (hM i).trans ((div_le_iff₀ hε).1 hi)

theorem Negligible.tendsto {f : ι → E} (h : Negligible R f) {l : Filter ι} (hR : Tendsto R l atTop) : Tendsto f l (𝓝 0) :=
  Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun _ hε =>
    let ⟨T, hT⟩ := h.exists_scale hε; (hR.eventually_ge_atTop T).mono fun i hi => mem_closedBall_zero_iff.2 (hT i (hi.trans (le_big _)))

theorem Negligible.eq_zero {F : Type*} [NormedAddCommGroup F] {x : F} (h : Negligible R fun _ => x) (hR : ∀ T, ∃ i, T ≤ R i) : x = 0 :=
  norm_le_zero_iff.1 <| le_of_forall_gt_imp_ge_of_dense fun _ hε =>
    let ⟨T, hT⟩ := h.exists_scale hε; let ⟨i, hi⟩ := hR T; hT i (hi.trans (le_big _))

theorem Bounded.negligible_of_large {f : ι → E} (hf : Bounded R f) (h : ∀ K : ℕ, ∃ M T, ∀ i, T ≤ big (R i) → big (R i) ^ K * ‖f i‖ ≤ M) :
    Negligible R f := fun K => by
  obtain ⟨M, T, hM⟩ := h K
  obtain ⟨C, hC⟩ := ((Bounded.self.big.pow K).mul hf.norm).exists_le
  exact ⟨Max.max M (T ^ C), fun i => (le_total T (big (R i))).elim (fun hi => le_max_of_le_left (hM i hi))
    fun hi => le_max_of_le_right ((hC i).trans (pow_le_pow_left₀ (big_pos _).le hi C))⟩

theorem exists_order {X : Type*} (g : ℕ → X → ℝ) (mono : ∀ x, Monotone fun r => g r x) (f : ι → X → E)
    (h : ∀ (e : ℕ → ι) (x : ℕ → X), (∀ r, ∃ M, ∀ m, g r (x m) ≤ M) → Bounded (fun m => R (e m)) fun m => f (e m) (x m)) :
    ∃ r : ℕ, ∀ i x, g r x ≤ 1 → ‖f i x‖ ≤ big (R i) ^ r := by
  by_contra! H
  choose e x hx lt using H
  obtain ⟨C, hC⟩ := h e x fun r => by
    obtain ⟨M, hM⟩ := Finite.exists_le fun m : Fin r => g r (x m)
    exact ⟨max M 1, fun m => (lt_or_ge m r).elim (fun l => le_max_of_le_left (hM ⟨m, l⟩)) fun l => le_max_of_le_right ((mono _ l).trans (hx m))⟩
  exact (lt C).not_ge (hC C)

section Many
variable {A : ι → Type*} {s : ∀ i, Finset (A i)} {f : ∀ i, A i → E}

private theorem norm_sum_le_mul {M : ι → ℝ} (h : ∀ x : Σ i, s i, ‖f x.1 x.2‖ ≤ M x.1) (i : ι) :
    ‖∑ a ∈ s i, f i a‖ ≤ ‖M i‖ * ‖((s i).card : ℝ)‖ :=
  (norm_sum_le_of_le _ fun a ha => (h ⟨i, a, ha⟩).trans (le_abs_self (M i))).trans (by simp [mul_comm])

theorem Bounded.sum_finset (hs : Bounded R fun i => ((s i).card : ℝ)) (h : Bounded (fun x : Σ i, s i => R x.1) fun x => f x.1 x.2) :
    Bounded R fun i => ∑ a ∈ s i, f i a := let ⟨_, a, _, c⟩ := h.exists_uniform Sigma.fst; a.of_le_mul hs (norm_sum_le_mul c)

theorem Negligible.sum_finset (hs : Bounded R fun i => ((s i).card : ℝ)) (h : Negligible (fun x : Σ i, s i => R x.1) fun x => f x.1 x.2) :
    Negligible R fun i => ∑ a ∈ s i, f i a := let ⟨_, a, _, c⟩ := h.exists_uniform Sigma.fst; a.of_le_mul hs (norm_sum_le_mul c)

variable [∀ i, Fintype (A i)]

theorem Bounded.sum_many (hs : Bounded R fun i => (Fintype.card (A i) : ℝ)) (h : Bounded (fun x : Σ i, A i => R x.1) fun x => f x.1 x.2) :
    Bounded R fun i => ∑ a, f i a := .sum_finset hs (h.comp fun x : Σ i, (Finset.univ : Finset (A i)) => ⟨x.1, x.2⟩)

theorem Negligible.sum_many (hs : Bounded R fun i => (Fintype.card (A i) : ℝ)) (h : Negligible (fun x : Σ i, A i => R x.1) fun x => f x.1 x.2) :
    Negligible R fun i => ∑ a, f i a := .sum_finset hs (h.comp fun x : Σ i, (Finset.univ : Finset (A i)) => ⟨x.1, x.2⟩)

end Many

def Counted (S : J → ℝ) : Prop := ∃ C : ℕ, Summable fun j => (big (S j) ^ C)⁻¹

variable {S T : J → ℝ} {S' : J' → ℝ}

theorem inv_big_pow_pos (r : ℝ) (C : ℕ) : 0 < (big r ^ C)⁻¹ := inv_pos.2 (pow_pos (big_pos r) C)

theorem Counted.countable (h : Counted S) : Countable J :=
  let ⟨C, hC⟩ := h; Set.countable_univ_iff.1 (hC.countable_support.mono fun _ _ => (inv_big_pow_pos _ C).ne')

theorem Counted.of_finite [Finite J] : Counted S := ⟨0, .of_finite⟩

theorem Counted.of_summable {w : J → ℝ} (pos : ∀ j, 0 < w j) (hw : Summable fun j => (w j)⁻¹) (h : Bounded S w) : Counted S :=
  let ⟨C, hC⟩ := h.exists_le; ⟨C, hw.of_nonneg_of_le (fun _ => (inv_big_pow_pos _ C).le) fun j => inv_anti₀ (pos j) (hC j)⟩

theorem Counted.mono (h : Counted S) (hT : Bounded T S) : Counted T := let ⟨C, hC⟩ := h; .of_summable (fun _ => pow_pos (big_pos _) C) hC (hT.big.pow C)

theorem Counted.comp (h : Counted S) {e : J' → J} (he : e.Injective) : Counted fun j => S (e j) := let ⟨C, hC⟩ := h; ⟨C, hC.comp_injective he⟩

theorem counted_nat : Counted fun j : ℕ => (j : ℝ) :=
  .of_summable (w := fun j : ℕ => ((j : ℝ) + 1) ^ 2) (fun _ => by positivity)
    (by simpa using (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)) (by bounded)

theorem Counted.prod {T : J × J' → ℝ} (h : Counted S) (h' : Counted S') (b : Bounded T fun j => S j.1) (b' : Bounded T fun j => S' j.2) :
    Counted T := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨C', hC'⟩ := h'
  refine .of_summable (w := fun j => big (S j.1) ^ C * big (S' j.2) ^ C') (fun _ => mul_pos (pow_pos (big_pos _) _) (pow_pos (big_pos _) _)) ?_ (by bounded)
  simpa only [mul_inv] using hC.mul_of_nonneg hC' (fun _ => (inv_big_pow_pos _ _).le) fun _ => (inv_big_pow_pos _ _).le

theorem Counted.of_card (M : ℝ) (C : ℕ) (h : ∀ T : ℝ, 2 ≤ T → ∀ s : Finset J, (∀ j ∈ s, |S j| ≤ T) → s.card ≤ M * T ^ C) : Counted S := by
  classical
  obtain ⟨c, hc⟩ := counted_nat
  have M0 : 0 ≤ M := by simpa using h 2 le_rfl ∅
  refine Counted.mono (S := fun j => (⌈|S j|⌉₊ : ℝ)) ⟨C + c, ?_⟩ (by bounded)
  refine summable_of_sum_le (c := ∑' m : ℕ, M * (big m ^ c)⁻¹) (fun _ => (inv_big_pow_pos _ _).le) fun s => ?_
  rw [Finset.sum_comp (fun m : ℕ => (big m ^ (C + c))⁻¹) fun j => ⌈|S j|⌉₊]
  refine (Finset.sum_le_sum fun m _ => ?_).trans ((hc.mul_left M).sum_le_tsum _ fun _ _ => mul_nonneg M0 (inv_big_pow_pos _ _).le)
  rw [nsmul_eq_mul, pow_add, mul_inv, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ((mul_inv_le_iff₀ (pow_pos (big_pos _) C)).2 (h _ (two_le_big _) _ fun j hj => ?_)) (inv_big_pow_pos _ _).le
  exact (Finset.mem_filter.1 hj).2 ▸ (Nat.le_ceil _).trans (le_big _)

theorem Counted.finite (h : Counted S) (T : ℝ) : {j | big (S j) ≤ T}.Finite := by
  obtain ⟨C, hC⟩ := h
  refine (eventually_cofinite.1 (hC.tendsto_cofinite_zero.eventually_lt_const (inv_big_pow_pos T C))).subset fun j hj => ?_
  exact (inv_anti₀ (pow_pos (big_pos _) C) (pow_le_pow_left₀ (big_pos _).le (le_trans hj (le_big T)) C)).not_gt

theorem Counted.bounded_card (h : Counted S) {s : ι → Finset J} (hs : Bounded (fun x : Σ i, s i => R x.1) fun x => S x.2) :
    Bounded R fun i => ((s i).card : ℝ) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨M, a, b, c⟩ := (hs.big.pow C).exists_uniform Sigma.fst
  refine (a.mul (.const (∑' j, (big (S j) ^ C)⁻¹))).of_nonneg (fun _ => Nat.cast_nonneg _) fun i => ?_
  rw [← tsum_mul_left, Finset.cast_card]
  refine (Finset.sum_le_sum fun j hj => ?_).trans ((hC.mul_left _).sum_le_tsum _ fun _ _ => mul_nonneg (by linarith [b i]) (inv_big_pow_pos _ _).le)
  exact (one_le_div (pow_pos (big_pos _) C)).2 ((le_abs_self _).trans (c ⟨i, j, hj⟩))

theorem Negligible.summable_norm {f : J → E} (hf : Negligible S f) (h : Counted S) : Summable fun j => ‖f j‖ :=
  let ⟨C, hC⟩ := h; let ⟨M, hM⟩ := hf C
  (hC.mul_left M).of_nonneg_of_le (fun _ => norm_nonneg _) fun j => (le_div_iff₀' (pow_pos (big_pos _) C)).2 (hM j)

theorem Negligible.summable [CompleteSpace E] {f : J → E} (hf : Negligible S f) (h : Counted S) : Summable f := (hf.summable_norm h).of_norm

private theorem norm_tsum_le_mul {f : J → E} {C : ℕ} {M : ℝ} (hC : Summable fun j => (big (S j) ^ C)⁻¹) (h : ∀ j, ‖big (S j) ^ C * ‖f j‖‖ ≤ M) :
    ‖∑' j, f j‖ ≤ M * ∑' j, (big (S j) ^ C)⁻¹ :=
  tsum_of_norm_bounded (hC.hasSum.mul_left M) fun j => (le_div_iff₀' (pow_pos (big_pos _) C)).2 ((le_abs_self _).trans (h j))

theorem Bounded.tsum {f : ι → J → E} (h : Counted S) (hf : ∀ K : ℕ, Bounded (fun x : ι × J => R x.1) fun x => big (S x.2) ^ K * ‖f x.1 x.2‖) :
    Bounded R fun i => ∑' j, f i j :=
  let ⟨C, hC⟩ := h; let ⟨_, a, _, c⟩ := (hf C).exists_uniform Prod.fst; (a.mul (.const _)).of_le fun i => norm_tsum_le_mul hC fun j => c (i, j)

theorem Negligible.tsum {f : ι → J → E} {T : ι × J → ℝ} (h : Counted S) (hf : Negligible T fun x => f x.1 x.2) (hR : Bounded T fun x => R x.1)
    (hS : Bounded T fun x => S x.2) : Negligible R fun i => ∑' j, f i j :=
  let ⟨C, hC⟩ := h; let ⟨_, a, _, c⟩ := (((hS.big.pow C).mul_negligible hf.norm).trans hR).exists_uniform Prod.fst
  (a.mul_bounded (.const _)).of_le fun i => norm_tsum_le_mul hC fun j => c (i, j)

end Grand.Limit
