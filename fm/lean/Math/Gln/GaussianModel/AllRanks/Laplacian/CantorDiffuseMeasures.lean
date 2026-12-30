import Gln.GaussianModel.AllRanks.Laplacian.HarnackErrorEstimate

noncomputable section
namespace Grand.Laplace
open Set Filter Topology Pointwise Space CappedLatticeSystems Stage

theorem sum_div_sqrt_le {ι : Type} [Fintype ι] {m : ι → ℝ} (p : ∀ i, 0 < m i) (α : ι → ℝ) (s : Finset ι) :
    ∑ i ∈ s, m i / √(∑ j with α i ≤ α j, m j) ≤ 2 * √(∑ i ∈ s, m i) := by
  classical
  induction s using Finset.induction_on_min_value α with
  | empty => simp
  | insert a s n l ih => ?_
  have s0 : 0 ≤ ∑ i ∈ s, m i := s.sum_nonneg fun i _ => (p i).le
  have t0 := add_pos_of_pos_of_nonneg (p a) s0
  have : m a / √(∑ j with α a ≤ α j, m j) ≤ m a / √(m a + ∑ i ∈ s, m i) := by
    refine div_le_div_of_nonneg_left (p a).le (by positivity) (Real.sqrt_le_sqrt ?_)
    rw [← s.sum_insert n]
    exact Finset.sum_le_sum_of_subset_of_nonneg (by simpa [Finset.subset_iff]) fun i _ _ => (p i).le
  have k : m a / √(m a + ∑ i ∈ s, m i) ≤ 2 * √(m a + ∑ i ∈ s, m i) - 2 * √(∑ i ∈ s, m i) :=
    (div_le_iff₀ (by positivity)).2 (by linarith [Real.sq_sqrt s0, Real.sq_sqrt t0.le, sq_nonneg (√(m a + ∑ i ∈ s, m i) - √(∑ i ∈ s, m i))])
  rw [s.sum_insert n, s.sum_insert n]; linarith

@[simps] def Stage.torRep (Ω : Stage) : Ω.Rep Ω.V :=
  ⟨fun u => Ω.T (Ω.tor u), by simp [T_add], fun _ => mean_T trivial, by fun_prop, fun n => (tendsto_tor.eventually_mem n).mono fun _ => mean_T⟩

theorem Stage.Weil.exists_levels {Ω : Stage} {K ε} (w : Ω.Weil K ε) {ι : Type} [Fintype ι] {m α : ι → ℝ} {b : ι → Ω.A} {g : Ω.X → ℝ} {k M}
    (p : ∀ i, 0 < m i) (o : ∑ i, m i = 1) (l : ∀ x, ∑ i, m i * w.w (b i) k x ^ 2 ≤ M) (t : ∀ i, 1 ≤ (w.w (b i) k).trap {x | α i ≤ g x}) :
    ∃ u : ι → Ω.W.Weight, ∑ i, m i * ‖(u i).fn‖ ≤ 2 * √M ∧ ∀ i, (u i).sys = w.sys ∧ 1 ≤ (u i).trap {x | α i ≤ g x} := by
  have H := sum_div_sqrt_le p α .univ
  lift m to ι → NNReal using fun i => (p i).le
  let θ (i) := ∑ j with α i ≤ α j, m j
  have q (i) : 0 < θ i := Finset.sum_pos (fun j _ => p j) ⟨i, by simp⟩
  refine ⟨fun i => (θ i)⁻¹ • ∑ j with α i ≤ α j, m j • w.w (b j) k, ?_, fun i => ⟨?_, ?_⟩⟩
  · rw [o, Real.sqrt_one, mul_one] at H
    refine le_trans ?_ (mul_le_mul_of_nonneg_right H M.sqrt_nonneg)
    simp only [Finset.sum_mul, div_mul_eq_mul_div, mul_div_assoc, ← NNReal.coe_sum]
    gcongr with i
    refine ContinuousMap.norm_le_of_abs fun x => ?_
    have : (∑ j with α i ≤ α j, m j * w.w (b j) k x) ^ 2 ≤ θ i * M := by
      refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (f := fun j => (m j : ℝ)) (g := fun j => m j * w.w (b j) k x ^ 2) (by simp)
        (fun _ _ => by positivity) fun _ _ => le_of_eq (by ring)).trans ?_
      rw [← NNReal.coe_sum]; gcongr; exact (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity).trans (l x)
    rw [← Real.sqrt_div' _ (θ i).coe_nonneg]
    refine Real.abs_le_sqrt ?_
    simp only [Weight.smul_fn, Weight.sum_fn, ContinuousMap.smul_apply, ContinuousMap.sum_apply, smul_eq_mul, mul_pow, NNReal.coe_inv]
    have q := q i
    exact (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq (by field_simp)
  · simpa [w.w_sys, ← Finset.sum_smul] using inv_smul_smul₀ (q i).ne' w.sys
  simp only [Weight.trap_smul, Weight.trap_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [NNReal.coe_inv, one_le_inv_mul₀ (by exact q i), NNReal.coe_sum]
  exact Finset.sum_le_sum fun j h => le_mul_of_one_le_right (m j).2 ((t j).trans (Weight.capturedWeight_mono _ fun x => (Finset.mem_filter.1 h).2.trans))

namespace Setting
variable {Ω : Setting} {O : Set Ω.A} {ν : Ω.Op} {C : ℝ}

theorem exists_spread (n : ¬TotallyBounded O) : ∃ t, ∀ M > 0, ∀ ε > 0, ∃ S, Ω.Mean O S ∧
    ∀ (g : C(Ω.X, ℝ)) k, (∀ x, g x ≤ M) → (∀ x, Ω.c k x ≤ t → g x ≤ 0) → ∀ x, (S • g) x ≤ ε := by
  rw [totallyBounded_iff_subset_finite_iUnion_nhds_zero] at n
  push Not at n
  obtain ⟨N, n, H⟩ := n
  obtain ⟨K, c, T⟩ := Ω.c_le_pt
  obtain ⟨F, -, l⟩ := (c.add c.neg).elim_nhds_subcover_nhdsSet (U := (· +ᵥ N)) fun a _ => by simpa
  obtain ⟨U, V, u, v, a, b, e⟩ := generalized_tube_lemma c c (isOpen_interior.preimage continuous_sub)
    fun p m => subset_interior_iff_mem_nhdsSet.2 l (sub_eq_add_neg K K ▸ sub_mem_sub m.1 m.2)
  obtain ⟨t, T⟩ := T _ (u.inter v) (subset_inter a b)
  obtain ⟨y, o, far⟩ := exists_seq_of_forall_finset_exists (· ∈ O) (fun a b => b - a ∉ ⋃ x ∈ F, x +ᵥ N) fun s _ => by
    obtain ⟨b, o, h⟩ := not_subset.1 (H _ (s.finite_toSet.add F.finite_toSet))
    refine ⟨b, o, fun a i j => h ?_⟩
    obtain ⟨x, m, z, n, e⟩ := mem_iUnion₂.1 j
    exact mem_biUnion (add_mem_add i m) ⟨z, n, by simp only [add_vadd, e]; simp⟩
  refine ⟨t, fun M p ε q => ?_⟩
  obtain ⟨n, h, n0⟩ := (((tendsto_const_div_atTop_nhds_zero_nat M).eventually_le_const q).and (eventually_ne_atTop 0)).exists
  refine ⟨∑ i ∈ .range n, (n : ℝ)⁻¹ • Ω.T (y i), convex_mean.sum_mem (by simp) (by simp [n0]) fun i _ => mean_T (o i),
    fun g k le z x => le_of_forall_pt (fun a => le_trans ?_ h) x⟩
  suffices ∑ i ∈ .range n, g (Ω.pt (y i + a)) ≤ M by simpa [Finset.sum_smul, ← Finset.mul_sum, div_eq_inv_mul, Nat.pos_of_ne_zero n0]
  have m (i) (h : 0 < g (Ω.pt (y i + a))) : y i + a ∈ U ∩ V := by_contra fun n => (z _ (T k _ n)).not_gt h
  have s (i j) (p q) : j ≤ i := not_lt.1 fun l => far i j l (by simpa using interior_subset (e (mk_mem_prod (m j q).1 (m i p).2)))
  by_cases! h : ∃ i, 0 < g (Ω.pt (y i + a))
  · obtain ⟨i, h⟩ := h
    refine (Finset.sum_le_sum (g := fun j => if j = i then M else 0) fun j _ => ?_).trans (by simp only [Finset.sum_ite_eq']; split_ifs <;> linarith)
    split_ifs with e
    exacts [le _, not_lt.1 fun k => e ((s i j h k).antisymm (s j i k h))]
  exact (Finset.sum_nonpos fun i _ => h i).trans p.le

theorem exists_chain (n : O ∈ 𝓝 0) : ∃ N : ℕ → Set Ω.A, (∀ l, N l ∈ 𝓝 0) ∧ ∀ S : ℕ → Ω.Op, (∀ l, Ω.Mean (N l) (S l)) →
    ∃ ν, Ω.Mean O ν ∧ ∀ l (g : C(Ω.X, ℝ)) r, (∀ x, (S l • g) x ≤ r) → ∀ x, (ν • g) x ≤ r := by
  obtain ⟨N, b, a⟩ := IsTopologicalAddGroup.exists_antitone_basis_nhds_zero Ω.A
  obtain ⟨s, o⟩ := b.mem_iff.1 n
  refine ⟨fun l => N (s + l + 1), fun _ => b.mem _, fun S m => ?_⟩
  have k (j l) : Ω.Mean (N (s + l)) (∏ i ∈ .range j, S (l + i)) := by
    induction j generalizing l with
    | zero => exact mean_one (mem_of_mem_nhds (b.mem _))
    | succ j ih => simpa [Finset.prod_range_succ', add_assoc, add_comm 1] using ((ih (l + 1)).mul (m l)).mono (a _)
  have k0 (j) : Ω.Mean O (∏ i ∈ .range j, S i) := by simpa using (k j 0).mono o
  have c (h : C(Ω.X, ℝ)) : CauchySeq fun j => (∏ i ∈ .range j, S i) • h := Metric.cauchySeq_iff'.2 fun ε p => by
    obtain ⟨l, e⟩ := b.mem_iff.1 (eventually_near h (half_pos p))
    refine ⟨l, fun j i => ?_⟩
    obtain ⟨j, rfl⟩ := exists_add_of_le i
    rw [dist_eq_norm, Finset.prod_range_add, mul_smul, ← smul_sub]
    exact (((k0 l).norm_le _).trans (ContinuousMap.norm_le_of_abs fun x => (k j l).abs_sub_le fun _ i => e (b.2 le_add_self i) x)).trans_lt (half_lt_self p)
  obtain ⟨ν, v, e⟩ := exists_mean (.of_forall k0) fun h => (c h).tendsto_limUnder
  refine ⟨ν, v, fun l g r h x => le_of_tendsto ((e g ▸ (c g).tendsto_limUnder).eval_const x) ((eventually_ge_atTop (l + 1)).mono fun j i => ?_)⟩
  obtain ⟨j, rfl⟩ := exists_add_of_le i
  rw [Finset.prod_range_add, Finset.prod_range_succ, mul_right_comm, mul_smul]
  exact ((k0 l).mul (k j _)).le fun _ _ => h _

theorem exists_square (big : ∀ O ∈ 𝓝 (0 : Ω.A), ¬TotallyBounded O) (n : O ∈ 𝓝 0) : ∃ ν, Ω.Mean O ν ∧ ∃ C, ∀ k x, (ν • Ω.c k ^ 2) x ≤ C := by
  obtain ⟨N, n, H⟩ := exists_chain n
  choose t T using fun l => exists_spread (big _ (n l))
  let r (l : ℕ) := t l ^ 2 + (l + 1)
  choose S m h using fun l => T l (r (l + 1)) (by positivity) (2⁻¹ ^ l) (by positivity)
  obtain ⟨ν, m, H⟩ := H S m
  refine ⟨ν, m, r 0 + 2, fun k x => ?_⟩
  have key (l) : (ν • (Ω.c k ^ 2 ⊓ .const _ (r l))) x ≤ r 0 + 2 - 2 * 2⁻¹ ^ l := by
    induction l with
    | zero => exact m.le (by simp)
    | succ l ih => ?_
    have := H l _ _ (h l (Ω.c k ^ 2 ⊓ .const _ (r (l + 1)) - Ω.c k ^ 2 ⊓ .const _ (r l)) k
      (fun x => (sub_le_self _ (le_min (sq_nonneg (Ω.c k x)) (show 0 ≤ r l by positivity))).trans (min_le_right ..))
      fun x i => sub_nonpos.2 ((min_le_left ..).trans (le_min le_rfl (le_add_of_le_of_nonneg (pow_le_pow_left₀ (Ω.c_nonneg k x) i 2) (by positivity))))) x
    rw [smul_sub, ContinuousMap.sub_apply] at this
    rw [pow_succ _ l]; linarith
  obtain ⟨l, a⟩ := exists_nat_ge ‖Ω.c k ^ 2‖
  refine (m.le_smul (fun x => le_min le_rfl ?_) x).trans ((key l).trans (by simp))
  change _ ≤ t l ^ 2 + (l + 1)
  linarith [(Ω.c k ^ 2).apply_le_norm x, sq_nonneg (t l)]

theorem good_of_square (m : Ω.Mean O ν) (l : ∀ k x, (ν • Ω.c k ^ 2) x ≤ C) : Ω.Good ν := fun ε p => by
  obtain ⟨s, q, h⟩ := exists_pos_mul_lt p C
  refine ⟨s⁻¹, fun k x => (m.le_smul (h := s • Ω.c k ^ 2) (fun x => ?_) x).trans ?_⟩
  · change max (Ω.c k x - s⁻¹) 0 ≤ s * Ω.c k x ^ 2
    refine max_le (le_of_mul_le_mul_left ?_ q) (by positivity)
    nlinarith [mul_inv_cancel₀ q.ne', sq_nonneg (s * Ω.c k x - 1 / 2)]
  rw [smul_comm, ContinuousMap.smul_apply, smul_eq_mul]; nlinarith [l k x]

theorem diffuse_of_square (m : Ω.Mean O ν) (o : Ω.Bounded O) (sq : ∀ k x, (star ν • Ω.c k ^ 2) x ≤ C) : Ω.torRep.Diffuse ν := by
  intro B b K n
  obtain ⟨w⟩ := Ω.weil n (ε := 1 / 4) (by simp)
  have bd := ((bounded_of_compact (isCompact_singleton (x := 0))).union b).add o
  obtain ⟨L, -, H⟩ := w.tame bd
  obtain ⟨j, tame⟩ := (H 0).exists
  obtain ⟨E, low⟩ := w.bounded j
  let M := 2 * E ^ 2 + 2 * L ^ 2 * (C + 1)
  refine ⟨352 * √M, fun g ω d r D osc le b mb x => ?_⟩
  have r0 : 0 ≤ r := (m.ge fun _ _ => (abs_nonneg _).trans (osc 0 (mem_of_mem_nhds n) _)).trans (le x)
  refine le_of_forall_pt (fun a => le_of_forall_pos_le_add fun ε p => ?_) x
  have δ0 : 0 < min 1 (ε / 5) := by positivity
  obtain ⟨k, trap⟩ := (w.eventually_one_le_innerMass_near bd g δ0).exists
  obtain ⟨ι, _, μ, y, pos, one, mem, ap⟩ := m.approx [Ω.pull (Ω.scale (-1)) (Ω.c k ^ 2), ω, |Ω.T b • g - g|] δ0
  simp only [List.forall_mem_cons, abs_le] at ap
  set δ := min 1 (ε / 5)
  have square (b) (i : b ∈ {0} ∪ B) (x) : ∑ i, μ i * w.w (b + y i) k x ^ 2 ≤ M := by
    have s : ∑ i, μ i * Ω.c k (-(b + y i) +ᵥ x) ^ 2 ≤ C + 1 := by
      have := (sub_le_iff_le_add'.1 (ap.1 (Ω.scale (-1) (-b +ᵥ x))).2).trans (add_le_add (sq k (-b +ᵥ x)) (min_le_left ..))
      simpa [add_vadd] using this
    refine le_trans (Finset.sum_le_sum (g := fun i => 2 * E ^ 2 * μ i + 2 * L ^ 2 * (μ i * Ω.c k (-(b + y i) +ᵥ x) ^ 2)) fun l _ => ?_)
      (by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, one, mul_one, M]; gcongr)
    have t := tame _ (add_mem_add i (mem l)) k (-(b + y l) +ᵥ x)
    rw [vadd_neg_vadd, sub_zero, max_eq_left (Ω.c_nonneg ..)] at t
    have : w.w (b + y l) k x ^ 2 ≤ (E + L * Ω.c k (-(b + y l) +ᵥ x)) ^ 2 := pow_le_pow_left₀ (w.nonneg ..) (by linarith [low (b + y l) x]) 2
    linarith [mul_le_mul_of_nonneg_left (this.trans add_sq_le) (pos l).le]
  have tr (b) (h : b ∈ {0} ∪ B) (i) : 1 ≤ (w.w (b + y i) k).trap {x | |g (a +ᵥ x) - g (Ω.pt (y i + (b + a)))| ≤ δ + ω (Ω.pt (y i + (b + a)))} :=
    (trap _ (add_mem_add h (mem i))).trans <| Weight.capturedWeight_mono _ fun x ⟨u, v, l⟩ =>
      (abs_sub_le ..).trans (add_le_add (by convert l a using 3; simp only [torRep_T, T_apply, vadd_pt]; abel_nf) (osc u v _))
  have half (b b') (h : b ∈ {0} ∪ B) (h' : b' ∈ {0} ∪ B) : ∃ e : ι → ℝ, ∑ i, μ i * e i ≤ 176 * √M * d ∧ ∀ i, 0 ≤ e i ∧
      g (Ω.pt (y i + (b + a))) - g (Ω.pt (y i + (b' + a))) ≤ e i + 2 * δ + ω (Ω.pt (y i + (b + a))) + ω (Ω.pt (y i + (b' + a))) := by
    obtain ⟨u, s, t⟩ := w.exists_levels (g := fun x => g (a +ᵥ x)) (α := fun i => g (Ω.pt (y i + (b + a))) - (δ + ω (Ω.pt (y i + (b + a)))))
      pos one (square b h) fun i => (tr b h i).trans (Weight.capturedWeight_mono _ fun x l => sub_le_of_abs_sub_le_left l.out)
    obtain ⟨v, s', t'⟩ := w.exists_levels (g := fun x => -g (a +ᵥ x)) (α := fun i => -(δ + ω (Ω.pt (y i + (b' + a))) + g (Ω.pt (y i + (b' + a)))))
      pos one (square b' h') fun i => (tr b' h' i).trans (Weight.capturedWeight_mono _ fun x l => neg_le_neg (sub_le_iff_le_add.1 (abs_le.1 l.out).2))
    have d0 := Bound.nonneg D
    refine ⟨fun i => 44 * d * (‖(v i).fn‖ + ‖(u i).fn‖), ?_, fun i => ⟨by positivity, ?_⟩⟩
    · simp only [mul_left_comm (μ _), ← Finset.mul_sum, mul_add, Finset.sum_add_distrib]; nlinarith
    have := (deg_mean D (mean_T (mem_univ a))).gap ((t' i).1.trans (t i).1.symm) (by rw [Weight.deg, (t' i).1]; linarith [w.degree_le])
      ((t' i).2.trans (Weight.capturedWeight_mono _ fun x l => le_of_neg_le_neg l.out)) (t i).2 (norm_sub_le ..)
    linarith
  obtain ⟨e, s, t⟩ := half b 0 (.inr mb) (.inl rfl)
  obtain ⟨e', s', t'⟩ := half 0 b (.inl rfl) (.inr mb)
  have : ∑ i, μ i * |Ω.T b • g - g| (y i +ᵥ Ω.pt a) ≤ ∑ i, μ i * (e i + e' i + 2 * δ + ω (y i +ᵥ Ω.pt (b + a)) + ω (y i +ᵥ Ω.pt a)) := by
    gcongr with i; exact (pos i).le
    simp only [zero_add] at t t'
    simp only [ContinuousMap.abs_apply, ContinuousMap.sub_apply, T_apply, vadd_pt, add_left_comm b, abs_le]
    constructor <;> linarith [(t i).1, (t i).2, (t' i).1, (t' i).2]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, one] at this
  linarith [(ap.2.1 (Ω.pt (b + a))).2, (ap.2.1 (Ω.pt a)).2, (ap.2.2.1 (Ω.pt a)).1, le (Ω.pt a), le (Ω.pt (b + a)), (min_le_right .. : δ ≤ ε / 5)]

end Grand.Laplace.Setting
