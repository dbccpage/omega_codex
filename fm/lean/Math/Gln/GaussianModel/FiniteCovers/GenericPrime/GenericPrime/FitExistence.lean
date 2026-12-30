import Gln.GaussianModel.FiniteCovers.GenericPrime.GenericPrime.ProbePolynomials

noncomputable section
namespace FiniteCoverTheory.Generic.Prime
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Motives MeasureTheory Set Filter Real Cost
open Integers (placesOver PrimePlace)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z}

theorem IsFit.dist_le_scales {S N} {s e a b : ℝ} {X Y} (x : IsFit P S (exp a) N s e X) (y : IsFit P S (exp b) N s e Y) (l : a ≤ b)
    (ex : ∀ ξ ∈ Icc a b, ∃ Y, IsFit P S (exp ξ) N s e Y) : dist X Y ≤ 24 * e * (b - a + 1) := by
  have z := x.1.nonneg
  have step {a b X Y} (x : IsFit P S (exp a) N s e X) (y : IsFit P S (exp b) N s e Y) (l : a ≤ b) (k : b ≤ a + 1) : dist X Y ≤ 8 * (3 * e) :=
    (x.mono (by linarith)).dist_le (y.shrink subset_rfl x.nonempty x.pos (exp_le_exp.2 l) (by
      rw [← mul_assoc]; gcongr
      · exact (weight_pos x.nonempty).le
      · exact (exp_le_exp.2 k).trans (by rw [exp_add]; nlinarith [exp_one_lt_three, exp_pos a])) (by norm_num))
  obtain ⟨n, k⟩ := exists_nat_ge (b - a - 1)
  induction n generalizing b Y with
  | zero => exact (step x y l (by push_cast at k; linarith)).trans (by nlinarith)
  | succ n ih =>
    rcases le_total b (a + 1) with c | c
    · exact (step x y l c).trans (by nlinarith)
    obtain ⟨Y', y'⟩ := ex (b - 1) ⟨by linarith, by linarith⟩
    have := ih y' (by linarith) (fun ξ m => ex ξ ⟨m.1, by linarith [m.2]⟩) (by push_cast at k; linarith)
    linarith [step y' y (by linarith) (by linarith), dist_triangle X Y' Y]

variable [Linear Z] (T : Target P)

set_option maxHeartbeats 400000 in
theorem eventually_values : ∀ᶠ K in atTop, ∀ ⦃e δ m b Box N⦄, Small K e δ m → Standard T Box N b m e → ∀ c ∈ Icc 0 (4 * b), ∃ X, ∀ ξ ≥ 1, e⁻¹ ≤ ξ + c →
    ∀ h ∈ Icc (δ / 2) δ, ∀ ⦃ι : Type⦄ ⦃k : Z → ι⦄ (I : Finset ι), Fine (ξ + 1) (51 * m) k → ↑I = range k →
      letI α (i) := (cellOf k i).indicator (stripOn T.H h ξ δ)
      ∃ (Y : ι → L.Sub Unit) (d : ι → ℝ), ∑ i ∈ I, d i ≤ h * δ / 8 ∧
        HasTotalLengthLeCost (2 * exp ξ * (h * δ)) (fun v a => ∑ i ∈ I, (rk (Y i ⊔ P.K T.w (α i)) - rk (redAt v a (Y i) ⊔ redAt v a (P.K T.w (α i))))) ∧
          ∀ i ∈ I, Y i ≤ X ∧ 0 ≤ d i ∧ (d i < mass (α i) → HasValues N T Box c ξ e (α i) X (Y i)) := by
  obtain ⟨C, pC, energy⟩ := exists_energy_strip T
  obtain ⟨p, good⟩ := P.eventually_good.exists
  filter_upwards [eventually_spread T, eventually_forall_ge_atTop.2 (eventually_remote T), eventually_ge_atTop (12000 * T.w : ℝ),
    eventually_ge_atTop (153 * C), eventually_ge_atTop (3 * log p)] with K spread remote k₁ k₂ k₃ e δ m b Box N sm st c hc
  obtain ⟨X, sp⟩ := spread sm st p ((abs_of_nonneg hc.1).trans_le hc.2)
  refine ⟨X, fun ξ one far h hh ι k I f eI => ?_⟩
  obtain rfl : I = f.1.finite.toFinset := by simpa [← Finset.coe_inj] using eI
  have w := (Nat.ofNat_le_cast (α := ℝ)).2 T.le_w
  have pe := sm.e_pos
  have pδ := sm.pos
  have big := sm.le_inv
  have ph : 0 < h := by linarith [hh.1]
  have e3 := sm.pow_le (C := 1) (i := 0) (j := 3) (by linarith)
  have δ₁ := sm.δ_le (C := 300) (i := 3) (by linarith)
  have δ₂ := sm.δ_le (i := 3) k₃
  have δ₃ := sm.mul_m_le (i := 3) k₂
  have lp := mul_nonneg pδ.le (log_natCast_nonneg p)
  have o := isOpenProfile_stripOn T.H (ξ := ξ) (ℓ := δ) ph.le
  have eμ := T.mass_stripOn (h := h) (ξ := ξ) pδ.le
  have thin : 2 * mass (stripOn T.H h ξ δ) ≤ e ^ 3 := by nlinarith [hh.2, sm.mem.2]
  have mw : mass (stripOn T.H h ξ δ) < T.w := by linarith
  have en := energy (ξ := ξ) f ph sm.mem (by rw [abs_of_pos (by linarith)]) (by linarith [sm.one_le_m]) (by linarith [sm.log_le_m, sm.one_le_m])
  have part := f.1.isPartition (stripOn T.H h ξ δ)
  obtain ⟨Y, sum, y⟩ := sp.exists_pieces o mw (fun z n => by
    by_contra n'; linarith [(stripOn_ne_zero.1 n).1.2.2, (stripOn_ne_zero.1 n').1.2.1, hc.1]) thin part en.fin
  set I := f.1.finite.toFinset
  let K' (i) := P.K T.w ((cellOf k i).indicator (stripOn T.H h ξ δ))
  have total := (part.sum_mass o.profile.integrable).trans eμ
  have ck (i) : T.w * cork (K' i) = mass ((cellOf k i).indicator (stripOn T.H h ξ δ)) := by
    rw [((P.fibred o mw).restrict (isOpen_cellOf k i)).jetCorank_eq_mass_div₂]; field_simp
  have q : 0 < exp ξ * (h * δ / 2) := by positivity
  have hK : ∑ i ∈ I, ht (K' i) ≤ (1 + 2 / 3 * e ^ 3) * (exp ξ * (h * δ / 2)) := by
    refine (Finset.sum_le_sum fun i a => ht_K_le (en.fin i a) ((mass_mono (en.fin i a).isOpen.profile o.profile
      (indicator_le_self' fun z _ => o.1 z)).trans_lt mw) fun z n => exp_le_of_strip (Ioc_subset_Icc_self sm.mem) (indicator_apply_ne_zero.1 n).2).trans ?_
    have : 1 + 2 * δ + C * (51 * m) * h ≤ 1 + 2 / 3 * e ^ 3 := by nlinarith [hh.2, mul_pos pC (one_pos.trans_le sm.one_le_m)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, total]; linarith [en.le, mul_le_mul_of_nonneg_right this q.le]
  have hX : exp (-c) * δ⁻¹ ≤ e ^ 3 * (exp ξ * (h * δ / 2)) := calc
    _ ≤ δ * (exp ξ * (δ * δ)) := by
      rw [← log_le_log_iff (by positivity) (by positivity)]
      simp (disch := positivity) only [log_mul, log_exp]
      linarith [sm.mul_log_le (C := 4) (by linarith), log_inv δ]
    _ = 4 * δ * (exp ξ * (δ / 2 * δ / 2)) := by ring
    _ ≤ _ := by gcongr; exacts [by linarith, hh.1]
  let D (i) := ht (Y i) - ht (Y i ⊓ K' i) + 2 * (ht (K' i) - (T.w - e ^ 3 - δ * log p) * exp ξ * cork (K' i))
  have pa : 0 < 20 * e ^ 3 * exp ξ := by positivity
  refine ⟨Y, fun i => D i / (20 * e ^ 3 * exp ξ), ?_, (HasTotalLengthLeCost.sum (H := fun i => ht (Y i) - ht (Y i ⊓ K' i) + ht (K' i)) fun i a => ?_).le ?_, fun i a => ?_⟩
  · have s : T.w * ∑ i ∈ I, cork (K' i) = h * δ / 2 := by simpa only [Finset.mul_sum, ck] using total
    have n := Finset.sum_nonneg fun i (_ : i ∈ I) => jetCorank_nonneg (K' i)
    have : (1 - 4 / 3 * e ^ 3) * (h * δ / 2) ≤ (T.w - e ^ 3 - δ * log p) * ∑ i ∈ I, cork (K' i) := by
      rw [← s, ← mul_assoc]; gcongr; nlinarith [pow_pos pe 3]
    rw [← Finset.sum_div, div_le_iff₀ pa, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib (f := fun i => ht (K' i)), ← Finset.mul_sum]
    linarith [mul_le_mul_of_nonneg_left this (exp_pos ξ).le]
  · have b := P.isBundle_K T.w (en.fin i a)
    exact (cost_lengthBound_sup (y i a).2.2.1 b).le (by linarith [ht_nonneg (Bdl.sup (y i a).2.2.1 b)])
  · rw [Finset.sum_add_distrib]; linarith [mul_le_mul_of_nonneg_right e3 q.le]
  obtain ⟨sub, rat, bdl, lo, hi⟩ := y i a
  have fin := en.fin i a
  have le : (cellOf k i).indicator (stripOn T.H h ξ δ) ≤ stripOn T.H h ξ δ := indicator_le_self' fun z _ => o.1 z
  have ms := mass_mono fin.isOpen.profile o.profile le
  have m₀ := mass_nonneg fin.isOpen.profile
  have far' := remote _ (big.trans far)
  have z : 0 ≤ D i := by
    have van := vanishes_mult (w := T.w) (ξ := ξ) (s := T.w - e ^ 3) good fin.isOpen (by linarith) (fun z => ((le z).trans (Cells.slab_le_thickness ph.le z)).trans hh.2)
      (fun z n => Ioo_subset_Ioo_right (by linarith [log_two_gt_d9]) (stripOn_ne_zero.1 (indicator_apply_ne_zero.1 n).2).1.2) (by linarith)
    have := loses_cell (N := fun _ => ⊤) (η := 0) (far'.nonempty (r := 1 / 3) (by norm_num)) one_pos (mul_nonneg (by linarith) (exp_pos ξ).le)
      (fun i => by linarith [(abs_lt.1 (mem_around.1 i).2).1]) (fun _ => Class.top _) bdl (P.isBundle_K _ fin) (P.on_K _ _) (P.const_mult _ _ _) (P.on_mult _ _ _)
      (isCompl_mult fin.isOpen (by linarith) p) (van.mono (sub.trans sp.le_mult) le_rfl) (van.mono (P.mult_anti _ _ (by linarith)) le_rfl)
      fun _ _ => .of_forall fun _ => (excess_eq_zero₂.2 (by simp)).le
    simpa only [zero_add, le_div_iff₀ this.size_pos, zero_mul] using this.nonneg
  refine ⟨sub, by positivity, fun lt => hasValues st ⟨hc.1, by linarith [hc.2, st.le.1]⟩ far' one sp good (by linarith) pe
    (by simpa using sm.pow_le (C := 12) (i := 0) (j := 1) (by linarith)) (by linarith) (by linarith) fin ⟨lt_of_le_of_lt (by positivity) lt, by linarith⟩ pδ
    (le.trans fun z => by rw [stripOn_apply, stripOn_apply]; split; exacts [hh.2, le_rfl]) sub rat bdl lo hi (((div_lt_iff₀ pa).1 lt).le.trans ?_)⟩
  have := mul_le_mul_of_nonneg_right (sm.pow_le (i := 2) (j := 3) k₁) (mul_nonneg (jetCorank_nonneg (K' i)) (exp_pos ξ).le)
  rw [← ck]; linarith

theorem eventually_exists_isFit : ∀ᶠ K in atTop, ∀ ⦃e δ m b Box N⦄, Small K e δ m → Standard T Box N b m e → ∀ c ∈ Icc e⁻¹ (3 * b), ∀ r ∈ Icc (1 / 50 : ℝ) (33 / 100),
    ∀ ξ ∈ Icc 0 (b - 2), ξ + 1 ≤ c → ∃ Y, IsFit P (around c r) (exp ξ) (fun ω => Box (primeOf T ω)) (rk (Box 1)) (3 * e) Y := by
  filter_upwards [eventually_values T] with K values e δ m b Box N sm st c hc r hr ξ hξ le
  have pδ := sm.pos
  obtain ⟨ι, k, f, gates⟩ := st.exists_gates st.fine (by linarith [hξ.1, hξ.2])
  obtain ⟨X, x⟩ := values sm st (c - (ξ + 1)) ⟨by linarith, by linarith [hξ.1, hξ.2, hc.2]⟩
  obtain ⟨Y, d, sum, -, y⟩ := x (ξ + 1) (by linarith [hξ.1]) (by linarith [hc.1]) δ ⟨by linarith, le_rfl⟩ f.1.finite.toFinset
    (f.mono (by linarith [hξ.2]) (by linarith [st.le.2])) (by simp)
  obtain ⟨i, a, lt⟩ := Finset.exists_lt_of_sum_lt (sum.trans_lt (lt_of_lt_of_eq (by rw [T.mass_stripOn pδ.le]; nlinarith)
    ((f.1.isPartition (stripOn T.H δ (ξ + 1) δ)).sum_mass (isOpenProfile_stripOn _ pδ.le).profile.integrable).symm))
  obtain ⟨τ, t, near⟩ := gates 1 ⟨one_mem _, by simp; linarith [hξ.1, hξ.2]⟩ ⟨1, by simpa using T.real 0⟩ i
  obtain ⟨A, fit, -⟩ := (y i a).2.2 lt r hr τ t 1 fun z n y hy py g eq => by
    obtain ⟨cell, n⟩ := indicator_apply_ne_zero.1 n
    obtain ⟨hz, pz⟩ := (stripOn_ne_zero.1 n).1
    have := abs_le.1 py
    refine near z ⟨hz, ?_⟩ (eq_of_mem_cellOf cell) y hy ?_ g (by simpa using eq) <;> rw [abs_le] <;> constructor <;>
      linarith [pz.1, pz.2, hξ.1, hξ.2, hc.2, sm.mem.2, this.1, this.2]
  exact ⟨A, by simpa using fit⟩

end FiniteCoverTheory.Generic.Prime
