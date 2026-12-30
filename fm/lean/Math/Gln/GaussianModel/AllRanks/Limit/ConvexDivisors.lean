import Gln.GaussianModel.AllRanks.Limit.Defs

namespace Grand.Limit

open Filter Topology

variable {P : Type} [Divisors P] {T V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W] {M M' c : ℝ}

section Size
variable {u v : P → V}

theorem SizeLE.mono (h : SizeLE u M) (hM : M ≤ M') : SizeLE u M' := fun p => (h p).trans (mul_le_mul_of_nonneg_right hM (majorant_pos p).le)
theorem SizeLE.nonneg (h : SizeLE u M) : 0 ≤ M :=
  let ⟨p⟩ := Divisors.nonempty P; nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h p)) (majorant_pos p)
theorem SizeLE.of_le {w : P → W} (h : SizeLE u M) (hw : ∀ p, ‖w p‖ ≤ ‖u p‖) : SizeLE w M := fun p => (hw p).trans (h p)
theorem SizeLE.congr (h : SizeLE u M) (e : ∀ p, u p = v p) : SizeLE v M := funext e ▸ h
theorem SizeLE.zero (h : 0 ≤ M) : SizeLE (fun _ : P => (0 : V)) M := fun p => by simpa using mul_nonneg h (majorant_pos p).le
theorem SizeLE.neg (h : SizeLE u M) : SizeLE (fun p => -u p) M := h.of_le fun _ => (norm_neg _).le
theorem SizeLE.add (h : SizeLE u M) (h' : SizeLE v M') : SizeLE (fun p => u p + v p) (M + M') := fun p =>
  (norm_add_le _ _).trans (by linarith [h p, h' p])
theorem SizeLE.sub (h : SizeLE u M) (h' : SizeLE v M') : SizeLE (fun p => u p - v p) (M + M') := by simpa only [sub_eq_add_neg] using h.add h'.neg
theorem SizeLE.symm (h : SizeLE (fun p => u p - v p) M) : SizeLE (fun p => v p - u p) M := by simpa using h.neg
theorem SizeLE.triangle {w : P → V} (h : SizeLE (fun p => u p - v p) M) (h' : SizeLE (fun p => v p - w p) M') :
    SizeLE (fun p => u p - w p) (M + M') := by simpa using h.add h'
theorem SizeLE.sum {s : Finset T} {u : T → P → V} {M : T → ℝ} (h : ∀ t ∈ s, SizeLE (u t) (M t)) :
    SizeLE (fun p => ∑ t ∈ s, u t p) (∑ t ∈ s, M t) := fun p => by
  rw [Finset.sum_mul]; exact norm_sum_le_of_le _ fun t ht => h t ht p
theorem SizeLE.mul_left {K : Type*} [NormedRing K] {u : P → K} (h : SizeLE u M) (c : K) : SizeLE (fun p => c * u p) (‖c‖ * M) := fun p =>
  (norm_mul_le _ _).trans (by rw [mul_assoc]; gcongr; exact h p)
theorem SizeLE.summable [CompleteSpace V] {u : T → P → V} {M : T → ℝ} (h : ∀ t, SizeLE (u t) (M t)) (hM : Summable M) (p : P) :
    Summable fun t => u t p := (hM.mul_right (majorant p)).of_norm_bounded fun t => h t p
theorem SizeLE.tsum {u : T → P → V} {M : T → ℝ} (h : ∀ t, SizeLE (u t) (M t)) (hM : Summable M) :
    SizeLE (fun p => ∑' t, u t p) (∑' t, M t) := fun p => tsum_of_norm_bounded (hM.hasSum.mul_right _) fun t => h t p

end Size

variable {u v w H H' : P → ℝ}

theorem SizeLE.abs_le (h : SizeLE u M) (p : P) : |u p| ≤ M * majorant p := h p
theorem SizeLE.le (h : SizeLE u M) (p : P) : u p ≤ M * majorant p := (le_abs_self _).trans (h p)
theorem SizeLE.neg_le (h : SizeLE u M) (p : P) : -(M * majorant p) ≤ u p := neg_le_of_abs_le (h p)
theorem sizeLE_majorant : SizeLE (majorant : P → ℝ) 1 := fun p => by simp [abs_of_pos (majorant_pos p)]
theorem SizeLE.const_mul (h : SizeLE u M) (hc : 0 ≤ c) : SizeLE (fun p => c * u p) (c * M) := by simpa [abs_of_nonneg hc] using h.mul_left c
theorem SizeLE.max (h : SizeLE u M) (h' : SizeLE v M) : SizeLE (fun p => max (u p) (v p)) M := fun p =>
  abs_max_le_max_abs_abs.trans (max_le (h p) (h' p))
theorem SizeLE.min (h : SizeLE u M) (h' : SizeLE v M) : SizeLE (fun p => min (u p) (v p)) M := fun p =>
  abs_min_le_max_abs_abs.trans (max_le (h p) (h' p))

theorem IsConvex.congr (h : IsConvex u) (e : ∀ p, u p = v p) : IsConvex v := funext e ▸ h
theorem IsConvex.of_unit (h : u ∈ units P) : IsConvex u := Divisors.unit_mem h
@[fun_prop] theorem isConvex_majorant : IsConvex (majorant : P → ℝ) := Divisors.majorant_mem
@[fun_prop] theorem IsConvex.zero : IsConvex fun _ : P => (0 : ℝ) := .of_unit (zero_mem _)
theorem IsConvex.exists_size (h : IsConvex u) : ∃ M, SizeLE u M := Divisors.exists_le h
@[fun_prop] theorem IsConvex.add (h : IsConvex u) (h' : IsConvex v) : IsConvex fun p => u p + v p := Divisors.add_mem h h'
@[fun_prop] theorem IsConvex.const_mul (h : IsConvex u) (hc : 0 ≤ c) : IsConvex fun p => c * u p := Divisors.smul_mem hc h
@[fun_prop] theorem IsConvex.max (h : IsConvex u) (h' : IsConvex v) : IsConvex fun p => max (u p) (v p) := Divisors.sup_mem h h'
@[fun_prop] theorem IsConvex.mul_const (h : IsConvex u) (hc : 0 ≤ c) : IsConvex fun p => u p * c := (h.const_mul hc).congr fun _ => mul_comm _ _
@[fun_prop] theorem IsConvex.div_const (h : IsConvex u) (hc : 0 ≤ c) : IsConvex fun p => u p / c := h.mul_const (inv_nonneg.2 hc)
theorem IsConvex.sub_unit (h : IsConvex u) (hv : v ∈ units P) : IsConvex fun p => u p - v p := h.add (.of_unit (neg_mem hv))

@[fun_prop] theorem IsConvex.sum {s : Finset T} {f : T → P → ℝ} (h : ∀ t ∈ s, IsConvex (f t)) : IsConvex fun p => ∑ t ∈ s, f t p := by
  induction s using Finset.cons_induction with
  | empty => exact .zero
  | cons k s hk ih => simpa only [Finset.sum_cons] using (h k (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem IsConvex.sup' {s : Finset T} (hs : s.Nonempty) {f : T → P → ℝ} (h : ∀ t ∈ s, IsConvex (f t)) : IsConvex fun p => s.sup' hs fun t => f t p :=
  (Finset.sup'_induction hs f (p := IsConvex) (fun _ h _ h' => h.max h') h).congr fun _ => Finset.sup'_apply ..

theorem IsConvex.of_limit (h : ∀ ε > 0, ∃ v, IsConvex v ∧ SizeLE (fun p => u p - v p) ε) : IsConvex u := Divisors.limit_mem h

theorem IsConvex.tsum {f : T → P → ℝ} {M : T → ℝ} (h : ∀ t, IsConvex (f t)) (hf : ∀ t, SizeLE (f t) (M t)) (hM : Summable M) :
    IsConvex fun p => ∑' t, f t p := .of_limit fun ε hε => by
  obtain ⟨s, hs⟩ := ((tendsto_tsum_compl_atTop_zero M).eventually_le_const hε).exists
  refine ⟨_, .sum (s := s) fun t _ => h t, ((SizeLE.tsum (fun t : {t // t ∉ s} => hf t) (hM.subtype _)).mono hs).congr fun p => ?_⟩
  rw [← (SizeLE.summable hf hM p).sum_add_tsum_subtype_compl s]; ring

theorem IsConvex.of_nets {f : T → P → ℝ} (hf : ∀ t, IsConvex (f t)) (hw : ∀ p, IsLUB (Set.range fun t => f t p) (w p))
    (h : ∀ ε > 0, ∃ s : Finset T, ∀ t p, ∃ t' ∈ s, f t p ≤ f t' p + ε * majorant p) : IsConvex w := .of_limit fun ε hε => by
  obtain ⟨s, hs⟩ := h ε hε
  obtain ⟨p₀⟩ := Divisors.nonempty P
  obtain ⟨_, t₀, -⟩ := (hw p₀).nonempty
  have ne : s.Nonempty := let ⟨t, ht, _⟩ := hs t₀ p₀; ⟨t, ht⟩
  refine ⟨_, .sup' ne fun t _ => hf t, fun p => ?_⟩
  rw [Real.norm_of_nonneg (sub_nonneg.2 (Finset.sup'_le _ _ fun t _ => (hw p).1 ⟨t, rfl⟩)), sub_le_iff_le_add']
  refine (hw p).2 (Set.forall_mem_range.2 fun t => ?_)
  obtain ⟨t', ht', e⟩ := hs t p
  linarith [Finset.le_sup' (fun t => f t p) ht']

def SizeContinuousOn [TopologicalSpace T] (f : T → P → V) (K : Set T) : Prop :=
  ∀ t ∈ K, ∀ ε > 0, ∀ᶠ t' in 𝓝[K] t, SizeLE (fun p => f t' p - f t p) ε

theorem SizeContinuousOn.exists_net [TopologicalSpace T] {f : T → P → V} {K : Set T} (hc : SizeContinuousOn f K) (hK : IsCompact K) {ε : ℝ}
    (hε : 0 < ε) : ∃ s : Finset K, ∀ t ∈ K, ∃ t' ∈ s, SizeLE (fun p => f t p - f t' p) ε := by
  obtain ⟨s, hs⟩ := hK.elim_nhdsWithin_subcover' _ fun t ht => hc t ht ε hε
  exact ⟨s, fun t ht => by simpa only [Set.mem_iUnion, exists_prop] using! hs ht⟩

theorem SizeContinuousOn.bddAbove [TopologicalSpace T] {f : T → P → ℝ} {K : Set T} (hc : SizeContinuousOn f K) (hK : IsCompact K) (p : P) :
    BddAbove ((fun t => f t p) '' K) := by
  obtain ⟨s, hs⟩ := hc.exists_net hK one_pos
  obtain ⟨b, hb⟩ := (s.finite_toSet.image fun t : K => f t p).bddAbove
  refine ⟨b + majorant p, Set.forall_mem_image.2 fun t ht => ?_⟩
  obtain ⟨t', ht', e⟩ := hs t ht
  linarith [e.le p, hb ⟨t', ht', rfl⟩]

theorem IsConvex.sSup [TopologicalSpace T] {f : T → P → ℝ} {K : Set T} (hf : ∀ t ∈ K, IsConvex (f t)) (hc : SizeContinuousOn f K)
    (hK : IsCompact K) : IsConvex fun p => sSup ((fun t => f t p) '' K) := by
  rcases K.eq_empty_or_nonempty with rfl | ne
  · simpa using IsConvex.zero
  refine .of_nets (f := fun t : K => f t) (fun t => hf t t.2) (fun p => ?_) fun ε hε => ?_
  · simpa only [Set.image_eq_range] using isLUB_csSup (ne.image _) (hc.bddAbove hK p)
  · obtain ⟨s, hs⟩ := hc.exists_net hK hε
    exact ⟨s, fun t p => let ⟨t', ht', e⟩ := hs t t.2; ⟨t', ht', by linarith [e.le p]⟩⟩

theorem Dominates.congr (h : Dominates H u) (eH : ∀ p, H p = H' p) (e : ∀ p, u p = v p) : Dominates H' v := funext eH ▸ funext e ▸ h
theorem Dominates.convex (h : Dominates H u) : IsConvex H := ((h.1.add h.2).div_const zero_le_two).congr fun _ => by ring
theorem Dominates.exists_size (h : Dominates H u) : ∃ M, SizeLE u M :=
  let ⟨_, a⟩ := h.1.exists_size; let ⟨_, b⟩ := h.convex.exists_size; ⟨_, (a.sub b).congr fun _ => by ring⟩
theorem IsConvex.dominates (h : IsConvex u) : Dominates u u := ⟨h.add h, by simpa using IsConvex.zero⟩
theorem IsConvex.dominates_unit (h : IsConvex H) (hu : u ∈ units P) : Dominates H u := ⟨h.add (.of_unit hu), h.sub_unit hu⟩
theorem IsConvex.dominates_zero (h : IsConvex H) : Dominates H fun _ => 0 := h.dominates_unit (zero_mem _)
theorem Dominates.neg (h : Dominates H u) : Dominates H fun p => -u p := ⟨h.2, by simpa using h.1⟩
theorem Dominates.add (h : Dominates H u) (h' : Dominates H' v) : Dominates (fun p => H p + H' p) fun p => u p + v p :=
  ⟨(h.1.add h'.1).congr fun _ => by ring, (h.2.add h'.2).congr fun _ => by ring⟩
theorem Dominates.sub (h : Dominates H u) (h' : Dominates H' v) : Dominates (fun p => H p + H' p) fun p => u p - v p := h.add h'.neg
theorem Dominates.add_convex (h : Dominates H u) (h' : IsConvex H') : Dominates (fun p => H p + H' p) u := by simpa using h.add h'.dominates_zero
theorem IsConvex.add_dominates (h' : IsConvex H') (h : Dominates H u) : Dominates (fun p => H' p + H p) u := by simpa using h'.dominates_zero.add h
theorem Dominates.mono (h : Dominates H u) (h' : IsConvex fun p => H' p - H p) : Dominates H' u := by simpa using h.add_convex h'
theorem Dominates.add_unit (h : Dominates H u) (hv : v ∈ units P) : Dominates H fun p => u p + v p := by
  simpa using h.add (IsConvex.zero.dominates_unit hv)

theorem Dominates.mul (h : Dominates H u) (hc : |c| ≤ M) : Dominates (fun p => M * H p) fun p => c * u p := by
  obtain ⟨h1, h2⟩ := abs_le.1 hc
  have a : 0 ≤ (M + c) / 2 := by linarith
  have b : 0 ≤ (M - c) / 2 := by linarith
  exact ⟨((h.1.const_mul a).add (h.2.const_mul b)).congr fun _ => by ring, ((h.1.const_mul b).add (h.2.const_mul a)).congr fun _ => by ring⟩

theorem Dominates.const_mul (h : Dominates H u) (hc : 0 ≤ c) : Dominates (fun p => c * H p) fun p => c * u p := h.mul (abs_of_nonneg hc).le
theorem Dominates.shrink (h : Dominates H u) (hc : |c| ≤ 1) : Dominates H fun p => c * u p := by simpa using h.mul hc
theorem Dominates.enlarge (h : Dominates H u) (hM : 1 ≤ M) : Dominates (fun p => M * H p) u := by simpa using h.mul (c := 1) (by simpa)

theorem Dominates.sum {s : Finset T} {H u : T → P → ℝ} (h : ∀ t ∈ s, Dominates (H t) (u t)) :
    Dominates (fun p => ∑ t ∈ s, H t p) fun p => ∑ t ∈ s, u t p :=
  ⟨(IsConvex.sum fun t ht => (h t ht).1).congr fun _ => Finset.sum_add_distrib, (IsConvex.sum fun t ht => (h t ht).2).congr fun _ => by simp⟩

theorem IsConvex.dominates_of_add (hH : IsConvex H) (h : IsConvex fun p => H p + w p) : Dominates (fun p => w p + 2 * H p) w :=
  ⟨(h.add h).congr fun _ => by ring, (hH.add hH).congr fun _ => by ring⟩

theorem Dominates.max (h : Dominates H u) (h' : Dominates H v) : Dominates (fun p => max (u p) (v p) + 2 * H p) fun p => max (u p) (v p) :=
  h.convex.dominates_of_add ((h.1.max h'.1).congr fun _ => max_add_add_left ..)

theorem Dominates.min (h : Dominates H u) (h' : Dominates H v) : Dominates (fun p => 2 * H p - min (u p) (v p)) fun p => min (u p) (v p) :=
  (h.neg.max h'.neg).neg.congr (fun _ => by rw [max_neg_neg]; ring) fun _ => by rw [max_neg_neg, neg_neg]

theorem sizeLE_sum_mul {A : Type*} [Fintype A] {u : A → P → ℝ} {N c : A → ℝ} (h : ∀ a, SizeLE (u a) (N a)) (hc : ∀ a, |c a| ≤ M) :
    SizeLE (fun p => ∑ a, c a * u a p) (M * ∑ a, N a) := by
  rw [Finset.mul_sum]
  exact .sum fun a _ => ((h a).mul_left (c a)).mono (mul_le_mul_of_nonneg_right (hc a) (h a).nonneg)

theorem IsOperation.convex {A : Type*} [Fintype A] {u H : A → P → ℝ} (hw : IsOperation M u w) (h : ∀ a, Dominates (H a) (u a)) :
    IsConvex fun p => M * ∑ a, H a p + w p := by
  choose c hc he hle using hw
  choose N hN using fun a => (h a).exists_size
  refine .of_nets (f := fun t p => M * ∑ a, H a p + ∑ a, c t a * u a p) (fun t => ?_) (fun p => ?_) fun ε hε => ?_
  · simpa only [Finset.mul_sum] using (Dominates.sum fun a (_ : a ∈ Finset.univ) => (h a).mul (hc t a)).1
  · exact IsGreatest.isLUB ⟨⟨p, by simp only [he]⟩, Set.forall_mem_range.2 fun t => by linarith [hle t p]⟩
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_mul_lt hε (∑ a, N a)
  have cp : IsCompact (Set.Icc (fun _ : A => -M) fun _ => M) := isCompact_Icc
  have tb : TotallyBounded (Set.range c) := cp.totallyBounded.subset
    (Set.range_subset_iff.2 fun t => Set.mem_Icc.2 ⟨fun a => (abs_le.1 (hc t a)).1, fun a => (abs_le.1 (hc t a)).2⟩)
  obtain ⟨s, hs, fin, cov⟩ := Metric.finite_approx_of_totallyBounded tb δ hδ
  choose t ht using fun x : s => hs x.2
  have := fin.to_subtype
  refine ⟨(Set.finite_range t).toFinset, fun q p => ?_⟩
  obtain ⟨x, hx, e⟩ := Set.mem_iUnion₂.1 (cov (Set.mem_range_self q))
  refine ⟨t ⟨x, hx⟩, by simp only [Set.Finite.mem_toFinset, Set.mem_range_self], ?_⟩
  have := ((sizeLE_sum_mul (c := fun a => c q a - x a) hN fun a => (dist_le_pi_dist (c q) x a).trans (le_of_lt e)).mono
    ((mul_comm _ _).trans_le hδε.le)).le p
  simp only [sub_mul, Finset.sum_sub_distrib] at this
  simp only [ht]; linarith

theorem IsOperation.dominates {A : Type*} [Fintype A] {u H : A → P → ℝ} (hw : IsOperation M u w) (hM : 0 ≤ M) (h : ∀ a, Dominates (H a) (u a)) :
    Dominates (fun p => w p + 2 * (M * ∑ a, H a p)) w :=
  ((IsConvex.sum fun a _ => (h a).convex).const_mul hM).dominates_of_add (hw.convex h)

theorem IsOperation.sizeLE {A : Type*} [Fintype A] {u : A → P → ℝ} {N : A → ℝ} (hw : IsOperation M u w) (h : ∀ a, SizeLE (u a) (N a)) :
    SizeLE w (M * ∑ a, N a) := fun p => let ⟨_, hc, e, _⟩ := hw p; e ▸ sizeLE_sum_mul h hc p

section Clip
variable {d x : ℝ}

theorem clamp_eq_self_of_abs_le (h : |x| ≤ d) : clip d x = x := by grind [clip]
theorem abs_clip_le (h : 0 ≤ d) : |clip d x| ≤ d := by grind [clip]
theorem abs_clamp_le_abs (h : 0 ≤ d) : |clip d x| ≤ |x| := by grind [clip]
theorem abs_sub_clamp (h : 0 ≤ d) : |x - clip d x| = max (|x| - d) 0 := by grind [clip]
@[simp] theorem clamp_zero_left : clip 0 x = 0 := by grind [clip]
theorem abs_clamp_sub_clamp_le (d d' x x' : ℝ) : |clip d x - clip d' x'| ≤ max |d - d'| |x - x'| := by grind [clip]

end Clip

end Grand.Limit
