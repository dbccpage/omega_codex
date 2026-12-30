import Gln.GaussianModel.AllRanks.EntryTimes.Atoms

noncomputable section

namespace Grand.Entry

open MeasureTheory 𝔸 Matrix Set Real Filter Topology

variable {n : ℕ} {c : Chain n} {N : Window} (A : Atoms c N) {t τ w δ h : ℝ} {x : N.Point n} {d C : ℕ}

theorem exists_norm (c : Chain n) (hw : 0 ≤ w) : ∃ u : Euc (Fin n), ‖u‖ = w :=
  have : NeZero n := ⟨c.dim_ne_zero⟩
  exists_norm_eq _ hw

theorem Atoms.eventually_misses (ht : t ∈ c.times N.mod) {F : Filter ℝ} (l : ∀ᶠ τ in F, τ ≤ t)
    (h : ∀ a ≠ 0, Within w (A.addr a) 0 → ∀ᶠ τ in F, τ ≤ A.time a) : ∀ᶠ τ in F, Iio τ ⊆ c.times N.mod ∧ A.Misses τ w 0 := by
  have := (A.finite_early ht w).eventually_all (l := F) (p := fun a τ => a ≠ 0 → Within w (A.addr a) 0 → τ ≤ A.time a)
  simp only [eventually_imp_distrib_left] at this
  filter_upwards [l, this.2 fun a _ => h a] with τ l H
  exact ⟨fun r m => c.isLowerSet_times _ (m.le.trans l) ht, fun a ne near =>
    (le_total t (A.time a)).elim l.trans fun l' => H a ⟨fun _ => l', by simpa using near.2⟩ ne near⟩

theorem Atoms.le_stop (hw : 0 < w) : τ ≤ A.stop w ↔ Iio τ ⊆ c.times N.mod ∧ spread c τ ≤ w ∧ A.Misses τ w 0 := by
  let S := {τ | Iio τ ⊆ c.times N.mod ∧ spread c τ ≤ w ∧ A.Misses τ w 0}
  have ne : S.Nonempty := by
    obtain ⟨t, ht⟩ := c.nonempty_times N.mod
    obtain ⟨τ, h, l⟩ := ((A.eventually_misses (w := w) ht (eventually_le_atBot t) fun a _ _ => eventually_le_atBot _).and
      (eventually_le_atBot (cap c w 0))).exists
    exact ⟨τ, h.1, ((le_cap hw).1 l).2, h.2⟩
  have bdd : BddAbove S := by
    obtain s | p := z_cases c
    swap
    · obtain ⟨t, e⟩ := exists_spread_eq p (add_pos hw hw)
      exact ⟨t, fun r h => ((spread_mono c).reflect_lt (by linarith [h.2.1])).le⟩
    by_cases! all : ∃ t, t ∉ c.times N.mod
    · exact all.imp fun t ht r h => le_of_not_gt fun l => ht (h.1 l)
    obtain ⟨u, hu⟩ := exists_norm c (half_pos hw).le
    obtain ⟨v, m, fin, r⟩ := (c.dense_iUnion_group _ s (eq_univ_of_forall all)).exists_mem_open
      (((isOpen_lattice (NeZero.ne (N.mod : ℚ))).preimage continuous_finite).inter ((isOpen_Ioo (a := 0) (b := w)).preimage continuous_real.norm))
      ⟨vec u 0, by simpa [hu]⟩
    obtain ⟨t, m⟩ := mem_iUnion.1 m
    obtain ⟨a, e, -⟩ := (A.sharp s t (all t) (real v, 0)).1 ⟨finite v, N.inCell_zero.2 fin, m⟩
    exact ⟨A.time a, fun τ h => h.2.2 a (fun z => norm_pos_iff.1 r.1 (by simpa [z] using (congrArg Prod.fst e).symm)) (by simpa [Within, e] using r.2.le)⟩
  refine ⟨fun l => ⟨fun t m => ?_, ((le_cap (τ := A.stop w) hw).1 (l.trans (csSup_le ne fun r h => (le_cap hw).2 ⟨le_csSup bdd h, h.2.1⟩))).2,
    fun a z near => l.trans (csSup_le ne fun r h => h.2.2 a z near)⟩, fun h => le_csSup bdd h⟩
  obtain ⟨r, h, l⟩ := exists_lt_of_lt_csSup ne (lt_of_lt_of_le m l)
  exact h.1 l

theorem Atoms.stop_cases (hw : 0 < w) :
    A.stop w ∉ c.times N.mod ∨ spread c (A.stop w) = w ∨ ∃ a ≠ 0, Within w (A.addr a) 0 ∧ A.time a = A.stop w := by
  obtain ⟨-, l, m⟩ := (A.le_stop hw).1 le_rfl
  by_contra! ⟨h₁, h₂, h₃⟩
  obtain ⟨t, lt, ht⟩ := ((c.isOpen_times _).eventually_mem h₁).exists_gt
  obtain ⟨τ, lt, h, h'⟩ := ((A.eventually_misses ht (eventually_le_nhds lt) fun a ne near =>
    eventually_le_nhds ((m a ne near).lt_of_ne' (h₃ a ne near))).and (((continuous_spread c).tendsto _).eventually_le_const (l.lt_of_ne h₂))).exists_gt
  exact lt.not_ge ((A.le_stop hw).2 ⟨h.1, h', h.2⟩)

theorem norm_le_of_shell (hx : x ∈ shell n N w) : ‖x.1‖ ≤ w := hx.elim (·.2.2) fun h => by linarith [h.2, norm_nonneg x.1]

theorem not_within_of_shell (hx : x ∈ shell n N w) (l : 2 * δ < w) : ¬Within δ x 0 := by
  simp only [Within, Prod.fst_zero, Prod.snd_zero, sub_zero]
  exact fun ⟨e, h⟩ => hx.elim (fun h => by linarith [h.2.1]) fun h => by simp [e] at h

theorem isCompact_shell (w) : IsCompact (shell n N w) :=
  ((isCompact_closedBall 0 w).prod isCompact_univ).of_isClosed_subset
    (.union (.inter ((isClosed_discrete {0}).preimage continuous_snd) (isClosed_Icc.preimage continuous_fst.norm))
      (.inter ((isClosed_discrete {y | addOrderOf y = 6}).preimage continuous_snd) (isClosed_Iic.preimage continuous_fst.norm)))
    fun _ h => ⟨mem_closedBall_zero_iff.2 (norm_le_of_shell h), trivial⟩

theorem exists_axis (hw : 0 < w) (l : w ≤ spread c τ) : ∃ v, v ⬝ᵥ blur c τ *ᵥ v ≤ n ∧ ‖WithLp.toLp 2 (blur c τ *ᵥ v)‖ = w := by
  obtain ⟨i, h⟩ := exists_trace_le c.dim_ne_zero (blur c τ)
  replace h := ((le_sqrt' hw).1 l).trans h
  have p : 0 < blur c τ i i := pos_of_mul_pos_right ((pow_pos hw 2).trans_le h) n.cast_nonneg
  set L := ‖WithLp.toLp 2 (blur c τ *ᵥ Pi.single i 1)‖ with hL
  have le : blur c τ i i ≤ L := le_trans (by simp [le_abs_self]) (PiLp.norm_apply_le _ i)
  have pL := p.trans_le le
  refine ⟨(w / L) • Pi.single i 1, ?_, ?_⟩
  · calc _ = w ^ 2 * blur c τ i i / L ^ 2 := by simp [mulVec_smul]; ring
      _ ≤ n * L * L / L ^ 2 := by grw [h]; gcongr
      _ = _ := by field_simp
  · rw [mulVec_smul, WithLp.toLp_smul, norm_smul, ← hL, norm_of_nonneg (by positivity), div_mul_cancel₀ _ pL.ne']

theorem exists_order_of_line {p : ℕ} (hp : p.Prime) (dv : p ∣ N.size) (h : Chain.HasLineAt p c.core) :
    ∃ a : N.Cell n, addOrderOf a = p ∧ (0, a) ∈ N.image c.core := by
  obtain ⟨y, ne, loc, H⟩ := h
  obtain ⟨K, hK, out⟩ : ∃ K : ℕ, K ≠ 0 ∧ y ∉ lattice (Fin n) K := by
    by_contra! h
    exact ne (funext fun i => eq_zero_of_multiples fun K hK => mem_lattice.1 (h K hK) i)
  obtain ⟨k, h₀, h₁⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun k => p ^ k • y ∈ lattice (Fin n) K) (by simpa)
    (loc.eventually_mem ((isOpen_lattice (by simpa)).mem_nhds (zero_mem _))).exists
  have iff {y} : (N.mod / K : ℚ) • y ∈ lattice (Fin n) N.mod ↔ y ∈ lattice (Fin n) K := by
    rw [smul_mem_lattice_iff (by simp [hK, NeZero.ne]), inv_div, div_mul_cancel₀ _ (NeZero.ne _)]
  rw [pow_succ', mul_smul, ← iff, smul_comm] at h₁
  obtain ⟨m, e⟩ := dv
  obtain ⟨a, ha⟩ : ∃ a, N.InCell ((N.mod / K : ℚ) • p ^ k • y) a := by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_mem_lattice_iff (mod_cast hp.ne_zero)] at h₁
    refine N.exists_inCell.2 (lattice_le m ?_ h₁)
    rw [← N.inv_mul_size, e]
    push_cast
    field_simp [hp.ne_zero]
  have := Fact.mk hp
  refine ⟨a, addOrderOf_eq_prime ?_ fun e => h₀ (iff.1 (N.inCell_zero.1 (e ▸ ha))), _, ha, ?_⟩
  · have := ha.zsmul p
    rw [natCast_zsmul, natCast_zsmul] at this
    exact this.unique (N.inCell_zero.2 h₁)
  · have := H ((N.mod / K : ℚ) • p ^ k • 1)
    rwa [smul_assoc, smul_assoc, one_smul] at this

theorem Atoms.exists_entered (six : 6 ∣ N.size) (hw : 0 < w) : ∃ x ∈ shell n N w, A.Entered (A.stop w) x := by
  have sh {u : Euc (Fin n)} (e : ‖u‖ = w) : (u, 0) ∈ shell n N w := .inl ⟨rfl, by simp [e, hw.le]⟩
  obtain h | h | ⟨a, ne, ⟨cell, near⟩, e⟩ := A.stop_cases hw
  · have s : c.z = 0 := (z_cases c).resolve_right fun p => h (by simp [c.times_of_z_pos _ p])
    have ent {x} (m : x ∈ N.image c.core) : A.Entered (A.stop w) x := .sharp s (by rwa [Chain.atoms, c.group_of_notMem _ h])
    obtain ⟨u, ne, H⟩ | H := c.hasLine_core
    · exact ⟨((w / ‖u‖) • u, 0), sh (by simp [norm_smul, ne, hw.le]), ent ⟨0, N.inCell_zero.2 (zero_mem _), H _⟩⟩
    obtain ⟨a, ha, m⟩ := exists_order_of_line Nat.prime_two (.trans (by decide) six) (H 2 Nat.prime_two)
    obtain ⟨b, hb, m'⟩ := exists_order_of_line Nat.prime_three (.trans (by decide) six) (H 3 Nat.prime_three)
    refine ⟨_, .inr ⟨?_, by simp; positivity⟩, ent (add_mem m m')⟩
    rw [Prod.snd_add, (AddCommute.all a b).addOrderOf_add_eq_mul_addOrderOf_of_coprime] <;> simp +decide [ha, hb]
  · obtain ⟨v, l, e⟩ := exists_axis hw h.ge
    exact ⟨_, sh e, .axis l⟩
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero] at cell near
  obtain s | p := z_cases c
  · have pos : 0 < ‖(A.addr a).1‖ := norm_pos_iff.2 fun z => ne (A.injective s (by rw [map_zero]; exact Prod.ext z cell))
    refine ⟨⌊w / ‖(A.addr a).1‖⌋₊ • A.addr a, .inl ⟨by simp [cell], ?_⟩, .sharp s (nsmul_mem ((A.addr_mem_atoms s).2 fun _ => e.le) _)⟩
    rw [Prod.smul_fst, RCLike.norm_nsmul ℝ, nsmul_eq_mul, mem_Icc, ← div_le_iff₀ pos, ← le_div_iff₀ pos, div_right_comm]
    exact ⟨(Nat.div_two_lt_floor ((one_le_div pos).2 near)).le, Nat.floor_le (by positivity)⟩
  obtain ⟨j, b, E, -, H, -⟩ := A.blurred p
  obtain ⟨k, v, hk, prim, ev⟩ := exists_primitive (E.map_ne_zero_iff.2 ne)
  obtain ⟨a', rfl⟩ := E.surjective v
  obtain rfl : a = k • a' := E.injective (by rwa [map_nsmul])
  have iff (k : ℕ) : (A.addr (k • a')).2 = 0 ↔ N.size ∣ k := by
    simp only [H, cell_frame_eq_zero, map_nsmul E, Pi.smul_apply, nsmul_eq_mul k (E a' _)]
    exact ⟨prim.dvd, fun h i => .mul_right (Int.natCast_dvd_natCast.2 h) _⟩
  obtain ⟨m, em⟩ := six
  have hm : m ≠ 0 := right_ne_zero_of_mul (em ▸ N.size_ne_zero)
  have le : 6 * m ≤ k := Nat.le_of_dvd hk (em ▸ (iff k).1 cell)
  obtain ⟨ne', et⟩ := A.time_smul p hm (right_ne_zero_of_smul ne)
  refine ⟨_, .inr ⟨Nat.dvd_right_iff_eq.1 fun i => ?_, ?_⟩, .atom ne' ?_⟩
  · rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← Prod.smul_snd, ← map_nsmul, smul_smul, iff, em, mul_dvd_mul_iff_right hm]
  · rw [map_nsmul, Prod.smul_fst, RCLike.norm_nsmul ℝ, nsmul_eq_mul] at near ⊢
    have : 6 * (m : ℝ) ≤ k := mod_cast le
    nlinarith [norm_nonneg (A.addr a').1]
  · rw [← e, et, (A.time_smul p hk.ne' (right_ne_zero_of_smul ne)).2]
    gcongr
    omega

theorem Atoms.Misses.shell {A : Atoms c N} (m : A.Misses τ (2 * w) 0) (hx : x ∈ shell n N w) : A.Misses (τ - 2 * c.z) (w / 6) x := by
  intro a ne ⟨cell, near⟩
  have tri := norm_le_insert' (A.addr a).1 x.1
  have := c.z_nonneg
  obtain ⟨e, -, l⟩ | ⟨e, l⟩ := hx
  · linarith [m a ne ⟨cell.trans e, by simp; linarith [norm_nonneg x.1]⟩]
  rw [← cell] at e
  have ne' : 6 • a ≠ 0 := fun z => by
    obtain ⟨s, r⟩ := (A.isOfFinAddOrder_iff.1 (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨6, by decide, z⟩)).resolve_left ne
    obtain ⟨k, hk⟩ := c.exists_leg_pow_smul N s (A.time_mem a) ((A.addr_mem_atoms s).2 fun _ => le_rfl) r
    have dv : 6 ∣ c.leg ^ k := e ▸ addOrderOf_dvd_of_nsmul_eq_zero (congrArg Prod.snd hk)
    have := Nat.prime_eq_prime_of_dvd_pow Nat.prime_two c.leg_prime (.trans (by decide) dv)
    have := Nat.prime_eq_prime_of_dvd_pow Nat.prime_three c.leg_prime (.trans (by decide) dv)
    omega
  have := (m _ ne' ⟨by rw [map_nsmul, ← e]; exact addOrderOf_nsmul_eq_zero _, ?_⟩).trans (A.time_smul_le ne')
  · have : log (6 : ℕ) ≤ 2 := by rw [log_le_iff_le_exp (by simp), ← one_add_one_eq_two, exp_add]; push_cast; nlinarith [exp_one_gt_d9]
    nlinarith
  · grw [map_nsmul, Prod.fst_zero, sub_zero, Prod.smul_fst, norm_nsmul_le]
    push_cast
    linarith

theorem Estimates.le_entry_shell (E : Estimates c C h) (hd : d ≠ 0) (hδ : 0 < δ) (l : 12 * δ ≤ w) (hx : x ∈ shell n N w) :
    cap c δ (A.stop (2 * w)) - (C + 2) * c.z ≤ entry c N d δ x + c.zp d := by
  obtain ⟨sub, -, m⟩ := (A.le_stop (w := 2 * w) (by linarith)).1 le_rfl
  have := c.z_nonneg
  have h₁ := E.le_entry A (τ := A.stop (2 * w) - 2 * c.z) hd hδ ((Iio_subset_Iio (by linarith)).trans sub) (m.mono (by linarith) (by linarith))
    ((m.shell hx).mono le_rfl (by linarith)) (not_within_of_shell hx (by linarith))
  have h₂ : cap c δ (A.stop (2 * w)) - 2 * c.z ≤ cap c δ (A.stop (2 * w) - 2 * c.z) :=
    (le_cap hδ).2 ⟨by grw [cap_le], (spread_mono c (by linarith)).trans (spread_cap_le hδ (A.stop (2 * w)))⟩
  linarith

theorem nonempty_shell (c : Chain n) (hw : 0 ≤ w) : (shell n N w).Nonempty :=
  have ⟨u, e⟩ := exists_norm c hw
  ⟨(u, 0), .inl ⟨rfl, by simp [e, hw]⟩⟩

theorem Estimates.le_least (E : Estimates c C h) (hd : d ≠ 0) (hδ : 0 < δ) (l : 12 * δ ≤ w) :
    cap c δ (A.stop (2 * w)) - (C + 2) * c.z ≤ least c N d δ (shell n N w) + c.zp d :=
  sub_le_iff_le_add.1 <| le_csInf ((nonempty_shell c (by linarith)).image _) <|
    forall_mem_image.2 fun _ hx => sub_le_iff_le_add.2 (E.le_entry_shell A hd hδ l hx)

theorem Estimates.least_le (E : Estimates c C h) (six : 6 ∣ N.size) (hd : c.z = 0 → d = 1) (hδ : 0 < δ) (l : 12 * δ ≤ w) (l' : δ ≤ d) :
    least c N d δ (shell n N w) ≤ cap c δ (A.stop w) + C * c.z + C * (δ / d) * (1 + log (w / δ)) * h := by
  obtain ⟨x, hx, ent⟩ := A.exists_entered (w := w) six (by linarith)
  obtain ⟨-, sp, m⟩ := (A.le_stop (w := w) (by linarith)).1 le_rfl
  have := E.pos
  refine (csInf_le ⟨_, forall_mem_image.2 fun _ hx => sub_le_iff_le_add.2 (E.le_entry_shell A (Nat.cast_pos.1 (hδ.trans_le l')).ne' hδ l hx)⟩
    (mem_image_of_mem _ hx)).trans ?_
  grw [E.entry_le A hd hδ l' (m.mono le_rfl (by linarith)) ent (not_within_of_shell hx (by linarith)), posLog_spread_le hδ (by linarith) sp]

end Grand.Entry
