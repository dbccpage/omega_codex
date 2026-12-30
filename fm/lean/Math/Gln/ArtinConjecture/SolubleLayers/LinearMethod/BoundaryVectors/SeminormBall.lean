import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.EdgeFilters

noncomputable section
open Filter Topology Function Finset

namespace ArtinSoluble.L.Vec.UnitCoordinate
variable {p : ℕ} [Fact p.Prime] {X : Type}

def io : ℤ_[p] →+* ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom

theorem norm_padicIntEmbedding₂ (x : ℤ_[p]) : ‖io x‖ = ‖x‖ := norm_algebraMap' ℂ_[p] (x : ℚ_[p])

theorem expand (z : L.Roots p ℂ_[p]) {t : ℚ_[p]} {π : ℂ_[p]} (e : z.e (.ofAdd t) = π + 1) (h : ‖π‖ ≤ 1) (m : ℕ) (y : ℤ_[p]) :
    ‖∑ i ∈ range m, π ^ i * io (mahler i y) - z.e (.ofAdd (y * t))‖ ≤ ‖π‖ ^ m := by
  have c := (AddMonoidHomClass.isometry_of_norm (io (p := p)) norm_padicIntEmbedding₂).continuous
  refine PadicInt.denseRange_natCast.induction_on y (isClosed_le (Continuous.sub (by fun_prop) ?_).norm continuous_const) fun n => ?_
  · exact Units.continuous_val.comp (z.e.continuous.comp (continuous_ofAdd.comp (continuous_subtype_val.mul continuous_const)))
  rw [PadicInt.coe_natCast, ← nsmul_eq_mul, ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val, e, add_pow,
    sum_subset (range_mono (Nat.le_add_left (n + 1) m)) fun i _ hi => by simp [Nat.choose_eq_zero_of_lt (n := n) (k := i) (by simpa using hi)],
    sum_range_add]
  simp only [mahler_natCast_eq, map_natCast, one_pow, mul_one, sub_add_cancel_left, norm_neg]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
  grw [norm_mul, IsUltrametricDist.norm_natCast_le_one, mul_one, norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg _) h (by omega)

variable (p X) in
structure Gauge where
  Le : (X → ℂ_[p]) → ℝ → Prop
  mono : ∀ {f r s}, Le f r → r ≤ s → Le f s
  add : ∀ {f g r}, Le f r → Le g r → Le (f + g) r
  smul : ∀ {f r} (c : ℂ_[p]), Le f r → Le (c • f) (‖c‖ * r)
  of_norm : ∀ {f r}, 0 ≤ r → (∀ x, ‖f x‖ ≤ r) → Le f r

namespace Gauge
variable (ν : Gauge p X) {f : X → ℂ_[p]}

def Small (f : X → ℂ_[p]) : Prop := ∀ᶠ r in 𝓝[<] 1, ν.Le f r

def Keeps (z : L.Roots p ℂ_[p]) (y : X → ℚ_[p]) : Prop := ∀ t f r, ν.Le f r → ν.Le (fun x => z.e (.ofAdd (y x * t)) * f x) r

variable {ν}

theorem small_iff : ν.Small f ↔ ∃ r < 1, ν.Le f r :=
  ⟨fun h => (eventually_mem_nhdsWithin.and h).exists, fun ⟨_, lt, h⟩ => nhdsWithin_le_nhds ((eventually_ge_nhds lt).mono fun _ => ν.mono h)⟩

theorem sum {m : ℕ} {f : ℕ → X → ℂ_[p]} {r} (r0 : 0 ≤ r) (h : ∀ i ∈ range m, ν.Le (f i) r) (c : ℕ → ℂ_[p]) (hc : ∀ i, ‖c i‖ ≤ 1) :
    ν.Le (∑ i ∈ range m, c i • f i) r :=
  sum_induction _ (ν.Le · r) (fun _ _ => ν.add) (ν.of_norm r0 (by simp [r0])) fun i hi =>
    ν.mono (ν.smul _ (h i hi)) (mul_le_of_le_one_left r0 (hc i))

variable {G : Type} [CommGroup G] [TopologicalSpace G] (E : Edge p G) {z : L.Roots p ℂ_[p]} {y : X → ℤ_[p]}
include E

theorem small_mahler (hy : ν.Keeps z (y ·)) (le : ∀ x, ‖f x‖ ≤ 1) (h : ν.Small f) (m : ℕ) :
    ν.Small fun x => io (mahler m (y x)) * f x := by
  induction m using Nat.strong_induction_on with | h m ih =>
  obtain ⟨r, h, ih, r0, r1⟩ := (Eventually.and h (((eventually_all_finset (range m)).2 fun i hi => ih i (mem_range.1 hi)).and
    (Ioo_mem_nhdsLT one_pos))).exists
  obtain ⟨t, π, e, lt, big⟩ : ∃ (t : ℚ_[p]) (π : ℂ_[p]), z.e (.ofAdd t) = π + 1 ∧ ‖π‖ < 1 ∧ r < ‖π‖ ^ (m + 1) := by
    obtain ⟨n, hn⟩ := ((((E.tendsto_norm_t ℂ_[p]).comp (E.tendsto_θ z)).pow (m + 1)).eventually_const_lt (u := r) (by simpa)).exists
    exact ⟨(E.ℓ E.γ).toAdd / p ^ n, E.t (E.θ z n), by rw [Edge.t, sub_add_cancel, E.θ_apply], E.norm_t_lt _, hn⟩
  have π0 : π ≠ 0 := by rintro rfl; simpa using r0.trans big
  have a := ν.mono (ν.add (hy t f r h) (sum r0.le ih (fun i => -π ^ i) fun i => by
    simpa using pow_le_one₀ (norm_nonneg _) lt.le)) big.le
  have b := ν.of_norm (r0.trans big).le fun x => (norm_mul_le_of_le (expand z e lt.le (m + 1) (y x)) (le x)).trans_eq (mul_one _)
  refine small_iff.2 ⟨_, lt, ?_⟩
  convert ν.smul (π ^ m)⁻¹ (ν.add a b) using 1
  · ext x
    simp only [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul, sum_range_succ, neg_mul, sum_neg_distrib, ← mul_assoc, ← sum_mul]
    rw [eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ π0)]; ring
  · simp [pow_succ, π0]

theorem small_comp (hy : ν.Keeps z (y ·)) (le : ∀ x, ‖f x‖ ≤ 1) (h : ν.Small f) (φ : C(ℤ_[p], ℤ_[p])) :
    ν.Small fun x => io (φ (y x)) * f x := by
  obtain ⟨m, c, hc⟩ : ∃ (m : ℕ) (c : ℕ → ℤ_[p]), ∀ x, ‖io (φ x - ∑ i ∈ range m, c i * mahler i x)‖ ≤ 1 / 2 := by
    obtain ⟨m, hm⟩ := (Metric.tendsto_nhds.1 (PadicInt.hasSum_mahler φ).tendsto_sum_nat _ one_half_pos).exists
    refine ⟨m, fun i => (fwdDiff 1)^[i] φ 0, fun x => ?_⟩
    rw [norm_padicIntEmbedding₂, ← dist_eq_norm']
    simpa [PadicInt.mahlerTerm_apply, mul_comm] using (ContinuousMap.dist_apply_le_dist x).trans hm.le
  filter_upwards [(eventually_all_finset (range m)).2 fun i _ => small_mahler E hy le h i, Ioo_mem_nhdsLT one_half_lt_one] with r a ⟨b, _⟩
  have r0 : 0 ≤ r := by linarith
  convert ν.add (sum r0 a (fun i => io (c i)) fun i => (norm_padicIntEmbedding₂ _).trans_le (c i).2)
    (ν.of_norm r0 fun x => (norm_mul_le_of_le (hc (y x)) (le x)).trans (by linarith)) using 1
  ext x; simp [sub_mul, sum_mul, mul_assoc]

theorem small_indicator [TopologicalSpace X] [CompactSpace X] {W : Set X} (cl : IsClopen W)
    (sep : ∀ a ∈ W, ∀ b ∉ W, ∃ y, Continuous y ∧ y a ≠ y b ∧ ν.Keeps z y) (le : ∀ x, ‖f x‖ ≤ 1) (h : ν.Small f) :
    ν.Small (W.indicator f) := by
  let B (U : Set X) := IsClopen U ∧ ∀ f : X → ℂ_[p], (∀ x, ‖f x‖ ≤ 1) → ν.Small f → ν.Small (U.indicator f)
  have compl {U} (h : B U) : B Uᶜ := ⟨h.1.compl, fun f le s => by
    filter_upwards [s, h.2 f le s] with r a b
    rw [Set.indicator_compl']; exact ν.add a (by simpa using ν.smul (-1) b)⟩
  have cut {A C : Set X} (hC : IsClosed C) (h : ∀ b ∈ C, ∃ U, B U ∧ A ⊆ U ∧ b ∉ U) : ∃ U, B U ∧ A ⊆ U ∧ ∀ b ∈ C, b ∉ U := by
    refine hC.isCompact.induction_on ⟨.univ, ⟨isClopen_univ, by simp⟩, by simp⟩
      (fun _ _ s ⟨U, a, b, c⟩ => ⟨U, a, b, fun x hx => c x (s hx)⟩)
      (fun _ _ ⟨U, a, b, c⟩ ⟨U', a', b', c'⟩ => ⟨U ∩ U', ⟨a.1.inter a'.1, fun f le s => ?_⟩, Set.subset_inter b b',
        fun x hx k => hx.elim (c x · k.1) (c' x · k.2)⟩)
      fun x hx => (h x hx).elim fun U ⟨a, b, c⟩ => ⟨Uᶜ, nhdsWithin_le_nhds (a.1.1.compl_mem_nhds c), U, a, b, fun _ => id⟩
    rw [← Set.indicator_indicator]
    exact a.2 _ (fun x => (norm_indicator_le_norm_self _ _).trans (le x)) (a'.2 f le s)
  have two {a} (ha : a ∈ W) (b) (hb : b ∈ Wᶜ) : ∃ U, B U ∧ {a} ⊆ U ∧ b ∉ U := by
    obtain ⟨y, c, ne, k⟩ := sep a ha b hb
    obtain ⟨r, r0, hr⟩ := (isCompact_range c).isBounded.exists_pos_norm_le
    obtain ⟨d, hd⟩ := NormedField.exists_lt_norm ℚ_[p] r
    have int (x) : ‖y x / d‖ ≤ 1 := by rw [norm_div, div_le_one (r0.lt.trans hd)]; exact (hr _ ⟨x, rfl⟩).trans hd.le
    obtain ⟨u, cu, e⟩ : ∃ u : X → ℤ_[p], Continuous u ∧ ∀ x, u x = y x / d :=
      ⟨fun x => ⟨y x / d, int x⟩,
        (c.div_const d).subtype_mk int, fun _ => rfl⟩
    obtain ⟨V, cl, ma, mb⟩ := exists_isClopen_of_totally_separated (show u a ≠ u b from fun q => ne (by
      rw [← div_left_inj' (norm_pos_iff.1 (r0.trans hd)), ← e, q, e]))
    refine ⟨u ⁻¹' V, ⟨cl.preimage cu, fun f le s => ?_⟩, by simpa, mb⟩
    convert small_comp E (z := z) (y := u) (fun t => by simpa only [e, mul_comm_div] using k (t / d)) le s
      (LocallyConstant.charFn ℤ_[p] cl) using 1
    ext x; by_cases m : u x ∈ V <;> simp [LocallyConstant.coe_charFn, m]
  obtain ⟨U, a, b, c⟩ := cut (A := Wᶜ) cl.1 fun x hx =>
    (cut cl.compl.1 (two hx)).elim fun U ⟨a, b, c⟩ => ⟨Uᶜ, compl a, c, not_not.2 (b rfl)⟩
  rw [← (Set.compl_subset_comm.1 b).antisymm c]
  exact (compl a).2 f le h

end Gauge

theorem proportional {k L I : Type} [Field k] [CharZero k] [Field L] [Algebra k L] [FiniteDimensional k L] [Fintype I] {a b c d : I → L}
    (a0 : a ≠ 0) (b0 : b ≠ 0) (h : ∀ Γ : Matrix I I L, Algebra.trace k L (∑ i, ∑ j, Γ i j * (a i * b j)) =
      Algebra.trace k L (∑ i, ∑ j, Γ i j * (c i * d j))) : ∃ z : L, c = z • a ∧ b = z • d := by
  classical
  have e (i j) : a i * b j = c i * d j := by
    by_contra n
    obtain ⟨x, hx⟩ := Algebra.trace_surjective k L 1
    obtain ⟨t, rfl⟩ := mul_right_surjective₀ (sub_ne_zero.2 n) x
    have := h (.single i j t)
    simp [Matrix.single_apply, ite_and] at this
    simp [mul_sub, this] at hx
  obtain ⟨i, hi : a i ≠ 0⟩ := ne_iff.1 a0
  obtain ⟨j, hj : b j ≠ 0⟩ := ne_iff.1 b0
  refine ⟨c i / a i, ?_, ?_⟩ <;> ext l <;> rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hi]
  exacts [mul_right_cancel₀ hj (by linear_combination c l * e i j - c i * e l j), by linear_combination e i l]

end ArtinSoluble.L.Vec.UnitCoordinate
