import Gln.GaussianModel.AllRanks.Chain.ClosedSubgroupLines

noncomputable section

namespace Grand.Chain

open MeasureTheory Filter Topology 𝔸 Set

variable {n : ℕ} {N : Window} {H : AddSubgroup (Fin n → 𝔸)} {x : N.Point n} {u : Fin n → 𝔸} {ν : Measure (Fin n → 𝔸)} {q : ℚ}
  {f : (Fin n → 𝔸) → ℝ}

theorem mem_box_zero : u ∈ box 0 q ↔ real u = 0 ∧ finite u ∈ lattice (Fin n) q := and_congr_left' norm_le_zero_iff

variable (N) in
def above (x : N.Point n) : Set (Fin n → 𝔸) := {v | real v = x.1 ∧ N.InCell (finite v) x.2}

theorem point_mem_above (x : N.Point n) : N.point x ∈ above N x := ⟨rfl, N.inCell_lift _⟩

theorem preimage_above (h : u ∈ above N x) : (u + ·) ⁻¹' above N x = box 0 N.mod := Set.ext fun v => by
  rw [mem_box_zero]
  exact and_congr (by simp [h.1]) ⟨fun a => by simpa using a.sub_mem h.2, fun a => h.2.of_sub (by simpa)⟩

theorem isCompact_above (x : N.Point n) : IsCompact (above N x) :=
  (Homeomorph.addLeft (N.point x)).isCompact_preimage.1 (by rw [Homeomorph.coe_addLeft, preimage_above (point_mem_above x)]; exact isCompact_box ..)

theorem mem_image_iff_above : x ∈ N.image H ↔ ∃ u ∈ H, u ∈ above N x :=
  ⟨fun ⟨_, a, b⟩ => ⟨_, b, rfl, a⟩, fun ⟨_, m, a, b⟩ => ⟨_, b, a ▸ m⟩⟩

theorem measure_above (i : ∀ u ∈ H, ν.map (u + ·) = ν) (m : x ∈ N.image H) : ν (above N x) = ν (box 0 N.mod) := by
  obtain ⟨u, m, a⟩ := mem_image_iff_above.1 m
  rw [← preimage_above a, ← Measure.map_apply (by fun_prop) (isCompact_above x).measurableSet, i u m]

theorem measure_above_eq_zero (a : ∀ᵐ u ∂ν, u ∈ H) (m : x ∉ N.image H) : ν (above N x) = 0 :=
  measure_mono_null (fun u b c => m (mem_image_iff_above.2 ⟨u, c, b⟩)) (ae_iff.1 a)

variable (N) in
theorem isClosed_image (c : IsClosed (H : Set (Fin n → 𝔸))) : IsClosed (N.image H : Set (N.Point n)) := by
  have p : Continuous (N.point (n := n)) := continuous_vec continuous_fst (continuous_of_discreteTopology.comp continuous_snd)
  convert (c.add_right_of_isCompact (isCompact_box 0 N.mod)).preimage p
  ext x
  refine mem_image_iff_above.trans (exists_congr fun u => and_congr_right' ⟨fun a => ⟨N.point x - u, ?_, add_sub_cancel ..⟩, fun ⟨v, b, e⟩ => ?_⟩)
  · rw [← preimage_above a]; simpa using point_mem_above x
  · rw [eq_add_neg_of_add_eq e]; exact (preimage_above (point_mem_above x)).ge (by simpa [box] using b)

theorem mem_image_iInf {α : Type} [LinearOrder α] [Nonempty α] {H : α → AddSubgroup (Fin n → 𝔸)} (m : Monotone H)
    (c : ∀ s, IsClosed (H s : Set (Fin n → 𝔸))) (h : ∀ s, x ∈ N.image (H s)) : x ∈ N.image (⨅ s, H s) := by
  obtain ⟨u, i⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (fun s => (H s : Set (Fin n → 𝔸)) ∩ above N x)
    (Monotone.directed_ge fun s t l x i => ⟨m l i.1, i.2⟩) (fun s => mem_image_iff_above.1 (h s)) (fun s => (isCompact_above x).inter_left (c s))
    fun s => (c s).inter (isCompact_above x).isClosed
  rw [mem_iInter] at i
  exact mem_image_iff_above.2 ⟨u, AddSubgroup.mem_iInf.2 fun s => (i s).1, (i (Classical.arbitrary _)).2⟩

theorem exists_smul_eq_of_mem_image {d : ℕ} (h : ∀ u ∈ H, (d : ℚ)⁻¹ • u ∈ H) (dv : d ∣ N.size) (m : x ∈ N.image H) (e : ∃ a, d • a = x.2) :
    ∃ y ∈ N.image H, d • y = x := by
  obtain ⟨y, i, m⟩ := m
  obtain ⟨a, e⟩ := e
  have z : (d : ℚ) ≠ 0 := mod_cast ne_zero_of_dvd_ne_zero N.size_ne_zero dv
  obtain ⟨k, dv⟩ := dv
  have sm {y b} (i : N.InCell (n := n) y b) : N.InCell ((d : ℚ) • y) (d • b) := by simpa only [natCast_zsmul, Nat.cast_smul_eq_nsmul] using i.zsmul d
  have := lattice_le (q := (N.den : ℚ)⁻¹) k (by rw [← N.inv_mul_size, dv]; push_cast; field_simp) (smul_mem_lattice (d : ℚ)⁻¹ (i.sub_mem (e ▸ sm (N.inCell_lift a))))
  rw [smul_sub, inv_smul_smul₀ z] at this
  obtain ⟨b, j⟩ := (N.exists_inCell (y := (d : ℚ)⁻¹ • y)).2 (by simpa using add_mem this (N.inCell_lift a).mem)
  exact ⟨((d : ℚ)⁻¹ • x.1, b), ⟨_, j, h _ m⟩, Prod.ext (by simp [← Nat.cast_smul_eq_nsmul ℚ, z]) ((smul_inv_smul₀ z y ▸ sm j).unique i)⟩

structure IsClosedWithoutLine (H : AddSubgroup (Fin n → 𝔸)) : Prop where
  closed : IsClosed (H : Set (Fin n → 𝔸))
  no_line : ¬HasRealLine H

namespace IsClosedWithoutLine

theorem finite_image (h : IsClosedWithoutLine H) (N : Window) (R : ℝ) : {x | x ∈ N.image H ∧ ‖x.1‖ ≤ R}.Finite :=
  ((finite_real_image h.1 h.2 R (N.den : ℚ)⁻¹).prod finite_univ).subset fun _ ⟨⟨_, i, m⟩, l⟩ => ⟨⟨_, ⟨m, l, i.mem⟩, rfl⟩, trivial⟩

theorem countable (h : IsClosedWithoutLine H) (N : Window) : (N.image H : Set (N.Point n)).Countable :=
  (countable_iUnion fun k : ℕ => (h.finite_image N k).countable).mono fun x m => by exact mem_iUnion.2 ⟨_, m, Nat.le_ceil ‖x.1‖⟩

theorem eventually_mem (h : IsClosedWithoutLine H) (z : q ≠ 0) : ∀ᶠ u in 𝓝 0, u ∈ H → u ∈ box 0 q := by
  obtain ⟨ε, p, g⟩ := exists_real_gap h.1 h.2 q
  filter_upwards [box_mem_nhds (half_pos p) z] with u b m
  exact mem_box_zero.2 ⟨g u m b.2 (b.1.trans_lt (half_lt_self p)), b.2⟩

theorem measure_ne_zero (h : IsClosedWithoutLine H) (a : ∀ᵐ u ∂ν, u ∈ H) (p : ∀ U ∈ 𝓝 0, ν U ≠ 0) (z : q ≠ 0) : ν (box 0 q) ≠ 0 := fun e =>
  p _ (h.eventually_mem z) (measure_mono_null_ae (a.mono fun _ m i => i m) e)

theorem ae_eq_zero (a : ∀ᵐ u ∂ν, u ∈ H) (F : N.Fits f) : ∀ᵐ u ∂ν, u ∉ ⋃ x : N.image H, above N x.1 → f u = 0 := a.mono fun u m => not_imp_comm.1 fun z =>
  have ⟨b, i⟩ := N.exists_inCell.2 (F.support z); mem_iUnion.2 ⟨⟨(real u, b), _, i, m⟩, rfl, i⟩

theorem eqOn_above (F : N.Fits f) (x : N.Point n) : EqOn f (fun _ => f (N.point x)) (above N x) := fun _ m => F.periodic m.1 m.2

theorem integral_above (F : N.Fits f) (x : N.Point n) : ∫ u in above N x, f u ∂ν = ν.real (above N x) * f (N.point x) :=
  (setIntegral_congr_fun (isCompact_above x).measurableSet (eqOn_above F x)).trans (setIntegral_const _)

theorem hasSum (h : IsClosedWithoutLine H) (a : ∀ᵐ u ∂ν, u ∈ H) (F : N.Fits f) (i : Integrable f ν) : HasSum (fun x => ν.real (above N x) * f (N.point x)) (∫ u, f u ∂ν) := by
  have : Countable (N.image H) := h.countable N
  have := hasSum_integral_iUnion (s := fun x : N.image H => above N x.1) (fun x => (isCompact_above x.1).measurableSet)
    (fun x y e => disjoint_left.2 fun u a b => e (Subtype.ext (Prod.ext (a.1.symm.trans b.1) (a.2.unique b.2)))) i.integrableOn
  simp only [integral_above F, setIntegral_eq_integral_of_ae_compl_eq_zero (ae_eq_zero a F)] at this
  refine (hasSum_subtype_iff_of_support_subset (s := N.image H) (Function.support_subset_iff'.2 fun x m => ?_)).1 this
  simp [Measure.real, measure_above_eq_zero a m]

theorem integrable (h : IsClosedWithoutLine H) [IsFiniteMeasureOnCompacts ν] (a : ∀ᵐ u ∂ν, u ∈ H) (i : ∀ u ∈ H, ν.map (u + ·) = ν) (F : N.Fits f)
    (s : Summable fun x : N.image H => f (N.point x)) : Integrable f ν := by
  have : Countable (N.image H) := h.countable N
  refine (integrableOn_iUnion_of_summable_integral_norm (fun x => ?_) ?_).integrable_of_ae_notMem_eq_zero (ae_eq_zero a F)
  · exact (integrableOn_const (isCompact_above _).measure_ne_top).congr_fun (eqOn_above F _).symm (isCompact_above _).measurableSet
  · refine (s.norm.mul_left (ν.real (box 0 N.mod))).congr fun x => ?_
    rw [integral_above (f := (‖f ·‖)) ⟨fun z => F.1 (by simpa using z), fun a b => by rw [F.2 a b]⟩, Measure.real, Measure.real, measure_above i x.2]

end IsClosedWithoutLine

theorem mem_lattice_of_map [IsFiniteMeasureOnCompacts ν] {d : ℕ} (z : d ≠ 0) (p : ν (box 0 q) ≠ 0) (s : ν.map ((d : ℚ) • ·) = ν) (t : ν.map (u + ·) = ν)
    (m : u ∈ box 0 q) : finite u ∈ lattice (Fin n) (d * q) := by
  have z : (d : ℚ) ≠ 0 := mod_cast z
  have k := (isCompact_box (ι := Fin n) 0 (d * q)).measurableSet
  have A : ν (box 0 (d * q)) = ν (box 0 q) := by
    conv_lhs => rw [← s, Measure.map_apply (continuous_const_smul _).measurable k]
    congr 1; ext v; simp only [mem_preimage, mem_box_zero, map_smul, smul_eq_zero_iff_right z, smul_mem_lattice_iff z, inv_mul_cancel_left₀ z]
  have le : lattice (Fin n) (d * q) ≤ lattice _ q := lattice_le d (by simp [mul_comm])
  rw [mem_box_zero] at m
  by_contra no
  have : ν (box 0 (d * q) ∪ (u + ·) ⁻¹' box 0 (d * q)) ≤ ν (box 0 q) := measure_mono <| union_subset (fun v a => ⟨a.1, le a.2⟩) fun v a =>
    ⟨by simpa [m.1] using a.1, by simpa using sub_mem (le a.2) m.2⟩
  rw [measure_union' (disjoint_left.2 fun v a b => no (by simpa using sub_mem b.2 a.2)) k, ← Measure.map_apply (by fun_prop) k, t, A] at this
  exact this.not_gt (ENNReal.lt_add_right (isCompact_box ..).measure_ne_top p)

structure IsHaarOf (H : AddSubgroup (Fin n → 𝔸)) (ν : Measure (Fin n → 𝔸)) : Prop where
  finite : IsFiniteMeasureOnCompacts ν
  pos : ∀ U ∈ 𝓝 0, ν U ≠ 0
  ae_mem : ∀ᵐ u ∂ν, u ∈ H
  map_add : ∀ u ∈ H, ν.map (u + ·) = ν

theorem exists_isHaarOf (c : IsClosed (H : Set (Fin n → 𝔸))) : ∃ ν, IsHaarOf H ν := by
  have : LocallyCompactSpace H := c.locallyCompactSpace
  have : BorelSpace H := Subtype.borelSpace _
  have e : IsClosedEmbedding (Subtype.val : H → _) := c.isClosedEmbedding_subtypeVal
  refine ⟨(Measure.addHaar : Measure H).map Subtype.val, ⟨fun K k => ?_⟩, fun U o => ?_, e.measurableEmbedding.ae_map_iff.2 (.of_forall (·.2)), fun u m => ?_⟩
  · rw [e.measurableEmbedding.map_apply]; exact (e.isCompact_preimage k).measure_lt_top
  · rw [e.measurableEmbedding.map_apply]; exact (Measure.measure_pos_of_mem_nhds _ (e.continuous.tendsto 0 o)).ne'
  conv_rhs => rw [← map_add_left_eq_self (Measure.addHaar : Measure H) ⟨u, m⟩]
  rw [Measure.map_map (by fun_prop) measurable_subtype_coe, Measure.map_map measurable_subtype_coe (continuous_const_add _).measurable]; rfl

end Grand.Chain
