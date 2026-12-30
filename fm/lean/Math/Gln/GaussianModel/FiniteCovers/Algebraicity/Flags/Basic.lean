import Gln.GaussianModel.FiniteCovers.Algebraicity.Flags.Sums

noncomputable section
namespace FiniteCoverTheory.Flags
open GaussianFoundations MeasureTheory Filter Topology

variable {L : Type*} [CompleteLattice L] [RankLattice L] [CompleteSpace L] {a b s t : ℝ}

theorem dist_origin (y : GaussianFoundations.Flag L) : dist y 0 = ‖y‖ :=
  (norm_eq_dist y).symm
theorem dist_origin_left (y : GaussianFoundations.Flag L) : dist 0 y = ‖y‖ :=
  by rw [dist_comm, dist_origin]
theorem size_pos {y : GaussianFoundations.Flag L} : 0 < ‖y‖ ↔ y ≠ 0 :=
  by rw [(Flag.norm_nonneg y).lt_iff_ne', Ne, Flag.norm_eq_zero]
theorem size_triangle (y z : GaussianFoundations.Flag L) : ‖y‖ ≤ dist y z + ‖z‖ :=
  by simpa only [dist_origin] using dist_triangle y z 0
theorem abs_size_sub (y z : GaussianFoundations.Flag L) : |‖y‖ - ‖z‖| ≤ dist y z :=
  by simpa only [dist_origin] using abs_dist_sub_le y z 0
theorem pair_eq (y z : GaussianFoundations.Flag L) : Flag.pair y z = (‖y‖ ^ 2 + ‖z‖ ^ 2 - dist y z ^ 2) / 2 := by rw [dist_eq_d2, Flag.d2_sq]; ring
theorem dist_sq_eq (y z : GaussianFoundations.Flag L) : dist y z ^ 2 = ‖y‖ ^ 2 - 2 * Flag.pair y z + ‖z‖ ^ 2 :=
  by rw [pair_eq]; ring
theorem eq_of_pair {y z : GaussianFoundations.Flag L} (h : ‖y‖ ^ 2 ≤ Flag.pair y z) (k : ‖z‖ ^ 2 ≤ Flag.pair y z) : y = z :=
  Flag.eq_of_le_pair (by linarith)
theorem abs_pair_sub_left (x y z : GaussianFoundations.Flag L) : |Flag.pair x z - Flag.pair y z| ≤ dist x y * ‖z‖ :=
  by rw [dist_eq_d2]; exact Flag.abs_pair_sub_le x y z
theorem pair_ind (X Y : L) : Flag.pair (Flag.ind X) (Flag.ind Y) = rk (X ⊓ Y) :=
  by rw [Flag.pair_ind, Flag.meanOn_ind]
theorem pair_add_self_right (y z : GaussianFoundations.Flag L) : Flag.pair (y + z) z = Flag.pair y z + ‖z‖ ^ 2 :=
  by rw [coneAdd_comm₂, Flag.pair_add_self, Flag.pair_comm z y, add_comm]
theorem size_sq_anchor (a : ℝ) : ‖(Flag.const a : GaussianFoundations.Flag L)‖ ^ 2 = rk (⊤ : L) * a ^ 2 :=
  by rw [← Flag.pair_self, Flag.pair_const_left, Flag.mean_const]; ring
theorem abs_len_le (y : GaussianFoundations.Flag L) : |Flag.mean y| ≤ √(rk (⊤ : L)) * ‖y‖ := by
  refine abs_le_of_sq_le_sq' ?_ (mul_nonneg (Real.sqrt_nonneg _) y.norm_nonneg) |> abs_le.2
  rw [mul_pow, Real.sq_sqrt (rk_nonneg _)]
  exact y.mean_sq_le
theorem eq_add_of_norm_sq_le_pair {w y z : GaussianFoundations.Flag L} (h : ‖w‖ ^ 2 + (‖y‖ ^ 2 + 2 * Flag.pair y z + ‖z‖ ^ 2) ≤ 2 * (Flag.pair y w + Flag.pair z w)) :
    w = y + z := by
  refine Flag.eq_of_le_pair ?_
  rw [Flag.norm_add_sq, Flag.pair_comm w]
  linarith [Flag.le_pair_add_left y z w]
theorem dist_coneAdd_le₂ (y z y' z' : GaussianFoundations.Flag L) : dist (y + z) (y' + z') ≤ dist y y' + dist z z' := by
  simp only [dist_eq_d2]
  apply Flag.d2_add_add_le
theorem dist_add_left_eq_norm (y z : GaussianFoundations.Flag L) : dist (y + z) y = ‖z‖ :=
  by rw [dist_eq_d2, Flag.d2_add_self]
theorem dist_add_right_eq_norm (y z : GaussianFoundations.Flag L) : dist (y + z) z = ‖y‖ :=
  by rw [coneAdd_comm₂, dist_add_left_eq_norm]
theorem dist_dil (h : 0 ≤ t) (y z : GaussianFoundations.Flag L) : dist (t • y) (t • z) = t * dist y z := by
  simp only [dist_eq_d2, Flag.d2_smul y z h]
theorem dist_dil_all (t : ℝ) (y z : GaussianFoundations.Flag L) : dist (t • y) (t • z) = max t 0 * dist y z := by
  rw [← Flag.smul_max y, ← Flag.smul_max z, dist_dil (le_max_right t 0)]
theorem dist_dil_self (h : 0 ≤ s) (k : 0 ≤ t) (y : GaussianFoundations.Flag L) : dist (s • y) (t • y) = |s - t| * ‖y‖ :=
  by rw [dist_eq_d2, Flag.d2_smul_smul y h k]
theorem dist_dil_self_all (s t : ℝ) (y : GaussianFoundations.Flag L) : dist (s • y) (t • y) = |max s 0 - max t 0| * ‖y‖ := by
  rw [← Flag.smul_max y s, ← Flag.smul_max y t, dist_dil_self (le_max_right s 0) (le_max_right t 0)]
@[simp] theorem dist_shift (y z : GaussianFoundations.Flag L) (t : ℝ) : dist (Flag.shift y t) (Flag.shift z t) = dist y z :=
  by simp only [dist_eq_d2, Flag.d2_shift]
theorem shift_isometry (t : ℝ) : Isometry fun y : GaussianFoundations.Flag L => Flag.shift y t :=
  isometry_iff_dist_eq.mpr fun u v => dist_shift u v t
theorem dist_shift_self (y : GaussianFoundations.Flag L) (s t : ℝ) : dist (Flag.shift y s) (Flag.shift y t) = √(rk (⊤ : L)) * |s - t| :=
  by rw [dist_eq_d2, Flag.d2_shift_shift, mul_comm]
theorem dist_to_shift (y : GaussianFoundations.Flag L) (t : ℝ) : dist (Flag.shift y t) y = √(rk (⊤ : L)) * |t| := by
  have e := dist_shift_self y t 0
  rwa [Flag.shift_zero, sub_zero] at e
theorem abs_pair_cross_le (y y' z z' : GaussianFoundations.Flag L) :
    |Flag.pair y z - Flag.pair y' z - Flag.pair y z' + Flag.pair y' z'| ≤ dist y y' * dist z z' := by
  simp only [dist_eq_d2]
  apply Flag.abs_pair_cross_le
theorem quadrilateral (y y' z z' : GaussianFoundations.Flag L) :
    Flag.pair y z + Flag.pair y' z' - Flag.pair y z' - Flag.pair y' z ≤ dist y y' * dist z z' := by
  have e := (abs_le.mp (abs_pair_cross_le y y' z z')).2
  linarith
theorem d1_le (y z : GaussianFoundations.Flag L) : dist₁ y z ≤ √(rk (⊤ : L)) * dist y z :=
  by rw [dist_eq_d2]; exact Flag.dist_le_d2 y z
theorem d1_sq_le (y z : GaussianFoundations.Flag L) : dist₁ y z ^ 2 ≤ rk (⊤ : L) * dist y z ^ 2 :=
  by rw [dist_eq_d2]; exact Flag.dist_sq_le y z

section
variable {T : Type*} [TopologicalSpace T] {f g : T → GaussianFoundations.Flag L} {u : T → ℝ}
theorem F.continuous_val :
    @Continuous (GaussianFoundations.Flag L) (GaussianFoundations.Flag L) inferInstance Flag.instMetricSpace.toUniformSpace.toTopologicalSpace id :=
  @Continuous.comp _ _ _ _ _ Flag.instMetricSpace.toUniformSpace.toTopologicalSpace _ _ Flag.Sq.continuous_val (toSq (α := L)).continuous
@[fun_prop] theorem continuous_size : Continuous (norm : GaussianFoundations.Flag L → ℝ) :=
  Flag.Sq.continuous_norm.comp (toSq (α := L)).continuous
@[fun_prop] theorem F.continuous_len : Continuous (Flag.mean : GaussianFoundations.Flag L → ℝ) :=
  @Continuous.comp _ _ _ _ Flag.instMetricSpace.toUniformSpace.toTopologicalSpace _ _ _ Flag.continuous_mean F.continuous_val
@[fun_prop] protected theorem _root_.Continuous.pair (h : Continuous f) (k : Continuous g) : Continuous fun t => Flag.pair (f t) (g t) := by
  simp only [pair_eq]
  fun_prop
@[fun_prop] protected theorem _root_.Continuous.cadd (h : Continuous f) (k : Continuous g) : Continuous fun t => f t + g t := by
  refine continuous_iff_continuousAt.2 fun a => tendsto_iff_dist_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun t => dist_coneAdd_le₂ _ _ _ _) ?_
  simpa only [add_zero] using (tendsto_iff_dist_tendsto_zero.1 (h.tendsto a)).add (tendsto_iff_dist_tendsto_zero.1 (k.tendsto a))
@[fun_prop] protected theorem _root_.Continuous.dil (k : Continuous u) (h : Continuous f) : Continuous fun t => u t • f t :=
  toSq.symm.continuous.comp (Flag.Sq.continuous_smul.comp (k.prodMk (toSq.continuous.comp h)))
@[fun_prop] protected theorem _root_.Continuous.shift (h : Continuous f) (k : Continuous u) : Continuous fun t => Flag.shift (f t) (u t) :=
  toSq.symm.continuous.comp (Flag.Sq.continuous_shift.comp ((toSq.continuous.comp h).prodMk k))
@[fun_prop] protected theorem _root_.Continuous.gap (h : Continuous f) (k : Continuous g) :
    Continuous fun t => Flag.excess (f t) (g t) 0 := by
  have h' := @Continuous.comp _ _ _ _ _ Flag.instMetricSpace.toUniformSpace.toTopologicalSpace _ _ F.continuous_val h
  have k' := @Continuous.comp _ _ _ _ _ Flag.instMetricSpace.toUniformSpace.toTopologicalSpace _ _ F.continuous_val k
  letI := (Flag.instMetricSpace (α := L)).toUniformSpace.toTopologicalSpace
  exact (Flag.continuous_excess 0).comp (h'.prodMk k')
@[fun_prop] protected theorem _root_.Continuous.call (h : Continuous f) (k : Continuous g) (c : Continuous u) :
    Continuous fun t => Flag.excess (g t) (f t) (u t) := by
  have e := k.gap (h.shift c)
  exact e.congr fun t => (excess_eq_shift _ _ _).symm
protected theorem _root_.Filter.Tendsto.call {ι : Type*} {l : Filter ι} {f g : ι → GaussianFoundations.Flag L} {u : ι → ℝ} {y z : GaussianFoundations.Flag L}
    (h : Tendsto f l (𝓝 y)) (k : Tendsto g l (𝓝 z)) (c : Tendsto u l (𝓝 s)) :
    Tendsto (fun i => Flag.excess (g i) (f i) (u i)) l (𝓝 (Flag.excess z y s)) := by
  have e : Continuous fun p : GaussianFoundations.Flag L × GaussianFoundations.Flag L × ℝ => Flag.excess p.2.1 p.1 p.2.2 :=
    continuous_fst.call continuous_snd.fst continuous_snd.snd
  exact (e.tendsto (y, z, s)).comp (h.prodMk_nhds (k.prodMk_nhds c))
scoped instance instContinuousAddFlag : ContinuousAdd (GaussianFoundations.Flag L) := ⟨continuous_fst.cadd continuous_snd⟩
scoped instance instContinuousSMulFlag : ContinuousSMul ℝ (GaussianFoundations.Flag L) := ⟨continuous_fst.dil continuous_snd⟩
scoped instance instOrderClosedTopologyF : OrderClosedTopology (GaussianFoundations.Flag L) :=
  ⟨by simpa only [gap_eq_zero] using isClosed_eq ((continuous_fst (X := GaussianFoundations.Flag L)).gap continuous_snd) (continuous_const (y := 0))⟩
end

variable {y z : GaussianFoundations.Flag L}
namespace InCap
theorem cut_top (h : y ∈ Set.Icc (Flag.const a) (Flag.const b)) (k : t ≤ a) : y t = ⊤ := by
  have e := Flag.le_def.1 h.1 t
  rwa [Flag.const_apply, if_pos k, top_le_iff] at e
theorem cut_bot (h : y ∈ Set.Icc (Flag.const a) (Flag.const b)) (k : b < t) : y t = ⊥ := by
  have e := Flag.le_def.1 h.2 t
  rwa [Flag.const_apply, if_neg k.not_ge, le_bot_iff] at e
theorem clip_eq_self_of_mem_Icc (h : y ∈ Set.Icc (Flag.const a) (Flag.const b)) : clip y a b = y := by
  unfold clip
  rw [inf_of_le_left h.2, sup_of_le_left h.1]
theorem mono (h : y ∈ Set.Icc (Flag.const a) (Flag.const b)) (l : s ≤ a) (r : b ≤ t) : y ∈ Set.Icc (Flag.const s) (Flag.const t) :=
  Set.Icc_subset_Icc (anchor_mono l) (anchor_mono r) h
protected theorem shift (h : y ∈ Set.Icc (Flag.const a) (Flag.const b)) (s : ℝ) :
    Flag.shift y s ∈ Set.Icc (Flag.const (a + s)) (Flag.const (b + s)) := by
  rw [← Flag.shift_const, ← Flag.shift_const]
  exact ⟨shift_mono s h.1, shift_mono s h.2⟩
protected theorem dil (h : y ∈ Set.Icc (Flag.const a) (Flag.const b)) (k : 0 ≤ t) :
    t • y ∈ Set.Icc (Flag.const (t * a)) (Flag.const (t * b)) := by
  rw [← dil_anchor k, ← dil_anchor k]
  exact ⟨dil_mono t h.1, dil_mono t h.2⟩
theorem capped (h : y ∈ Set.Icc (Flag.const a) (Flag.const b)) : Capped y := ⟨a, b, h⟩
end InCap
theorem clip_mem_Icc_const (x : GaussianFoundations.Flag L) (h : a ≤ b) : clip x a b ∈ Set.Icc (Flag.const a) (Flag.const b) := by
  unfold clip
  exact ⟨le_sup_right, sup_le inf_le_right (anchor_mono h)⟩
theorem capped_clip_flag (y : GaussianFoundations.Flag L) (a b : ℝ) : Capped (clip y a b) := by
  refine ⟨a, max a b, le_sup_right, sup_le ?_ (anchor_mono (le_max_left a b))⟩
  exact inf_le_of_right_le (anchor_mono (le_max_right a b))
theorem capped_zero : Capped (0 : GaussianFoundations.Flag L) := ⟨0, 0, le_rfl, le_rfl⟩
namespace Capped
theorem cap (h : Capped y) : ∃ a b, y ∈ Set.Icc (Flag.const a) (Flag.const b) := h
protected theorem shift (h : Capped y) (t : ℝ) : Capped (Flag.shift y t) := by
  obtain ⟨a, b, e⟩ := h
  exact InCap.capped (InCap.shift e t)
theorem of_between {x : GaussianFoundations.Flag L} (h : Capped x) (k : Capped z) (l : x ≤ y) (r : y ≤ z) : Capped y := by
  obtain ⟨a, -, e, -⟩ := h
  obtain ⟨-, b, -, e'⟩ := k
  exact ⟨a, b, e.trans l, r.trans e'⟩
theorem eventually (h : Capped y) : ∀ᶠ t in atTop, y ∈ Set.Icc (Flag.const (-t)) (Flag.const t) := by
  obtain ⟨a, b, e⟩ := h
  filter_upwards [eventually_ge_atTop (-a), eventually_ge_atTop b] with t p q using InCap.mono e (by linarith) q
end Capped
protected theorem Simple.shift (h : Flag.IsFinite y) (t : ℝ) : Flag.IsFinite (Flag.shift y t) :=
  Set.Finite.subset h (by rintro _ ⟨s, rfl⟩; exact ⟨s - t, (Flag.shift_apply y t s).symm⟩)
theorem Simple.capped (h : Flag.IsFinite y) : Capped y := by
  obtain ⟨a, p⟩ := h.exists_top
  obtain ⟨b, q⟩ := h.exists_bot
  exact ⟨a, b, anchor_le_iff.2 p, le_anchor_iff.2 fun t l => le_bot_iff.1 (q ▸ y.step_le l.le)⟩

end FiniteCoverTheory.Flags
