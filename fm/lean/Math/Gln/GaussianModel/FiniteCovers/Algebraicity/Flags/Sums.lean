import Gln.GaussianModel.FiniteCovers.Algebraicity.Flags.Notation

noncomputable section
namespace FiniteCoverTheory.Flags
open GaussianFoundations MeasureTheory Filter Topology

variable {L : Type*} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] {a b s t : ℝ}

theorem clip_apply_eq_ite (y : GaussianFoundations.Flag L) (a b t : ℝ) : clip y a b t = if t ≤ a then ⊤ else if t ≤ b then y t else ⊥ := by
  simp only [clip, Flag.sup_apply, Flag.inf_apply, Flag.const_apply]
  split_ifs <;> simp
theorem le_cut_of_forall_lt {x : GaussianFoundations.Flag L} {U : L} (h : ∀ s < t, U ≤ x s) : U ≤ x t :=
  ge_of_tendsto (x.tendsto_lt t) (eventually_nhdsWithin_of_forall h)
theorem inf_le_add_apply_add (y z : GaussianFoundations.Flag L) (a b : ℝ) : y a ⊓ z b ≤ (y + z) (a + b) :=
  Flag.add_le_iff.1 le_rfl a b
theorem len_eq_cut (y : GaussianFoundations.Flag L) : y.mean = ∫ t, tailLen y t :=
  y.integrates_mean.2.symm
theorem integrable_tail (y : GaussianFoundations.Flag L) : Integrable (tailLen y) :=
  y.integrates_mean.1
theorem integrable_gap_cut (y z : GaussianFoundations.Flag L) : Integrable fun t => exc (y t) (z t) :=
  (Flag.integrates_excess₂ y z).1
theorem integral_gap_cut (y z : GaussianFoundations.Flag L) : ∫ t, exc (y t) (z t) = Flag.excess y z 0 := by
  simpa using (Flag.integrates_excess y z 0).2
theorem integral_dist_cut (y z : GaussianFoundations.Flag L) : ∫ t, dist (y t) (z t) = dist₁ y z :=
  (Flag.integrates_dist y z).2

theorem shift_right_comm (y : GaussianFoundations.Flag L) (a b : ℝ) : (y.shift a).shift b = (y.shift b).shift a := by
  rw [Flag.shift_shift, Flag.shift_shift, add_comm]
theorem shift_origin (a : ℝ) : (0 : GaussianFoundations.Flag L).shift a = Flag.const a := by
  rw [← Flag.const_zero, Flag.shift_const, zero_add]
theorem shift_inf (y z : GaussianFoundations.Flag L) (t : ℝ) : (y ⊓ z).shift t = y.shift t ⊓ z.shift t :=
  GaussianFoundations.Flag.ext fun u => by simp
theorem shift_sup (y z : GaussianFoundations.Flag L) (t : ℝ) : (y ⊔ z).shift t = y.shift t ⊔ z.shift t :=
  GaussianFoundations.Flag.ext fun u => by simp
theorem shift_clip_eq_clip_shift (y : GaussianFoundations.Flag L) (a b t : ℝ) : (clip y a b).shift t = clip (y.shift t) (a + t) (b + t) := by
  simp only [clip, shift_sup, shift_inf, Flag.shift_const]
@[gcongr] theorem shift_le_shift {y z : GaussianFoundations.Flag L} (h : y ≤ z) (k : s ≤ t) : y.shift s ≤ z.shift t := by
  intro u
  simp only [Flag.shift_apply]
  exact (h _).trans (z.step_le (sub_le_sub_left k u))
theorem shift_mono (t : ℝ) : Monotone fun y : GaussianFoundations.Flag L => y.shift t := by
  intro y z h
  exact Flag.comp_mono (.add t) h
theorem monotone_shift (y : GaussianFoundations.Flag L) : Monotone y.shift := by
  intro s t h u
  simpa only [Flag.shift_apply] using y.step_le (sub_le_sub_left h u)
theorem shift_le_shift_iff {y z : GaussianFoundations.Flag L} : y.shift t ≤ z.shift t ↔ y ≤ z := by
  refine ⟨fun h u => ?_, fun h => shift_mono t h⟩
  simpa using Flag.le_def.1 h (u + t)
theorem shift_le (y : GaussianFoundations.Flag L) (h : t ≤ 0) : y.shift t ≤ y := by
  refine Flag.le_def.2 fun u => ?_
  rw [Flag.shift_apply]
  exact y.step_le (by linarith)
theorem le_shift_iff {y z : GaussianFoundations.Flag L} : y ≤ z.shift t ↔ y.shift (-t) ≤ z := by
  rw [← shift_le_shift_iff (t := -t), Flag.shift_shift, add_neg_cancel, Flag.shift_zero]
theorem anchor_mono : Monotone (Flag.const : ℝ → GaussianFoundations.Flag L) := by
  intro a b h
  rw [← shift_origin, ← shift_origin]
  exact monotone_shift 0 h
theorem anchor_nonneg (h : 0 ≤ a) : (0 : GaussianFoundations.Flag L) ≤ Flag.const a := anchor_mono h
theorem anchor_nonpos (h : a ≤ 0) : Flag.const a ≤ (0 : GaussianFoundations.Flag L) := anchor_mono h
theorem anchor_le_iff {y : GaussianFoundations.Flag L} : Flag.const a ≤ y ↔ y a = ⊤ := by
  refine ⟨fun h => top_le_iff.1 ?_, fun h => Flag.le_def.2 fun u => ?_⟩
  · simpa [Flag.const_apply] using Flag.le_def.1 h a
  · rw [Flag.const_apply]
    split_ifs with k
    · exact h.ge.trans (y.step_le k)
    · exact bot_le
theorem le_anchor_iff {y : GaussianFoundations.Flag L} : y ≤ Flag.const b ↔ ∀ t, b < t → y t = ⊥ := by
  refine forall_congr' fun u => ?_
  change y u ≤ Flag.const b u ↔ _
  rw [Flag.const_apply]
  rcases le_or_gt u b with k | k
  · simp [k, k.not_gt]
  · simp [k, k.not_ge]

theorem coneAdd_comm₂ (y z : GaussianFoundations.Flag L) : y + z = z + y :=
  add_comm y z
theorem coneAdd_zero₂ (y : GaussianFoundations.Flag L) : y + 0 = y :=
  add_zero y
theorem flag_zero_add (y : GaussianFoundations.Flag L) : 0 + y = y :=
  zero_add y
theorem shift_add_shift (y z : GaussianFoundations.Flag L) (s t : ℝ) : y.shift s + z.shift t = (y + z).shift (s + t) := by
  rw [Flag.shift_add, Flag.add_shift, Flag.shift_shift, add_comm t]

theorem dil_nonpos (h : t ≤ 0) (y : GaussianFoundations.Flag L) : t • y = 0 := by rw [← Flag.smul_max, max_eq_right h, Flag.zero_smul]
theorem dil_mul (h : 0 ≤ s) (k : 0 ≤ t) (y : GaussianFoundations.Flag L) : (s * t) • y = s • t • y :=
  (Flag.smul_smul y h k).symm
theorem dil_comm (s t : ℝ) (y : GaussianFoundations.Flag L) : s • t • y = t • s • y := by
  rw [← Flag.smul_max _ s, ← Flag.smul_max y t, ← Flag.smul_max (s • y) t, ← Flag.smul_max y s,
    Flag.smul_smul y (le_max_right ..) (le_max_right ..), Flag.smul_smul y (le_max_right ..) (le_max_right ..), mul_comm]
theorem dil_inv_dil (h : 0 < s) (y : GaussianFoundations.Flag L) : s • s⁻¹ • y = y := by
  rw [Flag.smul_smul y h.le (inv_pos.2 h).le, mul_inv_cancel₀ h.ne', Flag.one_smul]
theorem inv_dil_dil (h : 0 < s) (y : GaussianFoundations.Flag L) : s⁻¹ • s • y = y := by
  rw [Flag.smul_smul y (inv_pos.2 h).le h.le, inv_mul_cancel₀ h.ne', Flag.one_smul]
theorem flag_smul_add (t : ℝ) (y z : GaussianFoundations.Flag L) : t • (y + z) = t • y + t • z := by
  simpa only [Flag.smul_max] using Flag.smul_add y z (le_max_right t 0)
theorem dil_mono (t : ℝ) : Monotone fun y : GaussianFoundations.Flag L => t • y := by
  intro y z h
  rcases le_or_gt t 0 with k | k
  · simp only [dil_nonpos k, le_refl]
  · exact Flag.le_def.2 fun u => by simpa only [Flag.smul_apply _ k] using Flag.le_def.1 h (u / t)
theorem dil_anchor (h : 0 ≤ t) (a : ℝ) : t • (Flag.const a : GaussianFoundations.Flag L) = Flag.const (t * a) := by
  rw [Flag.smul_eq _ h, Flag.const_comp]
theorem dil_inf (t : ℝ) (y z : GaussianFoundations.Flag L) : t • (y ⊓ z) = t • y ⊓ t • z := by
  rcases le_or_gt t 0 with k | k
  · simp only [dil_nonpos k, inf_idem]
  · exact GaussianFoundations.Flag.ext fun u => by simp only [Flag.smul_apply _ k, Flag.inf_apply]
theorem dil_sup (t : ℝ) (y z : GaussianFoundations.Flag L) : t • (y ⊔ z) = t • y ⊔ t • z := by
  rcases le_or_gt t 0 with k | k
  · simp only [dil_nonpos k, sup_idem]
  · exact GaussianFoundations.Flag.ext fun u => by simp only [Flag.smul_apply _ k, Flag.sup_apply]
theorem smul_clip_of_nonneg (h : 0 ≤ t) (y : GaussianFoundations.Flag L) (a b : ℝ) : t • clip y a b = clip (t • y) (t * a) (t * b) := by
  unfold clip
  rw [← dil_anchor h, ← dil_anchor h, ← dil_inf, ← dil_sup]

end FiniteCoverTheory.Flags
