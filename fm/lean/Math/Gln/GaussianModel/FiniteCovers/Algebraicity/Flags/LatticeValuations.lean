import Gln.GaussianModel.FiniteCovers.Algebraicity.Flags.Defs

noncomputable section
namespace FiniteCoverTheory.Flags
open GaussianFoundations

section
variable {L : Type*} [Lattice L] [OrderBot L] [RankLattice L]

theorem rk_monotone : Monotone (rk : L → ℝ) :=
  fun _ _ => rk_mono
theorem eq_of_le_of_rk_eq {x y : L} (h : x ≤ y) (k : rk x = rk y) : x = y := eq_of_le_of_rk_le h k.ge

variable (x y z : L)
theorem excess_eq_rank_sup_sub : exc x y = rk (x ⊔ y) - rk y := rfl
theorem exc_eq_zero_of_le {x y : L} (h : x ≤ y) : exc x y = 0 := excess_eq_zero₂.2 h
theorem le_of_exc_nonpos {x y : L} (h : exc x y ≤ 0) : x ≤ y :=
  excess_eq_zero₂.1 (h.antisymm (exc_nonneg x y))
theorem excess_mono_left {x y : L} (h : x ≤ y) (z : L) : exc x z ≤ exc y z := excess_mono₃ h le_rfl
theorem excess_anti_right {y z : L} (h : y ≤ z) : exc x z ≤ exc x y := excess_mono₃ le_rfl h
theorem exc_self_inf₂ : exc x (x ⊓ y) = exc x y := by
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_left_idem]
theorem excess_sub_excess_swap : exc x y - exc y x = rk x - rk y := by linarith [excess_swap₂ x y]
theorem rank_sub_rank_le_excess : rk x - rk y ≤ exc x y := by linarith [rk_le_rk_add_excess x y]
theorem exc_inf_inf_le : exc (x ⊓ y) (x ⊓ z) ≤ exc y z := by
  simpa only [inf_comm _ x] using excess_inf_right_le y z x
theorem exc_sup_sup_le₂ : exc (x ⊔ y) (x ⊔ z) ≤ exc y z := by
  simpa only [sup_comm _ x] using excess_sup_right_le y z x

instance (priority := 50) instIsModularLattice_gaussianModel : IsModularLattice L := RankLattice.isModular

protected theorem _root_.Continuous.len {T : Type*} [TopologicalSpace T] {f : T → L} (h : Continuous f) : Continuous fun t => rk (f t) :=
  continuous_rk.comp h
end

variable {L : Type*} [Lattice L] [BoundedOrder L] [RankLattice L]

variable (L) in
theorem total_nonneg : 0 ≤ rk (⊤ : L) := rk_nonneg _
theorem len_eq_total {X : L} : rk X = rk (⊤ : L) ↔ X = ⊤ :=
  ⟨eq_of_le_of_rk_eq le_top, congrArg rk⟩


theorem len_val (x y : GaussianFoundations.Flag L) : Flag.mean (x ⊔ y) + Flag.mean (x ⊓ y) = Flag.mean x + Flag.mean y := by
  have := (Flag.integrates_rk_sub (x ⊔ y) y).unique (Flag.integrates_rk_sub x (x ⊓ y)) fun t => excess_eq_rank_sub_rank_inf₂ (x t) (y t)
  linarith
theorem strictMono_len : StrictMono (Flag.mean : GaussianFoundations.Flag L → ℝ) :=
  fun _ _ h => lt_of_not_ge fun k => h.ne (Flag.eq_of_le_of_mean_le h.le k)
theorem len_mono : Monotone (Flag.mean : GaussianFoundations.Flag L → ℝ) :=
  fun _ _ => Flag.mean_mono
theorem eq_of_len_eq {x y : GaussianFoundations.Flag L} (h : x ≤ y) (k : Flag.mean x = Flag.mean y) : x = y := Flag.eq_of_le_of_mean_le h k.ge

variable (x y z w : GaussianFoundations.Flag L)
theorem gap_eq_sup : Flag.excess x y 0 = Flag.mean (x ⊔ y) - Flag.mean y := by simp [Flag.mean_sup, Flag.excess]
theorem gap_eq : Flag.excess x y 0 = Flag.mean x - Flag.mean (x ⊓ y) := by linarith [gap_eq_sup x y, len_val x y]
@[simp] theorem gap_self : Flag.excess x x 0 = 0 := by
  rw [gap_eq, inf_idem, sub_self]
theorem gap_of_le {x y : GaussianFoundations.Flag L} (h : x ≤ y) : Flag.excess x y 0 = 0 := by
  rw [gap_eq, inf_eq_left.2 h, sub_self]
theorem gap_of_ge {x y : GaussianFoundations.Flag L} (h : y ≤ x) : Flag.excess x y 0 = Flag.mean x - Flag.mean y := by
  rw [gap_eq, inf_eq_right.2 h]
theorem le_of_gap {x y : GaussianFoundations.Flag L} (h : Flag.excess x y 0 ≤ 0) : x ≤ y := by
  rw [gap_eq, sub_nonpos] at h
  exact inf_eq_left.1 (Flag.eq_of_le_of_mean_le inf_le_left h)
theorem gap_eq_zero {x y : GaussianFoundations.Flag L} : Flag.excess x y 0 = 0 ↔ x ≤ y := by
  rw [gap_eq_sup, sub_eq_zero, ← sup_eq_right]
  exact ⟨fun e => (eq_of_len_eq le_sup_right e.symm).symm, congrArg Flag.mean⟩
theorem gap_mono_left {x y : GaussianFoundations.Flag L} (h : x ≤ y) (z : GaussianFoundations.Flag L) : Flag.excess x z 0 ≤ Flag.excess y z 0 :=
  (Flag.integrates_excess x z 0).le (Flag.integrates_excess y z 0) fun _ => excess_mono_left (h _) _
theorem gap_anti_right {y z : GaussianFoundations.Flag L} (h : y ≤ z) : Flag.excess x z 0 ≤ Flag.excess x y 0 :=
  (Flag.integrates_excess x z 0).le (Flag.integrates_excess x y 0) fun _ => excess_anti_right _ (h _)
@[gcongr] theorem excess_mono {x y z w : GaussianFoundations.Flag L} {a b : ℝ} (h : x ≤ z) (k : w ≤ y) (l : b ≤ a) : Flag.excess x y a ≤ Flag.excess z w b :=
  (Flag.integrates_excess x y a).le (Flag.integrates_excess z w b) fun t =>
    excess_mono₃ ((h _).trans (z.step_le (by linarith))) (k t)
theorem gap_mono {x y z w : GaussianFoundations.Flag L} (h : x ≤ z) (k : w ≤ y) : Flag.excess x y 0 ≤ Flag.excess z w 0 := excess_mono h k le_rfl
theorem gap_inf' : Flag.excess x (x ⊓ y) 0 = Flag.excess x y 0 := by
  rw [gap_eq, gap_eq, inf_left_idem]
theorem gap_sub_rev : Flag.excess x y 0 - Flag.excess y x 0 = Flag.mean x - Flag.mean y := by
  rw [gap_eq, gap_eq, inf_comm]
  ring
theorem sub_le_gap : Flag.mean x - Flag.mean y ≤ Flag.excess x y 0 := by
  linarith [gap_sub_rev x y, Flag.excess_nonneg y x 0]
theorem gap_triangle : Flag.excess x z 0 ≤ Flag.excess x y 0 + Flag.excess y z 0 := by
  simpa only [add_zero] using Flag.excess_triangle x y z 0 0
theorem gap_inf_right_le : Flag.excess (x ⊓ z) (y ⊓ z) 0 ≤ Flag.excess x y 0 := by
  have e : x ⊓ z ⊓ (y ⊓ z) = x ⊓ z ⊓ y := by rw [inf_comm y z, ← inf_assoc, inf_right_idem]
  have := gap_mono_left (inf_le_left : x ⊓ z ≤ x) y
  rwa [gap_eq (x ⊓ z) y, ← e, ← gap_eq] at this
theorem gap_sup_right_le : Flag.excess (x ⊔ z) (y ⊔ z) 0 ≤ Flag.excess x y 0 := by
  have e : x ⊔ z ⊔ (y ⊔ z) = x ⊔ (y ⊔ z) := by rw [sup_assoc, sup_eq_right.2 (le_sup_right : z ≤ y ⊔ z)]
  have := gap_anti_right x (le_sup_left : y ≤ y ⊔ z)
  rwa [gap_eq_sup x (y ⊔ z), ← e, ← gap_eq_sup] at this
theorem gap_inf_left_le : Flag.excess (x ⊓ y) (x ⊓ z) 0 ≤ Flag.excess y z 0 := by
  simpa only [inf_comm _ x] using gap_inf_right_le y z x
theorem gap_sup_left_le : Flag.excess (x ⊔ y) (x ⊔ z) 0 ≤ Flag.excess y z 0 := by
  simpa only [sup_comm _ x] using gap_sup_right_le y z x
theorem gap_inf_le : Flag.excess (x ⊓ y) (z ⊓ w) 0 ≤ Flag.excess x z 0 + Flag.excess y w 0 := by
  linarith [gap_triangle (x ⊓ y) (x ⊓ w) (z ⊓ w), gap_inf_left_le x y w, gap_inf_right_le x z w]
theorem gap_sup_le : Flag.excess (x ⊔ y) (z ⊔ w) 0 ≤ Flag.excess x z 0 + Flag.excess y w 0 := by
  linarith [gap_triangle (x ⊔ y) (x ⊔ w) (z ⊔ w), gap_sup_left_le x y w, gap_sup_right_le x z w]
theorem gap_add_source : Flag.excess (x ⊔ y) z 0 ≤ Flag.excess x z 0 + Flag.excess y z 0 := by
  have := gap_sup_le x y z z
  rwa [sup_idem] at this
theorem gap_add_target : Flag.excess x (y ⊓ z) 0 ≤ Flag.excess x y 0 + Flag.excess x z 0 := by
  have := gap_inf_le x x y z
  rwa [inf_idem] at this

theorem d1_eq : dist₁ x y = Flag.excess x y 0 + Flag.excess y x 0 := by
  rw [Flag.dist_eq_inf, gap_eq, gap_eq, inf_comm y x]
  ring
theorem d1_eq_sub : dist₁ x y = Flag.mean (x ⊔ y) - Flag.mean (x ⊓ y) := by
  rw [d1_eq, gap_eq_sup x y, gap_eq y x, inf_comm y x]
  ring
theorem d1_comm : dist₁ x y = dist₁ y x := by rw [d1_eq, d1_eq, add_comm]
theorem d1_nonneg : 0 ≤ dist₁ x y := by
  rw [d1_eq]
  exact add_nonneg (Flag.excess_nonneg ..) (Flag.excess_nonneg ..)
@[simp] theorem d1_self : dist₁ x x = 0 := by rw [d1_eq, gap_self, add_zero]
theorem d1_triangle : dist₁ x z ≤ dist₁ x y + dist₁ y z := by
  simp only [d1_eq]
  linarith [gap_triangle x y z, gap_triangle z y x]
theorem gap_le_d1 : Flag.excess x y 0 ≤ dist₁ x y := by
  linarith [d1_eq x y, Flag.excess_nonneg y x 0]
theorem d1_inf_le : dist₁ (x ⊓ y) (z ⊓ w) ≤ dist₁ x z + dist₁ y w := by
  simp only [d1_eq]
  linarith [gap_inf_le x y z w, gap_inf_le z w x y]
theorem d1_sup_le : dist₁ (x ⊔ y) (z ⊔ w) ≤ dist₁ x z + dist₁ y w := by
  simp only [d1_eq]
  linarith [gap_sup_le x y z w, gap_sup_le z w x y]

instance isModular : IsModularLattice (GaussianFoundations.Flag L) :=
  ⟨fun {x} y {z} h => (Flag.eq_of_le_of_mean_le (le_inf (sup_le_sup_left inf_le_left x) (sup_le h inf_le_right)) <| by
    have a := len_val (x ⊔ y) z
    have b := len_val x (y ⊓ z)
    rw [sup_right_comm, sup_eq_right.2 h, sup_comm] at a
    rw [inf_left_comm, inf_eq_left.2 h, inf_comm y x] at b
    linarith [len_val x y, len_val y z]).ge⟩

end FiniteCoverTheory.Flags
