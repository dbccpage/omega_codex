import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaPoleCount.PoleIndicatorEntry

open Complex
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.PoleOrbitCombinatorics
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.GammaPoleCount
open GeneralLinearForms.Proofs₂.GammaPoleCount_box

def E3 : ArchimedeanParameterMultiset := {0, (1, 1 / 2), (-1, 1 / 2)}

theorem mem_threeShifts {e : ℤ × ℂ} : e ∈ E3 ↔ e = 0 ∨ e = (1, 1 / 2) ∨ e = (-1, 1 / 2) := by simp [E3]

theorem threeShifts_re_bounds {e : ℤ × ℂ} (h : e ∈ E3) : 0 ≤ e.2.re ∧ e.2.re ≤ 1 / 2 := by
  rcases mem_threeShifts.1 h with rfl | rfl | rfl <;> norm_num

theorem poleIndicator_le_one (s : ℂ) (w : ℤ × ℂ) : pl s w ≤ 1 := by unfold pl; split_ifs <;> simp

theorem delta_self (c : ℤ × ℂ) : GammaPoleCount_box.dl c c = 1 := by simp [GammaPoleCount_box.dl]

theorem dl_zero_neg_le_pl (s : ℂ) (w : ℤ × ℂ) : dl (0, -s) w ≤ pl s w := by
  unfold GammaPoleCount_box.dl
  split_ifs with h
  · subst h
    rw [pl, if_pos ⟨0, by simp⟩]
  · exact Nat.zero_le _

theorem pl_eq_zero_of_re_add_pos {s : ℂ} {w : ℤ × ℂ} (h : 0 < s.re + w.2.re) : pl s w = 0 := by
  rw [pl, if_neg]
  rintro ⟨j, hj⟩
  have h1 := congrArg Complex.re hj
  simp only [add_re, neg_re, natCast_re, div_ofNat_re, intCast_re] at h1
  have hi0 : (0 : ℝ) ≤ ((|w.1| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg w.1
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  linarith

theorem exists_shift_eq_of_pl_ne_zero {s : ℂ} {w : ℤ × ℂ} (h : -1 < s.re + w.2.re) (h0 : pl s w ≠ 0) : ∃ e ∈ E3, w + e = (0, -s) := by
  unfold pl at h0
  split_ifs at h0 with hp
  swap
  · exact absurd rfl h0
  obtain ⟨j, hj⟩ := hp
  have h1 := congrArg Complex.re hj
  simp only [add_re, neg_re, natCast_re, div_ofNat_re, intCast_re] at h1
  have hi0 : (0 : ℝ) ≤ ((|w.1| : ℤ) : ℝ) := by exact_mod_cast abs_nonneg w.1
  have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
  have hj1 : (j : ℝ) < 1 := by linarith
  have hj' : j = 0 := Nat.lt_one_iff.1 (by exact_mod_cast hj1)
  have hi1 : ((|w.1| : ℤ) : ℝ) < 2 := by linarith
  have hi2 : |w.1| < 2 := by exact_mod_cast hi1
  subst hj'
  obtain ⟨i, z⟩ := w
  have : i = 0 ∨ i = -1 ∨ i = 1 := by
    have := abs_lt.1 hi2
    simp only at this
    omega
  rcases this with rfl | rfl | rfl
  · refine ⟨0, mem_threeShifts.2 (Or.inl rfl), Prod.ext (by simp) ?_⟩
    simp at hj ⊢; linear_combination hj
  · refine ⟨(1, 1 / 2), mem_threeShifts.2 (Or.inr (Or.inl rfl)), Prod.ext (by simp) ?_⟩
    simp at hj ⊢; linear_combination hj
  · refine ⟨(-1, 1 / 2), mem_threeShifts.2 (Or.inr (Or.inr rfl)), Prod.ext (by simp) ?_⟩
    simp at hj ⊢; linear_combination hj

theorem pl_le_sum_dl_shift {s : ℂ} {w c u : ℤ × ℂ} {B : ArchimedeanParameterMultiset} (h : pl s w ≠ 0 → ∃ e ∈ B, u + e = c) : pl s w ≤ (B.map fun e => dl c (u + e)).sum := by
  by_cases h0 : pl s w = 0
  · rw [h0]; exact Nat.zero_le _
  · obtain ⟨e, he, hc⟩ := h h0
    refine (poleIndicator_le_one s w).trans ?_
    have := Multiset.single_le_sum (s := B.map fun e => dl c (u + e)) (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem _ he)
    rwa [hc, delta_self] at this

theorem count_le_poleCount (a : ArchimedeanParameterMultiset) (s : ℂ) : a.count (0, -s) ≤ pc a s := by
  rw [count_eq, poleCount_eq_sum]; exact Multiset.sum_map_le_sum_map _ _ fun w _ => dl_zero_neg_le_pl s w

theorem poleCount_mono {a b : ArchimedeanParameterMultiset} (h : a ≤ b) (s : ℂ) : pc a s ≤ pc b s := by
  obtain ⟨d, rfl⟩ := Multiset.le_iff_exists_add.1 h
  rw [poleCount_eq_sum, poleCount_eq_sum, Multiset.map_add, Multiset.sum_add]; exact Nat.le_add_right _ _

theorem tR_right (a b c : ArchimedeanParameterMultiset) : tR (tR a b) c = tR (tR a c) b := by rw [tR_assoc, tR_comm b, ← tR_assoc]

theorem poleCount_le_count {a : ArchimedeanParameterMultiset} {s : ℂ} (h : ∀ w ∈ a, -1 < s.re + w.2.re) : pc a s ≤ (tR a E3).count (0, -s) := by
  rw [poleCount_eq_sum, count_eq, sum_tR]
  exact Multiset.sum_map_le_sum_map _ _ fun w hw => pl_le_sum_dl_shift (exists_shift_eq_of_pl_ne_zero (h w hw))

theorem poleCount_dual_le_count {a : ArchimedeanParameterMultiset} {s : ℂ} (h : ∀ w ∈ a, s.re + w.2.re < 2) : pc (dualParameter a) (1 - s) ≤ (tR a (E3.map fun e => -e - (0, 1))).count (0, -s) := by
  rw [poleCount_dualParameter_eq_sum, count_eq, sum_tR]
  refine Multiset.sum_map_le_sum_map _ _ fun w hw => pl_le_sum_dl_shift fun h0 => ?_
  obtain ⟨e, he, hc⟩ := exists_shift_eq_of_pl_ne_zero (by have := h w hw; simp; linarith) h0
  refine ⟨_, Multiset.mem_map_of_mem _ he, ?_⟩
  have h1 := congrArg Prod.fst hc
  have h2 := congrArg Prod.snd hc
  simp at h1 h2
  ext
  · simp; omega
  · simp; linear_combination -h2

theorem count_filter (U p : ArchimedeanParameterMultiset) (Q : ℤ × ℂ → Prop) (c : ℤ × ℂ) (h : ∀ t ∈ U, ∀ q ∈ p, t + q = c → Q t) :
    (tR (U.filter Q) p).count c = (tR U p).count c := by
  conv_rhs => rw [← Multiset.filter_add_not Q U, tR_add, Multiset.count_add]
  have : (tR (U.filter fun t => ¬ Q t) p).count c = 0 := by
    rw [Multiset.count_eq_zero, mem_tR]
    rintro ⟨t, ht, q, hq, e⟩
    rw [Multiset.mem_filter] at ht
    exact ht.2 (h t ht.1 q hq e)
  rw [this, add_zero]

theorem le_orb (Y : ArchimedeanParameterMultiset) : Y ≤ Y.bind orb := by
  induction Y using Multiset.induction_on with
  | empty => simp
  | cons t Y ih =>
    rw [Multiset.cons_bind, ← Multiset.singleton_add]
    refine add_le_add (Multiset.singleton_le.2 ?_) ih
    unfold orb; split_ifs <;> simp

theorem mem_orb {Y : ArchimedeanParameterMultiset} {w : ℤ × ℂ} (h : w ∈ Y.bind orb) : ∃ t ∈ Y, w.2 = t.2 := by
  obtain ⟨t, ht, hw⟩ := Multiset.mem_bind.1 h
  refine ⟨t, ht, ?_⟩
  unfold orb at hw
  split_ifs at hw
  · rw [Multiset.mem_singleton.1 hw]
  · simp at hw
    rcases hw with rfl | rfl <;> rfl

theorem fin (W : ArchimedeanParameterMultiset) (s : ℂ) (h : ∀ w ∈ W, -1 < s.re + w.2.re ∧ s.re + w.2.re ≠ 0) : pc (withUnitShift W) s ≤ (bxF W).count (0, -s) := by
  rw [withUnitShift_eq_tensor, bxF, poleCount_eq_sum, count_eq, sum_tR, sum_tR]
  refine Multiset.sum_map_le_sum_map _ _ fun w hw => ?_
  obtain ⟨h1, h2⟩ := h w hw
  have h3 : pl s (w + (0, 1)) = 0 := pl_eq_zero_of_re_add_pos (by simp; linarith)
  rw [Multiset.insert_eq_cons 0, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton, h3, add_zero, add_zero]
  refine pl_le_sum_dl_shift fun h0 => ?_
  obtain ⟨e, he, hc⟩ := exists_shift_eq_of_pl_ne_zero h1 h0
  rcases mem_threeShifts.1 he with rfl | rfl | rfl
  · rw [add_zero] at hc
    subst hc
    simp at h2
  · exact ⟨_, by simp, hc⟩
  · exact ⟨_, by simp, hc⟩

end GeneralLinearForms.Proofs₂.PoleOrbitCombinatorics
