import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaPoleCount.PoleIndicatorEntry

open Complex
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaPoleCount_box
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.GammaPoleCount

theorem poleIndicator_shift_identity (s : ℂ) (w : ℤ × ℂ) : pl s w + pl s (w + (0, 1)) = pl s (w + (1, 1 / 2)) + pl s (w + (-1, 1 / 2)) + dl (0, -s) w ∧
    pl (1 - s) (-w) + pl (1 - s) (-(w + (0, 1))) = pl (1 - s) (-(w + (1, 1 / 2))) + pl (1 - s) (-(w + (-1, 1 / 2))) + dl (0, -s) w := by
  by_cases h : ∃ m : ℤ, s + w.2 + w.1 / 2 = m
  · obtain ⟨m, h⟩ := h
    have h1 : s + (w + (0, 1)).2 + (w + ((0, 1) : ℤ × ℂ)).1 / 2 = (m + 1 : ℤ) := by simp; linear_combination h
    have h2 : s + (w + (1, 1 / 2)).2 + (w + ((1, 1 / 2) : ℤ × ℂ)).1 / 2 = (m + 1 : ℤ) := by simp; linear_combination h
    have h3 : s + (w + (-1, 1 / 2)).2 + (w + ((-1, 1 / 2) : ℤ × ℂ)).1 / 2 = m := by simp; linear_combination h
    rw [poleIndicator_entry_aux h, poleIndicator_entry_aux h1, poleIndicator_entry_aux h2, poleIndicator_entry_aux h3, poleIndicator_dual_of_int h, poleIndicator_dual_of_int h1, poleIndicator_dual_of_int h2, poleIndicator_dual_of_int h3, delta_of_int h]
    simp only [Prod.fst_add]
    constructor <;> split_ifs <;> omega
  · push Not at h
    have h1 : ∀ m : ℤ, s + (w + (0, 1)).2 + (w + ((0, 1) : ℤ × ℂ)).1 / 2 ≠ m := fun m hm => h (m - 1) (by simp at hm ⊢; linear_combination hm)
    have h2 : ∀ m : ℤ, s + (w + (1, 1 / 2)).2 + (w + ((1, 1 / 2) : ℤ × ℂ)).1 / 2 ≠ m := fun m hm => h (m - 1) (by simp at hm ⊢; linear_combination hm)
    have h3 : ∀ m : ℤ, s + (w + (-1, 1 / 2)).2 + (w + ((-1, 1 / 2) : ℤ × ℂ)).1 / 2 ≠ m := fun m hm => h m (by simp at hm ⊢; linear_combination hm)
    rw [pl_eq_zero_of_ne_int h, pl_eq_zero_of_ne_int h1, pl_eq_zero_of_ne_int h2, pl_eq_zero_of_ne_int h3, poleIndicator_dual_of_not_int h, poleIndicator_dual_of_not_int h1, poleIndicator_dual_of_not_int h2, poleIndicator_dual_of_not_int h3, dl_eq_zero_of_ne_int h]
    simp

theorem sum_tensor_withUnitShift (f : ℤ × ℂ → ℕ) (Y p : ArchimedeanParameterMultiset) : ((tR (withUnitShift Y) p).map f).sum = ((tR Y p).map fun w => f w + f (w + (0, 1))).sum := by
  rw [withUnitShift_eq_tensor, tR_assoc, tR_comm _ p, ← tR_assoc, sum_tR]; simp

theorem sum_tensor_halfShifts (f : ℤ × ℂ → ℕ) (Y p : ArchimedeanParameterMultiset) : ((tR (bxF Y) p).map f).sum = ((tR Y p).map fun w => f (w + (1, 1 / 2)) + f (w + (-1, 1 / 2))).sum := by
  rw [bxF, tR_assoc, tR_comm _ p, ← tR_assoc, sum_tR]; simp

def nN (w : ℂ) : ℕ := if ∃ j : ℕ, w = -j then 1 else 0
def nZ (w : ℂ) : ℕ := if ∃ m : ℤ, w = m then 1 else 0

theorem nN_int (m : ℤ) : nN m = if m ≤ 0 then 1 else 0 := by
  unfold nN
  congr 1; apply propext
  constructor
  · rintro ⟨j, hj⟩
    have : m = -j := by exact_mod_cast hj
    omega
  · intro h
    refine ⟨(-m).toNat, ?_⟩
    have : m = -((-m).toNat : ℤ) := by omega
    exact_mod_cast congrArg (Int.cast (R := ℂ)) this

theorem poleIndicator_add_eq_dual (s : ℂ) (w : ℤ × ℂ) : pl s w + nZ (s + w.2 + w.1 / 2) = pl (1 - s) (-w) + nN (s + w.2 + w.1 / 2) + nN (s + w.2 - w.1 / 2) := by
  by_cases h : ∃ m : ℤ, s + w.2 + w.1 / 2 = m
  · rw [nZ, if_pos h]
    obtain ⟨m, h⟩ := h
    have h1 : s + w.2 - w.1 / 2 = (m - w.1 : ℤ) := by push_cast; linear_combination h
    rw [poleIndicator_entry_aux h, poleIndicator_dual_of_int h, h, h1, nN_int, nN_int]
    split_ifs <;> omega
  · rw [nZ, if_neg h]
    push Not at h
    rw [pl_eq_zero_of_ne_int h, poleIndicator_dual_of_not_int h, nN, nN, if_neg, if_neg]
    · rintro ⟨j, hj⟩
      exact h (w.1 - j) (by push_cast; linear_combination hj)
    · rintro ⟨j, hj⟩
      exact h (-j) (by push_cast; linear_combination hj)

theorem poleCount_tensor_eq_dual_add (c a : ArchimedeanParameterMultiset) (s : ℂ) (ha : IsSignSymmetricList a) :
    pc (tR c a) s + (c.map fun x => ((pR a).map fun u => nZ (s + x.2 + x.1 / 2 + u)).sum).sum =
      pc (dualParameter (tR c a)) (1 - s) + (c.map fun x => ((pR a).map fun u => nN (s + x.2 + x.1 / 2 + u) + nN (s + x.2 - x.1 / 2 + u)).sum).sum := by
  rw [poleCount_eq_sum, poleCount_dualParameter_eq_sum, sum_tR, sum_tR, ← Multiset.sum_map_add, ← Multiset.sum_map_add]
  refine congrArg _ (Multiset.map_congr rfl fun x _ => ?_)
  have h2 : ((pR a).map fun u => nN (s + x.2 - x.1 / 2 + u)) = a.map fun y => nN (s + (x + y).2 - (x + y).1 / 2) := by
    conv_lhs => rw [← ha]
    simp only [pR, Multiset.map_map]
    refine Multiset.map_congr rfl fun y _ => ?_
    simp only [Function.comp, Prod.fst_add, Prod.snd_add]
    congr 1; push_cast; ring
  rw [Multiset.sum_map_add, h2]
  simp only [pR, Multiset.map_map]
  rw [← Multiset.sum_map_add, ← Multiset.sum_map_add, ← Multiset.sum_map_add]
  refine congrArg _ (Multiset.map_congr rfl fun y _ => ?_)
  have h3 : s + x.2 + x.1 / 2 + (y.1 / 2 + y.2) = s + (x + y).2 + (x + y).1 / 2 := by simp; ring
  simp only [Function.comp, h3]
  rw [poleIndicator_add_eq_dual, add_assoc]

theorem swap (c a b : ArchimedeanParameterMultiset) (s : ℂ) (ha : IsSignSymmetricList a) (hb : IsSignSymmetricList b) (h : pR a = pR b) :
    pc (tR c a) s + pc (dualParameter (tR c b)) (1 - s) = pc (tR c b) s + pc (dualParameter (tR c a)) (1 - s) := by
  have h1 := poleCount_tensor_eq_dual_add c a s ha
  have h2 := poleCount_tensor_eq_dual_add c b s hb
  rw [h] at h1
  omega

theorem main : GammaPoleCount.St_box := by
  refine ⟨fun Y p s => ⟨?_, ?_⟩, fun Y => ⟨?_, fun h => ⟨?_, ?_⟩⟩, fun c a b s => swap c a b s⟩
  · rw [poleCount_eq_sum, poleCount_eq_sum, count_eq, sum_tensor_withUnitShift, sum_tensor_halfShifts, ← Multiset.sum_map_add]
    exact congrArg _ (Multiset.map_congr rfl fun w _ => (poleIndicator_shift_identity s w).1)
  · rw [poleCount_dualParameter_eq_sum, poleCount_dualParameter_eq_sum, count_eq, sum_tensor_withUnitShift, sum_tensor_halfShifts, ← Multiset.sum_map_add]
    exact congrArg _ (Multiset.map_congr rfl fun w _ => (poleIndicator_shift_identity s w).2)
  · rw [withUnitShift_eq_tensor, bxF, pR_tR_eq_bind_map_add, pR_tR_eq_bind_map_add]
    have : pR {0, (0, 1)} = pR {(1, 1 / 2), (-1, 1 / 2)} := by
      rw [Multiset.pair_comm]
      simp only [pR, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
      norm_num
    rw [this]
  · rw [withUnitShift_eq_tensor]; exact Sy_tR_of_Sy h (by simp [IsSignSymmetricList])
  · refine Sy_tR_of_Sy h ?_
    unfold IsSignSymmetricList
    conv_rhs => rw [Multiset.pair_comm]
    simp

end GeneralLinearForms.Proofs₂.GammaPoleCount_box
