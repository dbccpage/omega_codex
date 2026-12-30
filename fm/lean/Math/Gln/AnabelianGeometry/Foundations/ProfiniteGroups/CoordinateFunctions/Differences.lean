import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.WeightFiltration.WordWeights

noncomputable section

namespace PadicSections
namespace G
namespace HasNonzeroRiemannRochSpace

open scoped BigOperators

theorem one_le_wt₂ {d : ℕ} (i : Fin d) : 1 ≤ wt i := by
  unfold wt; split_ifs <;> omega

theorem wt_le_two {d : ℕ} (i : Fin d) : wt i ≤ 2 := by
  unfold wt; split_ifs <;> omega

theorem wtw_nil {d : ℕ} : wordWeight₂ ([] : List (Fin d)) = 0 := by simp [wordWeight₂]

theorem wtw_cons {d : ℕ} (i : Fin d) (w : List (Fin d)) :
    wordWeight₂ (i :: w) = wt i + wordWeight₂ w := by simp [wordWeight₂]

theorem wtw_append {d : ℕ} (u v : List (Fin d)) :
    wordWeight₂ (u ++ v) = wordWeight₂ u + wordWeight₂ v := by simp [wordWeight₂]

theorem length_le_wtw {d : ℕ} (w : List (Fin d)) : w.length ≤ wordWeight₂ w := by
  induction w with
  | nil => simp [wordWeight₂]
  | cons i w ih => rw [wtw_cons]; have := one_le_wt₂ i; simp; omega

theorem wtw_eq_take_add_drop {d : ℕ} (w : List (Fin d)) (t : ℕ) :
    wordWeight₂ w = wordWeight₂ (w.take t) + wordWeight₂ (w.drop t) := by
  rw [← wtw_append, List.take_append_drop]

theorem Dw_finset_sum_mul {F : Type} [Group F] {d : ℕ} (x : Fin d → F) {A : Type} [CommRing A]
    {T : Type} (s : Finset T) (c : T → A) (w : List (Fin d)) :
    ∀ f : T → F → A, IteratedWordDifference x w (fun g => ∑ t ∈ s, c t * f t g) =
      fun g => ∑ t ∈ s, c t * IteratedWordDifference x w (f t) g := by
  induction w with
  | nil => intro f; rfl
  | cons i w ih =>
    intro f
    have h : D x i (fun g => ∑ t ∈ s, c t * f t g) =
        fun g => ∑ t ∈ s, c t * D x i (f t) g := by
      funext g; simp only [D, ← Finset.sum_sub_distrib, mul_sub]
    show IteratedWordDifference x w (D x i _) = _
    rw [h, ih]; rfl

theorem Dw_wsum_mul {F : Type} [Group F] {d : ℕ} (x : Fin d → F) {A : Type} [CommRing A]
    (k : ℕ) (c : List (Fin d) → A) (w : List (Fin d)) :
    ∀ f : List (Fin d) → F → A, IteratedWordDifference x w (fun g => sumOverWordsWeightLe k (fun u => c u * f u g)) =
      fun g => sumOverWordsWeightLe k (fun u => c u * IteratedWordDifference x w (f u) g) := by
  induction w with
  | nil => intro f; rfl
  | cons i w ih =>
    intro f
    have h : D x i (fun g => sumOverWordsWeightLe k (fun u => c u * f u g)) =
        fun g => sumOverWordsWeightLe k (fun u => c u * D x i (f u) g) := by
      funext g; simp only [D, sumOverWordsWeightLe, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun u _ => ?_
      split_ifs <;> ring
    show IteratedWordDifference x w (D x i _) = _
    rw [h, ih]; rfl

theorem difference_fi_eq_sum_take_mul_drop (l : ℕ) [Fact l.Prime] {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] {d : ℕ} (x : Fin d → F) (fi : List (Fin d) → F → ℤ_[l])
    (hfi : IsWordCoordinateSystem l x fi) (de : F ≃ₜ* F) (i : Fin d) (w : List (Fin d)) :
    D x i (fun g => fi w (de g)) = fun g =>
      ∑ t ∈ Finset.Ico 1 (w.length + 1), fi (w.take t) (de (x i)) * fi (w.drop t) (de g) := by
  funext g
  simp only [D]
  rw [map_mul, hfi.2.2.2.2, Finset.sum_range_succ', Finset.sum_Ico_eq_sum_range]
  simp only [List.take_zero, List.drop_zero, hfi.2.1, one_mul, add_sub_cancel_right,
    Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Nat.add_comm 1 t]

theorem Dw_fi_eq_sum_take_mul_Dw_drop (l : ℕ) [Fact l.Prime] {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] {d : ℕ} (x : Fin d → F) (fi : List (Fin d) → F → ℤ_[l])
    (hfi : IsWordCoordinateSystem l x fi) (de : F ≃ₜ* F) (i : Fin d) (w w' : List (Fin d)) :
    IteratedWordDifference x (i :: w') (fun g => fi w (de g)) = fun g =>
      ∑ t ∈ Finset.Ico 1 (w.length + 1),
        fi (w.take t) (de (x i)) * IteratedWordDifference x w' (fun g => fi (w.drop t) (de g)) g := by
  show IteratedWordDifference x w' (D x i _) = _
  rw [difference_fi_eq_sum_take_mul_drop l x fi hfi de i w]
  exact Dw_finset_sum_mul x _ (fun t => fi (w.take t) (de (x i))) w'
    (fun t g => fi (w.drop t) (de g))

end HasNonzeroRiemannRochSpace
end G
end PadicSections
