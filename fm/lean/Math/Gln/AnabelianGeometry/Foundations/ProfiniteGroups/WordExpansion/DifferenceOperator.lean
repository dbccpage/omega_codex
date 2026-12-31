import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.WeightFiltration.WordWeights

noncomputable section

namespace PadicSections
namespace G
namespace HasNonzeroRiemannRochSpace

open scoped BigOperators

theorem wordCoeff_generator_mul (l : ℕ) [Fact l.Prime] {F : Type} [Group F] [TopologicalSpace F] {d : ℕ}
    (x : Fin d → F) (fi : List (Fin d) → F → ℤ_[l]) (hP : IsWordCoordinateSystem l x fi) (i : Fin d)
    (w : List (Fin d)) (g : F) :
    fi w (x i * g) = fi w g + (match w with
      | [] => 0
      | j :: w' => if j = i then fi w' g else 0) := by
  obtain ⟨_, h0, _, hx, hm⟩ := hP
  rw [hm]
  cases w with
  | nil => simp [hx]
  | cons j w' =>
    rw [Finset.sum_range_succ']
    simp only [List.length_cons]
    rw [Finset.sum_range_succ']
    have hrest : ∀ t ∈ Finset.range w'.length,
        fi (List.take (t + 1 + 1) (j :: w')) (x i) * fi (List.drop (t + 1 + 1) (j :: w')) g = 0 := by
      intro t ht
      have hlt : t < w'.length := Finset.mem_range.mp ht
      have hne : List.take (t + 1) w' ≠ [] := by
        intro h
        rw [List.take_eq_nil_iff] at h
        rcases h with h | h
        · omega
        · subst h; simp at hlt
      have : ¬ (List.take (t + 1 + 1) (j :: w') = [] ∨ List.take (t + 1 + 1) (j :: w') = [i]) := by
        rw [List.take_succ_cons]
        simp only [List.cons_ne_nil, false_or, List.cons.injEq, not_and]
        intro _ h
        exact hne h
      rw [hx, if_neg this, zero_mul]
    rw [Finset.sum_eq_zero hrest]
    by_cases hj : j = i
    · subst hj; simp [hx, add_comm]
    · simp [hx, hj, add_comm]

theorem difference_wordFunction (l : ℕ) [Fact l.Prime] {F : Type} [Group F] [TopologicalSpace F] {d : ℕ}
    (x : Fin d → F) (fi : List (Fin d) → F → ℤ_[l]) (hP : IsWordCoordinateSystem l x fi) (i : Fin d)
    (w : List (Fin d)) (g : F) :
    D x i (fi w) g = match w with
      | [] => 0
      | j :: w' => if j = i then fi w' g else 0 := by
  simp only [D]
  rw [wordCoeff_generator_mul l x fi hP i w g]
  abel

end HasNonzeroRiemannRochSpace
end G
end PadicSections
