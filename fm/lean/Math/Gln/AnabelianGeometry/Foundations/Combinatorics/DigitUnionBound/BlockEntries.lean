import Mathlib
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitPatterns.Reduction
import Gln.AnabelianGeometry.Foundations.Combinatorics.DigitUnionBound.CyclicMatching

noncomputable section

namespace PadicSections
namespace G
namespace BackgroundBlockBounds

open Finset KummerReductionSourceData DigitBackgroundSet CyclicPositionMatching

variable {K : Type} [Field K]

theorem exists_eq_of_mem_backgroundLetters {q : ℕ} {l : Fin 3 → ℕ} (h : l ∈ backgroundLetters q) :
    ∃ d, d < q ∧ (l = ![d, 0, q - 1] ∨ l = ![d, q - 1, 0] ∨ l = ![d, q - 1, q - 1]) := by
  unfold backgroundLetters at h
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] at h
  obtain ⟨d, hd, h⟩ := h
  exact ⟨d, hd, h⟩

theorem apply_lt_of_mem_backgroundLetters {q : ℕ} {l : Fin 3 → ℕ} (h : l ∈ backgroundLetters q) : ∀ w, l w < q := by
  obtain ⟨d, hd, h⟩ := exists_eq_of_mem_backgroundLetters h
  intro w
  rcases h with rfl | rfl | rfl <;> fin_cases w <;> simp <;> omega

theorem bgF_inBackground {q : ℕ} {l : Fin 3 → ℕ} (h : l ∈ backgroundLetters q) : InBackground q l := by
  obtain ⟨d, hd, h⟩ := exists_eq_of_mem_backgroundLetters h
  rcases h with rfl | rfl | rfl <;> simp [InBackground, hd]

theorem zero_zero_pred_mem_backgroundLetters (q : ℕ) (hq : 1 < q) : (![0, 0, q - 1] : Fin 3 → ℕ) ∈ backgroundLetters q := by
  unfold backgroundLetters; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨0, by omega, Or.inl rfl⟩

theorem one_pred_zero_mem_backgroundLetters (q : ℕ) (hq : 1 < q) : (![1, q - 1, 0] : Fin 3 → ℕ) ∈ backgroundLetters q := by
  unfold backgroundLetters; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨1, by omega, Or.inr (Or.inl rfl)⟩

theorem zero_zero_pred_apply_ne_one_pred_zero_apply (q : ℕ) (hq : 1 < q) (w : Fin 3) :
    (![0, 0, q - 1] : Fin 3 → ℕ) w ≠ (![1, q - 1, 0] : Fin 3 → ℕ) w := by
  fin_cases w <;> simp <;> omega

theorem blk_lt (X : Src K) (wj : Fin X.J → List (Idx X.J X.t → ℕ)) (f1 f2 : List (Fin 3 → ℕ)) (N : ℕ)
    (h1 : ∀ l ∈ f1, ∀ w, l w < qq X) (h2 : ∀ l ∈ f2, ∀ w, l w < qq X)
    (hw : ∀ j, ∀ l ∈ wj j, ∀ idx, l idx < qq X) :
    ∀ l ∈ blkOf X wj f1 f2 N, ∀ w, l w < qq X := by
  intro l hl w
  unfold blkOf at hl
  simp only [List.mem_append, List.mem_flatMap, List.mem_flatten, List.mem_replicate] at hl
  rcases hl with (hl | ⟨j, _, m, ⟨_, hm⟩, hl⟩) | hl
  · exact h1 l hl w
  · subst hm
    obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
    exact hw j l' hl' _
  · exact h2 l hl w

theorem blk_get (X : Src K) (wj : Fin X.J → List (Idx X.J X.t → ℕ)) (f1 f2 : List (Fin 3 → ℕ)) (N : ℕ)
    (j : Fin X.J) (c x : ℕ) (hc : c < N) (hx : x < (wj j).length) :
    (blkOf X wj f1 f2 N)[offOf X wj f1 N j + c * (wj j).length + x]? = some (prj j ((wj j).get ⟨x, hx⟩)) := by
  unfold blkOf offOf
  have hg := flatMap_get X.J (fun j => (List.replicate N ((wj j).map (prj j))).flatten) j
    (c * (wj j).length + x) (by
      simp only [List.length_flatten, List.map_replicate, List.sum_replicate, List.length_map,
        smul_eq_mul]
      nlinarith)
  have hs : (∑ j' : Fin X.J, if j' < j then
      ((List.replicate N ((wj j').map (prj j'))).flatten).length else 0) =
      N * ∑ j' : Fin X.J, if j' < j then (wj j').length else 0 := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j' _
    split_ifs <;> simp [List.length_flatten, List.map_replicate, List.sum_replicate]
  rw [hs] at hg
  have hr := getElem_opt_flatten_replicate_mul_add ((wj j).map (prj j)) N c x hc (by simpa using hx)
  rw [List.length_map] at hr
  rw [hr] at hg
  rw [List.append_assoc, List.getElem?_append_right (by omega)]
  have hlt : N * (∑ j' : Fin X.J, if j' < j then (wj j').length else 0) + (c * (wj j).length + x) <
      ((List.finRange X.J).flatMap (fun j => (List.replicate N ((wj j).map (prj j))).flatten)).length := by
    by_contra hcon
    rw [List.getElem?_eq_none (by omega)] at hg
    simp at hg
    omega
  rw [List.getElem?_append_left (by omega)]
  rw [show f1.length + N * (∑ j' : Fin X.J, if j' < j then (wj j').length else 0) + c * (wj j).length + x
      - f1.length = N * (∑ j' : Fin X.J, if j' < j then (wj j').length else 0) + (c * (wj j).length + x) by omega]
  rw [hg]; simp [List.getElem?_eq_getElem hx]

end BackgroundBlockBounds
end G
end PadicSections

