import Mathlib
import Gln.AnabelianGeometry.Foundations.Combinatorics.CutWords.PatternPositions
import Gln.AnabelianGeometry.Foundations.Combinatorics.CutWords.DigitLetterLifts
import Gln.AnabelianGeometry.Foundations.Combinatorics.CutWords.ListLemmas

noncomputable section

namespace PadicSections
namespace G
namespace BlockLists

open KummerReductionSourceData DigitBackgroundSet BlockPositionFacts DigitLetterLifts PositionWordConcatenation ListDefaultLookup

variable {K : Type} [Field K]

def liftedBlockLetter (X : Src K) (hq : 0 < qq X) (blk : List (Fin 3 → ℕ)) (x : ℕ) : SiV X :=
  targetLetterOfDigits X hq (blk.getD x (fun _ => 0))

theorem blk_lists (X : Src K) (hq : 0 < qq X) (wj : Fin X.J → List (Idx X.J X.t → ℕ))
    (f1 ga0 : List (Fin 3 → ℕ)) (N nn : ℕ) (d : ℕ → Fin 3 → ℕ) (j : Fin X.J) (bj qj a : ℕ)
    (h1 : bj + f1.length ≤ qj)
    (h2 : qj + (wj j).length + f1.length ≤ bj + (blkOf X wj f1 (ga0 ++ f1) N).length)
    (hA3 : ∀ x (hx : x < (wj j).length), uL X nn d (qj + x) = (wj j).get ⟨x, hx⟩)
    (hA5 : ∀ y, DigitBackgroundSet.prj j (uL X nn d y) = d ((a + y) % nn))
    (hA6 : ∀ x (hx : x < (blkOf X wj f1 (ga0 ++ f1) N).length),
      d ((a + (bj + x)) % nn) = (blkOf X wj f1 (ga0 ++ f1) N).get ⟨x, hx⟩)
    (hwq : ∀ j', ∀ l ∈ wj j', ∀ idx, l idx < qq X) (hf1q : ∀ l ∈ f1, ∀ w, l w < qq X)
    (hga0q : ∀ l ∈ ga0, ∀ w, l w < qq X) (hwG : ∀ j', WordOperatorStatements.DigitWordLettersInG X ((wj j').map (DigitBackgroundSet.prj j')))
    (hga0G : WordOperatorStatements.DigitWordLettersInG X ga0) :
    (∀ z, z < (blkOf X wj f1 (ga0 ++ f1) N).length →
      targetLetterOfDigits X hq (DigitBackgroundSet.prj j (uL X nn d (bj + z))) = liftedBlockLetter X hq (blkOf X wj f1 (ga0 ++ f1) N) z) ∧
    LettersBetweenPositions (liftedBlockLetter X hq (blkOf X wj f1 (ga0 ++ f1) N)) 0 f1.length = f1.map (targetLetterOfDigits X hq) ∧
    LettersBetweenPositions (liftedBlockLetter X hq (blkOf X wj f1 (ga0 ++ f1) N)) ((blkOf X wj f1 (ga0 ++ f1) N).length - f1.length)
      (blkOf X wj f1 (ga0 ++ f1) N).length = f1.map (targetLetterOfDigits X hq) ∧
    LettersBetweenPositions (liftedBlockLetter X hq (blkOf X wj f1 (ga0 ++ f1) N)) (qj - bj) (qj - bj + (wj j).length) =
      ((wj j).map (sourceLetterOfDigits X hq)).map (KummerReductionSourceData.prj X j) ∧
    (∀ y, f1.length ≤ y → y < (blkOf X wj f1 (ga0 ++ f1) N).length - f1.length →
      liftedBlockLetter X hq (blkOf X wj f1 (ga0 ++ f1) N) y ∈ GapLetters X) ∧
    (∀ l ∈ blkOf X wj f1 (ga0 ++ f1) N, ∀ w, l w < qq X) := by
  set blk := blkOf X wj f1 (ga0 ++ f1) N with hblk
  set mid := (List.finRange X.J).flatMap
      (fun j => (List.replicate N ((wj j).map (DigitBackgroundSet.prj j))).flatten) with hmid
  have hblk2 : blk = (f1 ++ mid) ++ (ga0 ++ f1) := by simp only [hblk, blkOf, hmid]
  have hblk3 : blk = ((f1 ++ mid) ++ ga0) ++ f1 := by simp only [hblk2, List.append_assoc]
  have hb4 : blk = f1 ++ ((mid ++ ga0) ++ f1) := by simp only [hblk2, List.append_assoc]
  have hblen : blk.length = f1.length + mid.length + (ga0.length + f1.length) := by
    rw [hblk2]; simp only [List.length_append]
  have hej : ∀ z, z < blk.length → targetLetterOfDigits X hq (DigitBackgroundSet.prj j (uL X nn d (bj + z))) = liftedBlockLetter X hq blk z := by
    intro z hz
    rw [hA5, hA6 z hz]
    show _ = targetLetterOfDigits X hq (blk.getD z _)
    rw [List.getD_eq_getElem _ _ hz]
    rfl
  refine ⟨hej, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← positionWord_getD_eq_map f1 (fun _ => 0) (targetLetterOfDigits X hq)]
    apply positionWord_congr _ _ _ _ _ _ rfl
    intro z hz
    simp only [liftedBlockLetter, Nat.zero_add]
    congr 1
    rw [hblk2, getD_pre _ _ _ _ (by simp; omega), getD_pre _ _ _ _ (by omega)]
  · rw [← positionWord_getD_eq_map f1 (fun _ => 0) (targetLetterOfDigits X hq)]
    apply positionWord_congr _ _ _ _ _ _ (by omega)
    intro z hz
    simp only [liftedBlockLetter, Nat.zero_add]
    congr 1
    have hl3 : ((f1 ++ mid) ++ ga0).length = blk.length - f1.length := by
      rw [hblen]; simp only [List.length_append]; omega
    rw [← hl3, hblk3, getD_append_length_add]
  · rw [List.map_map]
    rw [show (KummerReductionSourceData.prj X j ∘ sourceLetterOfDigits X hq) = fun l => targetLetterOfDigits X hq (DigitBackgroundSet.prj j l) from rfl]
    rw [← positionWord_getD_eq_map (wj j) (fun _ => 0) (fun l => targetLetterOfDigits X hq (DigitBackgroundSet.prj j l))]
    apply positionWord_congr _ _ _ _ _ _ (by omega)
    intro z hz
    rw [Nat.zero_add, ← hej (qj - bj + z) (by omega), show bj + (qj - bj + z) = qj + z by omega,
      hA3 z (by omega), List.getD_eq_getElem _ _ (by omega)]
    rfl
  · intro y h1 h2
    have hmem : blk.getD y (fun _ => 0) ∈ mid ++ ga0 := by
      rw [hb4, show y = f1.length + (y - f1.length) by omega, getD_append_length_add, getD_pre _ _ _ _ (by
        simp only [List.length_append]; omega)]
      exact getD_mem _ _ _ (by simp only [List.length_append]; omega)
    simp only [liftedBlockLetter]
    rcases List.mem_append.1 hmem with h | h
    · obtain ⟨j', -, hj'⟩ := List.mem_flatMap.1 h
      obtain ⟨l', hl', hl'e⟩ := List.mem_flatten.1 hj'
      obtain ⟨-, rfl⟩ := List.mem_replicate.1 hl'
      have hq' : ∀ a ∈ (wj j').map (DigitBackgroundSet.prj j'), ∀ w, a w < qq X := by
        intro a ha w
        obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 ha
        exact hwq j' l0 hl0 _
      exact hwG j' _ (hasTargetDigitLetters_map_targetLetterOfDigits X hq _ hq') _ (List.mem_map_of_mem hl'e)
    · exact hga0G _ (hasTargetDigitLetters_map_targetLetterOfDigits X hq _ hga0q) _ (List.mem_map_of_mem h)
  · intro l hl w
    rw [hblk2] at hl
    simp only [List.mem_append] at hl
    rcases hl with (h | h) | (h | h)
    · exact hf1q l h w
    · obtain ⟨j', -, hj'⟩ := List.mem_flatMap.1 h
      obtain ⟨l', hl', hl'e⟩ := List.mem_flatten.1 hj'
      obtain ⟨-, rfl⟩ := List.mem_replicate.1 hl'
      obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl'e
      exact hwq j' l0 hl0 _
    · exact hga0q l h w
    · exact hf1q l h w

end BlockLists
end G
end PadicSections
