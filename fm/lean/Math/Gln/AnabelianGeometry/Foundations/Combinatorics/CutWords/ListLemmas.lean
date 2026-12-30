import Mathlib
import Gln.AnabelianGeometry.Foundations.Combinatorics.CutWords.PositionWords

namespace PadicSections
namespace G
namespace ListDefaultLookup

open PositionWordConcatenation

variable {β γ : Type}

theorem positionWord_congr (e e' : ℕ → γ) (a b a' b' : ℕ) (hl : b - a = b' - a')
    (h : ∀ z, z < b - a → e (a + z) = e' (a' + z)) : LettersBetweenPositions e a b = LettersBetweenPositions e' a' b' := by
  unfold LettersBetweenPositions
  rw [← hl]
  apply List.map_congr_left
  intro z hz
  exact h z (List.mem_range.1 hz)

theorem positionWord_getD_eq_map (l : List β) (dflt : β) (f : β → γ) :
    LettersBetweenPositions (fun x => f (l.getD x dflt)) 0 l.length = l.map f := by
  unfold LettersBetweenPositions
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.getElem_map, List.getElem_range, Nat.zero_add, Nat.sub_zero]
    rw [List.getD_eq_getElem _ _ (by simpa using h2)]

theorem getD_pre (l l' : List β) (dflt : β) (x : ℕ) (hx : x < l.length) :
    (l ++ l').getD x dflt = l.getD x dflt := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hx, List.getElem_append_left hx]

theorem getD_append_length_add (l l' : List β) (dflt : β) (x : ℕ) :
    (l ++ l').getD (l.length + x) dflt = l'.getD x dflt := by
  by_cases hx : x < l'.length
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ hx,
      List.getElem_append_right (by omega)]
    congr 1; omega
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_mem (l : List β) (dflt : β) (x : ℕ) (hx : x < l.length) : l.getD x dflt ∈ l := by
  rw [List.getD_eq_getElem _ _ hx]; exact List.getElem_mem hx

end ListDefaultLookup
end G
end PadicSections
