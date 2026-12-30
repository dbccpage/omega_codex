import Gln.AnabelianGeometry.Foundations.LieTheory.LyndonWords.IntermediateStatementsKey

namespace PadicSections
namespace G

namespace LyndonMinimalSplit

variable {X : Type} [LinearOrder X]

theorem min_exists (w : List X) (hw : 2 ≤ w.length) :
    ∃ k0, 0 < k0 ∧ k0 < w.length ∧ ∀ k, 0 < k → k < w.length → w.drop k0 ≤ w.drop k := by
  have hne : (Finset.Ioo 0 w.length).Nonempty := ⟨1, by simp; omega⟩
  obtain ⟨k0, hk0, hmin⟩ := Finset.exists_min_image _ (fun k => w.drop k) hne
  simp only [Finset.mem_Ioo] at hk0
  exact ⟨k0, hk0.1, hk0.2, fun k h1 h2 => hmin k (by simp; omega)⟩

theorem isLyndon_drop_of_minimal (w : List X) (k0 : ℕ) (h1 : 0 < k0) (h2 : k0 < w.length)
    (hmin : ∀ k, 0 < k → k < w.length → w.drop k0 ≤ w.drop k) : LyndonWordBrackets.IsLyndon (w.drop k0) := by
  refine ⟨?_, ?_⟩
  · intro h; have := congrArg List.length h; simp at this; omega
  · intro j hj hjl
    simp only [List.length_drop] at hjl
    rw [List.drop_drop]
    have hle := hmin (k0 + j) (by omega) (by omega)
    refine lt_of_le_of_ne hle ?_
    intro h; have := congrArg List.length h; simp at this; omega

theorem ex (w : List X) (hw : 2 ≤ w.length) :
    ∃ k, 0 < k ∧ k < w.length ∧ LyndonWordBrackets.IsLyndon (w.drop k) := by
  obtain ⟨k0, h1, h2, hmin⟩ := min_exists w hw
  exact ⟨k0, h1, h2, isLyndon_drop_of_minimal w k0 h1 h2 hmin⟩

open Classical in
theorem split_eq (w : List X) (hw : 2 ≤ w.length) :
    LyndonWordBrackets.split w = Nat.find (ex w hw) := by
  unfold LyndonWordBrackets.split; rw [dif_pos (ex w hw)]

open Classical in
theorem split_spec (w : List X) (hw : 2 ≤ w.length) :
    0 < LyndonWordBrackets.split w ∧ LyndonWordBrackets.split w < w.length ∧ LyndonWordBrackets.IsLyndon (w.drop (LyndonWordBrackets.split w)) := by
  rw [split_eq w hw]; exact Nat.find_spec (ex w hw)

open Classical in
theorem split_min (w : List X) (hw : 2 ≤ w.length) :
    ∀ k, 0 < k → k < w.length → w.drop (LyndonWordBrackets.split w) ≤ w.drop k := by
  obtain ⟨k0, h1, h2, hmin⟩ := min_exists w hw
  have hz := isLyndon_drop_of_minimal w k0 h1 h2 hmin
  have hs : LyndonWordBrackets.split w ≤ k0 := by rw [split_eq w hw]; exact Nat.find_min' _ ⟨h1, h2, hz⟩
  obtain ⟨s1, s2, hv⟩ := split_spec w hw
  rcases lt_or_eq_of_le hs with hlt | heq
  · exfalso
    have hvz := hv.2 (k0 - LyndonWordBrackets.split w) (by omega) (by simp; omega)
    rw [List.drop_drop, show LyndonWordBrackets.split w + (k0 - LyndonWordBrackets.split w) = k0 by omega] at hvz
    exact absurd (hmin _ s1 s2) (not_le.mpr hvz)
  · rw [heq]; exact hmin

theorem split_bounds (w : List X) (hw : 2 ≤ w.length) : 0 < LyndonWordBrackets.split w ∧ LyndonWordBrackets.split w < w.length :=
  ⟨(split_spec w hw).1, (split_spec w hw).2.1⟩

end LyndonMinimalSplit

end G
end PadicSections
