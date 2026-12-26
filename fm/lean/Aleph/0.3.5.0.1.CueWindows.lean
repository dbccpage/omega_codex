import Init.Omega

/-!
# Aleph.«0.3.5.0.1.CueWindows»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U0/CueWindows.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/

namespace Unpointed.CueWindows

/-- Frame onsets use a common integer clock. Offsets and the error bound are
agreed before the take. The endpoints of the response window count. -/
def Fits (center response error : Int) : Prop :=
  center - error ≤ response ∧ response ≤ center + error

/-- There is an integer response frame compatible with either cue model
exactly when their centers are at most twice the tolerance apart. -/
theorem possible_overlap (lean beat error : Int) :
    (∃ response, Fits lean response error ∧ Fits beat response error) ↔
      lean - beat ≤ 2 * error ∧ beat - lean ≤ 2 * error := by
  constructor
  · rintro ⟨r, ⟨hl₁, hl₂⟩, ⟨hb₁, hb₂⟩⟩
    omega
  · rintro ⟨hl, hb⟩
    by_cases h : lean ≤ beat
    · exact ⟨beat - error, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · exact ⟨lean - error, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

theorem touching_windows (lean error : Int) (he : 0 ≤ error) :
    Fits lean (lean + error) error ∧ Fits (lean + 2 * error) (lean + error) error := by
  unfold Fits
  omega

example : Fits 104 105 1 ∧ Fits 106 105 1 := by unfold Fits; decide
example : Fits 104 105 1 ∧ ¬ Fits 107 105 1 := by unfold Fits; decide
example : ¬ Fits 104 110 1 ∧ ¬ Fits 107 110 1 := by unfold Fits; decide

end Unpointed.CueWindows
