import Std

namespace ComputationReview.BoundaryLabels

/-- Fixed public order for the five possible marks of each of two kinds. -/
abbrev Marks := Fin 5 × Fin 5

def splitCode (p : Marks) : Nat := 8 * p.1.val + p.2.val
def jointCode (p : Marks) : Nat := 5 * p.1.val + p.2.val

theorem widths (p : Marks) : splitCode p < 64 ∧ jointCode p < 32 := by
  have := p.1.isLt
  have := p.2.isLt
  unfold splitCode jointCode
  constructor <;> omega

/-- Reading the two digits recovers both marks for every legal label. -/
theorem decode (p : Marks) :
    (splitCode p / 8, splitCode p % 8) = (p.1.val, p.2.val) ∧
    (jointCode p / 5, jointCode p % 5) = (p.1.val, p.2.val) := by
  have := p.2.isLt
  unfold splitCode jointCode
  constructor <;> apply Prod.ext <;> dsimp <;> omega

theorem same_report (p q : Marks) :
    (splitCode p = splitCode q ↔ p = q) ∧ (jointCode p = jointCode q ↔ p = q) := by
  have recover (h : (p.1.val, p.2.val) = (q.1.val, q.2.val)) : p = q :=
    Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
  constructor
  · constructor
    · intro h
      apply recover
      rw [← (decode p).1, h, (decode q).1]
    · rintro rfl
      rfl
  · constructor
    · intro h
      apply recover
      rw [← (decode p).2, h, (decode q).2]
    · rintro rfl
      rfl

theorem truncated_collision :
    let p : Marks := (0, 0)
    let q : Marks := (4, 0)
    p ≠ q ∧ splitCode p % 32 = splitCode q % 32 ∧ jointCode p ≠ jointCode q := by
  decide

end ComputationReview.BoundaryLabels
