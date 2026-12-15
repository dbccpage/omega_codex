import Computation.BinaryTMClock

namespace ComputationReview.UnaryTapeCost

open OmegaCodex.Computation.TuringRewriting
open OmegaCodex.Computation.BinaryTMClock

private def marks (xs : List Cell) : Nat := (xs.filterMap id).length

private def occupied : Cell → Nat
  | none => 0
  | some _ => 1

private theorem marks_cons (x : Cell) (xs : List Cell) :
    marks (x :: xs) = marks xs + occupied x := by
  cases x <;> simp [marks, occupied]

private theorem occupied_le_one (x : Cell) : occupied x ≤ 1 := by
  cases x <;> decide +revert

/-- Off-head marks require both reaching a cell and writing it. -/
private def potential (c : Config n) : Nat :=
  2 * (marks c.left + marks c.right) + occupied c.head

private theorem length_eq (c : Config n) :
    (output c).length = marks c.left + marks c.right + occupied c.head := by
  simp only [output, List.filterMap_append, List.length_append, List.filterMap_reverse,
    List.length_reverse]
  change marks c.left + marks (c.head :: c.right) = _
  rw [marks_cons]; omega

private theorem step_potential {p : Program n} {c d : Config n} (h : step p c = some d) :
    potential d ≤ potential c + 1 := by
  obtain ⟨q, x, left, right⟩ := c
  cases hp : p q x with
  | none => simp [step, hp] at h
  | some instr =>
    obtain ⟨q', act⟩ := instr
    have hx := occupied_le_one x
    cases act with
    | write b =>
      simp [step, hp] at h; subst d
      have hb := occupied_le_one b
      simp only [potential]; omega
    | moveLeft =>
      cases left with
      | nil =>
        simp [step, hp] at h; subst d
        have blank : occupied (default : Cell) = 0 := rfl
        simp only [potential, marks_cons, blank]; omega
      | cons y ys =>
        simp [step, hp] at h; subst d
        simp only [potential, marks_cons]; omega
    | moveRight =>
      cases right with
      | nil =>
        simp [step, hp] at h; subst d
        have blank : occupied (default : Cell) = 0 := rfl
        simp only [potential, marks_cons, blank]; omega
      | cons y ys =>
        simp [step, hp] at h; subst d
        simp only [potential, marks_cons]; omega

private theorem clock_potential (p : Program n) (fuel : Nat) (c z : Config n) (k : Nat)
    (h : clock p fuel c = some (z, k)) : potential z ≤ potential c + k := by
  induction fuel generalizing c z k with
  | zero =>
    cases hs : step p c <;> simp [clock, hs] at h
    obtain ⟨rfl, rfl⟩ := h; omega
  | succ fuel ih =>
    cases hs : step p c with
    | none =>
      simp [clock, hs] at h; obtain ⟨rfl, rfl⟩ := h; omega
    | some d =>
      cases ht : clock p fuel d with
      | none => simp [clock, hs, ht] at h
      | some ans =>
        obtain ⟨finish, t⟩ := ans
        simp [clock, hs, ht] at h; obtain ⟨rfl, rfl⟩ := h
        have := ih d finish t ht
        have := step_potential hs
        omega

/-- From a blank tape every halted output with N marked cells costs at least 2N−1 steps. -/
theorem cost_from_blank (p : Program n) (q : Fin n) (fuel : Nat) (z : Config n) (k : Nat)
    (done : clock p fuel (initial q []) = some (z, k)) :
    2 * (output z).length - 1 ≤ k := by
  have h := clock_potential p fuel _ z k done
  have blank : potential (initial q []) = 0 := rfl
  rw [blank, Nat.zero_add] at h
  rw [length_eq]
  unfold potential at h
  have := occupied_le_one z.head
  omega

/-- A fresh blank is written, then the head moves right unless the requested count is exhausted. -/
def writer (N : Nat) : Program (N + 1) := fun q head =>
  if q.val = 0 then none
  else match head with
    | none => some (⟨q.val - 1, by have := q.isLt; omega⟩, .write (some true))
    | some _ => some (q, .moveRight)

private theorem writer_block (N r : Nat) (fits : r + 1 < N + 1) (left : List Cell) :
    clock (writer N) (2 * r + 1) ⟨⟨r + 1, fits⟩, none, left, []⟩ =
      some (⟨0, some true, List.replicate r (some true) ++ left, []⟩, 2 * r + 1) := by
  induction r generalizing left with
  | zero => rfl
  | succ r ih =>
    have h : r + 1 < N + 1 := by omega
    rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 1 + 1 by omega]
    change (((clock (writer N) (2 * r + 1)
        ⟨⟨r + 1, h⟩, none, some true :: left, []⟩).map _).map _) = _
    rw [ih h]
    simp [List.replicate_succ', List.append_assoc]

/-- A finite controller for each requested length attains the lower bound, including zero. -/
theorem writer_attains (N : Nat) :
    ∃ z, clock (writer N) (2*N - 1) (initial ⟨N, Nat.lt_succ_self N⟩ []) =
      some (z, 2*N - 1) ∧ output z = List.replicate N true := by
  cases N with
  | zero => exact ⟨_, rfl, rfl⟩
  | succ r =>
    rw [show 2 * (r+1) - 1 = 2*r+1 by omega]
    refine ⟨_, writer_block (r+1) r (by omega) [], ?_⟩
    simp [output, List.replicate_succ']

/-- Three unary units and a final source-level answer can take four abstract steps.
    Four tape transitions cannot even materialize the three marks from blank. -/
theorem three_marks_exceed_four (p : Program n) (q : Fin n) (z : Config n) (k : Nat)
    (three : (output z).length = 3) : clock p 4 (initial q []) ≠ some (z, k) := by
  intro done
  have lower := cost_from_blank p q 4 z k done
  have upper := (clock_sound p 4 _ z k done).1
  rw [three] at lower
  omega

end ComputationReview.UnaryTapeCost
