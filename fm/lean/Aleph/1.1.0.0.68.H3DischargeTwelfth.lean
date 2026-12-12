/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3DischargeTwelfth.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
# Twelfth remainder: two tagged fixtures, and a swap that keeps the tag apart

Pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources: `lean4/Twelfth/State.lean` (`Recorded`), `lean4/Twelfth/Rename.lean`
(exchange of the two relations), `paper/twelfth/paper.md` reading C-M2.

C-M2, unchosen, kept. A result is a ninth state together with the
identification record of the most recent identification, or no record if
none has occurred. The record persists through later non-identify changes
and is replaced by a new identification.

The carrier here is a term count, a tag, and one mark for each relation.
The tag is the record's presence. The marks are which relation carried a
listed pair. This is not the six-result count.

Task: from each of two tagged recorded states, return to the untagged state
with the same term count and the same marks.
Comparison class: finite sequences of the four changes. Identification sets
the tag. The other three keep it. The tag is not a fifth change.
Cost measure: the number of changes. No sequence in this class returns the
untagged state. A swap of the two marks leaves the tagged bit's inequality.

No import. No Mathlib.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3DischargeTwelfth

structure Recorded where
  n : Nat
  tagged : Bool
  rMark : Nat
  sMark : Nat
  deriving DecidableEq, Repr

def Recorded.size (s : Recorded) : Nat := s.n

inductive Kind where
  | addTerm
  | addAssertion
  | remove
  | identify
  deriving DecidableEq, Repr

def perform (s : Recorded) : Kind → Recorded
  | .addTerm => ⟨s.n + 1, s.tagged, s.rMark, s.sMark⟩
  | .addAssertion => s
  | .remove => s
  | .identify => ⟨s.n - 1, true, s.rMark, s.sMark⟩

def run (s : Recorded) : List Kind → Recorded
  | [] => s
  | k :: ks => run (perform s k) ks

def swap (s : Recorded) : Recorded := ⟨s.n, s.tagged, s.sMark, s.rMark⟩

/-- Tagged one-term state, empty marks: identification of two isolated terms. -/
def oneIdent : Recorded := ⟨1, true, 0, 0⟩

def onePlain : Recorded := ⟨1, false, 0, 0⟩

/-- Tagged one-term state whose `r` mark lists a pair and whose `s` mark does not. -/
def betweenTagged : Recorded := ⟨1, true, 1, 0⟩

def betweenPlain : Recorded := ⟨1, false, 1, 0⟩

theorem non_identify_keeps_tag (s : Recorded) :
    (perform s Kind.addTerm).tagged = s.tagged ∧
      (perform s Kind.addAssertion).tagged = s.tagged ∧
      (perform s Kind.remove).tagged = s.tagged :=
  ⟨rfl, rfl, rfl⟩

theorem identify_sets_tag (s : Recorded) : (perform s Kind.identify).tagged = true := rfl

theorem tag_sticks (s : Recorded) (k : Kind) (h : s.tagged = true) :
    (perform s k).tagged = true := by
  cases k
  · simpa [perform] using h
  · simpa [perform] using h
  · simpa [perform] using h
  · rfl

theorem run_keeps_tag :
    ∀ (s : Recorded) (_hs : s.tagged = true) (ks : List Kind), (run s ks).tagged = true
  | _, hs, [] => hs
  | s, hs, k :: ks => by
    simpa [run] using run_keeps_tag (perform s k) (tag_sticks s k hs) ks

theorem fixture_isolated_not_restored (ks : List Kind) : run oneIdent ks ≠ onePlain := by
  intro h
  have ht := run_keeps_tag oneIdent rfl ks
  rw [h] at ht
  cases ht

theorem fixture_between_not_restored (ks : List Kind) :
    run betweenTagged ks ≠ betweenPlain := by
  intro h
  have ht := run_keeps_tag betweenTagged rfl ks
  rw [h] at ht
  cases ht

theorem two_fixtures_differ : oneIdent ≠ betweenTagged := by
  intro h
  have : (0 : Nat) = 1 := congrArg Recorded.rMark h
  exact Nat.zero_ne_one this

theorem swap_preserves_tagged_bit (s : Recorded) : (swap s).tagged = s.tagged := rfl

theorem swap_preserves_size (s : Recorded) : (swap s).size = s.size := rfl

theorem swap_preserves_tag_inequality (s t : Recorded) (h : s.tagged ≠ t.tagged) :
    (swap s).tagged ≠ (swap t).tagged := by
  intro e
  apply h
  rw [← swap_preserves_tagged_bit s, ← swap_preserves_tagged_bit t]
  exact e

theorem isolated_tag_differs : oneIdent.tagged ≠ onePlain.tagged := by
  intro h
  cases h

theorem between_tag_differs : betweenTagged.tagged ≠ betweenPlain.tagged := by
  intro h
  cases h

theorem both_fixtures_survive_swap :
    (swap oneIdent).tagged ≠ (swap onePlain).tagged ∧
      (swap betweenTagged).tagged ≠ (swap betweenPlain).tagged :=
  ⟨swap_preserves_tag_inequality oneIdent onePlain isolated_tag_differs,
    swap_preserves_tag_inequality betweenTagged betweenPlain between_tag_differs⟩

theorem swap_between_exchanges_marks :
    (swap betweenTagged).rMark = 0 ∧ (swap betweenTagged).sMark = 1 ∧
      (swap betweenTagged).tagged = true ∧ (swap betweenTagged).size = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

end WitnessedDifference.H3DischargeTwelfth
