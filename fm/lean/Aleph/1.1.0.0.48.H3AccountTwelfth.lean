/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3AccountTwelfth.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
# Twelfth seed: under C-M2 a record is part of the result

Pin: `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources: `research/twelfth/reading_the_seed.md` (C-M2), `paper/twelfth/paper.md`,
`lean4/Twelfth/Compare.lean` (`recorded_extra`, `recorded_cost_is_size`,
`no_cross_constraint`).

Task: return from a recorded one-term result to the same terms with an empty record.
Comparison class: the four twelfth changes. Identification sets the record;
the other three keep it.
Cost measure: the number of changes.
No length attains the return. The record is not an assertion, so the counted size
stays the number of terms. The `r` record and the `s` record may differ.
Core Lean only. No Mathlib, no proof placeholder, no declared postulate.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3AccountTwelfth

structure Recorded where
  n : Nat
  tagged : Bool
  deriving DecidableEq, Repr

def onePlain : Recorded := ⟨1, false⟩
def oneIdent : Recorded := ⟨1, true⟩
def twoIsolated : Recorded := ⟨2, false⟩

inductive Kind where
  | addTerm
  | addAssertion
  | remove
  | identify
  deriving DecidableEq, Repr

def perform (s : Recorded) : Kind → Recorded
  | .addTerm => ⟨s.n + 1, s.tagged⟩
  | .addAssertion => s
  | .remove => s
  | .identify => ⟨s.n - 1, true⟩

def run (s : Recorded) : List Kind → Recorded
  | [] => s
  | k :: ks => run (perform s k) ks

theorem recorded_extra : onePlain ≠ oneIdent := by decide

theorem recorded_cost_is_size (n : Nat) (tag : Bool) :
    (⟨n, tag⟩ : Recorded).n = n := rfl

/-- `0 r 1` fills the `r` record and leaves the `s` record empty. -/
structure PairRec where
  rEmpty : Bool
  sEmpty : Bool
  deriving DecidableEq, Repr

theorem records_can_differ :
    (⟨false, true⟩ : PairRec) ≠ ⟨true, true⟩ := by decide

theorem tag_sticks (s : Recorded) (k : Kind) (h : s.tagged = true) :
    (perform s k).tagged = true := by
  cases k <;> simp [perform, h]

theorem run_keeps_tag : ∀ (s : Recorded) (_hs : s.tagged = true) (ks : List Kind),
    (run s ks).tagged = true
  | s, hs, [] => hs
  | s, hs, k :: ks => by
    simpa [run] using run_keeps_tag (perform s k) (tag_sticks s k hs) ks

theorem recorded_not_restored (ks : List Kind) : run oneIdent ks ≠ onePlain := by
  intro h
  have ht := run_keeps_tag oneIdent rfl ks
  rw [h] at ht
  cases ht

theorem empty_record_survives_addition :
    (perform twoIsolated Kind.addTerm).tagged = false ∧
      (perform twoIsolated Kind.addTerm).n = 3 := by
  decide

theorem identify_then_add_stays_recorded :
    (perform (perform twoIsolated Kind.identify) Kind.addTerm).tagged = true := by
  decide

end WitnessedDifference.H3AccountTwelfth
