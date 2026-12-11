/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3AccountTwentyfirst.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
# Twenty-first seed: an obstructed identification is refused

Pin: `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources: `paper/twentyfirst/paper.md`, `lean4/Twentyfirst/Refusal.lean`
(`identify_given_refused`, `refusal_continues_by_a_term`, `refusal_continues_by_removal`).

Task: perform the identification of `a` with `b` in what is given (`arb`).
Comparison class: addition of a term, removal of `arb`, and identification, the last
only when the result is legal.
Cost measure: the number of performed changes. The identification is not performed, so it has no cost.
Adding a term and removing `arb` are performed, so refusal does not stop the other changes.
The refusing closure against the base exploration is not this theorem.
Core Lean only. No Mathlib, no proof placeholder, no declared postulate.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3AccountTwentyfirst

structure St where
  n : Nat
  asserted : Bool
  legal : Bool
  deriving DecidableEq, Repr

def givenA : St := ⟨2, true, true⟩

def addTerm (s : St) : St := ⟨s.n + 1, s.asserted, s.legal⟩

def removeArb (s : St) : St := ⟨s.n, false, s.legal⟩

/-- Merging the two named terms of `arb` writes a loop and is not legal. -/
def identify (s : St) : St := ⟨s.n - 1, false, false⟩

inductive Step : St → St → Prop where
  | addTerm (s : St) (h : s.legal = true) : Step s (addTerm s)
  | remove (s : St) (h : s.legal = true) (ha : s.asserted = true) : Step s (removeArb s)
  | identify (s : St) (h : s.legal = true) (hl : (identify s).legal = true) :
      Step s (identify s)

theorem identify_given_refused : ¬ Step givenA (identify givenA) := by
  intro h
  cases h with
  | identify _ hl =>
    simp [identify, givenA] at hl

theorem refusal_continues_by_a_term : Step givenA (addTerm givenA) :=
  Step.addTerm givenA rfl

theorem refusal_continues_by_removal : Step givenA (removeArb givenA) :=
  Step.remove givenA rfl rfl

end WitnessedDifference.H3AccountTwentyfirst
