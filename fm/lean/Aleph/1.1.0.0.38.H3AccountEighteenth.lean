/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3AccountEighteenth.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
# Eighteenth seed: a different writing is a different result

Pin: `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources: `paper/eighteenth/paper.md` (findings 2, 5, and 7),
`lean4/Eighteenth/Writing.lean` (`given_ne_bra`, `swapped_ne_given`, `swapped_ne_bra`).

Task: separate the written forms of what is given, and separate the next-index
letter from an unbounded supply of letters.
Comparison class: written states with the same two terms, and injections of those
two name-places into `Nat`.
Cost measure: distinctness of writings. The three written states below are three results.
The exploration's new letter is the next index. For every bound `N` there is an injection
whose second letter lies past `N`, so the letter-supply reading is not that exploration.
The order-free census of 137 and 69 writings is not this theorem.
Core Lean only. No Mathlib, no proof placeholder, no declared postulate.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3AccountEighteenth

structure Written where
  atoms : List (Nat × Nat)
  a : Nat
  b : Nat
  deriving DecidableEq, Repr

/-- `arb`, names on `0` and `1`. -/
def givenA : Written := ⟨[(0, 1)], 0, 1⟩

/-- `bra`, names still on `0` and `1`. -/
def braWritten : Written := ⟨[(1, 0)], 0, 1⟩

/-- `bra`, names exchanged. -/
def swappedGiven : Written := ⟨[(1, 0)], 1, 0⟩

theorem writings_differ :
    givenA ≠ braWritten ∧ swappedGiven ≠ givenA ∧ swappedGiven ≠ braWritten := by
  decide

structure Inj where
  f0 : Nat
  f1 : Nat
  distinct : f0 ≠ f1

def nextIndex (used : Nat) : Nat := used

theorem exploration_uses_next_index (used : Nat) : nextIndex used = used := rfl

theorem letter_supply_unbounded (N : Nat) : ∃ w : Inj, N < w.f1 := by
  refine ⟨⟨0, N + 1, ?_⟩, ?_⟩
  · omega
  · change N < N + 1
    omega

theorem letter_supply_outside_the_given_names (N : Nat) (hN : 1 < N) :
    ∃ w : Inj, w.f0 = 0 ∧ w.f1 = N ∧ (w.f0, w.f1) ≠ (givenA.a, givenA.b) := by
  refine ⟨⟨0, N, ?_⟩, rfl, rfl, ?_⟩
  · omega
  · intro h
    have : N = 1 := congrArg Prod.snd h
    omega

end WitnessedDifference.H3AccountEighteenth
