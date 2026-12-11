import Aleph.«1.1.0.0.83.H3SeedSixth»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3SeedFifth.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# Fifth seed: the cost returns on the path that clears `arb`

Pin: `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources: `paper/fifth/paper.md` (finding 4 and D8), `paper/fifth/claim_ledger.md` D8,
`lean4/Fifth/Step.lean` (`Step5`), `lean4/Fifth/Cost.lean` (`lostA5`, `costA5`),
`lean4/Fifth/Reach.lean`.

`isStep5` and `cost5` are the fifth rules already fixed in `H3SeedSixth`:
no added loop, and no identification of a related pair. Destroyed givens are `2`
once the names are one term (`m0 = 1` at the beginning without `bra`).
This file does not restate the sixth loop, and it does not import Mathlib.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3SeedFifth

open WitnessedDifference.H3SeedSixth

/-- Terms `a` and `b`, `arb` removed, names still apart. -/
def bare : St where
  n := 2
  atoms := []
  a := 0
  b := 1

/-- One term, both names on it, nothing asserted. -/
def cleared : St where
  n := 1
  atoms := []
  a := 0
  b := 0

/-- Fifth-seed reachability. A step is `isStep5`, not the sixth step.
The result is named, with an equality, so a concrete target can be inverted. -/
inductive Reach5 : St → St → Nat → Prop
  | refl (s : St) : Reach5 s s 0
  | step {s u t : St} {n : Nat} (k : Kind) (hk : isStep5 u k) (ht : t = perform u k)
      (h : Reach5 s u n) : Reach5 s t (n + 1)

theorem Reach5.zero_eq {s t : St} (h : Reach5 s t 0) : s = t := by
  cases h with
  | refl => rfl

theorem remove_arb : isStep5 givenA (.remove 0 1) := by
  unfold isStep5
  decide

theorem perform_remove : perform givenA (.remove 0 1) = bare := by
  decide

theorem identify_bare : isStep5 bare (.identify 0 1) := by
  unfold isStep5
  decide

theorem perform_identify : perform bare (.identify 0 1) = cleared := by
  rfl

theorem reach_cleared : Reach5 givenA cleared 2 := by
  have h1 : Reach5 givenA bare 1 :=
    Reach5.step (.remove 0 1) remove_arb perform_remove.symm (Reach5.refl _)
  exact Reach5.step (.identify 0 1) identify_bare perform_identify.symm h1

theorem identify_given_blocked : ¬ isStep5 givenA (.identify 0 1) := by
  intro h
  dsimp [isStep5] at h
  have hone : count givenA.atoms (0, 1) = 1 := by decide
  omega

/-- No single fifth change from what is given reaches the cleared one-term state.
Identification is blocked while `arb` is present, and the other three kinds keep two terms
or add a third. -/
theorem not_in_one (k : Kind) (hk : isStep5 givenA k) : perform givenA k ≠ cleared := by
  cases k with
  | addTerm =>
      intro h
      have hn := congrArg St.n h
      simp [perform, St.addTerm, givenA, cleared] at hn
  | addAssertion _ _ =>
      intro h
      have hn := congrArg St.n h
      simp [perform, St.addAssertion, givenA, cleared] at hn
  | remove _ _ =>
      intro h
      have hn := congrArg St.n h
      simp [perform, St.remove, givenA, cleared] at hn
  | identify u v =>
      dsimp [isStep5] at hk
      rcases hk with ⟨_, hv, hcount, _⟩
      have hv2 : v < 2 := by simpa [givenA] using hv
      have hu0 : u = 0 := by omega
      have hv1 : v = 1 := by omega
      subst hu0
      subst hv1
      have hone : count givenA.atoms (0, 1) = 1 := by decide
      omega

/-- Task: reach `cleared` (one term, both names on it, nothing asserted) from `givenA`
(terms `a` and `b`, `arb` once, names apart).
Comparison class: sequences `Reach5 givenA cleared n` of fifth-seed changes
(add a term, add a non-loop assertion, remove an asserted pair, identify two
present terms that are not related).
Cost measure: the number of changes `n`.
Lower bound: `2`, equal to `cost5 cleared - cost5 givenA`, attained by removing
`arb` and then identifying the two terms.
Layer: operational specification.
Source: `paper/fifth/claim_ledger.md` D8, `lean4/Fifth/Cost.lean`. -/
theorem cleared_minimum :
    cost5 cleared = cost5 givenA + 2 ∧
      Reach5 givenA cleared 2 ∧
      ∀ n, Reach5 givenA cleared n → 2 ≤ n := by
  refine ⟨by decide, reach_cleared, ?_⟩
  intro n h
  cases n with
  | zero =>
      exact absurd (Reach5.zero_eq h) (by decide : givenA ≠ cleared)
  | succ m =>
      cases m with
      | zero =>
          cases h with
          | step k hk ht prev =>
              have hu := Reach5.zero_eq prev
              subst hu
              exact (not_in_one k hk ht.symm).elim
      | succ _ =>
          exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))

end WitnessedDifference.H3SeedFifth
