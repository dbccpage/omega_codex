/-
  UniqueMarkQuery.lean

  Track A zero-Mathlib Lean reconstruction of the unique-mark classical query
  check of `007_quantum_computing` (paper.md, "Complexity plants and one query
  bound"). The blueprint is the miss-only recursion `some_strategy_works` and
  the counting criterion `counting_bound_suffices` in this paper's own
  `code/qc_computation.py`, which stop at `enumeration_ceiling_n_6`.

  Scope differences: the Lean recursion abstracts the candidate set to its
  size. After a miss, every remaining set of the same size presents the same
  recursion, so `searchWins k b` recurses on the pair `(k, b)` only. It does
  not execute an index choice and does not store the mark. The all-n theorem
  below removes the Python enumeration ceiling `n <= 6`. It is not a quantum
  query lower bound and not a randomized or worst-case algorithmic claim
  beyond the miss-only recursion itself.

  AuthorityEffect: None.
-/

namespace UniqueMarkQuery

/-- Miss-only search on the candidate count. `k` is the number of remaining
    candidates and `b` the remaining query budget. One candidate or none needs
    no further query; at least two candidates with no budget fails; otherwise
    the query misses and the recursion continues on one fewer candidate. -/
def searchWins : Nat → Nat → Bool
  | 0, _ => true
  | 1, _ => true
  | _ + 2, 0 => false
  | k + 2, b + 1 => searchWins (k + 1) b

/-- The counting criterion of `counting_bound_suffices`: the budget is at
    least `n - 1`. -/
def countingSuffices (n b : Nat) : Bool := decide (n - 1 ≤ b)

theorem searchWins_matches_counting_criterion (n : Nat) (hn : 1 ≤ n) (b : Nat) :
    searchWins n b = countingSuffices n b := by
  revert n
  induction b with
  | zero =>
    intro n hn
    match n with
    | 1 => rfl
    | k + 2 => rfl
  | succ b ih =>
    intro n hn
    match n with
    | 1 => rfl
    | k + 2 =>
      have hstep : searchWins (k + 2) (b + 1) = searchWins (k + 1) b := rfl
      have hrest := ih (k + 1) (by omega)
      show searchWins (k + 2) (b + 1) = decide (k + 1 ≤ b + 1)
      rw [hstep, hrest, countingSuffices]
      have hsucc : (k ≤ b) = (k + 1 ≤ b + 1) :=
        propext (Iff.intro (fun h => by omega) (fun h => by omega))
      exact decide_eq_decide.mpr (Iff.of_eq hsucc)

/-- The six Python enumeration rows become instances of the all-n theorem;
    recorded here as closed checks with the Python budget range 0 through n. -/
def enumerationAgreesOn (n : Nat) : Bool :=
  (List.range (n + 1)).all (fun b => searchWins n b == countingSuffices n b)

theorem six_domains_agree :
    enumerationAgreesOn 1 ∧ enumerationAgreesOn 2 ∧ enumerationAgreesOn 3 ∧
      enumerationAgreesOn 4 ∧ enumerationAgreesOn 5 ∧ enumerationAgreesOn 6 := by
  decide

theorem n4_budget_two_misses : searchWins 4 2 = false := by
  decide

theorem n4_budget_three_wins : searchWins 4 3 = true := by
  decide

end UniqueMarkQuery
