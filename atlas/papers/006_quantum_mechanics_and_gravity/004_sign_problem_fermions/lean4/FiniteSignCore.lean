/-!
Finite fermion-sign statements checked by Lean 4.33.0.

No Mathlib and no incomplete proof. These four facts are the proof-checker claims the
monograph is allowed to cite:

1. A weight-preserving sign-reversing pair cancels.
2. An odd cycle obstructs a positive diagonal gauge and a 2-coloring; an even
   cycle does not.
3. A signed sum can be zero without an equal-weight pairing (`[2, -1, -1]`).
4. A cancelling pair need not preserve an observable.

The pair, the unequal sum, and the observable counterexample are adapted from
`fm/lean/Sciences/Physics/Quantum/FermionSign/FermionSignOrbits.lean`
(`involution_sum_zero`, `unequal_cancellation`) and
`fm/lean/Sciences/Physics/Quantum/FermionSign/MeronCharacter.lean`
(`unequal_three_term_cancellation`, `observable_doublet_counterexample`).
The cycle statements are the three-edge and four-edge cases of the same
balance fact. They do not import `FermionSignAll` or `regge_wdw_core`.
-/

namespace FiniteSignCore

def listSum : List Int → Int
  | [] => 0
  | x :: xs => x + listSum xs

theorem listSum_neg (xs : List Int) : listSum (xs.map fun x => -x) = -listSum xs := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp [listSum, ih, Int.neg_add]

/-- A weight-preserving sign-reversing pair cancels. -/
theorem weight_preserving_sign_reversing_pair_cancels (w s : Int) :
    w * s + w * (-s) = 0 := by
  rw [Int.mul_neg, Int.add_right_neg]

/-- The same cancellation on a two-element list. -/
theorem sign_reversing_pair_list_cancels (w : Int) :
    listSum [w, -w] = 0 := by
  show w + (-w + 0) = 0
  rw [Int.add_zero, Int.add_right_neg]

/-- Odd positive triangle: no diagonal gauge clears every positive edge. -/
def edgeCleared (positive gi gj : Bool) : Prop :=
  Bool.xor positive (Bool.xor gi gj) = false

theorem odd_cycle_obstructs_positive_diagonal_gauge :
    ¬ ∃ g0 g1 g2 : Bool,
      edgeCleared true g0 g1 ∧ edgeCleared true g1 g2 ∧ edgeCleared true g2 g0 := by
  intro h
  rcases h with ⟨g0, g1, g2, h01, h12, h20⟩
  cases g0 <;> cases g1 <;> cases g2 <;> simp [edgeCleared] at h01 h12 h20

/-- Even positive 4-cycle: the alternating gauge clears every edge. -/
theorem even_cycle_admits_positive_diagonal_gauge :
    ∃ g0 g1 g2 g3 : Bool,
      edgeCleared true g0 g1 ∧ edgeCleared true g1 g2 ∧
      edgeCleared true g2 g3 ∧ edgeCleared true g3 g0 := by
  refine ⟨true, false, true, false, ?_, ?_, ?_, ?_⟩
  · show Bool.xor true (Bool.xor true false) = false; decide
  · show Bool.xor true (Bool.xor false true) = false; decide
  · show Bool.xor true (Bool.xor true false) = false; decide
  · show Bool.xor true (Bool.xor false true) = false; decide

/-- Odd cycle: no 2-coloring. -/
theorem odd_cycle_obstructs_two_coloring :
    ¬ ∃ c0 c1 c2 : Bool, c0 ≠ c1 ∧ c1 ≠ c2 ∧ c2 ≠ c0 := by
  intro h
  rcases h with ⟨c0, c1, c2, h01, h12, h20⟩
  cases c0 <;> cases c1 <;> cases c2 <;> simp_all

/-- Even cycle: a 2-coloring exists. -/
theorem even_cycle_admits_two_coloring :
    ∃ c0 c1 c2 c3 : Bool, c0 ≠ c1 ∧ c1 ≠ c2 ∧ c2 ≠ c3 ∧ c3 ≠ c0 := by
  refine ⟨true, false, true, false, ?_, ?_, ?_, ?_⟩
  all_goals decide

/-- `[2, -1, -1]` sums to zero and is not an equal-weight opposite pair. -/
theorem unequal_cancellation :
    listSum [2, -1, -1] = 0 ∧ (2 : Int) ≠ 1 ∧ (2 : Int) ≠ -1 := by
  decide

/-- A sign-reversing pair can cancel while the paired observable numerator does not. -/
theorem pairing_need_not_preserve_observable :
    ((1 : Int) + (-1) = 0) ∧ ((1 : Int) * 1 + (-1) * (-1) = 2) := by
  decide

#print axioms weight_preserving_sign_reversing_pair_cancels
#print axioms odd_cycle_obstructs_positive_diagonal_gauge
#print axioms even_cycle_admits_positive_diagonal_gauge
#print axioms odd_cycle_obstructs_two_coloring
#print axioms even_cycle_admits_two_coloring
#print axioms unequal_cancellation
#print axioms pairing_need_not_preserve_observable

end FiniteSignCore
