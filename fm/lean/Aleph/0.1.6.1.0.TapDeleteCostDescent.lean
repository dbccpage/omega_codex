/-!
# Tap/delete card cost descent

AuthorityEffect: None.

A two-instruction card machine (`tap`, `delete`) where every `program taps`
computes the same output `deleteTap`, each step removes one `tap` and strictly
decreases runtime cost, and `[delete]` is a fixed point.
(Renamed from `0.1.6.1.0.SourceMinimumRSI` / `MinimumRSI`.)
-/

set_option autoImplicit false

namespace Aleph.TapDeleteCostDescent

inductive Instruction where
  | tap
  | delete
  deriving DecidableEq

open Instruction
abbrev Card := List Instruction

def deleteTap : Card → Card
  | [] => []
  | tap :: rest => rest
  | delete :: rest => delete :: deleteTap rest

def run : Card → Card → Card × Nat
  | [], input => (input, 0)
  | tap :: rest, input =>
    let (result, cost) := run rest input
    (result, cost + 1)
  | delete :: _, input => (deleteTap input, 1)

def program (taps : Nat) : Card := List.replicate taps tap ++ [delete]
def step (card : Card) : Card := (run card card).1

theorem program_result_and_cost (taps : Nat) (input : Card) :
    run (program taps) input = (deleteTap input, taps + 1) := by
  induction taps with
  | zero => rfl
  | succ n ih =>
    have unfolds : program (n + 1) = tap :: program n := by
      simp [program, List.replicate_succ]
    rw [unfolds, run, ih]

theorem all_programs_same_output (left right : Nat) (input : Card) :
    (run (program left) input).1 = (run (program right) input).1 := by
  rw [program_result_and_cost, program_result_and_cost]

theorem successor_removes_one_tap (taps : Nat) : step (program (taps + 1)) = program taps := by
  rw [step, program_result_and_cost]
  simp only [program, List.replicate_succ, List.cons_append, deleteTap]

theorem strict_step_cost (taps : Nat) (input : Card) :
    (run (step (program (taps + 1))) input).2 < (run (program (taps + 1)) input).2 := by
  rw [successor_removes_one_tap, program_result_and_cost, program_result_and_cost]
  exact Nat.lt_succ_self _

theorem delete_card_fixed : step (program 0) = program 0 := rfl

#print axioms program_result_and_cost
#print axioms all_programs_same_output
#print axioms successor_removes_one_tap
#print axioms strict_step_cost
#print axioms delete_card_fixed

end Aleph.TapDeleteCostDescent
