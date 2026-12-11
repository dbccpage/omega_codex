/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3AccountFourteenth.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
# Fourteenth seed: a removal leftover is not the size

Pin: `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources: `paper/fourteenth/paper.md`, `lean4/Fourteenth/Compare.lean`
(`tagged_one_nothing`, `tagged_extra`, `tagged_cost_fails`, `add_remove`).

Task: reach the one-term state whose leftover records the removal of the loop `(0, 0)`.
Comparison class: fourteenth tagged changes on a term count and a loop count.
Adding a term or a loop tags the result as an addition. Removing a loop tags the removal.
Cost measure: the number of changes.
The addition-tagged one-term state is reached in 1 change, and its size is 1.
The removal-tagged one-term state is reached in 3, and every such sequence has length at least 3.
The two tags are different results. The removal cost is not the size.
Core Lean only. No Mathlib, no proof placeholder, no declared postulate.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3AccountFourteenth

inductive Tag where
  | add
  | remove
  deriving DecidableEq, Repr

structure Tg where
  n : Nat
  loops : Nat
  tag : Tag
  deriving DecidableEq, Repr

inductive Kind where
  | addTerm
  | addLoop
  | removeLoop
  | identify
  deriving DecidableEq, Repr

def start : Tg := ⟨0, 0, .add⟩
def oneAdd : Tg := ⟨1, 0, .add⟩
def oneRemove : Tg := ⟨1, 0, .remove⟩

def Tg.size (s : Tg) : Nat := s.n + s.loops

def step (s : Tg) : Kind → Option Tg
  | .addTerm => some ⟨s.n + 1, s.loops, .add⟩
  | .addLoop => if 0 < s.n then some ⟨s.n, s.loops + 1, .add⟩ else none
  | .removeLoop => if 0 < s.loops then some ⟨s.n, s.loops - 1, .remove⟩ else none
  | .identify => if 1 < s.n then some ⟨s.n - 1, s.loops, .add⟩ else none

def run (s : Tg) : List Kind → Option Tg
  | [] => some s
  | k :: ks =>
    match step s k with
    | none => none
    | some t => run t ks

theorem tagged_extra : oneAdd ≠ oneRemove := by decide

theorem path_one_add : run start [Kind.addTerm] = some oneAdd := by
  simp [run, step, start, oneAdd]

theorem path_one_remove :
    run start [Kind.addTerm, Kind.addLoop, Kind.removeLoop] = some oneRemove := by
  simp [run, step, start, oneRemove]

theorem not_in_zero : run start [] ≠ some oneRemove := by decide

theorem not_in_one (k : Kind) : run start [k] ≠ some oneRemove := by
  cases k <;> decide

theorem not_in_two (k1 k2 : Kind) : run start [k1, k2] ≠ some oneRemove := by
  cases k1 <;> cases k2 <;> decide

theorem remove_minimum :
    run start [Kind.addTerm, Kind.addLoop, Kind.removeLoop] = some oneRemove ∧
      oneRemove.size = 1 ∧
      ∀ ks, run start ks = some oneRemove → 3 ≤ ks.length := by
  refine ⟨path_one_remove, rfl, ?_⟩
  intro ks h
  cases ks with
  | nil => exact absurd h not_in_zero
  | cons k ks =>
    cases ks with
    | nil => exact absurd h (not_in_one k)
    | cons k2 ks =>
      cases ks with
      | nil => exact absurd h (not_in_two k k2)
      | cons _ _ =>
        simp [List.length]

end WitnessedDifference.H3AccountFourteenth
