/-!
# Weighted discrete coarea

Terms: natural-valued vertex potentials, a finite list of edges and a
natural weight supplied for each edge. The evaluated cut at height `t`
counts an edge when one endpoint is at or below `t` and the other is above it.

AuthorityEffect: None.
-/

set_option autoImplicit false

namespace Aleph.WeightedDiscreteCoarea

def crosses (a b t : Nat) : Bool :=
  decide (a ≤ t ∧ t < b ∨ b ≤ t ∧ t < a)

def crossingCount (a b : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => crossingCount a b n + if crosses a b n then 1 else 0

theorem crossingCount_eq (a b n : Nat) :
    crossingCount a b n = min b n - min a n + (min a n - min b n) := by
  induction n with
  | zero => simp [crossingCount]
  | succ n ih =>
    by_cases h : a ≤ n ∧ n < b ∨ b ≤ n ∧ n < a <;>
      simp [crossingCount, crosses, ih, h] <;> omega

structure Edge where
  left : Nat
  right : Nat
  weight : Nat

def defectMass (edges : List Edge) : Nat :=
  (edges.map fun e => e.weight * (e.left - e.right + (e.right - e.left))).sum

def cutMass (edges : List Edge) (t : Nat) : Nat :=
  (edges.map fun e => if crosses e.left e.right t then e.weight else 0).sum

def accumulatedCutMass (edges : List Edge) : Nat → Nat
  | 0 => 0
  | n + 1 => accumulatedCutMass edges n + cutMass edges n

theorem accumulatedCutMass_eq (edges : List Edge) (n : Nat) :
    accumulatedCutMass edges n =
      (edges.map fun e => e.weight * crossingCount e.left e.right n).sum := by
  induction n with
  | zero =>
    induction edges with
    | nil => rfl
    | cons e edges ih => simpa [accumulatedCutMass, crossingCount] using ih
  | succ n ih =>
    rw [accumulatedCutMass, ih]
    unfold cutMass
    clear ih
    induction edges with
    | nil => rfl
    | cons e edges ih =>
      simp only [List.map_cons, List.sum_cons, crossingCount] at *
      rw [Nat.mul_add, ← ih]
      cases crosses e.left e.right n <;> simp <;> omega

theorem weighted_coarea (edges : List Edge) (n : Nat)
    (bound : ∀ e ∈ edges, e.left ≤ n ∧ e.right ≤ n) :
    accumulatedCutMass edges n = defectMass edges := by
  rw [accumulatedCutMass_eq]
  unfold defectMass
  congr 1
  apply List.map_congr_left
  intro e he
  have ⟨hl, hr⟩ := bound e he
  rw [crossingCount_eq, Nat.min_eq_left hl, Nat.min_eq_left hr, Nat.add_comm]

end Aleph.WeightedDiscreteCoarea
