import Init

namespace FiniteRecords

private def dot (a b x y : Bool) : Bool := (a && x) ^^ (b && y)

private def step (a b c d : Bool) (s : Bool × Bool) : Bool × Bool :=
  (dot a b s.1 s.2, dot c d s.1 s.2)

private def readBit (u v : Bool) (s : Bool × Bool) : Bool := dot u v s.1 s.2

/-- Cayley–Hamilton in dimension two over F₂ gives the party an explicit decoder.
Its inputs are the two readings and the coefficients of the supplied update. -/
theorem two_readings_predict :
    ∀ a b c d u v x y : Bool,
      let T := step a b c d
      let C := readBit u v
      let s := (x, y)
      C (T (T s)) =
        (((a && d) ^^ (b && c)) && C s) ^^ ((a ^^ d) && C (T s)) := by
  decide

/-- Legal runs start empty. Indices count occupied cells, fresh writes, and resets. -/
inductive Run (capacity : Nat) : Nat → Nat → Nat → Prop where
  | empty : Run capacity 0 0 0
  | write {occupied writes resets} : Run capacity occupied writes resets →
      occupied < capacity → Run capacity (occupied + 1) (writes + 1) resets
  | reset {occupied writes resets} : Run capacity (occupied + 1) writes resets →
      Run capacity occupied writes (resets + 1)

theorem cell_balance {capacity occupied writes resets : Nat}
    (run : Run capacity occupied writes resets) :
    occupied + resets = writes ∧ occupied ≤ capacity := by
  induction run with
  | empty => exact ⟨rfl, Nat.zero_le _⟩
  | write _ room ih =>
      exact ⟨(Nat.succ_add _ _).trans (congrArg Nat.succ ih.1), room⟩
  | reset _ ih =>
      exact ⟨(Nat.succ_add _ _).symm.trans ih.1, Nat.le_trans (Nat.le_succ _) ih.2⟩

theorem reset_floor {capacity occupied writes resets : Nat}
    (run : Run capacity occupied writes resets) : writes - capacity ≤ resets := by
  have balance := cell_balance run
  apply Nat.sub_le_of_le_add
  calc
    writes = occupied + resets := balance.1.symm
    _ = resets + occupied := Nat.add_comm _ _
    _ ≤ resets + capacity := Nat.add_le_add_left balance.2 _

theorem empty_end_resets {capacity writes resets : Nat}
    (run : Run capacity 0 writes resets) : resets = writes := by
  exact (Nat.zero_add resets).symm.trans (cell_balance run).1

#print axioms two_readings_predict
#print axioms cell_balance
#print axioms reset_floor
#print axioms empty_end_resets

end FiniteRecords
