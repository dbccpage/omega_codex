/-
Paper 000, Tier 3: observer passivity / no creation.

The observer quotient supplies the passivity inequality
PhiO (O q) <= Phi q.  The theorem packages the inequality and the
strict-positive contrapositive: an observed positive obstruction must
come from a positive core obstruction.
-/

theorem observer_passivity {Q R : Type}
    (O : Q → R) (Phi : Q → Nat) (PhiO : R → Nat)
    (passive : ∀ q : Q, PhiO (O q) ≤ Phi q)
    (q : Q) :
    PhiO (O q) ≤ Phi q ∧ (0 < PhiO (O q) → 0 < Phi q) := by
  constructor
  · exact passive q
  · intro hpositive
    have hle : PhiO (O q) ≤ Phi q := passive q
    exact Nat.lt_of_lt_of_le hpositive hle

#print axioms observer_passivity
