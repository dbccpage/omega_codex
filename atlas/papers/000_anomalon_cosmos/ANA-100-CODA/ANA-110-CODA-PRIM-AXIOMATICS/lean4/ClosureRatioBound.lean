/-
Paper 000, Tier 2: closure-ratio bound.

This natural-number kernel records the guarded arithmetic content of
Theorem E: if Gamma <= ||d1|| * Phi, then the integer-scaled ratio
Gamma / Phi is bounded by ||d1||.
-/

theorem closure_ratio_bound (phi gamma opNorm : Nat)
    (_hphi : 0 < phi)
    (operator_bound : gamma ≤ opNorm * phi) :
    gamma / phi ≤ opNorm := by
  exact Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using operator_bound)

#print axioms closure_ratio_bound
