import Mathlib.Data.ZMod.Basic

namespace FiniteCoverTheory.DivisibilityMarkings.Fan

def oddUnit (n q : ℕ) : (ZMod (2 ^ n))ˣ := if h : Odd q then ZMod.unitOfCoprime q (h.coprime_two_right.pow_right n) else 1

theorem val_oddUnit {n q : ℕ} (h : Odd q) : (oddUnit n q : ZMod (2 ^ n)) = q := by simp [oddUnit, h]

end FiniteCoverTheory.DivisibilityMarkings.Fan
