import Mathlib.Basic.Complex.Basic

namespace MUBN6Full.Smoke

/-- Smoke theorem confirming Mathlib `ℂ` elaborates cleanly without `sorryAx` or custom axioms. -/
theorem complex_unit_normSq : Complex.normSq (1 : ℂ) = 1 := by
  simp

#print axioms complex_unit_normSq

end MUBN6Full.Smoke
