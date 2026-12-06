import Init.Data.Rat.Lemmas

set_option autoImplicit false

namespace GrokCosmos

/-- Wigner score `3/5 + 4/5 + 4/5 - (-3/5) = 14/5`. Arithmetic only. -/
theorem g25 :
    (3 : Rat) / 5 + (4 : Rat) / 5 + (4 : Rat) / 5 - (-((3 : Rat) / 5)) = (14 : Rat) / 5 := by
  decide +kernel

/-- Same sum with denominator 5 cleared: `3 + 4 + 4 + 3 = 14`. -/
theorem g25_cleared : (3 + 4 + 4 + 3 : Int) = 14 := by
  omega

def q2Tuple : Rat × Rat × Rat × Rat :=
  ((3 : Rat) / 5, (3 : Rat) / 5, (4 : Rat) / 5, -((4 : Rat) / 5))

def wignerTuple : Rat × Rat × Rat × Rat :=
  ((3 : Rat) / 5, (4 : Rat) / 5, (4 : Rat) / 5, -((3 : Rat) / 5))

theorem g25_tuples_differ : q2Tuple ≠ wignerTuple := by
  decide +kernel

end GrokCosmos
