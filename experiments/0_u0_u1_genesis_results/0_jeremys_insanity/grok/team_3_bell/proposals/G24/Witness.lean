import Init.Data.Rat.Lemmas

set_option autoImplicit false

namespace GrokCosmos

/-- Q2 score `3/5 + 3/5 + 4/5 - (-4/5) = 14/5`. Arithmetic only. -/
theorem g24 :
    (3 : Rat) / 5 + (3 : Rat) / 5 + (4 : Rat) / 5 - (-((4 : Rat) / 5)) = (14 : Rat) / 5 := by
  decide +kernel

/-- Same sum with denominator 5 cleared: `3 + 3 + 4 + 4 = 14`. -/
theorem g24_cleared : (3 + 3 + 4 + 4 : Int) = 14 := by
  omega

end GrokCosmos
