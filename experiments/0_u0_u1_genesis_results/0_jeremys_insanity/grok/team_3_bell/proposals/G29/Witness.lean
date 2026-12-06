/-!
G29. Kill. No statement of `2 * sqrt 2` is proved.
The integer comparison below is not Tsirelson attainment.
-/
set_option autoImplicit false

namespace GrokCosmos

/-- `14 * 10 < 29 * 5`. This is not Tsirelson attainment. -/
theorem g29_integer_comparison : (14 : Int) * 10 < 29 * 5 := by
  decide

end GrokCosmos
