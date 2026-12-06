set_option autoImplicit false

namespace GrokCosmos

/-- Cleared comparison `14/5 > 2`, written `14 > 2*5`. -/
theorem g23 : (14 : Int) > 2 * 5 := by
  omega

end GrokCosmos
