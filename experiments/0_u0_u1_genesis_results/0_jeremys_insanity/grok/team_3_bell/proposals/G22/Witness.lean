set_option autoImplicit false

namespace GrokCosmos

/-- Cleared comparison `(14/5)^2 < 8`, written `14*14 < 8*(5*5)`. -/
theorem g22 : (14 : Int) * 14 < 8 * (5 * 5) := by
  omega

end GrokCosmos
