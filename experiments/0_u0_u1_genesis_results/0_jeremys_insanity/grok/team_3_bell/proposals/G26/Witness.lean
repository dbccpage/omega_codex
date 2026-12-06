/-!
G26. Section 19.11 numerators `(4, 4, 4, -2)` over the shared denominator 5.
`4+4+4-(-2) = 14`, so the sum is `14/5`.
That four-component tuple is not the Q2 numerators `(3, 3, 4, -4)`.
No Pauli product is formed.
-/
set_option autoImplicit false

namespace GrokCosmos

def section1911 : Int × Int × Int × Int := (4, 4, 4, -2)

def q2 : Int × Int × Int × Int := (3, 3, 4, -4)

/-- Numerators over 5: `4/5+4/5+4/5-(-2/5) = 14/5`. -/
theorem g26_section1911_sum :
    ((4 : Int) + 4 + 4 - (-2)) * 5 = 14 * 5 := by
  decide

theorem g26_section1911_ne_q2 : section1911 ≠ q2 := by
  decide

end GrokCosmos
