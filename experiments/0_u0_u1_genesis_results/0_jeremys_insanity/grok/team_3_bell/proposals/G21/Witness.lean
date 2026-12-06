set_option autoImplicit false

namespace GrokCosmos

/-- CHSH combination `a + b + c - d`. Arithmetic only; not an operator product. -/
def chsh (a b c d : Int) : Int :=
  a + b + c - d

theorem g21 : chsh 1 1 1 (-1) = 4 := by
  unfold chsh
  omega

end GrokCosmos
