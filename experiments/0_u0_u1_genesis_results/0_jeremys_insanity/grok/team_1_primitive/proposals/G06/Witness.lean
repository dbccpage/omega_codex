set_option autoImplicit false

namespace GrokCosmos

/-- `false` counts as zero. -/
def countsAsZero (result : Bool) : Prop := result = false

/-- Equal `Bool` inputs return the zero bit. -/
def compare (x y : Bool) : Bool := x != y

def fixedInput : Bool := false
def alternative0 : Bool := false
def alternative1 : Bool := true

/-- The fixed input compares as zero. The two alternatives stay separated. -/
theorem fixed_input_related_to_zero_alternatives_separated :
    countsAsZero (compare fixedInput alternative0) ∧
      ¬ countsAsZero (compare alternative0 alternative1) ∧
      alternative0 ≠ alternative1 := by
  show compare fixedInput alternative0 = false ∧
      compare alternative0 alternative1 ≠ false ∧
      alternative0 ≠ alternative1
  decide

end GrokCosmos
