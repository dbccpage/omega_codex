/-!
G17. One arithmetic witness at one matrix point.
`706440 = 4 * 21 * 841 * 10` and `88305 * 8 = 706440`.
Not an all-temperature theorem: the scope is `onePoint`.
-/

set_option autoImplicit false

namespace GrokCosmos

inductive TemperatureScope where
  | onePoint
  | allTemperatures
  deriving DecidableEq, Repr

structure OneMatrixPoint where
  bigL : Nat
  bigM : Nat
  rNum : Nat
  rDen : Nat
  deriving DecidableEq, Repr

def gateEPoint : OneMatrixPoint where
  bigL := 4
  bigM := 1
  rNum := 1
  rDen := 10

def gateEScope : TemperatureScope := .onePoint

theorem g17_denominators :
    (706440 : Nat) = 4 * 21 * 841 * 10 ∧ (88305 : Nat) * 8 = 706440 := by
  decide

theorem g17_one_point :
    gateEPoint.bigL = 4 ∧ gateEPoint.bigM = 1 ∧
    gateEPoint.rNum = 1 ∧ gateEPoint.rDen = 10 ∧
    gateEScope = TemperatureScope.onePoint ∧
    gateEScope ≠ TemperatureScope.allTemperatures := by
  decide

end GrokCosmos
