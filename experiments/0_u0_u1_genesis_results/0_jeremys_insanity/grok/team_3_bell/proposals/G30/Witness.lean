/-!
G30. Kill. Two report shapes stored as data.
-/
set_option autoImplicit false

namespace GrokCosmos

inductive ReportShape
  | oneWeight (weight : Int)
  | twoWeights (leftNum leftDen rightNum rightDen : Int)

def shapeOne : ReportShape := .oneWeight 1

def shapeTwo : ReportShape := .twoWeights 9 25 16 25

/-- The two report shapes are not equal. This does not select the Born rule. -/
theorem g30_shapes_ne : shapeOne ≠ shapeTwo := by
  intro h
  cases h

end GrokCosmos
