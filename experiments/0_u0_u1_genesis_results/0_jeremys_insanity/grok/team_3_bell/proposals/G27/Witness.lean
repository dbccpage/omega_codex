/-!
G27. The constant loss sequence `(3/20, 3/20, 3/20, 3/20)` is not the Q2 correlator tuple.
Each component is stored as `(numerator, denominator)`.
-/
set_option autoImplicit false

namespace GrokCosmos

def constantLoss : (Int × Int) × (Int × Int) × (Int × Int) × (Int × Int) :=
  ((3, 20), (3, 20), (3, 20), (3, 20))

def q2Correlators : (Int × Int) × (Int × Int) × (Int × Int) × (Int × Int) :=
  ((3, 5), (3, 5), (4, 5), (-4, 5))

theorem g27_constant_loss_ne_q2 : constantLoss ≠ q2Correlators := by
  decide

/-- `3/20` and `3/5` are not the same rational. -/
theorem g27_first_components_differ : (3 : Int) * 5 ≠ 3 * 20 := by
  decide

end GrokCosmos
