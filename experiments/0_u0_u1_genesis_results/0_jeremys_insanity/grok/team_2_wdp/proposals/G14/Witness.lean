/-!
G14. If `cellWidth ≤ 2 * eps`, `L ≤ N * cellWidth`, and `0 ≤ N`, then
`L ≤ N * (2 * eps)`.

Recomputed from `fm/lean/WitnessedDifference/WdpBatch6.lean` lines 123–132.
That module is not imported.
-/

set_option autoImplicit false

namespace GrokCosmos

theorem covering_inequality (N : Nat) (cellWidth eps L : Int)
    (hwidth : cellWidth ≤ 2 * eps)
    (hcover : L ≤ (N : Int) * cellWidth)
    (hN : 0 ≤ (N : Int)) :
    L ≤ (N : Int) * (2 * eps) := by
  have hmul : (N : Int) * cellWidth ≤ (N : Int) * (2 * eps) :=
    Int.mul_le_mul_of_nonneg_left hwidth hN
  omega

theorem covering_example :
    let N : Nat := 4
    let cellWidth : Int := 3
    let eps : Int := 2
    let L : Int := 12
    cellWidth ≤ 2 * eps ∧
      L ≤ (N : Int) * cellWidth ∧
      0 ≤ (N : Int) ∧
      L ≤ (N : Int) * (2 * eps) := by
  decide

theorem covering_zero_cells :
    let N : Nat := 0
    let cellWidth : Int := 5
    let eps : Int := 3
    let L : Int := 0
    cellWidth ≤ 2 * eps ∧
      L ≤ (N : Int) * cellWidth ∧
      0 ≤ (N : Int) ∧
      L ≤ (N : Int) * (2 * eps) := by
  decide

/-- A negative factor is outside `covering_inequality`: the width bound can reverse. -/
theorem covering_fails_for_negative_factor :
    let N : Int := -1
    let cellWidth : Int := -4
    let eps : Int := -1
    let L : Int := 3
    cellWidth ≤ 2 * eps ∧
      L ≤ N * cellWidth ∧
      ¬ (0 ≤ N) ∧
      ¬ (L ≤ N * (2 * eps)) := by
  decide

end GrokCosmos
