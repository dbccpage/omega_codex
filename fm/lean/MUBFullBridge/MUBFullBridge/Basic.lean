import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Quaternion
import MUB.IsolatedWall

/-!
Smoke-test module for `MUBFullBridge`, verifying that Mathlib prebuilt `.olean`s
and the core `MUB.*` modules elaborate together cleanly with standard Lean axioms only.
-/

namespace MUBFullBridge

theorem isolated_match_floor_a_lt_one :
    MUB.IsolatedWall.matchFloor.a < 1 := by
  change ((24 : Rat) / 120) < 1
  decide +kernel

theorem quaternion_normSq_nonneg (q : Quaternion ℝ) :
    0 ≤ Quaternion.normSq q := by
  exact Quaternion.normSq_nonneg

#print axioms isolated_match_floor_a_lt_one
#print axioms quaternion_normSq_nonneg

end MUBFullBridge
