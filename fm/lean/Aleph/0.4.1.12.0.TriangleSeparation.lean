/-!
# Squared triangle separation

Source: `atlas/papers/003_projection_obstruction/040_so_k_invariant_gauge_classification`,
Theorem 5.2 and `gs002_l003_01_triangle_separation`. The paper compares the
rational numbers `2` and `√2` by their squares: the coordinate-separable cost
of the normalized triangle is `1 + 1 = 2`, its square is `4`, and the squared
Euclidean cost is `1² + 1² = 2`.

This module states those identities on `Nat`. It does not construct `√2`.

AuthorityEffect: None.

Terms: the two cycle coordinates are the supplied values `1` and `1`.
-/

namespace Aleph.TriangleSeparation

def triangleCycleX : Nat := 1

def triangleCycleY : Nat := 1

def coordinateSeparableTriangleCost : Nat :=
  triangleCycleX + triangleCycleY

def euclideanTriangleSquaredCost : Nat :=
  triangleCycleX ^ 2 + triangleCycleY ^ 2

theorem coordinate_separable_triangle_cost :
    coordinateSeparableTriangleCost = 2 := by
  decide

theorem euclidean_triangle_squared_cost :
    euclideanTriangleSquaredCost = 2 := by
  decide

theorem coordinate_separable_triangle_cost_squared :
    coordinateSeparableTriangleCost ^ 2 = 4 := by
  decide

theorem triangle_separation : (2 : Nat) ^ 2 ≠ 2 := by
  decide

theorem normalized_triangle_observer_separation :
    coordinateSeparableTriangleCost ^ 2 ≠ euclideanTriangleSquaredCost := by
  decide

#print axioms coordinate_separable_triangle_cost
#print axioms euclidean_triangle_squared_cost
#print axioms triangle_separation
#print axioms normalized_triangle_observer_separation

end Aleph.TriangleSeparation
