/-!
  # GaugeRigidity.DiscreteCoordinateL1
  Coordinate-wise additivity, ℓ¹ norm selection, and arithmetic counterexample witnesses.
  AuthorityEffect: None.
-/

namespace ProjectionObstruction.GaugeRigidity

/-- Standard basis vector on a finite list representation of coordinates. -/
def basisVector (k : Nat) (i : Nat) : List Nat :=
  List.ofFn (fun (j : Fin k) => if j.val = i then 1 else 0)

/-- Positive finite coordinate gauge axioms over length-k coordinate vectors. -/
structure CoordNatL1Axioms (k : Nat) where
  ν : List Nat → Nat
  map_zero : ν (List.replicate k 0) = 0
  disjoint_add : ∀ x y : List Nat,
    x.length = k → y.length = k →
    (∀ (i : Nat), x.getD i 0 = 0 ∨ y.getD i 0 = 0) →
    ν (List.zipWith (· + ·) x y) = ν x + ν y
  coord_hom : ∀ (i : Nat) (n : Nat),
    i < k →
    ν (List.ofFn (fun (j : Fin k) => if j.val = i then n else 0)) = n * ν (basisVector k i)
  basis_equal : ∀ (i j : Nat), i < k → j < k → ν (basisVector k i) = ν (basisVector k j)

/-- Counterexample 1 arithmetic core: A quadratic ℓ²-style gauge is not a scalar multiple of ℓ¹. -/
theorem ce1_quadratic_not_l1_scalar :
    ¬ (∃ w : Nat, ∀ x y : Nat, x ^ 2 + y ^ 2 = w * (x + y)) := by
  intro h
  rcases h with ⟨w, hw⟩
  have h10 := hw 1 0
  have h20 := hw 2 0
  omega

/-- Counterexample 2 arithmetic core: Removing coordinate symmetry permits weighted coordinate ℓ¹ gauges. -/
theorem ce2_weighted_l1_not_uniform :
    ¬ (∃ w : Nat, ∀ x y : Nat, x + 2 * y = w * (x + y)) := by
  intro h
  rcases h with ⟨w, hw⟩
  have h10 := hw 1 0
  have h01 := hw 0 1
  omega

/-- Counterexample 3 arithmetic core: Removing edge locality permits cross-edge coupling. -/
theorem ce3_cross_edge_coupling_not_edge_local :
    ¬ (∃ f g : Nat → Nat, ∀ a b : Nat, a + b + a * b = f a + g b) := by
  intro h
  rcases h with ⟨f, g, hfg⟩
  have h00 := hfg 0 0
  have h10 := hfg 1 0
  have h01 := hfg 0 1
  have h11 := hfg 1 1
  omega

/-- Counterexample 5: For p = 2, the gauge is not absolutely homogeneous. -/
theorem ce5_lp_not_homogeneous :
    ¬ (∀ c x : Nat, (c * x) ^ 2 = c * x ^ 2) := by
  intro h
  have := h 2 1
  revert this
  decide

/-- Theorem 3 two-edge arithmetic core: Uniform weights collapse a two-edge weighted ℓ¹ sum. -/
theorem edge_uniformity_collapses_two_edge_l1 (w x y : Nat) :
    w * x + w * y = w * (x + y) := by
  exact (Nat.mul_add w x y).symm

/-- Finite list sum of products with uniform weight. -/
theorem list_weighted_sum_uniform (w : Nat) :
    ∀ l : List Nat, (l.map (fun x => w * x)).foldr (· + ·) 0 = w * l.foldr (· + ·) 0
  | [] => rfl
  | x :: xs => by
    dsimp [List.map, List.foldr]
    rw [list_weighted_sum_uniform w xs]
    exact (Nat.mul_add w x (List.foldr (fun x1 x2 => x1 + x2) 0 xs)).symm

end ProjectionObstruction.GaugeRigidity
