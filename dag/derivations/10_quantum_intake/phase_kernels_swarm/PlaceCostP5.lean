/-!
# A place-dependent step cost at p = 5 that keeps mass and is no relabelled quadratic (core only)

Counterexample from the review of PR #293 (2026-11-17) to extending the p = 3 census of
`schrodinger_from_terms.md` §6 to every odd prime.

Take σ = (0, 2, 1, 3, 4) on Z/5, `W(x, y) = x · σ(y) mod 5`, the kernel
`K(x, y) = ζ^(W(x, y))` with ζ of exact order 5 in Z[ζ_5], and the step cost
`c(x, d) = W(x, x + d)`.

* `rows_flat`: for x ≠ x' the differences `W(x, y) − W(x', y)` over y take every residue
  mod 5 exactly once. In Z[ζ_5] (characteristic zero, Φ_5 the minimal polynomial of ζ)
  each row pairing is then `1 + ζ + … + ζ^4 = 0`, so `K K† = 5·I`.
* `rep_mixed`: any `R(x, y) = a(y − x)² + b(y − x) + f(y) − f(x) + g(x)`, which is
  `c(x, d) = a d² + b d + f(x + d) − f(x) + g(x)` read at `y = x + d`, has mixed
  difference `−2a` at every point, whatever f and g are.
* `not_rep`: W has mixed differences 2 and −1 at (0, 0) and (0, 1). So no a, b, f, g give
  W, even only mod 5 and only on the six points x ≤ 1, y ≤ 2.
-/

namespace PlaceCostP5

def sigma : Nat → Nat
  | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 4 | _ => 0

def W (x y : Nat) : Nat := (x * sigma y) % 5

/-- Histogram over y of `W x y − W x' y` mod 5. -/
def hist (x x' : Nat) : List Nat :=
  (List.range 5).map fun r =>
    ((List.range 5).filter fun y => (W x y + 5 - W x' y) % 5 == r).length

theorem rows_flat :
    (List.range 5).all (fun x => (List.range 5).all (fun x' =>
      x == x' || hist x x' == [1, 1, 1, 1, 1])) = true := by
  decide +kernel

/-- Mixed differences of W along y at x = 0 and x = 1: `(2, 4, 2, 1, 1)` mod 5. -/
theorem mixed_W :
    (List.range 5).map (fun y => (W 1 ((y + 1) % 5) + 10 - W 1 y - W 0 ((y + 1) % 5) + W 0 y) % 5)
      = [2, 4, 2, 1, 1] := by
  decide +kernel

/-- Second differences in d at d = 0 of `c(x, d) = W(x, x + d)`: `(0, 3, 3, 0, 4)`. -/
theorem second_c :
    (List.range 5).map (fun x => (W x ((x + 2) % 5) + 10 - 2 * W x ((x + 1) % 5) + W x x) % 5)
      = [0, 3, 3, 0, 4] := by
  decide +kernel

def R (a b : Int) (f g : Int → Int) (x y : Int) : Int :=
  a * ((y - x) * (y - x)) + b * (y - x) + f y - f x + g x

theorem rep_mixed (a b : Int) (f g : Int → Int) (x y : Int) :
    R a b f g (x + 1) (y + 1) - R a b f g (x + 1) y - R a b f g x (y + 1) + R a b f g x y
      = -2 * a := by
  unfold R
  have h1 : y + 1 - (x + 1) = y - x := by omega
  have h2 : y - (x + 1) = (y - x) - 1 := by omega
  have h3 : y + 1 - x = (y - x) + 1 := by omega
  rw [h1, h2, h3]
  generalize y - x = u
  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]
  omega

/-- W as an integer function (σ swaps 1 and 2). -/
def Wz (x y : Int) : Int := x * (if y = 1 then 2 else if y = 2 then 1 else y)

theorem Wz_eq_W (x y : Nat) (hx : x ≤ 4) (hy : y ≤ 4) :
    (5 : Int) ∣ (Wz x y - (W x y : Int)) := by
  have hx' : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
  have hy' : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by omega
  rcases hx' with rfl | rfl | rfl | rfl | rfl <;> rcases hy' with rfl | rfl | rfl | rfl | rfl <;>
    decide

theorem not_rep (a b : Int) (f g : Int → Int) :
    ¬ (∀ x y : Int, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 2 → (5 : Int) ∣ (Wz x y - R a b f g x y)) := by
  intro h
  have m0 := rep_mixed a b f g 0 0
  have m1 := rep_mixed a b f g 0 1
  have e00 := h 0 0 (by decide) (by decide) (by decide) (by decide)
  have e01 := h 0 1 (by decide) (by decide) (by decide) (by decide)
  have e02 := h 0 2 (by decide) (by decide) (by decide) (by decide)
  have e10 := h 1 0 (by decide) (by decide) (by decide) (by decide)
  have e11 := h 1 1 (by decide) (by decide) (by decide) (by decide)
  have e12 := h 1 2 (by decide) (by decide) (by decide) (by decide)
  simp (config := { decide := true }) only [Wz, ite_true, ite_false] at e00 e01 e02 e10 e11 e12
  simp only [Int.reduceAdd] at m0 m1
  omega

end PlaceCostP5

#print axioms PlaceCostP5.rows_flat
#print axioms PlaceCostP5.mixed_W
#print axioms PlaceCostP5.second_c
#print axioms PlaceCostP5.rep_mixed
#print axioms PlaceCostP5.Wz_eq_W
#print axioms PlaceCostP5.not_rep
