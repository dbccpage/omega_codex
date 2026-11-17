/-!
# Place-dependent p = 5 kernels outside the fixed-coordinate quadratic family (core only)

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

The added `conjugated_*` statements give a second witness, (σ(y)-σ(x))², that also
self-composes. It is outside this fixed-coordinate family but inside the orbit of
the usual quadratic under simultaneous site permutations. These are finite
histogram/obstruction statements; the cyclotomic interpretation uses Φ_5. The added
review regressions await native Lean replay; earlier proof receipts do not cover them.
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

namespace PlaceCostP5

/-! A second witness also passes self-composition. The coordinate change is the
same nonaffine site permutation on rows and columns. It is outside the fixed-shift
family R, but is a permutation conjugate of the ordinary quadratic kernel.
The histogram identity below is exact before quotienting by Phi_5. -/
def conjugatedQuadratic (x y : Nat) : Nat :=
  let d := (sigma y + 5 - sigma x) % 5
  (d * d) % 5

def conjugatedRowHist (x x' : Nat) : List Nat :=
  (List.range 5).map fun r =>
    ((List.range 5).filter fun y =>
      (conjugatedQuadratic x y + 5 - conjugatedQuadratic x' y) % 5 == r).length

def conjugatedSquareHist (x y : Nat) : List Nat :=
  (List.range 5).map fun r =>
    ((List.range 5).filter fun m =>
      (conjugatedQuadratic x m + conjugatedQuadratic m y) % 5 == r).length

def gaussTwoCounts : List Nat := [1, 0, 2, 2, 0]

def rotateFive (v : List Nat) (j : Nat) : List Nat :=
  (List.range 5).map fun r => v.getD ((r + 5 - j) % 5) 0

theorem conjugated_rows_flat :
    (List.range 5).all (fun x => (List.range 5).all (fun x' =>
      x == x' || conjugatedRowHist x x' == [1, 1, 1, 1, 1])) = true := by
  decide +kernel

/-- G(2) = 1 + 2 zeta^2 + 2 zeta^3 is nonzero under the cyclotomic reading:
its coefficient vector is not constant. -/
theorem gauss_two_counts_not_flat :
    gaussTwoCounts.all (fun n => n == gaussTwoCounts.headD 0) = false := by
  decide +kernel

/-- For every matrix entry, K^2 = G(2) K', where the exponent of K' is
3 (sigma(y)-sigma(x))^2 mod 5. This proves the exact count-vector identity. -/
theorem conjugated_square_count_identity :
    (List.range 5).all (fun x => (List.range 5).all (fun y =>
      conjugatedSquareHist x y ==
        rotateFive gaussTwoCounts ((3 * conjugatedQuadratic x y) % 5))) = true := by
  decide +kernel

theorem conjugated_mixed_differences :
    (List.range 5).map (fun y =>
      (conjugatedQuadratic 1 ((y + 1) % 5) + 10 - conjugatedQuadratic 1 y -
        conjugatedQuadratic 0 ((y + 1) % 5) + conjugatedQuadratic 0 y) % 5)
      = [2, 4, 2, 1, 1] := by
  decide +kernel

def sigmaZ (x : Int) : Int := if x = 1 then 2 else if x = 2 then 1 else x

def conjugatedQuadraticZ (x y : Int) : Int :=
  (sigmaZ y - sigmaZ x) * (sigmaZ y - sigmaZ x)

theorem conjugatedQuadraticZ_eq (x y : Nat) (hx : x ≤ 4) (hy : y ≤ 4) :
    (5 : Int) ∣ (conjugatedQuadraticZ x y - (conjugatedQuadratic x y : Int)) := by
  have hx' : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
  have hy' : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by omega
  rcases hx' with rfl | rfl | rfl | rfl | rfl <;>
    rcases hy' with rfl | rfl | rfl | rfl | rfl <;> decide

/-- The self-composing witness is outside the fixed-coordinate family R, already
on the six points x ≤ 1, y ≤ 2. This does not exclude arbitrary site bijections. -/
theorem conjugated_not_rep (a b : Int) (f g : Int → Int) :
    ¬ (∀ x y : Int, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 2 →
      (5 : Int) ∣ (conjugatedQuadraticZ x y - R a b f g x y)) := by
  intro h
  have m0 := rep_mixed a b f g 0 0
  have m1 := rep_mixed a b f g 0 1
  have e00 := h 0 0 (by decide) (by decide) (by decide) (by decide)
  have e01 := h 0 1 (by decide) (by decide) (by decide) (by decide)
  have e02 := h 0 2 (by decide) (by decide) (by decide) (by decide)
  have e10 := h 1 0 (by decide) (by decide) (by decide) (by decide)
  have e11 := h 1 1 (by decide) (by decide) (by decide) (by decide)
  have e12 := h 1 2 (by decide) (by decide) (by decide) (by decide)
  simp (config := { decide := true }) only [conjugatedQuadraticZ, sigmaZ, ite_true,
    ite_false] at e00 e01 e02 e10 e11 e12
  simp only [Int.reduceAdd] at m0 m1
  omega

end PlaceCostP5

#print axioms PlaceCostP5.conjugated_rows_flat
#print axioms PlaceCostP5.gauss_two_counts_not_flat
#print axioms PlaceCostP5.conjugated_square_count_identity
#print axioms PlaceCostP5.conjugated_mixed_differences
#print axioms PlaceCostP5.conjugatedQuadraticZ_eq
#print axioms PlaceCostP5.conjugated_not_rep
