/-!
# Enclosure algebra

Core-only Lean 4.33, no Mathlib, no `Classical.choice`. The exact statements behind the three
Python checks of the finite-to-continuum integration, over the integers (rational bounds are
written with a cleared common denominator):

* interval arithmetic (`scripts/ftc_rational_intervals.py`, port of
  `atlas/030_finite_to_continuum/code/interval_calculus.py`): sums, negatives and differences of
  enclosures enclose, products of nonnegative enclosures enclose, and outward rounding to a
  grid `1/d` (floor of the lower end, ceiling of the upper end) only widens;
* defect carriers (`scripts/check_ftc_discretization_defect.py`, port of
  `code/discretization_defect.py`): a value within `B` of `v` lies in `[v - B, v + B]`, a value
  in two enclosures lies in their intersection, and the trapezoid sum on `x^2` over `[0, 1]`
  with `N` panels (defined as `trapScaled`, scaled by `2 N^3`) has error exactly `1/(6 N^2)` for
  every `N`, i.e. the bound `(M2/12) h^2` with `M2 = 2` is attained; with the understated
  `M2 = 1` the enclosure misses `1/3` at every `N >= 1`;
* Neville extrapolation (`scripts/check_ftc_neville_extrapolation.py`, port of
  `code/wilsonian_extrapolator.py`): for data `g_i = f + c x_i` with `x_i = 1/A_i`, the
  two-node tableau entry `(A_2 g_2 - A_1 g_1)/(A_2 - A_1)` equals `f`; data `f + c / L^3`
  with `c ≠ 0`, extrapolated as if the power were `1`, do not return `f` for any two distinct
  positive lengths.

Not carried: transcendental enclosures (their written certificates are in the Python
docstrings), general products, the regularity constants of any observable (OWED: declared
regularity), and any thermodynamic or continuum limit.
-/

namespace FiniteToContinuum.EnclosureAlgebra

/-! Interval arithmetic. -/

theorem add_encloses (l1 a h1 l2 b h2 : Int) (ha : l1 ≤ a ∧ a ≤ h1) (hb : l2 ≤ b ∧ b ≤ h2) :
    l1 + l2 ≤ a + b ∧ a + b ≤ h1 + h2 :=
  ⟨by omega, by omega⟩

theorem neg_encloses (l a h : Int) (ha : l ≤ a ∧ a ≤ h) : -h ≤ -a ∧ -a ≤ -l :=
  ⟨by omega, by omega⟩

theorem sub_encloses (l1 a h1 l2 b h2 : Int) (ha : l1 ≤ a ∧ a ≤ h1) (hb : l2 ≤ b ∧ b ≤ h2) :
    l1 - h2 ≤ a - b ∧ a - b ≤ h1 - l2 :=
  ⟨by omega, by omega⟩

theorem mul_encloses_nonneg (l1 a h1 l2 b h2 : Int) (h0 : 0 ≤ l1) (h0' : 0 ≤ l2)
    (ha : l1 ≤ a ∧ a ≤ h1) (hb : l2 ≤ b ∧ b ≤ h2) :
    l1 * l2 ≤ a * b ∧ a * b ≤ h1 * h2 :=
  ⟨Int.mul_le_mul ha.1 hb.1 h0' (by omega), Int.mul_le_mul ha.2 hb.2 (by omega) (by omega)⟩

/-- Floor rounding of `a/d` to the grid `1/s`, written as `floor(a s / d) * d <= a s`. -/
theorem round_down_le (a s d : Int) (hd : 0 < d) : (a * s / d) * d ≤ a * s :=
  Int.ediv_mul_le _ (by omega)

/-- Ceiling rounding: `-floor(-a s / d) * d >= a s`. -/
theorem round_up_ge (a s d : Int) (hd : 0 < d) : a * s ≤ -((-(a * s)) / d) * d := by
  have h := Int.ediv_mul_le (-(a * s)) (show d ≠ 0 by omega)
  rw [Int.neg_mul]
  omega

/-! Defect carriers. -/

theorem carrier_encloses (v x b : Int) (h : x - v ≤ b ∧ v - x ≤ b) : v - b ≤ x ∧ x ≤ v + b :=
  ⟨by omega, by omega⟩

theorem refinement_encloses (x l1 h1 l2 h2 : Int) (h1' : l1 ≤ x ∧ x ≤ h1)
    (h2' : l2 ≤ x ∧ x ≤ h2) : max l1 l2 ≤ x ∧ x ≤ min h1 h2 :=
  ⟨Int.max_le.mpr ⟨h1'.1, h2'.1⟩, Int.le_min.mpr ⟨h1'.2, h2'.2⟩⟩

/-- `partialSum g N = g 0 + ... + g (N-1)`. -/
def partialSum (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => partialSum g n + g n

/-- Trapezoid sum on `[0, 1]` with `N` panels, scaled by `2 N^3`, for a function whose value at
`i/N` is `g i / N^2` (so `g i = i^2` is `x^2`): `2 N^3 T_N = g 0 + g N + 2 (g 1 + ... + g (N-1))`. -/
def trapScaled (g : Nat → Nat) (N : Nat) : Nat := g 0 + g N + 2 * (partialSum g N - g 0)

def sq (i : Nat) : Nat := i * i

def sumSq (N : Nat) : Nat := partialSum sq N

theorem trapScaled_square (N : Nat) : trapScaled sq N = N * N + 2 * sumSq N := by
  simp only [trapScaled, sumSq, sq, Nat.mul_zero, Nat.zero_add, Nat.sub_zero]

/-- The trapezoid error on `x^2` is exactly `1/(6 N^2)`: `T_N - 1/3 = 1/(6 N^2)`, cleared by
`6 N^3`, is `3 (2 N^3 T_N) = 2 N^3 + N`. With `h = 1/N` and `M2 = 2` this is `(M2/12) h^2`. -/
theorem trapezoid_square_error (N : Nat) : 3 * trapScaled sq N = 2 * (N * N * N) + N := by
  rw [trapScaled_square]
  induction N with
  | zero => rfl
  | succ n ih =>
    simp only [sumSq, partialSum, sq, Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at ih ⊢
    omega

/-- With the understated constant `M2 = 1` the enclosure misses `1/3` at every `N >= 1`: its lower
end `T_N - h^2/12` exceeds `1/3`, cleared by `12 N^3`: `6 (2 N^3 T_N) - N > 4 N^3`. -/
theorem understated_constant_misses (N : Nat) (h : 1 ≤ N) :
    6 * trapScaled sq N - N > 4 * (N * N * N) := by
  have e := trapezoid_square_error N
  omega

/-! Neville extrapolation. -/

/-- Two-node exactness: if `A1 g1 = f A1 + c` and `A2 g2 = f A2 + c`, the tableau numerator
`A2 g2 - A1 g1` is `f (A2 - A1)`. -/
theorem neville_two_node_exact (f c A1 A2 g1 g2 : Int) (h1 : A1 * g1 = f * A1 + c)
    (h2 : A2 * g2 = f * A2 + c) : A2 * g2 - A1 * g1 = f * (A2 - A1) := by
  rw [h1, h2, Int.mul_sub]
  omega

/-- Wrong power: data `g_i = f + c / L_i^3`, extrapolated with `x = 1/L` by the two-node
formula `(L2 g2 - L1 g1)/(L2 - L1)`, do not return `f` when `c ≠ 0` and `0 < L1 < L2`.
Cleared by `L1^3 L2^3`, with `G_i = L1^3 L2^3 g_i`, the numerator differs from `f (L2 - L1)` by
`c L1 L2 (L1^2 - L2^2)`, which is not zero. -/
theorem neville_wrong_power (f c L1 L2 G1 G2 : Int) (hc : c ≠ 0) (h1 : 0 < L1) (h12 : L1 < L2)
    (hG1 : G1 = f * (L1 ^ 3 * L2 ^ 3) + c * L2 ^ 3)
    (hG2 : G2 = f * (L1 ^ 3 * L2 ^ 3) + c * L1 ^ 3) :
    L2 * G2 - L1 * G1 ≠ f * (L1 ^ 3 * L2 ^ 3) * (L2 - L1) := by
  intro h
  have e : L2 * G2 - L1 * G1 - f * (L1 ^ 3 * L2 ^ 3) * (L2 - L1) =
      c * (L1 * L2) * ((L1 - L2) * (L1 + L2)) := by
    rw [hG1, hG2]
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_add, Int.mul_sub,
      Int.sub_mul]
    simp only [Int.mul_comm, Int.mul_left_comm]
    omega
  rw [h, Int.sub_self] at e
  have hL : L1 * L2 ≠ 0 := Int.mul_ne_zero (by omega) (by omega)
  have hd : (L1 - L2) * (L1 + L2) ≠ 0 := Int.mul_ne_zero (by omega) (by omega)
  exact Int.mul_ne_zero (Int.mul_ne_zero hc hL) hd e.symm

end FiniteToContinuum.EnclosureAlgebra
