import Init

namespace GRHCompression

/-!
# Coupled Dual-Height Cancellation, Two-Scale Amplification, and Obstruction Controls

Core Lean 4.33.0 formalization (`import Init` only; zero `Classical.choice`, zero `sorry`)
for the Dirichlet-GRH compression study on `grh-compact`.
-/

/-! ## 1. Candidate A1: Direct Coupled Dual-Height Elimination -/

/-- Direct elimination of the shared global determinant invariant from coupled upper
and lower height bounds without folding the remainder into the omitted-rank error:
from `0 ≤ 2 * (V + 2 * delta + pad) + 2 * (d * (2 * L - H))` and
`V ≤ n * (H - mR + L)`, one obtains directly
`2 * (n * mR) ≤ 2 * ((n + 2 * d) * L + 2 * delta + pad + (d - n) * (-H))`. -/
theorem coupled_dual_height_elimination
    (d n mR H L delta pad V : Int)
    (hProduct : 0 ≤ 2 * (V + 2 * delta + pad) + 2 * (d * (2 * L - H)))
    (hV : V ≤ n * (H - mR + L)) :
    2 * (n * mR) ≤
      2 * ((n + 2 * d) * L + 2 * delta + pad + (d - n) * (-H)) := by
  have h1 : d * (2 * L - H) = 2 * (d * L) - d * H := by
    rw [Int.mul_sub, Int.mul_left_comm]
  have h2 : n * (H - mR + L) = n * H - n * mR + n * L := by
    rw [Int.mul_add, Int.mul_sub]
  have h3 : (n + 2 * d) * L = n * L + 2 * (d * L) := by
    rw [Int.add_mul, Int.mul_assoc]
  have h4 : (d - n) * (-H) = n * H - d * H := by
    rw [Int.sub_mul, Int.mul_neg, Int.mul_neg, Int.sub_neg, Int.add_comm, ← Int.sub_eq_add_neg]
  rw [h1] at hProduct
  rw [h2] at hV
  rw [h3, h4]
  omega

/-- Direct replacement for the algebraic core of `New/Main.star_inequality` from
`LongForms.integral_forms_long`: `d * (H - 3 * L) ≤ V + 2 * delta` and
`V ≤ n * (H - m * R + L)` directly imply
`n * (m * R) ≤ (n + 3 * d) * L + 2 * delta + (d - n) * (-H)`.
Crucially, `R` (`D.remainder`) never enters `(d - n) * (-H)`, removing the need for
`+ D.m * |D.remainder|` (and its `mainAsk` / `chowlaSelbergConst` bounds) in
`ShortAndEnough.abs_mainHeight_add_remainder_le`. -/
theorem integral_forms_direct_star
    (d n m R H L delta V : Int)
    (hLong : d * (H - 3 * L) ≤ V + 2 * delta)
    (hV : V ≤ n * (H - m * R + L)) :
    n * (m * R) ≤ (n + 3 * d) * L + 2 * delta + (d - n) * (-H) := by
  have h1 : d * (H - 3 * L) = d * H - 3 * (d * L) := by
    rw [Int.mul_sub, Int.mul_left_comm]
  have h2 : n * (H - m * R + L) = n * H - n * (m * R) + n * L := by
    rw [Int.mul_add, Int.mul_sub]
  have h3 : (n + 3 * d) * L = n * L + 3 * (d * L) := by
    rw [Int.add_mul, Int.mul_assoc]
  have h4 : (d - n) * (-H) = n * H - d * H := by
    rw [Int.sub_mul, Int.mul_neg, Int.mul_neg, Int.sub_neg, Int.add_comm, ← Int.sub_eq_add_neg]
  rw [h1] at hLong
  rw [h2] at hV
  rw [h3, h4]
  omega

/-- At full rank (`n = d`), `H` (`mainHeight`) cancels identically with zero crude bound. -/
theorem full_rank_eliminates_mainHeight
    (d m R H L delta V : Int)
    (hLong : d * (H - 3 * L) ≤ V + 2 * delta)
    (hV : V ≤ d * (H - m * R + L)) :
    d * (m * R) ≤ 4 * (d * L) + 2 * delta := by
  have h := integral_forms_direct_star d d m R H L delta V hLong hV
  have h4 : (d + 3 * d) * L = 4 * (d * L) := by
    have hd : d + 3 * d = 4 * d := by omega
    rw [hd, Int.mul_assoc]
  have h0 : (d - d) * (-H) = 0 := by simp [Int.sub_self]
  rw [h4, h0] at h
  omega

/-- Sharpness witness: for every `d, n, K, L, delta`, setting `H = -K` and
`V = d * (H - 3 * L) - 2 * delta` satisfies `d * (H - 3 * L) ≤ V + 2 * delta`, and
`n * (H + L) - V` equals `(n + 3 * d) * L + 2 * delta + (d - n) * K` identically. -/
theorem incomplete_rank_saturation_witness
    (d n K L delta : Int) :
    let H := -K
    let rhs := (n + 3 * d) * L + 2 * delta + (d - n) * K
    let V := d * (H - 3 * L) - 2 * delta
    d * (H - 3 * L) ≤ V + 2 * delta ∧
      n * (H + L) - V = rhs := by
  dsimp only
  have h1 : d * (-K - 3 * L) = -(d * K) - 3 * (d * L) := by
    rw [Int.mul_sub, Int.mul_neg, Int.mul_left_comm]
  have h2 : n * (-K + L) = -(n * K) + n * L := by
    rw [Int.mul_add, Int.mul_neg]
  have h3 : (n + 3 * d) * L = n * L + 3 * (d * L) := by
    rw [Int.add_mul, Int.mul_assoc]
  have h4 : (d - n) * K = d * K - n * K := Int.sub_mul d n K
  refine ⟨by omega, ?_⟩
  rw [h1, h2, h3, h4]
  omega

/-- Reversing the shared-witness inequality direction allows `R = 1 > 0`
under `U ≤ M - R`, `M ≤ L`, `U ≤ L`. -/
theorem reversed_sign_order_counterexample :
    let M : Int := 0
    let R : Int := 1
    let U : Int := -2
    let L : Int := 0
    U ≤ M - R ∧ M ≤ L ∧ U ≤ L ∧ 0 < R := by
  decide

/-! ## 2. Candidate A2: Two-Scale Cancellation and the `p = N` Square-Root Barrier -/

/-- Exact cancellation of the stretched-exponential jet scale `a = x * b > 0`
between the amplified remainder `m * (a * K * E)` and the `m`-independent budget `a * B`. -/
theorem jet_scale_cancels
    (a m K E B : Int) (ha : 0 < a)
    (hStar : m * (a * K * E) ≤ a * B) :
    m * K * E ≤ B := by
  have h1 : a * (m * K * E) ≤ a * B := by
    have eq : a * (m * K * E) = m * (a * K * E) := by
      simp only [Int.mul_comm, Int.mul_left_comm]
    rw [eq]
    exact hStar
  exact Int.le_of_mul_le_mul_left h1 ha

/-- The `p = N` quadratic-in-`m` barrier:
1. Canceling `m`-step archimedean jet excess forces `m * ell ≤ logN`.
2. Clearing `m`-step Fourier denominators at `p = N` costs valuation `4 * m * fb` (`fb = f * b > 0`).
3. Fitting `Loss_N = (4 * m * fb) * logN` inside `budget = fb * (x * ellCube)` cancels `fb`
   and forces `4 * m * m * ell ≤ x * ellCube` (so `m ≲ √x · ell` when `ellCube = ell^3`). -/
theorem ramified_prime_quadratic_barrier
    (m ell logN fb x ellCube : Int)
    (hm : 0 ≤ m) (hfb : 0 < fb)
    (hLevel : m * ell ≤ logN)
    (hBudget : (4 * m * fb) * logN ≤ fb * (x * ellCube)) :
    4 * m * m * ell ≤ x * ellCube := by
  have hmul : 4 * m * fb * (m * ell) ≤ 4 * m * fb * logN := by
    have hnonneg : 0 ≤ 4 * m * fb :=
      Int.mul_nonneg (Int.mul_nonneg (by decide) hm) (Int.le_of_lt hfb)
    exact Int.mul_le_mul_of_nonneg_left hLevel hnonneg
  have hchain : fb * (4 * m * m * ell) ≤ fb * (x * ellCube) := by
    have eq : fb * (4 * m * m * ell) = 4 * m * fb * (m * ell) := by
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
    rw [eq]
    exact Int.le_trans hmul hBudget
  exact Int.le_of_mul_le_mul_left hchain hfb

/-! ## 3. Uncoupled Quotient Shear & Projector Coverage Obstructions -/

def visibleGram (t : Int) : Int := t * t + 1

/-- Full `2 × 2` unimodular shear Gram `[[t^2 + 1, -t], [-t, 1]]` has determinant `1` for all `t`. -/
theorem shear_full_gram_det_one (t : Int) :
    visibleGram t * 1 - (-t) * (-t) = 1 := by
  unfold visibleGram
  rw [Int.mul_one, Int.neg_mul_neg]
  omega

def henselParam : Nat → Int
  | 0 => 2
  | n + 1 => henselParam n + visibleGram (henselParam n)

def fivePow : Nat → Int
  | 0 => 1
  | n + 1 => 5 * fivePow n

/-- Core Lean 4.33.0 proof that the visible 1D Gram minor is divisible by `5^(n+1)`
while the full 2D Gram determinant stays identically `1`. -/
theorem uncoupled_quotient_shear_divisibility (n : Nat) :
    ∃ u h : Int,
      henselParam n = 5 * u + 2 ∧
      visibleGram (henselParam n) = fivePow (n + 1) * h := by
  induction n with
  | zero =>
    exact ⟨0, 1, rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨u, h, hu, hh⟩
    let p := henselParam k
    let v := visibleGram p
    let m := 2 * u + 1 + fivePow k * h
    refine ⟨u + fivePow k * h, h * m, ?_, ?_⟩
    · change henselParam k + visibleGram (henselParam k) = 5 * (u + fivePow k * h) + 2
      have hv : visibleGram (henselParam k) = 5 * (fivePow k * h) := by
        rw [hh]
        exact Int.mul_assoc 5 (fivePow k) h
      rw [hv, hu, Int.mul_add]
      omega
    · show (p + v) * (p + v) + 1 = fivePow (k + 2) * (h * m)
      have step1 : (p + v) * (p + v) + 1 = v * (1 + 2 * p + v) := by
        have vp : p * p + 1 = v := rfl
        have lhs : (p + v) * (p + v) + 1 = (p * p + 1) + (p * v + v * p) + v * v := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add]
          omega
        have rhs : v * (1 + 2 * p + v) = v + v * (2 * p) + v * v := by
          rw [Int.mul_add, Int.mul_add, Int.mul_one]
        have mid : p * v + v * p = v * (2 * p) := by
          have two_p : 2 * p = p + p := by omega
          rw [two_p, Int.mul_add, Int.mul_comm p v]
        rw [lhs, vp, mid, rhs]
      have step2 : 1 + 2 * p + v = 5 * m := by
        change 1 + 2 * henselParam k + visibleGram (henselParam k) =
          5 * (2 * u + 1 + fivePow k * h)
        have hv : visibleGram (henselParam k) = 5 * (fivePow k * h) := by
          rw [hh]
          exact Int.mul_assoc 5 (fivePow k) h
        rw [hv, hu, Int.mul_add, Int.mul_add]
        omega
      rw [step1, step2]
      change visibleGram (henselParam k) * (5 * m) = (5 * fivePow (k + 1)) * (h * m)
      rw [hh]
      simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

/-- Exact integer verification of the 2D shear-lift projector coverage counterexample (`1/1025 < 1/4`):
`v = (32, 0)` and `w = (32, 1)` have nonzero determinant `32` and exact recovery,
yet second-coordinate overlap is `0` on `v` and `1/1025 < 1/4` on `w`. -/
theorem shear_projector_coverage_one_over_1025 :
    let v1 : Int := 32; let v2 : Int := 0
    let w1 : Int := 32; let w2 : Int := 1
    v1 * w2 - v2 * w1 = 32 ∧
    w1 * w1 + w2 * w2 = 1025 ∧
    4 * (w2 * w2) < w1 * w1 + w2 * w2 ∧
    v2 * v2 = 0 := by
  decide

/-- Coordinate-swap truncation leakage (`P = diag(1,0)`, `A = [[0,1],[1,0]]`):
`P A P = 0` on every vector while `P A^2 P (1, 0) = (1, 0) ≠ (0, 0)`. -/
def projE1 (x : Int × Int) : Int × Int := (x.1, 0)
def swapOp (x : Int × Int) : Int × Int := (x.2, x.1)

theorem swap_truncation_leakage_witness :
    (∀ x : Int × Int, projE1 (swapOp (projE1 x)) = (0, 0)) ∧
    projE1 (swapOp (swapOp (1, 0))) = (1, 0) := by
  refine ⟨fun ⟨_, _⟩ => rfl, rfl⟩

/-! ## 4. Non-Canceling Twist Witness Descent vs. Signed Cancellation -/

def sumDiff : List (Nat × Nat) → Int
  | [] => 0
  | (a, b) :: xs => ((a : Int) - (b : Int)) + sumDiff xs

def anyUntwistedPos : List (Nat × Nat) → Prop
  | [] => False
  | (a, _) :: xs => 0 < a ∨ anyUntwistedPos xs

def allTwistedZero : List (Nat × Nat) → Prop
  | [] => True
  | (_, b) :: xs => b = 0 ∧ allTwistedZero xs

theorem sumDiff_nonneg_of_twist_zero (xs : List (Nat × Nat))
    (hZero : allTwistedZero xs) : 0 ≤ sumDiff xs := by
  induction xs with
  | nil => decide
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    rcases hZero with ⟨hb, htl⟩
    subst hb
    have htl_nonneg := ih htl
    dsimp [sumDiff]
    omega

/-- Under simultaneous quadratic-twist nonvanishing (`allTwistedZero`), the scalar
residue numerator `sumDiff` preserves the existential zero witness (`0 < sumDiff ↔ anyUntwistedPos`)
while discarding which character in the family vanished. -/
theorem non_canceling_twist_witness_descent (xs : List (Nat × Nat))
    (hZero : allTwistedZero xs) :
    0 < sumDiff xs ↔ anyUntwistedPos xs := by
  induction xs with
  | nil =>
    constructor
    · intro h; exact absurd h (by decide)
    · intro h; exact False.elim h
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    rcases hZero with ⟨hb, htl⟩
    subst hb
    have htl_nonneg := sumDiff_nonneg_of_twist_zero tl htl
    have ih_iff := ih htl
    dsimp [sumDiff, anyUntwistedPos]
    constructor
    · intro hpos
      cases a with
      | zero =>
        right
        apply ih_iff.mp
        omega
      | succ a' =>
        left
        exact Nat.zero_lt_succ a'
    · intro hor
      cases hor with
      | inl ha => omega
      | inr hrest =>
        have hpos := ih_iff.mpr hrest
        omega

/-- Scalar residue aggregation forgets character identity while retaining existence,
and fails by signed cancellation whenever twist zeros are unexcluded. -/
theorem twist_aggregation_controls :
    sumDiff [(1, 0), (0, 0)] = sumDiff [(0, 0), (1, 0)] ∧
    anyUntwistedPos [(1, 0), (0, 1)] ∧ sumDiff [(1, 0), (0, 1)] = 0 ∧
    sumDiff [(1, 2)] < 0 := by
  refine ⟨rfl, ⟨Or.inl (by decide), ⟨rfl, by decide⟩⟩⟩

/-! ## 5. Mirror Non-Identification and Off-Line Counterexamples -/

/-- Passing to the unordered mirror orbit `{z, J z}` identifies an off-line pair `z ≠ J z`
(a collapse collision) rather than proving `z = J z`. -/
theorem mirror_orbit_identifies_without_excluding
    {Z : Type} (J : Z → Z) (hInv : ∀ z, J (J z) = z)
    (orbitEq : Z → Z → Prop)
    (hOrbit : ∀ x y, orbitEq x y ↔ (x = y ∨ x = J y))
    (z : Z) (hOffLine : z ≠ J z) :
    orbitEq z (J z) ∧ z ≠ J z := by
  refine ⟨(hOrbit z (J z)).mpr (Or.inr (hInv z).symm), hOffLine⟩

/-- Counterexample 1 (`F(s) = (4s - 1)(4s - 3)` at `s = n / 4`): reflection-invariant
under `n ↦ 4 - n`, with zeros at `n = 1, 3` (`s = 1/4, 3/4 ≠ 1/2`). -/
def reflPolyQuarter (n : Int) : Int := (n - 1) * (n - 3)

theorem reflection_alone_off_line_witness :
    (∀ n : Int, reflPolyQuarter (4 - n) = reflPolyQuarter n) ∧
    reflPolyQuarter 1 = 0 ∧
    reflPolyQuarter 3 = 0 ∧
    reflPolyQuarter 2 ≠ 0 := by
  refine ⟨?_, ⟨rfl, ⟨rfl, by decide⟩⟩⟩
  intro n
  unfold reflPolyQuarter
  have h1 : (4 - n - 1) = -(n - 3) := by omega
  have h2 : (4 - n - 3) = -(n - 1) := by omega
  rw [h1, h2, Int.neg_mul_neg, Int.mul_comm]

/-- Counterexample 2 (`Z(s) = (1 - 8·16^{-s}) / (1 - 16·16^{-s})`): positive net counts
`16^(d+1) - 8^(d+1) > 0` at every degree, vanishing at `s = 3/4` (`u = 1/8`) and nonzero
at `s = 1/4` (`u = 1/2`). -/
def powNat (base : Int) : Nat → Int
  | 0 => 1
  | n + 1 => base * powNat base n

theorem necklace_counts_pos_and_offline_asymmetry (d : Nat) :
    powNat 8 (d + 1) < powNat 16 (d + 1) ∧
    (8 : Int) - 8 * 1 = 0 ∧
    (2 : Int) - 8 * 1 ≠ 0 := by
  refine ⟨?_, ⟨rfl, by decide⟩⟩
  induction d with
  | zero => decide
  | succ k ih =>
    change 8 * powNat 8 (k + 1) < 16 * powNat 16 (k + 1)
    have hpos : 0 < powNat 8 (k + 1) := by
      clear ih
      induction k with
      | zero => decide
      | succ j ihj =>
        change 0 < 8 * powNat 8 (j + 1)
        exact Int.mul_pos (by decide) ihj
    omega

#print axioms coupled_dual_height_elimination
#print axioms integral_forms_direct_star
#print axioms full_rank_eliminates_mainHeight
#print axioms incomplete_rank_saturation_witness
#print axioms reversed_sign_order_counterexample
#print axioms jet_scale_cancels
#print axioms ramified_prime_quadratic_barrier
#print axioms shear_full_gram_det_one
#print axioms uncoupled_quotient_shear_divisibility
#print axioms shear_projector_coverage_one_over_1025
#print axioms swap_truncation_leakage_witness
#print axioms non_canceling_twist_witness_descent
#print axioms twist_aggregation_controls
#print axioms mirror_orbit_identifies_without_excluding
#print axioms reflection_alone_off_line_witness
#print axioms necklace_counts_pos_and_offline_asymmetry

end GRHCompression
