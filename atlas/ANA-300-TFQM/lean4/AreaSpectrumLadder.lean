/- Imported so that this repository carries its own Lean evidence.
   Original sha256: efd95db2533c677db5a742e4b5f36dd27f38fd79dbf47709aa70a4850d63cf9f (bytes as found)
   Imported on    : 2027-01-01
   Source         : fm/lean/Aleph/WitnessedDifference/AreaSpectrumLadder.lean
   Module         : AreaSpectrumLadder
   Changes        : line endings as delivered by the GitHub text resource (LF); no declaration, proof or comment edited.
   AuthorityEffect: None. -/
/-!
# The area spectrum as a finite fixture: one Casimir on every weight of a spin ladder
(Milestone 7.6)

Loop quantum gravity reads the area of a surface pierced once by an edge of spin `j` as
proportional to `√(j(j+1))`. This module keeps that as a finite integer fixture, not as a
theory of gravity. Spins are doubled throughout: `n = 2j`, `k = 2m`.

## Terms

* **Ladder terms** (`su2_ladder_terms`, OWE-10702): a spin-`j` ladder has weights
  `m = −j, …, j`, and the squared raising coefficient from `m` to `m + 1` is `(j − m)(j + m + 1)`.
  Doubled and multiplied by four this is `ladder n k = (n − k)(n + k + 2)`. The coefficient is
  supplied, not derived here.
* **Area reading** (OWE-10702): that the Casimir is an area, and the factor `8πγℓ_P²` in front of
  its square root, are imported from loop quantum gravity and are not claimed.

## Results

* `casimir_on_ladder`: on every weight, lowering-then-raising plus `J_z² + J_z` gives the same
  value: `ladder n k + k² + 2k = n(n + 2)` (four times `j(j + 1)`), for all integers `n`, `k`.
* `ladder_commutator`: consecutive coefficients differ by the weight:
  `ladder n (k − 2) − ladder n k = 4k`, the doubled form of `[J₊, J₋] = 2J_z`.
* `ladder_ends`: the coefficient vanishes at the top weight `k = n` and below the bottom weight,
  `k = −n − 2`, so the ladder has exactly `n + 1` weights (`ladder_positive_inside`).
* `area2_smallest`, `area2_strict_mono`, `area2_gap`: the squared levels `n(n + 2)` are
  `0, 3, 8, 15, …`; the smallest nonzero is `3` at spin one half; they strictly increase and the
  gap from `n` to `n + 1` is `2n + 3`, so the levels of the area itself are not evenly spaced in
  the squares.
* `area2_not_square`: for `n ≥ 1`, `n(n + 2)` is never a perfect square: `n² < n(n + 2) < (n + 1)²`.
  So no nonzero level is a rational multiple of the unit: `√(j(j+1))` is irrational for every
  `j ≥ 1/2`.

Layer: a formal identity on integer tables; no physical reading. Core Lean only; no imports.
-/

namespace WitnessedDifference.AreaSpectrumLadder

/-- Four times the squared raising coefficient of the spin-`n/2` ladder at weight `k/2`. -/
def ladder (n k : Int) : Int := (n - k) * (n + k + 2)

/-- Four times `j(j+1)` with `n = 2j`. -/
def area2 (n : Nat) : Nat := n * (n + 2)

theorem casimir_on_ladder (n k : Int) : ladder n k + k * k + 2 * k = n * (n + 2) := by
  simp only [ladder, Int.sub_mul, Int.mul_add, Int.mul_comm k n]
  omega

theorem ladder_commutator (n k : Int) : ladder n (k - 2) - ladder n k = 4 * k := by
  simp only [ladder, Int.sub_mul, Int.mul_add, Int.mul_sub, Int.mul_comm k n]
  omega

theorem ladder_ends (n : Int) : ladder n n = 0 ∧ ladder n (-n - 2) = 0 := by
  constructor
  · simp [ladder]
  · have : n + (-n - 2) + 2 = 0 := by omega
    simp [ladder, this]

/-- Strictly inside the ladder (`−n ≤ k < n`) the coefficient is positive. -/
theorem ladder_positive_inside (n k : Int) (h1 : -n ≤ k) (h2 : k < n) : 0 < ladder n k := by
  unfold ladder
  exact Int.mul_pos (by omega) (by omega)

theorem area2_values : area2 0 = 0 ∧ area2 1 = 3 ∧ area2 2 = 8 ∧ area2 3 = 15 := by decide

theorem area2_smallest (n : Nat) (h : 0 < area2 n) : 3 ≤ area2 n := by
  unfold area2 at *
  cases n with
  | zero => simp at h
  | succ m =>
    have : (m + 1) * (m + 1 + 2) = m * m + 4 * m + 3 := by
      simp only [Nat.add_mul, Nat.mul_add]; omega
    omega

theorem area2_gap (n : Nat) : area2 (n + 1) = area2 n + (2 * n + 3) := by
  unfold area2
  simp only [Nat.add_mul, Nat.mul_add]
  omega

theorem area2_strict_mono (a b : Nat) (h : a < b) : area2 a < area2 b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [area2_gap]
    by_cases hab : a = b
    · subst hab; omega
    · have := ih (by omega); omega

/-- For `n ≥ 1`, `n(n+2)` lies strictly between `n²` and `(n+1)²`. -/
theorem area2_not_square (n r : Nat) (hn : 1 ≤ n) : r * r ≠ area2 n := by
  unfold area2
  have hexp : n * (n + 2) = n * n + 2 * n := by simp only [Nat.mul_add]; omega
  rw [hexp]
  intro h
  by_cases hr : r ≤ n
  · have := Nat.mul_le_mul hr hr
    omega
  · have hr' : n + 1 ≤ r := by omega
    have := Nat.mul_le_mul hr' hr'
    have hsq : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
      simp only [Nat.add_mul, Nat.mul_add]; omega
    omega

end WitnessedDifference.AreaSpectrumLadder
