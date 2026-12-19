/-
  Paper012Claims.lean
  Minimal, dependency-free (`import Init` only) Lean 4 formalization of finite
  algebraic witnesses mapping to `experiments/012_gr_sr_gm_bell_aleph_one/paper.md`
  and the OP-3.5 / OP-06..OP-10 checks.

  Zero `sorry`, zero `admit`, zero custom axioms.
  AuthorityEffect: None.
-/

import Init

namespace Paper012Claims

/-- Exact 3-cycle antisymmetric sum `W_12 + W_23 + W_31`. -/
def cycleSum3 (w12 w23 w31 : Int) : Int :=
  w12 + w23 + w31

/-- Origin gauge invariance of a 3-cycle antisymmetric sum (`T-P-04` / `OP-06`). -/
theorem cycleSum3_gauge_invariant (w12 w23 w31 h1 h2 h3 : Int) :
    cycleSum3 (w12 + (h2 - h1)) (w23 + (h3 - h2)) (w31 + (h1 - h3)) =
    cycleSum3 w12 w23 w31 := by
  unfold cycleSum3
  omega

/-- Hidden-null 2x2 cross-residual determinant witness (`CM-P-03` / `OP-06`). -/
def det2 (a b c d : Int) : Int :=
  a * d - b * c

theorem cm_p03_cross_residual_det_neg_one :
    det2 0 1 1 0 = -1 := by
  decide

/-- Relay-dominance violation scaled by 24: `2/3 = 16/24 < 17/24` (`OP-06`). -/
theorem op06_relay_dominance_gap :
    (16 : Int) - 17 = -1 := by
  decide

/-- Second difference `q2 - 2*q1 + q0` (`EXP-09` / `A-16`). -/
def secondDiff (q0 q1 q2 : Int) : Int :=
  q2 - 2 * q1 + q0

/-- `EXP-09` witness `(4, 4, 1)` gives second difference `-3 < 0`. -/
theorem exp09_second_diff_witness :
    secondDiff 4 4 1 = -3 := by
  decide

/-- For any affine scalar coordinate `x(t) = a + b*t`, the squared separation
    second difference equals `2 * b * b >= 0` (`A-16`). -/
theorem affine_sq_second_diff_nonneg (a b : Int) :
    secondDiff (a * a) ((a + b) * (a + b)) ((a + 2 * b) * (a + 2 * b)) = 2 * (b * b) := by
  unfold secondDiff
  have h1 : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have hc : b * a = a * b := Int.mul_comm b a
    rw [hc]
    omega
  have h2 : (a + 2 * b) * (a + 2 * b) = a * a + 4 * (a * b) + 4 * (b * b) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have hc1 : (2 * b) * a = 2 * (a * b) := by
      rw [Int.mul_assoc, Int.mul_comm b a]
    have hc2 : a * (2 * b) = 2 * (a * b) := by
      rw [Int.mul_left_comm]
    have hc3 : (2 * b) * (2 * b) = 4 * (b * b) := by
      rw [Int.mul_assoc, Int.mul_left_comm b 2 b, ← Int.mul_assoc]
      omega
    rw [hc1, hc2, hc3]
    omega
  rw [h1, h2]
  omega

/-- Sign value in `{-1, +1}`. -/
def sgn (x : Bool) : Int :=
  if x then 1 else -1

/-- Deterministic CHSH value `a0*b0 + a0*b1 + a1*b0 - a1*b1`. -/
def chshDet (a0 a1 b0 b1 : Bool) : Int :=
  sgn a0 * sgn b0 + sgn a0 * sgn b1 + sgn a1 * sgn b0 - sgn a1 * sgn b1

/-- Exhaustive finite CHSH bound `|S| <= 2` over all 16 deterministic assignments (`T-Q-01` / `A-20`). -/
theorem chsh_det_bound (a0 a1 b0 b1 : Bool) :
    -2 ≤ chshDet a0 a1 b0 b1 ∧ chshDet a0 a1 b0 b1 ≤ 2 := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> decide

/-- `J_0` tidal-phase obstruction witness: `(2*1 - 1)^2 - (2*(1/2) - 1)^2 = 1 != 0`,
    scaled by 4 to stay in `Int` (`OP-3.5` / `OP-09`). -/
def j0ResidualScaled (twoP1 twoP2 : Int) : Int :=
  (twoP1 - 1) * (twoP1 - 1) - (twoP2 - 1) * (twoP2 - 1)

theorem op35_j0_witness_nonzero :
    j0ResidualScaled 2 1 ≠ 0 := by
  decide

/-- `J_delta` witness with `V=1, phi_0=0`: at `k=1`, `2*P_+(1) - 1 = 0` forces
    `cos(2*delta) = 2*0^2 - 1 = -1`, hence `P_+(2) = 0 != 1/2` (`OP-3.5` / `OP-09`). -/
def doubleAngleCos (c : Int) : Int :=
  2 * c * c - 1

theorem op35_j_delta_k2_contradiction :
    doubleAngleCos 0 = -1 ∧ (1 + doubleAngleCos 0) ≠ 1 := by
  decide

end Paper012Claims
