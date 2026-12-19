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

/-! ### `OP-3.5`: PR-box no-signaling and exact signed weights (`A-20`, `A-21`, Stage 6 CM #2) -/

/-- PR-box probability scaled by 2: `1` iff `(a xor b) == (x && y)`, else `0`. -/
def prBoxScaled (a b x y : Bool) : Nat :=
  if (xor a b == (x && y)) then 1 else 0

theorem prBox_norm (x y : Bool) :
    prBoxScaled false false x y + prBoxScaled false true x y +
    prBoxScaled true false x y + prBoxScaled true true x y = 2 := by
  cases x <;> cases y <;> decide

theorem prBox_no_signaling_alice (a x y1 y2 : Bool) :
    prBoxScaled a false x y1 + prBoxScaled a true x y1 =
    prBoxScaled a false x y2 + prBoxScaled a true x y2 := by
  cases a <;> cases x <;> cases y1 <;> cases y2 <;> decide

theorem prBox_no_signaling_bob (b y x1 x2 : Bool) :
    prBoxScaled false b x1 y + prBoxScaled true b x1 y =
    prBoxScaled false b x2 y + prBoxScaled true b x2 y := by
  cases b <;> cases y <;> cases x1 <;> cases x2 <;> decide

/-- PR-box signed weight scaled by 16: `1 + a0*b0 + a0*b1 + a1*b0 - a1*b1`. -/
def prSignedWeight16 (a0 a1 b0 b1 : Bool) : Int :=
  1 + sgn a0 * sgn b0 + sgn a0 * sgn b1 + sgn a1 * sgn b0 - sgn a1 * sgn b1

theorem prSignedWeight16_values (a0 a1 b0 b1 : Bool) :
    prSignedWeight16 a0 a1 b0 b1 = 3 ∨ prSignedWeight16 a0 a1 b0 b1 = -1 := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> decide

def allBool4 : List (Bool × Bool × Bool × Bool) :=
  let bs := [false, true]
  bs.flatMap fun a0 =>
  bs.flatMap fun a1 =>
  bs.flatMap fun b0 =>
  bs.map fun b1 => (a0, a1, b0, b1)

theorem prSignedWeight16_sum_and_neg_mass :
    (allBool4.foldl (fun acc (a0, a1, b0, b1) => acc + prSignedWeight16 a0 a1 b0 b1) 0 = 16) ∧
    (allBool4.foldl (fun acc (a0, a1, b0, b1) =>
      let w := prSignedWeight16 a0 a1 b0 b1
      if w < 0 then acc + w else acc) 0 = -8) := by
  decide

/-! ### `OP-06`: 4-cycle gauge invariance, `EXP-04` relay bound, and `CM-P-03` derivation -/

/-- Exact 4-cycle antisymmetric sum `W_12 + W_23 + W_34 + W_41`. -/
def cycleSum4 (w12 w23 w34 w41 : Int) : Int :=
  w12 + w23 + w34 + w41

/-- Normalized origin-gauge invariance of a 4-cycle antisymmetric sum (`OP-06`). -/
theorem cycleSum4_gauge_invariant (w12 w23 w34 w41 h1 h2 h3 h4 : Int) :
    cycleSum4 (w12 + (h2 - h1)) (w23 + (h3 - h2)) (w34 + (h4 - h3)) (w41 + (h1 - h4)) =
    cycleSum4 w12 w23 w34 w41 := by
  unfold cycleSum4
  omega

/-- `EXP-04` triangle relay bound for `(S12, S13, S23) = (3, 4, 5)`. -/
theorem exp04_relay_bound_witness :
    min (3 + 4 - 5 : Int) (min (3 + 5 - 4) (4 + 5 - 3)) = 2 := by
  decide

/-- Full integer-exact `CM-P-03` 5-ship hidden-null witness:
    base `(D12^2, D13^2, D23^2) = (9, 16, 25)`, Ship 4 `(25, 16, 9)`,
    Ship 5 `(25, 16, 73)`, observed `D45^2 = 62`. -/
theorem cm_p03_five_ship_prediction :
    let b24 : Int := (9 + 25 - 16) / 2
    let b34 : Int := (16 + 25 - 9) / 2
    let b25 : Int := (9 + 25 - 16) / 2
    let b35 : Int := (16 + 25 - 73) / 2
    let d45_pred : Int := 25 + 25 - 2 * (9 - 16)
    let delta45 : Int := (25 + 25 - 62) / 2 - (9 - 16)
    b24 = 9 ∧ b34 = 16 ∧ b25 = 9 ∧ b35 = -16 ∧
    (9 * 9) / 9 + (16 * 16) / 16 = 25 ∧
    (9 * 9) / 9 + ((-16) * (-16)) / 16 = 25 ∧
    d45_pred = 64 ∧ delta45 = 1 ∧ det2 0 1 1 0 = -1 := by
  decide

/-! ### `OP-07` & Stage 6 Countermodel #4 asymmetry check -/

/-- Scaled by 5: inertial `(0, 5, 0)` vs twirled `(3, 0, 4)` share norm² `25` and differ in `z`. -/
theorem op07_bearing_distinction_scaled :
    ((0 : Int) * 0 + 5 * 5 + 0 * 0 = 25) ∧
    ((3 : Int) * 3 + 0 * 0 + 4 * 4 = 25) ∧
    ((0 : Int) ≠ 4) := by
  decide

/-- Stage 6 Countermodel #4 (`9/8 s + 15/8 sqrt(s^2+16)` scaled by 8 at `s = ±3`) is asymmetric,
    whereas centered `L(m)^2 = 4(v^2 m^2 + b^2)` (scaled by 25 at `v=3/5, b=3, m=±4`) is symmetric. -/
theorem stage6_cm4_asymmetry_witness :
    (9 * 3 + 15 * 5 : Int) ≠ (9 * (-3) + 15 * 5 : Int) ∧
    (4 * (9 * (4 * 4) + 25 * 9) : Int) = 4 * (9 * ((-4) * (-4)) + 25 * 9) := by
  decide

/-! ### `OP-08`: Real-quantum local-tomography failure (`rho_0 = I/4`, `rho_1 = (I + Y⊗Y)/4`) -/

def matI2 (i j : Fin 2) : Int :=
  if i == j then 1 else 0

def matX2 (i j : Fin 2) : Int :=
  if i != j then 1 else 0

def matZ2 (i j : Fin 2) : Int :=
  if i == j then (if i.val == 0 then 1 else -1) else 0

def pauliReal (k : Fin 3) : Fin 2 → Fin 2 → Int :=
  match k.val with
  | 0 => matI2
  | 1 => matX2
  | _ => matZ2

def kron4 (a b : Fin 2 → Fin 2 → Int) (r c : Fin 4) : Int :=
  a ⟨r.val / 2, by omega⟩ ⟨c.val / 2, by omega⟩ *
  b ⟨r.val % 2, by omega⟩ ⟨c.val % 2, by omega⟩

def yy4 (r c : Fin 4) : Int :=
  match r.val, c.val with
  | 0, 3 => -1
  | 1, 2 => 1
  | 2, 1 => 1
  | 3, 0 => -1
  | _, _ => 0

def rho0Scaled (r c : Fin 4) : Int :=
  kron4 matI2 matI2 r c

def rho1Scaled (r c : Fin 4) : Int :=
  kron4 matI2 matI2 r c + yy4 r c

def fin4All : List (Fin 4) := [0, 1, 2, 3]

def traceProd4 (a b : Fin 4 → Fin 4 → Int) : Int :=
  fin4All.foldl (fun acc i =>
    acc + fin4All.foldl (fun inner k => inner + a i k * b k i) 0) 0

theorem op08_real_local_tomography_indistinguishable (p q : Fin 3) :
    traceProd4 rho0Scaled (kron4 (pauliReal p) (pauliReal q)) =
    traceProd4 rho1Scaled (kron4 (pauliReal p) (pauliReal q)) := by
  have hp : p = 0 ∨ p = 1 ∨ p = 2 := by omega
  have hq : q = 0 ∨ q = 1 ∨ q = 2 := by omega
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> decide

theorem op08_nonlocal_yy_distinguishes :
    traceProd4 rho0Scaled yy4 = 0 ∧ traceProd4 rho1Scaled yy4 = 4 := by
  decide

/-! ### `OP-09`: Phase second-difference invariance & unbounded drift countermodel -/

def phaseSecondDiff (p1 p2 p3 : Int) : Int :=
  p1 + p3 - 2 * p2

theorem phaseSecondDiff_shift_invariant (p1 p2 p3 c : Int) :
    phaseSecondDiff (p1 + c) (p2 + c) (p3 + c) = phaseSecondDiff p1 p2 p3 := by
  unfold phaseSecondDiff
  omega

theorem phaseSecondDiff_linear_zero (p0 d k s : Int) :
    phaseSecondDiff (p0 + d * k) (p0 + d * (k + s)) (p0 + d * (k + 2 * s)) = 0 := by
  unfold phaseSecondDiff
  have h1 : d * (k + s) = d * k + d * s := Int.mul_add d k s
  have h2 : d * (k + 2 * s) = d * k + 2 * (d * s) := by
    rw [Int.mul_add, Int.mul_left_comm d 2 s]
  rw [h1, h2]
  omega

theorem op09_unbounded_drift_reproduces (obs base : Int) :
    ∃ drift : Int, base + drift = obs :=
  ⟨obs - base, by omega⟩

/-- Integer absolute value used by the Stage 7 per-point drift counterexample (`OP-09`). -/
def iabs (x : Int) : Int := if x ≥ 0 then x else -x

/-- DeepSeek Stage 7 counterexample showing `|d_i| <= 5` (scaled `eps = 0.05`) can produce
    second-difference numerator `15 > 10 = 2*eps`, defeating the Stage 4 `2*eps` bound. -/
theorem drift_counterexample :
    ∃ d1 d2 d3 : Int,
      iabs d1 ≤ 5 ∧ iabs d2 ≤ 5 ∧ iabs d3 ≤ 5 ∧
      (0 + d1) + (70 + d3) - 2 * (35 + d2) = 15 := by
  refine ⟨0, -5, 5, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Sharp per-point bounded-drift bound on equally spaced labels: `|d_i| <= eps` implies
    `|d1 + d3 - 2*d2| <= 4*eps` (`OP-09`). -/
theorem op09_per_point_drift_bound_exact (d1 d2 d3 eps : Int)
    (h1 : iabs d1 ≤ eps) (h2 : iabs d2 ≤ eps) (h3 : iabs d3 ≤ eps) :
    iabs (d1 + d3 - 2 * d2) ≤ 4 * eps := by
  unfold iabs at *
  omega

/-! ### `OP-10`: One-loop transport/phase joint discriminator -/

structure OneLoopRec where
  h00 : Int
  h01 : Int
  h10 : Int
  h11 : Int
  phase : Int
  deriving DecidableEq

def metricRec : OneLoopRec := ⟨0, -1, 1, 0, 1⟩
def fixedFlatRec : OneLoopRec := ⟨1, 0, 0, 1, 0⟩
def flatDriftRec (d : Int) : OneLoopRec := ⟨1, 0, 0, 1, d⟩
def adjFlatRec (r : OneLoopRec) : OneLoopRec := r

theorem op10_metric_ne_fixed_flat : metricRec ≠ fixedFlatRec := by
  decide

theorem op10_metric_ne_flat_drift (d : Int) : metricRec ≠ flatDriftRec d := by
  intro h
  have h00 : metricRec.h00 = (flatDriftRec d).h00 := congrArg OneLoopRec.h00 h
  simp [metricRec, flatDriftRec] at h00

theorem op10_metric_eq_adjustable_flat : ∃ q : OneLoopRec, adjFlatRec q = metricRec :=
  ⟨metricRec, rfl⟩

end Paper012Claims
