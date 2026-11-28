/-!
# Ponzano–Regge 6j Fixtures, Exterior-Angle Convention, and Schläfli Path Bounds

Covers three exact mathematical clarifications from the GR-002 review:
1. Executable Racah factorial evaluation for `{1 1 1; 1 1 1} = 1/6` and
   `{1 1 1; 1 2 2}^2 = 1/20`.
2. Distinction between Roberts' exterior dihedral-angle phase `∑ J_e (π - θ_e)`
   (used with `+π/4`) and the interior dihedral-angle phase `∑ J_e θ_e`.
3. Discrete two-step Schläfli action-variation bound: arbitrary paths require
   summing step variations `∑ ||ΔJ||₁` (discrete `∫ ||J̇||₁ dt`); the bound
   collapses to endpoint distance `||J₂ - J₀||₁` under coordinate monotonicity
   (including straight segments), whereas non-monotone paths can strictly exceed
   the endpoint distance.
-/

namespace GR002.PonzanoRegge6j

theorem rat_abs_mul (a b : Rat) :
    Rat.abs (a * b) = Rat.abs a * Rat.abs b := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · have hab : 0 ≤ a * b := Rat.mul_nonneg ha hb
    rw [Rat.abs_of_nonneg hab, Rat.abs_of_nonneg ha, Rat.abs_of_nonneg hb]
  · have hb_le : b ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hb)
    have hnb : 0 ≤ -b := by grind
    have hnab : 0 ≤ -(a * b) := by
      have h : -(a * b) = a * (-b) := by grind
      rw [h]; exact Rat.mul_nonneg ha hnb
    have hab : a * b ≤ 0 := by grind
    rw [Rat.abs_of_nonpos hab, Rat.abs_of_nonneg ha, Rat.abs_of_nonpos hb_le]
    grind
  · have ha_le : a ≤ 0 := Rat.le_of_lt (Rat.not_le.mp ha)
    have hna : 0 ≤ -a := by grind
    have hnab : 0 ≤ -(a * b) := by
      have h : -(a * b) = (-a) * b := by grind
      rw [h]; exact Rat.mul_nonneg hna hb
    have hab : a * b ≤ 0 := by grind
    rw [Rat.abs_of_nonpos hab, Rat.abs_of_nonpos ha_le, Rat.abs_of_nonneg hb]
    grind
  · have ha_le : a ≤ 0 := Rat.le_of_lt (Rat.not_le.mp ha)
    have hb_le : b ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hb)
    have hna : 0 ≤ -a := by grind
    have hnb : 0 ≤ -b := by grind
    have hab : 0 ≤ a * b := by
      have h : a * b = (-a) * (-b) := by grind
      rw [h]; exact Rat.mul_nonneg hna hnb
    rw [Rat.abs_of_nonneg hab, Rat.abs_of_nonpos ha_le, Rat.abs_of_nonpos hb_le]
    grind

theorem rat_abs_add_le (a b : Rat) :
    Rat.abs (a + b) ≤ Rat.abs a + Rat.abs b := by
  have ha1 : a ≤ Rat.abs a := by dsimp [Rat.abs]; split <;> grind
  have ha2 : -a ≤ Rat.abs a := by dsimp [Rat.abs]; split <;> grind
  have hb1 : b ≤ Rat.abs b := by dsimp [Rat.abs]; split <;> grind
  have hb2 : -b ≤ Rat.abs b := by dsimp [Rat.abs]; split <;> grind
  dsimp [Rat.abs]
  split <;> grind

def spin1_perimeter : Nat := 1 + 1 + 1

def z3_term : Int := -24
def z4_term : Int := 120

def raw_sum : Int := z3_term + z4_term

def prefactor : Rat := 1 / 576

theorem racah_sum_is_96 : raw_sum = 96 := rfl

theorem regular_fixture_arithmetic_equals_one_sixth :
    prefactor * (raw_sum : Rat) = 1 / 6 := by
  dsimp [prefactor, raw_sum, z3_term, z4_term]
  grind

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Executable Racah verification for `{1 1 1; 1 1 1}` from `fact`. -/
theorem racah_111_111_prefactor_sq_and_sum :
    let triSq : Rat := ((fact 1 * fact 1 * fact 1 : Nat) : Rat) / ((fact 4 : Nat) : Rat)
    let z3 : Int := -((fact 4 : Nat) : Int) / ((fact 0 : Nat) : Int)
    let z4 : Int := ((fact 5 : Nat) : Int) / ((fact 1 : Nat) : Int)
    triSq * triSq * triSq * triSq = (1 / 576 : Rat) * (1 / 576) ∧
      z3 + z4 = 96 ∧
      (1 / 576 : Rat) * ((z3 + z4 : Int) : Rat) = 1 / 6 := by
  dsimp [fact]
  refine ⟨by grind, by decide, by grind⟩

/-- Exact square of `{1 1 1; 1 2 2} = -1/√20` from Racah factorials:
- Triad squares: `Δ(1,1,1)² = 1!1!1!/4! = 1/24`, `Δ(1,2,2)² = 1!3!1!/6! = 1/120`,
  `Δ(1,1,2)² = 0!2!2!/5! = 1/30`, and `Δ(1,2,1)² = 2!0!2!/5! = 1/30`, with
  product `1 / (24 · 120 · 30 · 30) = 1 / 2592000`.
- Single `z = 5` summation term (`max(3, 5, 4, 4) = 5 = min(5, 6, 5)`):
  `(-1)^5 · 6! / (2!0!1!1!0!1!0!) = -720 / 2 = -360`.
- Total square: `(-360)² / 2592000 = 129600 / 2592000 = 1 / 20`. -/
theorem racah_111_122_sq_is_one_twentieth :
    let d111Sq : Rat := ((fact 1 * fact 1 * fact 1 : Nat) : Rat) / ((fact 4 : Nat) : Rat)
    let d122Sq : Rat := ((fact 1 * fact 3 * fact 1 : Nat) : Rat) / ((fact 6 : Nat) : Rat)
    let d112Sq : Rat := ((fact 0 * fact 2 * fact 2 : Nat) : Rat) / ((fact 5 : Nat) : Rat)
    let d121Sq : Rat := ((fact 2 * fact 0 * fact 2 : Nat) : Rat) / ((fact 5 : Nat) : Rat)
    let z5Den : Nat := fact 2 * fact 0 * fact 1 * fact 1 * fact 0 * fact 1 * fact 0
    let z5Term : Rat := -(((fact 6 : Nat) : Rat) / (z5Den : Rat))
    d111Sq * d122Sq * d112Sq * d121Sq * (z5Term * z5Term) = (1 / 20 : Rat) := by
  dsimp [fact]
  grind

/-! ### Roberts Exterior-Angle vs. Interior Dihedral-Angle Phase -/

structure Vec6 where
  e1 : Rat
  e2 : Rat
  e3 : Rat
  e4 : Rat
  e5 : Rat
  e6 : Rat

def sum6 (v : Vec6) : Rat :=
  v.e1 + v.e2 + v.e3 + v.e4 + v.e5 + v.e6

def exteriorAngle (pi theta_int : Rat) : Rat :=
  pi - theta_int

def interiorPhase (J theta : Vec6) : Rat :=
  J.e1 * theta.e1 + J.e2 * theta.e2 + J.e3 * theta.e3 +
  J.e4 * theta.e4 + J.e5 * theta.e5 + J.e6 * theta.e6

def robertsExteriorPhase (pi : Rat) (J theta : Vec6) : Rat :=
  J.e1 * exteriorAngle pi theta.e1 + J.e2 * exteriorAngle pi theta.e2 +
  J.e3 * exteriorAngle pi theta.e3 + J.e4 * exteriorAngle pi theta.e4 +
  J.e5 * exteriorAngle pi theta.e5 + J.e6 * exteriorAngle pi theta.e6

theorem roberts_exterior_plus_interior_eq_pi_sum (pi : Rat) (J theta : Vec6) :
    robertsExteriorPhase pi J theta + interiorPhase J theta = pi * sum6 J := by
  dsimp [robertsExteriorPhase, interiorPhase, exteriorAngle, sum6]
  grind

theorem roberts_exterior_ne_interior_when_nonorthogonal (pi : Rat) (J theta : Vec6)
    (hne : interiorPhase J theta ≠ (pi / 2) * sum6 J) :
    robertsExteriorPhase pi J theta ≠ interiorPhase J theta := by
  intro heq
  have hsum := roberts_exterior_plus_interior_eq_pi_sum pi J theta
  rw [heq] at hsum
  apply hne
  grind

/-! ### Schläfli Discrete Path Variation vs. Coordinate-Monotone Endpoint Bound -/

def l1_6 (v : Vec6) : Rat :=
  Rat.abs v.e1 + Rat.abs v.e2 + Rat.abs v.e3 +
  Rat.abs v.e4 + Rat.abs v.e5 + Rat.abs v.e6

def sub6 (u v : Vec6) : Vec6 :=
  ⟨u.e1 - v.e1, u.e2 - v.e2, u.e3 - v.e3, u.e4 - v.e4, u.e5 - v.e5, u.e6 - v.e6⟩

def var_6 (u v : Vec6) : Rat := l1_6 (sub6 v u)

theorem abs_mul_le_abs_mul_bound (d a b : Rat) (hb : Rat.abs a ≤ b) :
    Rat.abs (d * a) ≤ Rat.abs d * b := by
  rw [rat_abs_mul]
  exact Rat.mul_le_mul_of_nonneg_left hb Rat.abs_nonneg

theorem abs_sum2_le (x1 x2 : Rat) :
    Rat.abs (x1 + x2) ≤ Rat.abs x1 + Rat.abs x2 :=
  rat_abs_add_le x1 x2

theorem fixed_angle_holder_6 (dJ theta : Vec6) (theta_max : Rat)
    (hb1 : Rat.abs theta.e1 ≤ theta_max)
    (hb2 : Rat.abs theta.e2 ≤ theta_max)
    (hb3 : Rat.abs theta.e3 ≤ theta_max)
    (hb4 : Rat.abs theta.e4 ≤ theta_max)
    (hb5 : Rat.abs theta.e5 ≤ theta_max)
    (hb6 : Rat.abs theta.e6 ≤ theta_max) :
    Rat.abs (interiorPhase dJ theta) ≤ l1_6 dJ * theta_max := by
  dsimp [interiorPhase, l1_6]
  have h1 := abs_mul_le_abs_mul_bound dJ.e1 theta.e1 theta_max hb1
  have h2 := abs_mul_le_abs_mul_bound dJ.e2 theta.e2 theta_max hb2
  have h3 := abs_mul_le_abs_mul_bound dJ.e3 theta.e3 theta_max hb3
  have h4 := abs_mul_le_abs_mul_bound dJ.e4 theta.e4 theta_max hb4
  have h5 := abs_mul_le_abs_mul_bound dJ.e5 theta.e5 theta_max hb5
  have h6 := abs_mul_le_abs_mul_bound dJ.e6 theta.e6 theta_max hb6
  have ht1 := rat_abs_add_le (dJ.e1 * theta.e1 + dJ.e2 * theta.e2 + dJ.e3 * theta.e3 +
    dJ.e4 * theta.e4 + dJ.e5 * theta.e5) (dJ.e6 * theta.e6)
  have ht2 := rat_abs_add_le (dJ.e1 * theta.e1 + dJ.e2 * theta.e2 + dJ.e3 * theta.e3 +
    dJ.e4 * theta.e4) (dJ.e5 * theta.e5)
  have ht3 := rat_abs_add_le (dJ.e1 * theta.e1 + dJ.e2 * theta.e2 + dJ.e3 * theta.e3)
    (dJ.e4 * theta.e4)
  have ht4 := rat_abs_add_le (dJ.e1 * theta.e1 + dJ.e2 * theta.e2) (dJ.e3 * theta.e3)
  have ht5 := rat_abs_add_le (dJ.e1 * theta.e1) (dJ.e2 * theta.e2)
  grind

theorem discrete_path_action_bound_two_step (S0 S1 S2 : Rat) (J0 J1 J2 : Vec6)
    (theta_max : Rat)
    (hs1 : Rat.abs (S1 - S0) ≤ var_6 J0 J1 * theta_max)
    (hs2 : Rat.abs (S2 - S1) ≤ var_6 J1 J2 * theta_max) :
    Rat.abs (S2 - S0) ≤ (var_6 J0 J1 + var_6 J1 J2) * theta_max := by
  have heq : S2 - S0 = (S2 - S1) + (S1 - S0) := by grind
  have htri := rat_abs_add_le (S2 - S1) (S1 - S0)
  rw [← heq] at htri
  grind

theorem abs_add_eq_of_same_sign (a b : Rat) (hab : 0 ≤ a * b) :
    Rat.abs a + Rat.abs b = Rat.abs (a + b) := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · rw [Rat.abs_of_nonneg ha, Rat.abs_of_nonneg hb, Rat.abs_of_nonneg (by grind : 0 ≤ a + b)]
  · have hb_lt : b < 0 := Rat.not_le.mp hb
    have ha_zero : a = 0 := by
      by_cases ha0 : a = 0
      · exact ha0
      · have hap : 0 < a := by grind
        have hnb : 0 < -b := by grind
        have hnab : 0 < -(a * b) := by
          have h : -(a * b) = a * (-b) := by grind
          rw [h]; exact Rat.mul_pos hap hnb
        grind
    rw [ha_zero, Rat.abs_zero, Rat.zero_add, Rat.zero_add]
  · have ha_lt : a < 0 := Rat.not_le.mp ha
    have hb_zero : b = 0 := by
      by_cases hb0 : b = 0
      · exact hb0
      · have hbp : 0 < b := by grind
        have hna : 0 < -a := by grind
        have hnab : 0 < -(a * b) := by
          have h : -(a * b) = (-a) * b := by grind
          rw [h]; exact Rat.mul_pos hna hbp
        grind
    rw [hb_zero, Rat.abs_zero, Rat.add_zero, Rat.add_zero]
  · have ha_le : a ≤ 0 := Rat.le_of_lt (Rat.not_le.mp ha)
    have hb_le : b ≤ 0 := Rat.le_of_lt (Rat.not_le.mp hb)
    rw [Rat.abs_of_nonpos ha_le, Rat.abs_of_nonpos hb_le,
      Rat.abs_of_nonpos (by grind : a + b ≤ 0)]
    grind

theorem coordinate_monotone_two_step_eq_endpoint (J0 J1 J2 : Vec6)
    (hm1 : 0 ≤ (J1.e1 - J0.e1) * (J2.e1 - J1.e1))
    (hm2 : 0 ≤ (J1.e2 - J0.e2) * (J2.e2 - J1.e2))
    (hm3 : 0 ≤ (J1.e3 - J0.e3) * (J2.e3 - J1.e3))
    (hm4 : 0 ≤ (J1.e4 - J0.e4) * (J2.e4 - J1.e4))
    (hm5 : 0 ≤ (J1.e5 - J0.e5) * (J2.e5 - J1.e5))
    (hm6 : 0 ≤ (J1.e6 - J0.e6) * (J2.e6 - J1.e6)) :
    var_6 J0 J1 + var_6 J1 J2 = var_6 J0 J2 := by
  dsimp [var_6, l1_6, sub6]
  have s1 := abs_add_eq_of_same_sign (J1.e1 - J0.e1) (J2.e1 - J1.e1) hm1
  have s2 := abs_add_eq_of_same_sign (J1.e2 - J0.e2) (J2.e2 - J1.e2) hm2
  have s3 := abs_add_eq_of_same_sign (J1.e3 - J0.e3) (J2.e3 - J1.e3) hm3
  have s4 := abs_add_eq_of_same_sign (J1.e4 - J0.e4) (J2.e4 - J1.e4) hm4
  have s5 := abs_add_eq_of_same_sign (J1.e5 - J0.e5) (J2.e5 - J1.e5) hm5
  have s6 := abs_add_eq_of_same_sign (J1.e6 - J0.e6) (J2.e6 - J1.e6) hm6
  have e1 : (J1.e1 - J0.e1) + (J2.e1 - J1.e1) = J2.e1 - J0.e1 := by grind
  have e2 : (J1.e2 - J0.e2) + (J2.e2 - J1.e2) = J2.e2 - J0.e2 := by grind
  have e3 : (J1.e3 - J0.e3) + (J2.e3 - J1.e3) = J2.e3 - J0.e3 := by grind
  have e4 : (J1.e4 - J0.e4) + (J2.e4 - J1.e4) = J2.e4 - J0.e4 := by grind
  have e5 : (J1.e5 - J0.e5) + (J2.e5 - J1.e5) = J2.e5 - J0.e5 := by grind
  have e6 : (J1.e6 - J0.e6) + (J2.e6 - J1.e6) = J2.e6 - J0.e6 := by grind
  rw [e1] at s1; rw [e2] at s2; rw [e3] at s3; rw [e4] at s4; rw [e5] at s5; rw [e6] at s6
  grind

theorem nonmonotone_path_variation_exceeds_endpoint :
    let J0 : Vec6 := ⟨2, 2, 2, 2, 2, 2⟩
    let J1 : Vec6 := ⟨4, 2, 2, 2, 2, 2⟩
    let J2 : Vec6 := ⟨2, 2, 2, 2, 2, 2⟩
    var_6 J0 J1 + var_6 J1 J2 = 4 ∧ var_6 J0 J2 = 0 ∧
      var_6 J0 J2 < var_6 J0 J1 + var_6 J1 J2 := by
  dsimp [var_6, l1_6, sub6, Rat.abs]
  refine ⟨by grind, by grind, by grind⟩

/-! ### General Parameterized Integer-Spin Admissibility, `Δ²`, and Tetrahedral `S₄` Symmetries -/

def AdmissibleTriad (a b c : Nat) : Prop :=
  a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b

instance (a b c : Nat) : Decidable (AdmissibleTriad a b c) :=
  inferInstanceAs (Decidable (a ≤ b + c ∧ b ≤ a + c ∧ c ≤ a + b))

def Admissible6j (j1 j2 j3 j4 j5 j6 : Nat) : Prop :=
  AdmissibleTriad j1 j2 j3 ∧
  AdmissibleTriad j1 j5 j6 ∧
  AdmissibleTriad j4 j2 j6 ∧
  AdmissibleTriad j4 j5 j3

instance (j1 j2 j3 j4 j5 j6 : Nat) : Decidable (Admissible6j j1 j2 j3 j4 j5 j6) :=
  inferInstanceAs (Decidable (
    AdmissibleTriad j1 j2 j3 ∧
    AdmissibleTriad j1 j5 j6 ∧
    AdmissibleTriad j4 j2 j6 ∧
    AdmissibleTriad j4 j5 j3))

theorem admissibleTriad_perm12 (a b c : Nat) :
    AdmissibleTriad a b c ↔ AdmissibleTriad b a c := by
  dsimp [AdmissibleTriad]
  omega

theorem admissibleTriad_perm23 (a b c : Nat) :
    AdmissibleTriad a b c ↔ AdmissibleTriad a c b := by
  dsimp [AdmissibleTriad]
  omega

def triadDeltaSqNum (a b c : Nat) : Nat :=
  fact (a + b - c) * fact (a + c - b) * fact (b + c - a)

def triadDeltaSqDen (a b c : Nat) : Nat :=
  fact (a + b + c + 1)

theorem triadDeltaSqNum_perm12 (a b c : Nat) :
    triadDeltaSqNum a b c = triadDeltaSqNum b a c := by
  dsimp [triadDeltaSqNum]
  have e1 : a + b - c = b + a - c := by omega
  have e2 : a + c - b = c + a - b := by omega
  have e3 : b + c - a = c + b - a := by omega
  rw [e1]
  ac_rfl

theorem triadDeltaSqNum_perm23 (a b c : Nat) :
    triadDeltaSqNum a b c = triadDeltaSqNum a c b := by
  dsimp [triadDeltaSqNum]
  have e1 : a + b - c = a + b - c := rfl
  have e2 : b + c - a = c + b - a := by omega
  rw [e2]
  have hcomm : fact (a + b - c) * fact (a + c - b) = fact (a + c - b) * fact (a + b - c) :=
    Nat.mul_comm _ _
  rw [hcomm]

theorem triadDeltaSqDen_perm12 (a b c : Nat) :
    triadDeltaSqDen a b c = triadDeltaSqDen b a c := by
  dsimp [triadDeltaSqDen]
  rw [show a + b + c + 1 = b + a + c + 1 by omega]

theorem triadDeltaSqDen_perm23 (a b c : Nat) :
    triadDeltaSqDen a b c = triadDeltaSqDen a c b := by
  dsimp [triadDeltaSqDen]
  rw [show a + b + c + 1 = a + c + b + 1 by omega]

def triadDeltaSq (a b c : Nat) : Rat :=
  if AdmissibleTriad a b c then
    ((triadDeltaSqNum a b c : Nat) : Rat) / ((triadDeltaSqDen a b c : Nat) : Rat)
  else 0

theorem triadDeltaSq_zero_of_inadmissible (a b c : Nat) (h : ¬ AdmissibleTriad a b c) :
    triadDeltaSq a b c = 0 := by
  dsimp [triadDeltaSq]
  rw [if_neg h]

theorem triadDeltaSq_perm12 (a b c : Nat) :
    triadDeltaSq a b c = triadDeltaSq b a c := by
  dsimp [triadDeltaSq]
  by_cases h : AdmissibleTriad a b c
  · have h' := (admissibleTriad_perm12 a b c).mp h
    rw [if_pos h, if_pos h', triadDeltaSqNum_perm12, triadDeltaSqDen_perm12]
  · have h' : ¬ AdmissibleTriad b a c := fun hb => h ((admissibleTriad_perm12 a b c).mpr hb)
    rw [if_neg h, if_neg h']

theorem triadDeltaSq_perm23 (a b c : Nat) :
    triadDeltaSq a b c = triadDeltaSq a c b := by
  dsimp [triadDeltaSq]
  by_cases h : AdmissibleTriad a b c
  · have h' := (admissibleTriad_perm23 a b c).mp h
    rw [if_pos h, if_pos h', triadDeltaSqNum_perm23, triadDeltaSqDen_perm23]
  · have h' : ¬ AdmissibleTriad a c b := fun hb => h ((admissibleTriad_perm23 a b c).mpr hb)
    rw [if_neg h, if_neg h']

def racahZInRange (j1 j2 j3 j4 j5 j6 z : Nat) : Prop :=
  j1 + j2 + j3 ≤ z ∧
  j1 + j5 + j6 ≤ z ∧
  j4 + j2 + j6 ≤ z ∧
  j4 + j5 + j3 ≤ z ∧
  z ≤ j1 + j2 + j4 + j5 ∧
  z ≤ j2 + j3 + j5 + j6 ∧
  z ≤ j1 + j3 + j4 + j6

instance (j1 j2 j3 j4 j5 j6 z : Nat) : Decidable (racahZInRange j1 j2 j3 j4 j5 j6 z) :=
  inferInstanceAs (Decidable (
    j1 + j2 + j3 ≤ z ∧
    j1 + j5 + j6 ≤ z ∧
    j4 + j2 + j6 ≤ z ∧
    j4 + j5 + j3 ≤ z ∧
    z ≤ j1 + j2 + j4 + j5 ∧
    z ≤ j2 + j3 + j5 + j6 ∧
    z ≤ j1 + j3 + j4 + j6))

def racahZDen (j1 j2 j3 j4 j5 j6 z : Nat) : Nat :=
  fact (z - (j1 + j2 + j3)) *
  fact (z - (j1 + j5 + j6)) *
  fact (z - (j4 + j2 + j6)) *
  fact (z - (j4 + j5 + j3)) *
  fact (j1 + j2 + j4 + j5 - z) *
  fact (j2 + j3 + j5 + j6 - z) *
  fact (j1 + j3 + j4 + j6 - z)

/-- General parameterized Racah `z`-summand for integer spins `{j1 j2 j3; j4 j5 j6}`,
returning `0` whenever any triad violates the triangle inequality or `z` lies outside
the summation interval `[max α_i, min β_k]`. -/
def racahZTerm (j1 j2 j3 j4 j5 j6 z : Nat) : Rat :=
  if Admissible6j j1 j2 j3 j4 j5 j6 ∧ racahZInRange j1 j2 j3 j4 j5 j6 z then
    (if z % 2 = 0 then (1 : Rat) else -1) *
      ((fact (z + 1) : Nat) : Rat) / ((racahZDen j1 j2 j3 j4 j5 j6 z : Nat) : Rat)
  else 0

theorem racahZTerm_zero_of_inadmissible_triad1 (j1 j2 j3 j4 j5 j6 z : Nat)
    (h : ¬ AdmissibleTriad j1 j2 j3) :
    racahZTerm j1 j2 j3 j4 j5 j6 z = 0 := by
  dsimp [racahZTerm]
  rw [if_neg (fun hc => h hc.1.1)]

theorem racahZTerm_zero_of_inadmissible_triad2 (j1 j2 j3 j4 j5 j6 z : Nat)
    (h : ¬ AdmissibleTriad j1 j5 j6) :
    racahZTerm j1 j2 j3 j4 j5 j6 z = 0 := by
  dsimp [racahZTerm]
  rw [if_neg (fun hc => h hc.1.2.1)]

theorem racahZTerm_zero_of_inadmissible_triad3 (j1 j2 j3 j4 j5 j6 z : Nat)
    (h : ¬ AdmissibleTriad j4 j2 j6) :
    racahZTerm j1 j2 j3 j4 j5 j6 z = 0 := by
  dsimp [racahZTerm]
  rw [if_neg (fun hc => h hc.1.2.2.1)]

theorem racahZTerm_zero_of_inadmissible_triad4 (j1 j2 j3 j4 j5 j6 z : Nat)
    (h : ¬ AdmissibleTriad j4 j5 j3) :
    racahZTerm j1 j2 j3 j4 j5 j6 z = 0 := by
  dsimp [racahZTerm]
  rw [if_neg (fun hc => h hc.1.2.2.2)]

private theorem racahZDen_swap_cols_12 (j1 j2 j3 j4 j5 j6 z : Nat) :
    racahZDen j2 j1 j3 j5 j4 j6 z = racahZDen j1 j2 j3 j4 j5 j6 z := by
  dsimp [racahZDen]
  rw [show j2 + j1 + j3 = j1 + j2 + j3 by omega,
      show j2 + j4 + j6 = j4 + j2 + j6 by omega,
      show j5 + j1 + j6 = j1 + j5 + j6 by omega,
      show j5 + j4 + j3 = j4 + j5 + j3 by omega,
      show j2 + j1 + j5 + j4 = j1 + j2 + j4 + j5 by omega,
      show j1 + j3 + j4 + j6 = j1 + j3 + j4 + j6 by omega,
      show j2 + j3 + j5 + j6 = j2 + j3 + j5 + j6 by omega]
  ac_rfl

private theorem racahZDen_swap_cols_23 (j1 j2 j3 j4 j5 j6 z : Nat) :
    racahZDen j1 j3 j2 j4 j6 j5 z = racahZDen j1 j2 j3 j4 j5 j6 z := by
  dsimp [racahZDen]
  rw [show j1 + j3 + j2 = j1 + j2 + j3 by omega,
      show j1 + j6 + j5 = j1 + j5 + j6 by omega,
      show j4 + j3 + j5 = j4 + j5 + j3 by omega,
      show j4 + j6 + j2 = j4 + j2 + j6 by omega,
      show j1 + j3 + j4 + j6 = j1 + j3 + j4 + j6 by omega,
      show j3 + j2 + j6 + j5 = j2 + j3 + j5 + j6 by omega,
      show j1 + j2 + j4 + j5 = j1 + j2 + j4 + j5 by omega]
  ac_rfl

private theorem racahZDen_flip_12 (j1 j2 j3 j4 j5 j6 z : Nat) :
    racahZDen j4 j5 j3 j1 j2 j6 z = racahZDen j1 j2 j3 j4 j5 j6 z := by
  dsimp [racahZDen]
  rw [show j4 + j5 + j3 = j4 + j5 + j3 by omega,
      show j4 + j2 + j6 = j4 + j2 + j6 by omega,
      show j1 + j5 + j6 = j1 + j5 + j6 by omega,
      show j1 + j2 + j3 = j1 + j2 + j3 by omega,
      show j4 + j5 + j1 + j2 = j1 + j2 + j4 + j5 by omega,
      show j5 + j3 + j2 + j6 = j2 + j3 + j5 + j6 by omega,
      show j4 + j3 + j1 + j6 = j1 + j3 + j4 + j6 by omega]
  ac_rfl

/-- Tetrahedral `S₄` column-swap `(1 ↔ 2)` invariance of `racahZTerm`. -/
theorem racahZTerm_swap_cols_12 (j1 j2 j3 j4 j5 j6 z : Nat) :
    racahZTerm j2 j1 j3 j5 j4 j6 z = racahZTerm j1 j2 j3 j4 j5 j6 z := by
  dsimp [racahZTerm]
  have hcond : (Admissible6j j2 j1 j3 j5 j4 j6 ∧ racahZInRange j2 j1 j3 j5 j4 j6 z) ↔
      (Admissible6j j1 j2 j3 j4 j5 j6 ∧ racahZInRange j1 j2 j3 j4 j5 j6 z) := by
    dsimp [Admissible6j, AdmissibleTriad, racahZInRange]
    omega
  by_cases h : Admissible6j j1 j2 j3 j4 j5 j6 ∧ racahZInRange j1 j2 j3 j4 j5 j6 z
  · have h' := hcond.mpr h
    rw [if_pos h', if_pos h, racahZDen_swap_cols_12]
  · have h' : ¬ (Admissible6j j2 j1 j3 j5 j4 j6 ∧ racahZInRange j2 j1 j3 j5 j4 j6 z) :=
      fun hl => h (hcond.mp hl)
    rw [if_neg h', if_neg h]

/-- Tetrahedral `S₄` column-swap `(2 ↔ 3)` invariance of `racahZTerm`. -/
theorem racahZTerm_swap_cols_23 (j1 j2 j3 j4 j5 j6 z : Nat) :
    racahZTerm j1 j3 j2 j4 j6 j5 z = racahZTerm j1 j2 j3 j4 j5 j6 z := by
  dsimp [racahZTerm]
  have hcond : (Admissible6j j1 j3 j2 j4 j6 j5 ∧ racahZInRange j1 j3 j2 j4 j6 j5 z) ↔
      (Admissible6j j1 j2 j3 j4 j5 j6 ∧ racahZInRange j1 j2 j3 j4 j5 j6 z) := by
    dsimp [Admissible6j, AdmissibleTriad, racahZInRange]
    omega
  by_cases h : Admissible6j j1 j2 j3 j4 j5 j6 ∧ racahZInRange j1 j2 j3 j4 j5 j6 z
  · have h' := hcond.mpr h
    rw [if_pos h', if_pos h, racahZDen_swap_cols_23]
  · have h' : ¬ (Admissible6j j1 j3 j2 j4 j6 j5 ∧ racahZInRange j1 j3 j2 j4 j6 j5 z) :=
      fun hl => h (hcond.mp hl)
    rw [if_neg h', if_neg h]

/-- Tetrahedral `S₄` row-flip `(cols 1, 2)` invariance of `racahZTerm`. -/
theorem racahZTerm_flip_12 (j1 j2 j3 j4 j5 j6 z : Nat) :
    racahZTerm j4 j5 j3 j1 j2 j6 z = racahZTerm j1 j2 j3 j4 j5 j6 z := by
  dsimp [racahZTerm]
  have hcond : (Admissible6j j4 j5 j3 j1 j2 j6 ∧ racahZInRange j4 j5 j3 j1 j2 j6 z) ↔
      (Admissible6j j1 j2 j3 j4 j5 j6 ∧ racahZInRange j1 j2 j3 j4 j5 j6 z) := by
    dsimp [Admissible6j, AdmissibleTriad, racahZInRange]
    omega
  by_cases h : Admissible6j j1 j2 j3 j4 j5 j6 ∧ racahZInRange j1 j2 j3 j4 j5 j6 z
  · have h' := hcond.mpr h
    rw [if_pos h', if_pos h, racahZDen_flip_12]
  · have h' : ¬ (Admissible6j j4 j5 j3 j1 j2 j6 ∧ racahZInRange j4 j5 j3 j1 j2 j6 z) :=
      fun hl => h (hcond.mp hl)
    rw [if_neg h', if_neg h]

/-- Consistency check: general `racahZTerm` at `{1 1 1; 1 1 1}` reproduces `-24` and `120`. -/
theorem racahZTerm_111_111_matches_fixture :
    racahZTerm 1 1 1 1 1 1 3 = -24 ∧
    racahZTerm 1 1 1 1 1 1 4 = 120 ∧
    triadDeltaSq 1 1 1 = 1 / 24 := by
  dsimp [racahZTerm, racahZDen, triadDeltaSq, triadDeltaSqNum, triadDeltaSqDen, fact,
    Admissible6j, AdmissibleTriad, racahZInRange]
  refine ⟨by grind, by grind, by grind⟩

end GR002.PonzanoRegge6j
