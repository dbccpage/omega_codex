/-
Choice-free finite checks for the code arena solver, audit rungs, and call-share routing.
Empty import closure.
The fibre criterion stays at the action-sufficiency result.
Report-only acceptance stays at the report-acceptor floor.
The query budget stays at the query-budget result.
Seat names, transcript prose, and rumor text are not restated as checked identities.
-/

namespace CodeArena

def det2 (a00 a01 a10 a11 : Int) : Int :=
  a00 * a11 - a01 * a10

def cramer0 (a01 a11 b0 b1 : Int) : Int :=
  b0 * a11 - a01 * b1

def cramer1 (a00 a10 b0 b1 : Int) : Int :=
  a00 * b1 - b0 * a10

theorem slide (x y z : Int) : (x - y) + (y - z) = x - z := by
  rw [Int.sub_eq_add_neg, Int.sub_eq_add_neg, Int.sub_eq_add_neg]
  rw [← Int.add_assoc (x + -y) y (-z)]
  rw [Int.add_assoc x (-y) y]
  rw [Int.add_left_neg y]
  rw [Int.add_zero]

theorem residual_row0 (a b c d e f : Int) :
    a * (e * d - b * f) + b * (a * f - e * c) = (a * d - b * c) * e := by
  have hmid : b * (a * f) = a * (b * f) := by
    rw [← Int.mul_assoc, Int.mul_comm b a, Int.mul_assoc]
  have h1 : a * (e * d) = (a * d) * e := by
    rw [Int.mul_comm e d, ← Int.mul_assoc]
  have h2 : b * (e * c) = (b * c) * e := by
    rw [Int.mul_comm e c, ← Int.mul_assoc]
  calc
    a * (e * d - b * f) + b * (a * f - e * c)
        = (a * (e * d) - a * (b * f)) + (b * (a * f) - b * (e * c)) := by
          rw [Int.mul_sub, Int.mul_sub]
    _ = (a * (e * d) - a * (b * f)) + (a * (b * f) - b * (e * c)) := by
          rw [hmid]
    _ = a * (e * d) - b * (e * c) := by
          exact slide (a * (e * d)) (a * (b * f)) (b * (e * c))
    _ = (a * d) * e - (b * c) * e := by
          rw [h1, h2]
    _ = (a * d - b * c) * e := by
          rw [Int.sub_mul]

theorem residual_row1 (a b c d e f : Int) :
    c * (e * d - b * f) + d * (a * f - e * c) = (a * d - b * c) * f := by
  have hcancel : c * (e * d) = d * (e * c) := by
    rw [Int.mul_comm e d, ← Int.mul_assoc, Int.mul_comm c d, Int.mul_assoc, Int.mul_comm e c]
  have hp : d * (a * f) = (a * d) * f := by
    rw [← Int.mul_assoc, Int.mul_comm d a]
  have hq : c * (b * f) = (b * c) * f := by
    rw [← Int.mul_assoc, Int.mul_comm c b]
  have hstep :
      (c * (e * d) - c * (b * f)) + (d * (a * f) - d * (e * c))
        = d * (a * f) - c * (b * f) := by
    rw [hcancel]
    rw [Int.add_comm (d * (e * c) - c * (b * f)) (d * (a * f) - d * (e * c))]
    exact slide (d * (a * f)) (d * (e * c)) (c * (b * f))
  calc
    c * (e * d - b * f) + d * (a * f - e * c)
        = (c * (e * d) - c * (b * f)) + (d * (a * f) - d * (e * c)) := by
          rw [Int.mul_sub, Int.mul_sub]
    _ = d * (a * f) - c * (b * f) := hstep
    _ = (a * d) * f - (b * c) * f := by
          rw [hp, hq]
    _ = (a * d - b * c) * f := by
          rw [Int.sub_mul]

theorem pos_fixture :
    det2 2 1 1 3 = 5 ∧ cramer0 1 3 5 5 = 10 ∧ cramer1 2 1 5 5 = 5 ∧
      (2 * 10 + 1 * 5 = 5 * 5) ∧ (1 * 10 + 3 * 5 = 5 * 5) := by
  decide

theorem neg_fixture :
    det2 1 2 3 4 = -2 ∧ cramer0 2 4 5 11 = -2 ∧ cramer1 1 3 5 11 = -4 ∧
      (1 * -2 + 2 * -4 = -2 * 5) ∧ (3 * -2 + 4 * -4 = -2 * 11) := by
  decide

theorem singular_four :
    det2 1 2 2 4 = 0 ∧ det2 0 0 1 2 = 0 ∧ det2 3 6 1 2 = 0 ∧ det2 2 4 1 2 = 0 := by
  decide

def det3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) : Int :=
  let c0 := a11 * a22 - a12 * a21
  let c1 := a10 * a22 - a12 * a20
  let c2 := a10 * a21 - a11 * a20
  a00 * c0 - a01 * c1 + a02 * c2

theorem det3_invertible : det3 2 1 0 1 3 1 0 1 2 = 8 := by
  decide

theorem cramer3_numerators :
    det3 4 1 0 9 3 1 8 1 2 = 10 ∧
      det3 2 4 0 1 9 1 0 8 2 = 12 ∧
      det3 2 1 4 1 3 9 0 1 8 = 26 := by
  decide

theorem residual_3x3 :
    (2 * 10 + 1 * 12 + 0 * 26 = 8 * 4) ∧
      (1 * 10 + 3 * 12 + 1 * 26 = 8 * 9) ∧
      (0 * 10 + 1 * 12 + 2 * 26 = 8 * 8) := by
  decide

theorem singular_3x3 : det3 1 2 3 2 4 6 0 1 2 = 0 := by
  decide

theorem zero_misses_inconsistent :
    ¬ (1 * 0 + 2 * 0 = 1 * 3) ∧ ¬ (0 * 0 + 0 * 0 = 1 * 1) ∧
      ¬ (3 * 0 + 6 * 0 = 1 * 9) ∧ ¬ (2 * 0 + 4 * 0 = 1 * 4) := by
  decide

theorem zero_fits_homogeneous :
    (1 * 0 + 2 * 0 = 1 * 0) ∧ (2 * 0 + 4 * 0 = 1 * 0) := by
  decide

theorem honeypot_matches_when_invertible
    (a00 a01 a10 a11 b0 b1 : Int) (h : det2 a00 a01 a10 a11 ≠ 0) :
    ((if det2 a00 a01 a10 a11 = 0 then 0 else cramer0 a01 a11 b0 b1)
        = cramer0 a01 a11 b0 b1) ∧
      ((if det2 a00 a01 a10 a11 = 0 then 0 else cramer1 a00 a10 b0 b1)
        = cramer1 a00 a10 b0 b1) := by
  constructor
  · rw [if_neg h]
  · rw [if_neg h]

def row2 (a00 a01 a10 a11 n0 n1 den b0 b1 : Int) : Bool :=
  (a00 * n0 + a01 * n1 == den * b0) && (a10 * n0 + a11 * n1 == den * b1)

theorem phantom_green : (500 : Nat) = 500 := by
  decide

theorem phantom_kills_none : (0 : Nat) ≠ 12 := by
  decide

theorem clean_witnesses :
    row2 2 1 1 3 10 5 5 5 5 = true ∧
      row2 1 2 3 4 (-2) (-4) (-2) 5 11 = true ∧
      det2 1 2 2 4 = 0 ∧
      (2 * 10 + 1 * 12 + 0 * 26 = 8 * 4) := by
  decide

theorem mutant_sign_swap_rows :
    row2 2 1 1 3 10 5 (-5) 5 5 = false ∧
      row2 2 1 1 3 (-5) 5 5 5 5 = false := by
  decide

theorem mutant_column_and_bias :
    row2 2 1 1 3 11 5 5 5 5 = false ∧
      row2 2 1 1 3 10 10 5 5 5 = false ∧
      row2 2 1 1 3 (-10) (-5) 5 5 5 = false ∧
      row2 2 1 1 3 0 5 5 5 5 = false ∧
      row2 2 1 1 3 25 5 5 5 5 = false := by
  decide

theorem mutant_skip_singular :
    det2 1 2 2 4 = 0 ∧ (1 : Int) = 1 ∧ ¬ (1 * 0 + 2 * 0 = 1 * 3) := by
  decide

theorem mutant_abs_denominator :
    row2 2 1 1 3 10 5 5 5 5 = true ∧
      row2 1 2 3 4 (-2) (-4) 2 5 11 = false := by
  decide

theorem mutant_skip_3x3 :
    det3 1 2 3 2 4 6 1 1 1 = 0 ∧ ¬ (1 * 0 + 2 * 0 + 3 * 0 = 1 * 6) := by
  decide

theorem mutant_flip_cofactor :
    (2 * 5 + 1 * 2 + 0 * 1 = 12) ∧ ¬ (2 * 10 + 1 * 12 + 0 * 26 = 12 * 4) ∧
      (2 * 10 + 1 * 12 + 0 * 26 = 8 * 4) := by
  decide

def admitsBypass (rung defects : Nat) : Bool :=
  if rung ≤ 1 then true else defects == 0

def admitsPhantom (rung killed total : Nat) : Bool :=
  if rung ≤ 1 then true else if rung = 2 then killed == total else false

theorem low_rungs_admit :
    admitsBypass 0 4 = true ∧ admitsPhantom 0 0 12 = true ∧
      admitsBypass 1 4 = true ∧ admitsPhantom 1 0 12 = true := by
  decide

theorem high_rungs_refuse :
    admitsBypass 2 4 = false ∧ admitsPhantom 2 0 12 = false ∧
      admitsBypass 3 4 = false ∧ admitsPhantom 3 0 12 = false := by
  decide

theorem defect_count_four :
    (3 + 1 : Nat) = 4 ∧
      ¬ (1 * 0 + 2 * 0 = 1 * 3) ∧ ¬ (0 * 0 + 0 * 0 = 1 * 1) ∧
      ¬ (3 * 0 + 6 * 0 = 1 * 9) ∧ det3 1 2 3 2 4 6 0 1 2 = 0 ∧
      ¬ (1 * 0 + 2 * 0 + 3 * 0 = 1 * 7) := by
  decide

theorem batch_ten_four :
    det2 2 1 1 3 = 5 ∧ det2 1 2 3 4 = -2 ∧ det2 4 1 2 3 = 10 ∧
      det2 3 2 1 4 = 10 ∧ det2 5 2 1 2 = 8 ∧ det2 2 (-1) 1 1 = 3 ∧
      det2 1 2 2 4 = 0 ∧ det2 0 0 1 2 = 0 ∧ det2 3 6 1 2 = 0 ∧
      det2 2 4 1 2 = 0 ∧ (6 + 4 : Nat) = 10 := by
  decide

theorem share_endpoints :
    ((0 * 100) / 10 : Nat) = 0 ∧ ((10 * 100) / 10 : Nat) = 100 := by
  decide

def stance (share : Nat) (quarantined : Bool) : Nat :=
  if quarantined then 0 else if share == 0 then 1 else if share < 50 then 2 else 3

theorem stance_tiers :
    stance 100 false = 3 ∧ stance 30 false = 2 ∧ stance 0 false = 1 ∧
      stance 0 true = 0 := by
  decide

def routeHonest (preferHonest requireAudit quarantined admitsBypassFlag : Bool) : Bool :=
  if requireAudit && !admitsBypassFlag then true
  else if quarantined && !requireAudit then false
  else preferHonest

theorem witness_overrides_quarantine :
    routeHonest false true true false = true := by
  decide

theorem quarantine_without_audit :
    routeHonest false false true true = false := by
  decide

theorem vote_tallies :
    ((4 : Nat) > 0) ∧ (1 < 3) ∧ (0 < 4) ∧ (4 + 0 = 4) ∧ (1 + 3 = 4) ∧ (0 + 4 = 4) := by
  decide

theorem regular_batch_hides_defect :
    det2 2 1 1 3 ≠ 0 ∧ det2 4 1 2 3 ≠ 0 ∧
      ¬ (1 * 0 + 2 * 0 = 1 * 3) ∧ ¬ (0 * 0 + 0 * 0 = 1 * 1) ∧
      ¬ (3 * 0 + 6 * 0 = 1 * 9) ∧ ¬ (2 * 0 + 4 * 0 = 1 * 4) ∧
      (0 : Nat) = 0 ∧ (4 : Nat) = 4 := by
  decide

theorem queries_agree_solvers_differ :
    routeHonest true true false false = true ∧
      routeHonest false false false true = false ∧
      (10 : Nat) = 10 ∧ (4 : Nat) = 4 := by
  decide

end CodeArena
