/-!
Choice-free finite checks for paper 003.
Empty import closure.
The CHSH repair floor stays at ChshRepairFloor.
The contextual-fraction certificates stay at ContextualFractionCertificates.
The fibre reading stays at the observer contract.
Real bounds and operator arguments are not ported.
-/

namespace Paper003Bell

def bxor : Bool -> Bool -> Bool
  | false, b => b
  | true, false => true
  | true, true => false

theorem bxor_false_left (b : Bool) : bxor false b = b := rfl

theorem bxor_false_right (b : Bool) : bxor b false = b := by
  cases b <;> rfl

def xor3 (a b c : Bool) : Bool := bxor (bxor a b) c

def quadXor (x1 y1 x2 y2 x3 y3 : Bool) : Bool :=
  bxor (bxor (bxor (xor3 x1 y2 y3) (xor3 y1 x2 y3)) (xor3 y1 y2 x3)) (xor3 x1 x2 x3)

theorem quad_xor_clears (x1 y1 x2 y2 x3 y3 : Bool) :
    quadXor x1 y1 x2 y2 x3 y3 = false := by
  cases x1 <;> cases y1 <;> cases x2 <;> cases y2 <;> cases x3 <;> cases y3 <;> rfl

theorem ghz_pattern_refused (x1 y1 x2 y2 x3 y3 : Bool)
    (h1 : xor3 x1 y2 y3 = false)
    (h2 : xor3 y1 x2 y3 = false)
    (h3 : xor3 y1 y2 x3 = false) :
    xor3 x1 x2 x3 = false := by
  have h := quad_xor_clears x1 y1 x2 y2 x3 y3
  unfold quadXor at h
  rw [h1, h2, h3] at h
  rw [bxor_false_right false, bxor_false_right false, bxor_false_left] at h
  exact h

def hit (actual want : Bool) : Nat :=
  if actual == want then 1 else 0

def ghzHits (x1 y1 x2 y2 x3 y3 : Bool) : Nat :=
  hit (xor3 x1 y2 y3) false +
    hit (xor3 y1 x2 y3) false +
    hit (xor3 y1 y2 x3) false +
    hit (xor3 x1 x2 x3) true

theorem ghz_hits_le_three (x1 y1 x2 y2 x3 y3 : Bool) :
    ghzHits x1 y1 x2 y2 x3 y3 ≤ 3 := by
  cases x1 <;> cases y1 <;> cases x2 <;> cases y2 <;> cases x3 <;> cases y3 <;> decide

theorem all_plus_hits_three :
    ghzHits false false false false false false = 3 := by
  decide

def d (a b : Bool) : Nat :=
  if a == b then 0 else 1

def c4 (t0 t1 t2 t3 : Bool) : Nat :=
  d t0 t1 + d t1 t2 + d t2 t3 + d t3 t0

def c5 (t0 t1 t2 t3 t4 : Bool) : Nat :=
  d t0 t1 + d t1 t2 + d t2 t3 + d t3 t4 + d t4 t0

def c6 (t0 t1 t2 t3 t4 t5 : Bool) : Nat :=
  d t0 t1 + d t1 t2 + d t2 t3 + d t3 t4 + d t4 t5 + d t5 t0

def c7 (t0 t1 t2 t3 t4 t5 t6 : Bool) : Nat :=
  d t0 t1 + d t1 t2 + d t2 t3 + d t3 t4 + d t4 t5 + d t5 t6 + d t6 t0

theorem five_even (t0 t1 t2 t3 t4 : Bool) : c5 t0 t1 t2 t3 t4 % 2 = 0 := by
  cases t0 <;> cases t1 <;> cases t2 <;> cases t3 <;> cases t4 <;> rfl

theorem five_le_four (t0 t1 t2 t3 t4 : Bool) : c5 t0 t1 t2 t3 t4 ≤ 4 := by
  cases t0 <;> cases t1 <;> cases t2 <;> cases t3 <;> cases t4 <;> decide

theorem five_attains : c5 false true false true false = 4 := by
  decide

theorem five_all_disagree_empty (t0 t1 t2 t3 t4 : Bool)
    (h0 : d t0 t1 = 1) (h1 : d t1 t2 = 1) (h2 : d t2 t3 = 1)
    (h3 : d t3 t4 = 1) (h4 : d t4 t0 = 1) : False := by
  have h := five_even t0 t1 t2 t3 t4
  unfold c5 at h
  rw [h0, h1, h2, h3, h4] at h
  cases h

theorem four_all_disagree : c4 false true false true = 4 := by
  decide

theorem six_all_disagree : c6 false true false true false true = 6 := by
  decide

theorem seven_even (t0 t1 t2 t3 t4 t5 t6 : Bool) : c7 t0 t1 t2 t3 t4 t5 t6 % 2 = 0 := by
  cases t0 <;> cases t1 <;> cases t2 <;> cases t3 <;> cases t4 <;> cases t5 <;> cases t6 <;> rfl

theorem seven_le_six (t0 t1 t2 t3 t4 t5 t6 : Bool) : c7 t0 t1 t2 t3 t4 t5 t6 ≤ 6 := by
  cases t0 <;> cases t1 <;> cases t2 <;> cases t3 <;> cases t4 <;> cases t5 <;> cases t6 <;> decide

theorem seven_attains : c7 false true false true false true false = 6 := by
  decide

def cleared (k : Nat) : Nat := (3 * k - 4) * (k + 1) + 3

def polyNum (k : Nat) : Nat := 3 * k * k - k - 1

theorem smoothed_k2 : cleared 2 = 9 ∧ polyNum 2 = 9 ∧ polyNum 2 = 3 * (2 + 1) := by
  decide

theorem smoothed_k3 : cleared 3 = 23 ∧ polyNum 3 = 23 := by
  decide

theorem smoothed_k4 : cleared 4 = polyNum 4 ∧ polyNum 4 = 43 := by
  decide

theorem smoothed_k5 : cleared 5 = polyNum 5 ∧ polyNum 5 = 69 := by
  decide

theorem smoothed_k6 : cleared 6 = polyNum 6 ∧ polyNum 6 = 101 := by
  decide

theorem smoothed_k7 : cleared 7 = polyNum 7 ∧ polyNum 7 = 139 := by
  decide

theorem ratios_increase_on_six :
    polyNum 2 * (3 + 1) < polyNum 3 * (2 + 1) ∧
      polyNum 3 * (4 + 1) < polyNum 4 * (3 + 1) ∧
      polyNum 4 * (5 + 1) < polyNum 5 * (4 + 1) ∧
      polyNum 5 * (6 + 1) < polyNum 6 * (5 + 1) ∧
      polyNum 6 * (7 + 1) < polyNum 7 * (6 + 1) := by
  decide

def report (n : Nat) : Nat := if n = 0 then 0 else 0

def embed (r : Nat) : Nat := r

theorem report_collapses : report 0 = report 1 := by
  rfl

theorem image_is_zero (n : Nat) : report n = 0 := by
  cases n <;> rfl

theorem report_after_embed : report (embed (report 0)) = report 0 := by
  rfl

theorem collapsed_pair_has_no_section (s : Nat -> Nat)
    (h0 : s (report 0) = 0) (h1 : s (report 1) = 1) : False := by
  have hs : s (report 0) = s (report 1) := congrArg s report_collapses
  rw [h0, h1] at hs
  cases hs

theorem section_would_identify (s : Nat -> Nat) (h : ∀ n, s (report n) = n) : False :=
  collapsed_pair_has_no_section s (h 0) (h 1)

end Paper003Bell

