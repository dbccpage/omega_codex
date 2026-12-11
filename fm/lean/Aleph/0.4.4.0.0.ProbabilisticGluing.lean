set_option maxRecDepth 200000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 4000000

/-
Choice-free finite checks for triangle parity, losing-mass repair,
separator packing, and the archived one-click table.
Empty import closure.
The three-window obstruction stays at the overlap result.
Bell checks stay at the Bell floor.
The contextual-fraction checks stay at the contextual floor.
Report-only acceptance stays at the report-acceptor floor.
Pivot limits, named error enumerations, and canonical word choices are not restated as checked identities.
-/

namespace ProbabilisticGluing

def bit (n i : Nat) : Bool :=
  (n >>> i) &&& 1 == 1

def holds (a b u : Bool) : Bool :=
  (a != b) == u

def satAssign (mask assign : Nat) : Bool :=
  holds (bit assign 0) (bit assign 1) (bit mask 0) &&
    holds (bit assign 1) (bit assign 2) (bit mask 1) &&
    holds (bit assign 2) (bit assign 0) (bit mask 2)

def anySat (mask : Nat) : Bool :=
  (List.range 8).any (satAssign mask)

def evenFlags (mask : Nat) : Bool :=
  !(((bit mask 0) != (bit mask 1)) != (bit mask 2))

theorem triangle_parity :
    (List.range 8).all (fun m => anySat m == evenFlags m) = true := by
  decide

theorem triangle_all_unequal : anySat 7 = false ∧ evenFlags 7 = false := by
  decide

def satPair (mask assign pair : Nat) : Bool :=
  let e0 := holds (bit assign 0) (bit assign 1) (bit mask 0)
  let e1 := holds (bit assign 1) (bit assign 2) (bit mask 1)
  let e2 := holds (bit assign 2) (bit assign 0) (bit mask 2)
  match pair with
  | 0 => e0 && e1
  | 1 => e1 && e2
  | 2 => e2 && e0
  | _ => false

theorem triangle_pairs :
    (List.range 8).all (fun m =>
      (List.range 3).all (fun p =>
        (List.range 8).any (fun asg => satPair m asg p))) = true := by
  decide

def satProj (mask assign edge side value : Nat) : Bool :=
  let a := bit assign 0
  let b := bit assign 1
  let c := bit assign 2
  let e0 := holds a b (bit mask 0)
  let e1 := holds b c (bit mask 1)
  let e2 := holds c a (bit mask 2)
  let want := value == 1
  match edge, side with
  | 0, 0 => e0 && (a == want)
  | 0, 1 => e0 && (b == want)
  | 1, 0 => e1 && (b == want)
  | 1, 1 => e1 && (c == want)
  | 2, 0 => e2 && (c == want)
  | 2, 1 => e2 && (a == want)
  | _, _ => false

theorem triangle_projections :
    (List.range 8).all (fun m =>
      (List.range 3).all (fun edge =>
        (List.range 2).all (fun side =>
          (List.range 2).all (fun value =>
            (List.range 8).any (fun asg => satProj m asg edge side value))))) = true := by
  decide

def evenCount : Nat :=
  (List.range 8).foldl (fun acc m => if evenFlags m then acc + 1 else acc) 0

theorem triangle_mask_count : (List.range 8).length = 8 ∧ evenCount = 4 := by
  decide

def priceNum (n i : Nat) : Nat :=
  2 + (i + 2) % n

def priceOk (n : Nat) : Bool :=
  let p := priceNum n (n - 2)
  p == 2 &&
    (List.range n).all fun i =>
      p ≤ priceNum n i && (decide (i = n - 2) || p < priceNum n i)

theorem price_unique_through_eight :
    priceOk 3 && priceOk 4 && priceOk 5 && priceOk 6 && priceOk 7 && priceOk 8 = true := by
  decide

def gapOk (n : Nat) : Bool :=
  2 * n * n - n * (n - 1) == n * (n + 1)

theorem gap_numerators_through_eight :
    gapOk 3 && gapOk 4 && gapOk 5 && gapOk 6 && gapOk 7 && gapOk 8 = true := by
  decide

def distOk (n : Nat) : Bool :=
  2 * 2 * (n + 1) * (3 * n) == 2 * (n + 1) * (3 * 2 * n) &&
    2 * (n + 1) > 0 && 3 * n > 0

theorem distance_cross_through_eight :
    distOk 3 && distOk 4 && distOk 5 && distOk 6 && distOk 7 && distOk 8 = true := by
  decide

theorem symmetric_chsh : 20 - 4 * 3 = 8 ∧ 8 * 5 = 20 * 2 ∧ 2 * 8 * 5 = 4 * 20 := by
  decide

theorem asymmetric_chsh :
    25 + 25 + 25 + 81 = 156 ∧ 250 - 156 = 94 ∧ 94 * 125 = 250 * 47 ∧ 2 * 47 = 94 := by
  decide

theorem tenth_scale (k : Nat) : 2 * k * 5 = k * 10 := by
  rw [Nat.mul_assoc, Nat.mul_comm k 5, ← Nat.mul_assoc, Nat.mul_comm (2 * 5) k]

def gridCount : Nat :=
  (List.range 11).foldl (fun acc a =>
    (List.range 11).foldl (fun acc b =>
      (List.range 11).foldl (fun acc c =>
        (List.range 11).foldl (fun acc d =>
          if a + b + c + d ≤ 10 then acc + 1 else acc) acc) acc) acc) 0

theorem tenth_grid_count : gridCount = 1001 ∧ 14 * 13 * 12 * 11 = 24 * 1001 := by
  decide

def signAt (context outcome : Nat) : Int :=
  let positive :=
    if context == 3 then outcome == 1 || outcome == 2
    else outcome == 0 || outcome == 3
  if positive then 1 else if outcome < 4 then -1 else 0

def outcomeAt (strategy context : Nat) : Nat :=
  let alice := (strategy >>> (3 - (context >>> 1))) &&& 1
  let bob := (strategy >>> (1 - (context &&& 1))) &&& 1
  alice * 2 + bob

def strategyScore (s : Nat) : Int :=
  signAt 0 (outcomeAt s 0) + signAt 1 (outcomeAt s 1) +
    signAt 2 (outcomeAt s 2) + signAt 3 (outcomeAt s 3)

def positiveScores : Nat :=
  (List.range 16).foldl (fun acc s => if strategyScore s == 2 then acc + 1 else acc) 0

theorem deterministic_scores :
    positiveScores = 8 ∧
      (List.range 16).all (fun s => strategyScore s == 2 || strategyScore s == -2) = true ∧
      strategyScore 0 == 2 ∧ strategyScore 1 == 2 ∧ strategyScore 4 == 2 ∧
      strategyScore 6 == 2 ∧ strategyScore 9 == 2 ∧ strategyScore 11 == 2 ∧
      strategyScore 14 == 2 ∧ strategyScore 15 == 2 := by
  decide

def fourHit (context outcome : Nat) : Nat :=
  [0, 3, 12, 15].foldl (fun acc s => if outcomeAt s context == outcome then acc + 1 else acc) 0

theorem uniform_four_hits :
    (List.range 4).all (fun c => (List.range 4).all (fun o => fourHit c o == 1)) = true := by
  decide

def step20 (lo hi p : Int) : Int × Int :=
  (max 0 (max (lo - p) (p - hi)), min 20 (min (hi + p) (40 - lo - p)))

def run3 (p0 p1 p2 : Int) : Int :=
  let s0 := step20 0 0 p0
  let s1 := step20 s0.fst s0.snd p1
  let s2 := step20 s1.fst s1.snd p2
  s2.fst

theorem odd_mass_profiles : run3 20 20 20 = 20 ∧ run3 0 0 10 = 10 ∧ run3 1 2 15 = 12 := by
  decide

theorem priced_cycle_distances :
    2 * 2 * 1 = 4 ∧ 2 * 0 * 1 = 0 ∧ 2 * 4 * 3 * 5 = 8 * 3 * 5 ∧
      12 * 5 = 20 * 3 ∧ 4 * 3 < 2 * 9 ∧ 4 < 2 * 3 ∧ 0 < 1 ∧ 0 < 2 := by
  decide

def edge4 (i : Nat) : Nat × Nat :=
  (i, (i + 1) % 4)

def overlapLen (i j : Nat) : Nat :=
  let (a, b) := edge4 i
  let (c, d) := edge4 j
  (if a == c || a == d then 1 else 0) + (if b == c || b == d then 1 else 0)

def shareOutside (i j k : Nat) : Bool :=
  let (a, b) := edge4 i
  let (c, d) := edge4 j
  let (e, f) := edge4 k
  let shared (x : Nat) : Bool := (x == a || x == b) && (x == c || x == d)
  !(shared e || shared f)

theorem square_overlaps :
    (List.range 4).all (fun i =>
      (List.range 4).all (fun j =>
        !(j > i) ||
          (overlapLen i j == (if j == i + 2 then 0 else 1) &&
            (List.range 4).all (fun k =>
              !(k > j) || shareOutside i j k)))) = true := by
  decide

def step3 (lo hi mis : Int) : Int × Int :=
  (max 0 (max (lo - mis) (mis - hi)), min 3 (min (hi + mis) (6 - lo - mis)))

def close3 : Int :=
  let s0 := step3 0 0 0
  let s1 := step3 s0.fst s0.snd 0
  let s2 := step3 s1.fst s1.snd 2
  s2.fst

theorem biased_closing : close3 = 2 := by
  decide

def massStep (m lower upper t0 t1 t2 t3 : Int) : Int × Int :=
  let nextLower := max 0 (max (m - t0 - t2) (max (m - upper - t0) (lower - t2)))
  let nextUpper := min m (min (t1 + t3) (min (upper + t1) (m - lower + t3)))
  (nextLower, nextUpper)

def biasedInterval : Int × Int :=
  let s0 := massStep 1 1 1 2 0 0 1
  let s1 := massStep 1 s0.fst s0.snd 2 0 0 1
  massStep 1 s1.fst s1.snd 1 1 1 0

theorem biased_interval : biasedInterval = (0, 0) ∧ 2 * (1 - 0) = close3 := by
  decide

theorem biased_row_sums :
    2 + 0 + 0 + 1 = 3 ∧ 1 + 1 + 1 + 0 = 3 ∧
      0 + 1 = 0 + 1 ∧ 0 + 1 = 1 + 0 ∧ 1 + 0 = 0 + 1 := by
  decide

def compositions : List (Nat × Nat × Nat × Nat) :=
  (List.range 3).foldl (fun acc a =>
    (List.range (3 - a)).foldl (fun acc b =>
      (List.range (3 - a - b)).foldl (fun acc c =>
        (a, b, c, 2 - a - b - c) :: acc) acc) acc) []

def rowRight (r : Nat × Nat × Nat × Nat) : Nat :=
  r.snd.fst + r.snd.snd.snd

def rowLeft (r : Nat × Nat × Nat × Nat) : Nat :=
  r.snd.snd.fst + r.snd.snd.snd

def consistentCount : Nat :=
  compositions.foldl (fun acc a =>
    compositions.foldl (fun acc b =>
      compositions.foldl (fun acc c =>
        if rowRight a == rowLeft b && rowRight b == rowLeft c && rowRight c == rowLeft a then
          acc + 1
        else acc) acc) acc) 0

theorem composition_count : compositions.length = 10 := by
  decide

theorem consistent_triple_count : consistentCount = 40 := by
  decide

theorem constant_row_cells :
    2 * 1 + 0 = 2 ∧ 2 + 1 = 3 ∧ 0 + 0 = 0 := by
  decide

theorem two_sum (x y z : Nat) :
    (y + z) + (x + z) + (x + y) = (x + y + z) + (x + y + z) := by
  simp [Nat.add_left_comm, Nat.add_comm]

theorem l1_diracs (x y z : Nat) :
    2 * ((y + z) + (x + z) + (x + y)) = 4 * (x + y + z) := by
  rw [two_sum, ← Nat.two_mul, ← Nat.mul_assoc]

theorem packing_bounds : 3 * 1 * 2 = 2 * 3 ∧ 1 * 2 = 2 ∧ 2 < 3 ∧ 4 = 2 * 2 := by
  decide

theorem capacity_sixth : 1 * 2 * 6 = 4 * 3 * 1 ∧ 1 * 6 = 6 * 1 := by
  decide

theorem separator_costs : 4 + 5 = 9 ∧ 2 + 5 = 7 ∧ 2 + 4 = 6 ∧ 6 < 7 ∧ 7 < 9 ∧ 2 + 2 = 4 := by
  decide

theorem forest_bound : 1 * 2 + 1 * 3 = 5 ∧ 2 * 5 * 3 = 6 * 5 ∧ 10 * 3 = 6 * 5 := by
  decide

theorem lighter_context : 2 * 2 = 4 ∧ 2 * 2 = 4 ∧ 1 * 3 < 4 * 2 := by
  decide

theorem elimination_shape :
    1 ≤ 3 ∧ 2 ≤ 3 ∧ 3 ≤ 3 ∧ 3 ≤ 3 ∧
      0 < 1 ∧ 1 < 2 ∧ 1 < 3 ∧
      3 < 4 ∧ 2 < 4 := by
  decide

structure R5 where
  r0 : Nat
  r1 : Nat
  r2 : Nat
  r3 : Nat
  r4 : Nat

def rget (r : R5) : Nat → Nat
  | 0 => r.r0
  | 1 => r.r1
  | 2 => r.r2
  | 3 => r.r3
  | 4 => r.r4
  | _ => 99

def rset (r : R5) (i v : Nat) : R5 :=
  match i with
  | 0 => { r with r0 := v }
  | 1 => { r with r1 := v }
  | 2 => { r with r2 := v }
  | 3 => { r with r3 := v }
  | 4 => { r with r4 := v }
  | _ => r

def union5 (r : R5) (a b : Nat) : R5 :=
  let ra := rget r a
  let rb := rget r b
  let step (r : R5) (i : Nat) : R5 :=
    if rget r i == ra then rset r i rb else r
  step (step (step (step (step r 0) 1) 2) 3) 4

def id5 : R5 :=
  { r0 := 0, r1 := 1, r2 := 2, r3 := 3, r4 := 4 }

def glued : R5 :=
  union5 (union5 id5 3 0) 0 4

theorem component_roots :
    rget glued 0 = 4 ∧ rget glued 3 = 4 ∧ rget glued 4 = 4 ∧
      rget glued 2 = 2 ∧ rget glued 1 = 1 ∧ rget glued 0 ≠ rget glued 2 := by
  decide

theorem singleton_l1 : (3 - 2) + (3 - 2) = 2 ∧ 5 - 2 = 3 ∧ 2 * 5 = 10 ∧ 1 * 5 = 5 := by
  decide

theorem word_powers : 2 ^ 5 = 32 ∧ (1 : Nat) <<< 5 = 32 ∧ (1 : Nat) <<< 130 = 2 ^ 130 := by
  decide

theorem independent_width : (List.range 130).length = 130 := by
  decide

structure V4 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving BEq

def dot (x y : V4) : Int :=
  x.a * y.a + x.b * y.b + x.c * y.c + x.d * y.d

def archived (i : Nat) : V4 :=
  match i with
  | 0 => { a := 0, b := 0, c := 1, d := 0 }
  | 1 => { a := 0, b := 0, c := 0, d := 1 }
  | 2 => { a := 1, b := 1, c := 0, d := 0 }
  | 3 => { a := 1, b := -1, c := 0, d := 0 }
  | 4 => { a := 0, b := 1, c := 0, d := 0 }
  | 5 => { a := 1, b := 0, c := 1, d := 0 }
  | 6 => { a := 1, b := 0, c := -1, d := 0 }
  | 7 => { a := 1, b := 0, c := 0, d := 1 }
  | 8 => { a := 1, b := 0, c := 0, d := -1 }
  | 9 => { a := 0, b := 0, c := 1, d := 1 }
  | 10 => { a := 1, b := -1, c := 1, d := -1 }
  | 11 => { a := 1, b := -1, c := -1, d := 1 }
  | 12 => { a := 1, b := 1, c := 1, d := -1 }
  | 13 => { a := 1, b := 1, c := -1, d := 1 }
  | 14 => { a := 0, b := 1, c := 0, d := 1 }
  | 15 => { a := 1, b := 1, c := -1, d := -1 }
  | 16 => { a := 1, b := -1, c := 1, d := 1 }
  | 17 => { a := 0, b := 1, c := 1, d := 0 }
  | _ => { a := 0, b := 0, c := 0, d := 0 }

def inRange (v : V4) : Bool :=
  let ok (x : Int) := x == -1 || x == 0 || x == 1
  ok v.a && ok v.b && ok v.c && ok v.d

def firstOne (v : V4) : Bool :=
  if v.a != 0 then v.a == 1
  else if v.b != 0 then v.b == 1
  else if v.c != 0 then v.c == 1
  else v.d == 1

def vectorsOk : Bool :=
  (List.range 18).all fun i =>
    inRange (archived i) && firstOne (archived i) &&
      (List.range 18).all fun j => !(j > i) || archived i != archived j

def later (c s : Nat) : Nat :=
  match c, s with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3
  | 1, 0 => 4 | 1, 1 => 1 | 1, 2 => 5 | 1, 3 => 6
  | 2, 0 => 4 | 2, 1 => 0 | 2, 2 => 7 | 2, 3 => 8
  | 3, 0 => 2 | 3, 1 => 9 | 3, 2 => 10 | 3, 3 => 11
  | 4, 0 => 3 | 4, 1 => 9 | 4, 2 => 12 | 4, 3 => 13
  | 5, 0 => 5 | 5, 1 => 14 | 5, 2 => 11 | 5, 3 => 15
  | 6, 0 => 6 | 6, 1 => 14 | 6, 2 => 12 | 6, 3 => 16
  | 7, 0 => 7 | 7, 1 => 17 | 7, 2 => 10 | 7, 3 => 15
  | 8, 0 => 8 | 8, 1 => 17 | 8, 2 => 13 | 8, 3 => 16
  | _, _ => 99

def earlier (c s : Nat) : Nat :=
  match c, s with
  | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 2 | 0, 3 => 3
  | 1, 0 => 1 | 1, 1 => 4 | 1, 2 => 5 | 1, 3 => 6
  | 2, 0 => 11 | 2, 1 => 10 | 2, 2 => 2 | 2, 3 => 9
  | 3, 0 => 11 | 3, 1 => 15 | 3, 2 => 5 | 3, 3 => 14
  | 4, 0 => 0 | 4, 1 => 4 | 4, 2 => 7 | 4, 3 => 8
  | 5, 0 => 10 | 5, 1 => 15 | 5, 2 => 7 | 5, 3 => 17
  | 6, 0 => 3 | 6, 1 => 9 | 6, 2 => 12 | 6, 3 => 13
  | 7, 0 => 6 | 7, 1 => 14 | 7, 2 => 12 | 7, 3 => 16
  | 8, 0 => 8 | 8, 1 => 17 | 8, 2 => 13 | 8, 3 => 16
  | _, _ => 99

def remap (i : Nat) : Nat :=
  match i with
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 5 | 4 => 2
  | 5 => 7 | 6 => 4 | 7 => 6 | 8 => 8 | _ => 99

def insertNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

def sort4 (a b c d : Nat) : List Nat :=
  insertNat d (insertNat c (insertNat b (insertNat a [])))

def endpoint (r : Nat) : Nat × Nat :=
  match r with
  | 0 => (0, 2) | 1 => (0, 1) | 2 => (0, 3) | 3 => (0, 4)
  | 4 => (1, 2) | 5 => (1, 5) | 6 => (1, 6) | 7 => (2, 7)
  | 8 => (2, 8) | 9 => (3, 4) | 10 => (3, 7) | 11 => (3, 5)
  | 12 => (4, 6) | 13 => (4, 8) | 14 => (5, 6) | 15 => (5, 7)
  | 16 => (6, 8) | 17 => (7, 8) | _ => (99, 99)

def contextsOf (r : Nat) : List Nat :=
  (List.range 9).filter fun c =>
    later c 0 == r || later c 1 == r || later c 2 == r || later c 3 == r

def basisOk : Bool :=
  vectorsOk &&
    (List.range 9).all fun c =>
      sort4 (earlier c 0) (earlier c 1) (earlier c 2) (earlier c 3) ==
        sort4 (later (remap c) 0) (later (remap c) 1) (later (remap c) 2) (later (remap c) 3) &&
      (List.range 4).all fun i =>
        (List.range 4).all fun j =>
          !(j > i) || dot (archived (earlier c i)) (archived (earlier c j)) == 0

def dotCount : Nat :=
  (List.range 9).foldl (fun acc _c => acc + 6) 0

def endpointOk : Bool :=
  (List.range 18).all fun r =>
    match contextsOf r with
    | [p, q] => (p, q) == endpoint r || (q, p) == endpoint r
    | _ => false

theorem basis_geometry : basisOk = true ∧ endpointOk = true ∧ dotCount = 54 := by
  decide

def hits (rays : List Nat) (extra : Nat) (r : Nat) : Nat :=
  let chosen (c : Nat) : Nat :=
    (rays.filter fun ray =>
      let (a, b) := endpoint ray
      a == c || b == c).headD extra
  let (a, b) := endpoint r
  (if chosen a == r then 1 else 0) + (if chosen b == r then 1 else 0)

def hitSum (rays : List Nat) (extra : Nat) : Nat :=
  (List.range 18).foldl (fun acc r => acc + hits rays extra r) 0

theorem archived_matchings :
    hitSum [1, 11, 7, 12] 16 = 9 ∧ hits [1, 11, 7, 12] 16 16 = 1 ∧
      hits [1, 11, 7, 12] 16 1 = 2 ∧ hits [1, 11, 7, 12] 16 11 = 2 ∧
      hits [1, 11, 7, 12] 16 7 = 2 ∧ hits [1, 11, 7, 12] 16 12 = 2 ∧
      hitSum [1, 7, 9, 14] 17 = 9 ∧ hits [1, 7, 9, 14] 17 17 = 1 ∧
      hits [1, 7, 9, 14] 17 1 = 2 ∧ hits [1, 7, 9, 14] 17 7 = 2 ∧
      hits [1, 7, 9, 14] 17 9 = 2 ∧ hits [1, 7, 9, 14] 17 14 = 2 := by
  decide

def k4 (i : Nat) : Nat × Nat :=
  match i with
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3)
  | 3 => (1, 2) | 4 => (1, 3) | 5 => (2, 3)
  | _ => (0, 0)

def incident (c slot : Nat) : Nat :=
  match c, slot with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2
  | 1, 0 => 0 | 1, 1 => 3 | 1, 2 => 4
  | 2, 0 => 1 | 2, 1 => 3 | 2, 2 => 5
  | 3, 0 => 2 | 3, 1 => 4 | 3, 2 => 5
  | _, _ => 0

def defectSum (s0 s1 s2 s3 : Nat) : Nat :=
  let choice
    | 0 => incident 0 s0
    | 1 => incident 1 s1
    | 2 => incident 2 s2
    | 3 => incident 3 s3
    | _ => 0
  (List.range 6).foldl (fun acc r =>
    let (a, b) := k4 r
    acc + (if choice a == r then 1 else 0) + (if choice b == r then 1 else 0)) 0

theorem k4_selection_sum :
    (List.range 3).all (fun s0 =>
      (List.range 3).all (fun s1 =>
        (List.range 3).all (fun s2 =>
          (List.range 3).all (fun s3 => defectSum s0 s1 s2 s3 == 4)))) = true := by
  decide

def feasibleMask (mask : Nat) : Bool :=
  (List.range 4).all fun c =>
    (List.range 6).any fun i =>
      let (a, b) := k4 i
      (a == c && (mask >>> (2 * i)) &&& 1 == 1) ||
        (b == c && (mask >>> (2 * i + 1)) &&& 1 == 1)

def feasibleCount : Nat :=
  (List.range 4096).foldl (fun acc mask => if feasibleMask mask then acc + 1 else acc) 0

theorem k4_feasible : feasibleCount = 2401 ∧ 7 * 7 * 7 * 7 = 2401 := by
  decide

def det3 (a0 a1 a2 b0 b1 b2 c0 c1 c2 : Int) : Int :=
  a0 * (b1 * c2 - b2 * c1) + a1 * (b2 * c0 - b0 * c2) + a2 * (b0 * c1 - b1 * c0)

def normal (x y z : V4) : V4 :=
  { a := det3 x.b x.c x.d y.b y.c y.d z.b z.c z.d
  , b := -det3 x.a x.c x.d y.a y.c y.d z.a z.c z.d
  , c := det3 x.a x.b x.d y.a y.b y.d z.a z.b z.d
  , d := -det3 x.a x.b x.c y.a y.b y.c z.a z.b z.c }

def zeroV (v : V4) : Bool :=
  v.a == 0 && v.b == 0 && v.c == 0 && v.d == 0

def supportMask (n : V4) : Nat :=
  (List.range 18).foldl (fun acc i =>
    if dot (archived i) n == 0 then acc else acc ||| (1 <<< i)) 0

def offCount (m : Nat) : Nat :=
  (List.range 18).foldl (fun acc i => if (m >>> i) &&& 1 == 0 then acc + 1 else acc) 0

def addMask (seen : List Nat) (m : Nat) : List Nat :=
  if seen.contains m then seen else m :: seen

def hyperplane : List Nat × Bool :=
  (List.range 18).foldl (fun (seen, ok) i =>
    (List.range 18).foldl (fun (seen, ok) j =>
      if j ≤ i then (seen, ok) else
      (List.range 18).foldl (fun (seen, ok) k =>
        if k ≤ j then (seen, ok) else
        let n := normal (archived i) (archived j) (archived k)
        if zeroV n then (seen, ok) else
        let orth := dot (archived i) n == 0 && dot (archived j) n == 0 && dot (archived k) n == 0
        (addMask seen (supportMask n), ok && orth)) (seen, ok)) (seen, ok)) ([], true)

def maxOff (ps : List Nat) : Nat :=
  ps.foldl (fun acc m => max acc (offCount m)) 0

theorem hyperplane_patterns :
    hyperplane.fst.length = 96 ∧ hyperplane.snd = true ∧ maxOff hyperplane.fst = 7 := by
  decide

theorem first_ray_support :
    dot (archived 0) { a := 0, b := 0, c := 1, d := 0 } = 1 ∧
      dot (archived 1) { a := 0, b := 0, c := 1, d := 0 } = 0 ∧
      dot (archived 2) { a := 0, b := 0, c := 1, d := 0 } = 0 ∧
      dot (archived 3) { a := 0, b := 0, c := 1, d := 0 } = 0 := by
  decide

end ProbabilisticGluing
