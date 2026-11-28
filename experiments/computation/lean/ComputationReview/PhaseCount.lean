import Computation.SignedSumCount
import Computation.PhiOneDichotomyFixtures
import Computation.PeelOneForm

namespace ComputationReview.PhaseCount

open OmegaCodex.Computation.SignedSumCount

abbrev ZeroInput (n : Nat) (p : Poly) :=
  {x : List Bool // x.length = n ∧ eval x p = false}

abbrev ModelRow (n : Nat) (p : Poly) :=
  {a : List Bool // a.length = numVars n p ∧ cnfSat a (cnf n p) = true}

def extendZero (n : Nat) (p : Poly) (h : WellFormed n p) (x : ZeroInput n p) : ModelRow n p :=
  ⟨x.val ++ forcedY x.val p ++ forcedZ x.val p, by
    constructor
    · simp [x.property.1, length_forcedY, length_forcedZ, numVars]; omega
    · exact (cnf_sat_iff n p h _ _ _ x.property.1 (length_forcedY _ _) (length_forcedZ _ _)).2
        ⟨rfl, rfl, x.property.2⟩⟩

def readInput (n : Nat) (p : Poly) (h : WellFormed n p) (a : ModelRow n p) : ZeroInput n p :=
  ⟨a.val.take n, by
    have len := a.property.1
    refine ⟨?_, ((cnf_sat_iff_forced n p h _ len).1 a.property.2).2⟩
    simp [numVars] at len
    simp [List.length_take, len]⟩

theorem extend_read (n : Nat) (p : Poly) (h : WellFormed n p) (a : ModelRow n p) :
    extendZero n p h (readInput n p h a) = a := by
  apply Subtype.ext
  exact ((cnf_sat_iff_forced n p h a.val a.property.1).1 a.property.2).1.symm

theorem read_extend (n : Nat) (p : Poly) (h : WellFormed n p) (x : ZeroInput n p) :
    readInput n p h (extendZero n p h x) = x := by
  apply Subtype.ext
  rcases x with ⟨xs, hx, _⟩
  change (xs ++ forcedY xs p ++ forcedZ xs p).take n = xs
  rw [List.append_assoc, ← hx, List.take_left]

theorem fold_complement (bits : List Bool) (b : Bool) :
    bits.foldl xor (!b) = !(bits.foldl xor b) := by
  induction bits generalizing b with
  | nil => rfl
  | cons a bits ih => cases a <;> cases b <;> exact ih _

theorem toggle_value (p : Poly) (x : List Bool) :
    eval x ([] :: p) = !(eval x p) := by
  exact fold_complement (forcedY x p) false

def phase (b : Bool) : Int := if b then -1 else 1

-- An output row of the unnormalised Walsh transform is one particular choice of w.
def weighted (xs : List (List Bool)) (w : List Bool → Int) (p : Poly) : Int :=
  (xs.map fun x => w x * phase (eval x p)).sum

theorem weighted_toggle (xs : List (List Bool)) (w : List Bool → Int) (p : Poly) :
    weighted xs w ([] :: p) = -weighted xs w p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change w x * phase (eval x ([] :: p)) + weighted xs w ([] :: p) =
      -(w x * phase (eval x p) + weighted xs w p)
    rw [toggle_value, ih]
    cases eval x p <;> simp [phase] <;> omega

theorem same_squared_row (xs : List (List Bool)) (w : List Bool → Int) (p : Poly) :
    weighted xs w ([] :: p) ^ 2 = weighted xs w p ^ 2 := by
  rw [weighted_toggle]
  simp [Int.pow_succ, Int.neg_mul, Int.mul_neg]

theorem zero_row (n : Nat) (p : Poly) (h : WellFormed n p) :
    weighted (allVecs n) (fun _ => 1) p = 2 * (models n p : Int) - 2^n := by
  simpa [weighted, phase, signedSum] using signedSum_eq_models n p h

-- A reference arm carries amplitude 1; the other arm carries phase (p x).
def probeZeroWeight (xs : List (List Bool)) (p : Poly) : Int :=
  (xs.map fun x => (1 + phase (eval x p)) ^ 2).sum

theorem probe_counts (xs : List (List Bool)) (p : Poly) :
    probeZeroWeight xs p = 4 * (xs.countP (fun x => !eval x p) : Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (1 + phase (eval x p)) ^ 2 + probeZeroWeight xs p = _
    rw [ih, List.countP_cons]
    cases eval x p <;> simp [phase] <;> omega

theorem probe_model_count (n : Nat) (p : Poly) (h : WellFormed n p) :
    probeZeroWeight (allVecs n) p = 4 * (models n p : Int) := by
  rw [probe_counts, models_eq_zeros n p h]; rfl

theorem two_bit_counts :
    models 2 [[0,1]] = 3 ∧ models 2 [[],[0,1]] = 1 ∧
    probeZeroWeight (allVecs 2) [[0,1]] = 12 ∧
    probeZeroWeight (allVecs 2) [[],[0,1]] = 4 := by decide


-- Assign positive phase to a satisfying *whole formula row*.
def formulaGap (n : Nat) (p : Poly) : Int :=
  ((allVecs (numVars n p)).map fun a => if !cnfSat a (cnf n p) then (-1 : Int) else 1).sum

theorem raw_formula_gap (n : Nat) (p : Poly) :
    formulaGap n p = 2 * (models n p : Int) - 2 ^ numVars n p := by
  simpa [formulaGap, models, length_allVecs] using
    signed_sum_list (fun a => !cnfSat a (cnf n p)) (allVecs (numVars n p))

theorem parsimony_gap_shift (n : Nat) (p : Poly) (h : WellFormed n p) :
    formulaGap n p = signedSum n p - (2 ^ numVars n p - 2 ^ n) := by
  rw [raw_formula_gap, signedSum_eq_models n p h]
  omega

theorem domain_factor (n : Nat) (p : Poly) :
    2 ^ numVars n p = 2^n * 2^(2*p.length) := Nat.pow_add _ _ _

theorem cubic_whole_rows :
    zeros 3 [[0,1,2]] = 7 ∧ models 3 [[0,1,2]] = 7 ∧
    signedSum 3 [[0,1,2]] = 6 ∧ formulaGap 3 [[0,1,2]] = -18 := by decide

open Computation.PeelOneForm
open OmegaCodex.Computation.PhiOneDichotomyFixtures

abbrev Triple := Bool × Bool × Bool

def delta (f : Triple → Bool) (u x : Triple) : Bool :=
  xor (f (F3.add x u)) (f x)

def third (f : Triple → Bool) (u v w x : Triple) : Bool :=
  delta (delta (delta f u) v) w x

def cubic (x : Triple) : Bool := x.1 && x.2.1 && x.2.2

theorem cubic_polynomials (x : Triple) :
    eval [x.1, x.2.1, x.2.2] [[0,1,2]] = cubic x ∧
    eval [x.1, x.2.1, x.2.2] [[0,1,2],[0]] = xor (cubic x) x.1 := by
  rcases x with ⟨a,b,c⟩
  revert a b c
  decide

theorem delta_linear_shift (f : Triple → Bool) (u x : Triple) :
    delta (fun y => xor (f y) y.1) u x = xor (delta f u x) u.1 := by
  change xor (xor (f (F3.add x u)) (xor x.1 u.1)) (xor (f x) x.1) =
    xor (xor (f (F3.add x u)) (f x)) u.1
  cases f (F3.add x u) <;> cases f x <;> cases x.1 <;> cases u.1 <;> decide

theorem delta_constant_shift (f : Triple → Bool) (b : Bool) (u x : Triple) :
    delta (fun y => xor (f y) b) u x = delta f u x := by
  change xor (xor (f (F3.add x u)) b) (xor (f x) b) = xor (f (F3.add x u)) (f x)
  cases f (F3.add x u) <;> cases f x <;> cases b <;> decide

theorem third_linear_shift (f : Triple → Bool) (u v w x : Triple) :
    third (fun y => xor (f y) y.1) u v w x = third f u v w x := by
  have first : delta (fun y => xor (f y) y.1) u = fun y => xor (delta f u y) u.1 :=
    funext (delta_linear_shift f u)
  simp only [third, first]
  rw [show delta (fun y => xor (delta f u y) u.1) v = delta (delta f u) v from
    funext (delta_constant_shift (delta f u) u.1 v)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem cubic_third (u v w x : Triple) : third cubic u v w x = det3 u v w := by
  rcases u with ⟨a,b,c⟩
  rcases v with ⟨d,e,f⟩
  rcases w with ⟨g,h,i⟩
  rcases x with ⟨j,k,l⟩
  revert a b c d e f g h i j k l
  decide

theorem third_does_not_determine_count :
    (∀ u v w x, third cubic u v w x = third (fun y => xor (cubic y) y.1) u v w x) ∧
    models 3 [[0,1,2]] = 7 ∧ models 3 [[0,1,2],[0]] = 5 := by
  exact ⟨fun u v w x => (third_linear_shift cubic u v w x).symm, by decide, by decide⟩

private def table3 (a b c d e f g h : Bool) : Triple → Bool
  | (false, false, false) => a
  | (false, false, true) => b
  | (false, true, false) => c
  | (false, true, true) => d
  | (true, false, false) => e
  | (true, false, true) => f
  | (true, true, false) => g
  | (true, true, true) => h

def countCubeZeros (f : Triple → Bool) : Nat :=
  [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
   (true, false, false), (true, false, true), (true, true, false), (true, true, true)].countP (fun x => !(f x))

def cubicReport (f : Triple → Bool) : Prop :=
  ∀ u v w x, third f u v w x = det3 u v w

private def basisEntry (f : Triple → Bool) : Bool :=
  third f (true,false,false) (false,true,false) (false,false,true) (false,false,false)

private theorem basis_counts : ∀ a b c d e f g h : Bool,
    let t := table3 a b c d e f g h
    basisEntry t = true → [1,3,5,7].contains (countCubeZeros t) = true := by decide

theorem cubic_report_counts (f : Triple → Bool) (hf : cubicReport f) :
    [1,3,5,7].contains (countCubeZeros f) = true := by
  have full : f = table3 (f (false, false, false)) (f (false, false, true)) (f (false, true, false)) (f (false, true, true))
      (f (true, false, false)) (f (true, false, true)) (f (true, true, false)) (f (true, true, true)) := by
    funext x
    rcases x with ⟨a,b,c⟩
    cases a <;> cases b <;> cases c <;> rfl
  have atBasis : basisEntry f = true := hf _ _ _ _
  rw [full] at atBasis ⊢
  exact basis_counts _ _ _ _ _ _ _ _ atBasis

theorem complement_report (f : Triple → Bool) (hf : cubicReport f) :
    cubicReport (fun y => xor (f y) true) := by
  intro u v w x
  have first := funext (delta_constant_shift f true u)
  simpa only [third, first] using hf u v w x

theorem cubic_count_attainment :
    ∀ k ∈ [1,3,5,7], ∃ f, cubicReport f ∧ countCubeZeros f = k := by
  let shifted : Triple → Bool := fun y => xor (cubic y) y.1
  have orig : cubicReport cubic := cubic_third
  have shift : cubicReport shifted := fun u v w x => (third_linear_shift cubic u v w x).trans (orig u v w x)
  intro k hk
  simp at hk
  rcases hk with h | h | h | h <;> subst k
  · exact ⟨_, complement_report cubic orig, by decide⟩
  · exact ⟨_, complement_report shifted shift, by decide⟩
  · exact ⟨shifted, shift, by decide⟩
  · exact ⟨cubic, orig, by decide⟩

-- Predict a/d with tolerance r/d. The endpoint errors alone force radius three.
theorem cubic_count_radius_lower (a d r : Int) (_hd : 0 < d)
    (low : a-d ≤ r) (high : 7*d-a ≤ r) : 3*d ≤ r := by omega

def deletionCounts : List Nat :=
  (List.range zp3FiveFaces.length).map fun i =>
    (allZpAssign 3 5).countP fun a => unsatFaces 3 (zp3FiveFaces.eraseIdx i) a == 0

set_option maxRecDepth 12000 in
theorem every_face_deletion :
    deletionCounts = [3,3,3,3,3] ∧
    (allZpAssign 3 5).countP (fun a => unsatFaces 3 zp3FiveFaces a == 1) = 15 := by
  decide +kernel

end ComputationReview.PhaseCount
