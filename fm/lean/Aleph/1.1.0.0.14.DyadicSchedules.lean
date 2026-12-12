import WitnessedDifference.F2.FundamentalCalculus
import Aleph.«1.1.0.0.13.DyadicPresentation»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/DyadicSchedules.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-! Cofinal dyadic partition schedules and quantitative dyadic error bounds on [0,1].
Cofinality uses an explicit Archimedean hypothesis; rational schedules discharge it on Q
without constructing or assuming Cauchy completion. -/
namespace F2DyadicSchedules
open Lean.Grind Std WitnessedDifference.LocalCalculus
open WitnessedDifference.ConstructiveOrderedField F2IntervalDomain F2FundamentalCalculus
open WitnessedDifference.DyadicPresentation
open Preorder OrderedAdd
universe u
variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [DecidableLE R]
set_option linter.unusedSectionVars false
set_option autoImplicit false
attribute [local instance] Semiring.natCast Ring.intCast

local notation "Point" => UnitPoint R

theorem natCast_zero : ((0 : Nat) : R) = 0 := Semiring.natCast_zero

theorem natCast_one : ((1 : Nat) : R) = 1 := Semiring.natCast_one

theorem natCast_succ (n : Nat) : ((n + 1 : Nat) : R) = (n : R) + 1 :=
  Semiring.natCast_succ n

theorem natCast_add (m k : Nat) : ((m + k : Nat) : R) = (m : R) + (k : R) := by
  induction k with
  | zero =>
    change ((m : Nat) : R) = (m : R) + ((0 : Nat) : R)
    rw [natCast_zero, AddCommMonoid.add_zero]
  | succ k ih =>
    rw [← Nat.add_assoc, natCast_succ, ih, natCast_succ, Semiring.add_assoc]

theorem natCast_mul_two (m : Nat) : ((2 * m : Nat) : R) = (1 + 1) * (m : R) := by
  have h2 : 2 * m = m + m := Nat.two_mul m
  rw [h2, natCast_add, Semiring.right_distrib, Semiring.one_mul]

theorem natCast_nonneg (n : Nat) : (0 : R) ≤ (n : R) := by
  induction n with
  | zero => rw [natCast_zero]; exact le_refl _
  | succ n ih =>
    rw [natCast_succ]
    have h1 : (0 : R) ≤ 1 := Preorder.le_of_lt OrderedRing.zero_lt_one
    simpa only [AddCommMonoid.zero_add] using add_le_add ih h1

theorem natCast_mono {m k : Nat} (h : m ≤ k) : (m : R) ≤ (k : R) := by
  have hk : k = m + (k - m) := (Nat.add_sub_of_le h).symm
  rw [hk, natCast_add]
  simpa only [AddCommMonoid.add_zero] using add_le_add (le_refl (m : R)) (natCast_nonneg (k - m))

theorem natCast_strictMono {m k : Nat} (h : m < k) : (m : R) < (k : R) := by
  have hm1 : m + 1 ≤ k := h
  have hlt : (m : R) < ((m + 1 : Nat) : R) := by
    rw [natCast_succ]
    simpa only [AddCommMonoid.add_zero] using add_lt_right (m : R) OrderedRing.zero_lt_one
  exact Preorder.lt_of_lt_of_le hlt (natCast_mono hm1)

theorem lt_order (n : Nat) : n < order n := by
  induction n with
  | zero => simp [order]
  | succ n ih =>
    have hp := order_positive n
    simp only [order]
    omega

theorem order_cast_zero : ((order 0 : Nat) : R) = 1 := natCast_one

theorem order_cast_succ (n : Nat) :
    ((order (n + 1) : Nat) : R) = (1 + 1) * ((order n : Nat) : R) := by
  simp only [order, natCast_mul_two]

theorem order_cast_pos (n : Nat) : (0 : R) < ((order n : Nat) : R) := by
  simpa only [natCast_zero] using natCast_strictMono (R := R) (order_positive n)

theorem order_cast_ne_zero (n : Nat) : ((order n : Nat) : R) ≠ 0 :=
  Preorder.ne_of_gt (order_cast_pos n)

theorem natCast_lt_order (n : Nat) : (n : R) < ((order n : Nat) : R) :=
  natCast_strictMono (lt_order n)

theorem div_two_mul (x b : R) (hb : b ≠ 0) :
    half (x / b) = x / ((1 + 1) * b) := by
  unfold half
  have h2 : (1 + 1 : R) ≠ 0 := Preorder.ne_of_gt two_pos
  have hprod : ((1 + 1) * b) * (b⁻¹ * (1 + 1)⁻¹) = 1 := by
    calc
      ((1 + 1) * b) * (b⁻¹ * (1 + 1)⁻¹) = (1 + 1) * (b * b⁻¹) * (1 + 1)⁻¹ := by ac_rfl
      _ = (1 + 1) * 1 * (1 + 1)⁻¹ := by rw [Field.mul_inv_cancel hb]
      _ = (1 + 1) * (1 + 1)⁻¹ := by rw [Semiring.mul_one]
      _ = 1 := Field.mul_inv_cancel h2
  have hinv : ((1 + 1) * b)⁻¹ = b⁻¹ * (1 + 1)⁻¹ := by
    have hne : (1 + 1) * b ≠ 0 := fun hz => by
      rw [hz, Semiring.zero_mul] at hprod
      exact Field.zero_ne_one hprod
    calc
      ((1 + 1) * b)⁻¹ = ((1 + 1) * b)⁻¹ * 1 := (Semiring.mul_one _).symm
      _ = ((1 + 1) * b)⁻¹ * (((1 + 1) * b) * (b⁻¹ * (1 + 1)⁻¹)) := by rw [hprod]
      _ = (((1 + 1) * b)⁻¹ * ((1 + 1) * b)) * (b⁻¹ * (1 + 1)⁻¹) := by ac_rfl
      _ = 1 * (b⁻¹ * (1 + 1)⁻¹) := by rw [Field.inv_mul_cancel hne]
      _ = b⁻¹ * (1 + 1)⁻¹ := Semiring.one_mul _
  simp only [Field.div_eq_mul_inv, hinv, Semiring.mul_assoc]

theorem half_zero : half (0 : R) = 0 := by
  unfold half
  simp only [Field.div_eq_mul_inv, Semiring.zero_mul]

theorem half_nonneg {x : R} (hx : 0 ≤ x) : 0 ≤ half x := by
  unfold half
  rw [Field.div_eq_mul_inv]
  exact mul_nonneg hx (Preorder.le_of_lt (inv_pos two_pos))

theorem half_mono {x y : R} (hxy : x ≤ y) : half x ≤ half y := by
  unfold half
  rw [Field.div_eq_mul_inv, Field.div_eq_mul_inv]
  exact mul_le_right hxy (Preorder.le_of_lt (inv_pos two_pos))

theorem sub_half (x : R) : x - half x = half x := by
  calc
    x - half x = (half x + half x) - half x := by rw [half_add]
    _ = half x := AddCommGroup.add_sub_cancel

theorem two_mul_half (x : R) : (1 + 1) * half x = x := by
  rw [Semiring.right_distrib, Semiring.one_mul, half_add]

def midVal (x y : R) : R := x + half (y - x)

theorem midVal_left_sub (x y : R) : midVal x y - x = half (y - x) := by
  unfold midVal
  rw [Semiring.add_comm x _, AddCommGroup.add_sub_cancel]

theorem midVal_right_sub (x y : R) : y - midVal x y = half (y - x) := by
  unfold midVal
  calc
    y - (x + half (y - x)) = (y - x) - half (y - x) := by
      simp only [Ring.sub_eq_add_neg, AddCommGroup.neg_add]; ac_rfl
    _ = half (y - x) := sub_half (y - x)

theorem midVal_gt_left {x y : R} (hxy : x < y) : x < midVal x y := by
  unfold midVal
  have hp : 0 < half (y - x) := half_pos (sub_pos_iff.mpr hxy)
  simpa only [AddCommMonoid.add_zero] using add_lt_right x hp

theorem midVal_lt_right {x y : R} (hxy : x < y) : midVal x y < y := by
  have hp : 0 < half (y - x) := half_pos (sub_pos_iff.mpr hxy)
  have heq : y - midVal x y = half (y - x) := midVal_right_sub x y
  rw [← heq] at hp
  exact sub_pos_iff.mp hp

def midPoint (x y : Point) (hxy : x.val < y.val) : Point :=
  ⟨midVal x.val y.val,
    le_trans x.property.1 (Preorder.le_of_lt (midVal_gt_left hxy)),
    le_trans (Preorder.le_of_lt (midVal_lt_right hxy)) y.property.2⟩

/-- Explicit dyadic grid value a + k*(b-a)/2^n at level n and index k. -/
def dyadicGrid (a b : R) (n k : Nat) : R :=
  a + (k : R) * ((b - a) / (order n : R))

theorem dyadicGrid_zero (a b : R) (n : Nat) : dyadicGrid a b n 0 = a := by
  unfold dyadicGrid
  rw [natCast_zero, Semiring.zero_mul, AddCommMonoid.add_zero]

theorem dyadicGrid_end (a b : R) (n : Nat) : dyadicGrid a b n (order n) = b := by
  unfold dyadicGrid
  have hne := order_cast_ne_zero (R := R) n
  calc
    a + (order n : R) * ((b - a) / (order n : R))
      = a + ((b - a) / (order n : R)) * (order n : R) := by rw [CommRing.mul_comm]
    _ = a + (b - a) := by rw [Field.div_mul_cancel hne]
    _ = b := by rw [Semiring.add_comm a _, AddCommGroup.sub_add_cancel]

theorem dyadicGrid_step (a b : R) (n k : Nat) :
    dyadicGrid a b n (k + 1) - dyadicGrid a b n k = (b - a) / (order n : R) := by
  unfold dyadicGrid
  rw [shared_left_sub, natCast_succ, Semiring.right_distrib, Semiring.one_mul,
    Semiring.add_comm ((k : R) * _) _, AddCommGroup.add_sub_cancel]

theorem dyadicGrid_mono {a b : R} (hab : a ≤ b) (n : Nat) {j k : Nat} (hjk : j ≤ k) :
    dyadicGrid a b n j ≤ dyadicGrid a b n k := by
  unfold dyadicGrid
  have hstep : 0 ≤ (b - a) / (order n : R) := by
    rw [Field.div_eq_mul_inv]
    exact mul_nonneg (sub_nonneg_iff.mpr hab) (Preorder.le_of_lt (inv_pos (order_cast_pos n)))
  exact add_le_add (le_refl a) (mul_le_right (natCast_mono hjk) hstep)

theorem dyadicGrid_strictMono {a b : R} (hab : a < b) (n : Nat) {j k : Nat} (hjk : j < k) :
    dyadicGrid a b n j < dyadicGrid a b n k := by
  unfold dyadicGrid
  have hstep : 0 < (b - a) / (order n : R) :=
    positive_div (sub_pos_iff.mpr hab) (order_cast_pos n)
  have hmul : (j : R) * ((b - a) / (order n : R)) < (k : R) * ((b - a) / (order n : R)) :=
    OrderedRing.mul_lt_mul_of_pos_right (natCast_strictMono hjk) hstep
  exact add_lt_right a hmul

theorem dyadicGrid_inUnit (a b : Point) (hab : a.val ≤ b.val) (n : Nat)
    {k : Nat} (hk : k ≤ order n) : InUnit (dyadicGrid a.val b.val n k) := by
  constructor
  · have h0 := dyadicGrid_mono hab n (Nat.zero_le k)
    rw [dyadicGrid_zero] at h0
    exact le_trans a.property.1 h0
  · have h1 := dyadicGrid_mono hab n hk
    rw [dyadicGrid_end] at h1
    exact le_trans h1 b.property.2

theorem dyadicGrid_even (a b : R) (n k : Nat) :
    dyadicGrid a b (n + 1) (2 * k) = dyadicGrid a b n k := by
  unfold dyadicGrid
  have hstep : (b - a) / (order (n + 1) : R) = half ((b - a) / (order n : R)) := by
    rw [order_cast_succ, div_two_mul _ _ (order_cast_ne_zero n)]
  rw [hstep, natCast_mul_two]
  have hm : ((1 + 1) * (k : R)) * half ((b - a) / (order n : R)) =
      (k : R) * ((1 + 1) * half ((b - a) / (order n : R))) := by ac_rfl
  rw [hm, two_mul_half]

theorem dyadicGrid_odd (a b : R) (n k : Nat) :
    dyadicGrid a b (n + 1) (2 * k + 1) =
      midVal (dyadicGrid a b n k) (dyadicGrid a b n (k + 1)) := by
  have hdiff : dyadicGrid a b n (k + 1) - dyadicGrid a b n k = (b - a) / (order n : R) :=
    dyadicGrid_step a b n k
  have hstep : (b - a) / (order (n + 1) : R) = half ((b - a) / (order n : R)) := by
    rw [order_cast_succ, div_two_mul _ _ (order_cast_ne_zero n)]
  unfold midVal
  rw [hdiff, ← dyadicGrid_even a b n k]
  unfold dyadicGrid
  rw [natCast_succ, hstep, Semiring.right_distrib, Semiring.one_mul, Semiring.add_assoc]

/-- Cell-by-cell midpoint bisection of any finite partition. -/
def bisect {a b : Point} : Partition a b → Partition a b
  | .nil a => .nil a
  | .cons (a := x) (b := y) hxy tail =>
    .cons (b := midPoint x y hxy) (midVal_gt_left hxy)
      (.cons (b := y) (midVal_lt_right hxy) (bisect tail))

theorem bisect_size {a b : Point} (p : Partition a b) :
    (bisect p).size = 2 * p.size := by
  induction p with
  | nil => rfl
  | cons _ tail ih =>
    simp only [bisect, Partition.size, ih]
    omega

theorem bisect_refines {a b : Point} (p : Partition a b) :
    Refines (bisect p) p := by
  induction p with
  | nil a => exact .nil a
  | @cons x y z hxy tail ih =>
    let m := midPoint x y hxy
    let cell : Partition x y :=
      .cons (b := m) (midVal_gt_left hxy) (.cons (midVal_lt_right hxy) (.nil y))
    exact Refines.cons hxy cell ih

theorem max_half (u v : R) :
    (if half u ≤ half v then half v else half u) =
      half (if u ≤ v then v else u) := by
  split
  · next hle =>
    split
    · next _ => rfl
    · next hnuv =>
      have hvu : v ≤ u := le_of_not_le hnuv
      exact le_antisymm (half_mono hvu) hle
  · next hnle =>
    split
    · next huv =>
      exact False.elim (hnle (half_mono huv))
    · next _ => rfl

theorem bisect_mesh {a b : Point} (p : Partition a b) :
    (bisect p).mesh = half p.mesh := by
  induction p with
  | nil => simp only [bisect, Partition.mesh, half_zero]
  | @cons x y z hxy tail ih =>
    let m := midPoint x y hxy
    have hw1 : m.val - x.val = half (y.val - x.val) := midVal_left_sub x.val y.val
    have hw2 : y.val - m.val = half (y.val - x.val) := midVal_right_sub x.val y.val
    change Partition.mesh (.cons (b := m) (midVal_gt_left hxy)
      (.cons (b := y) (midVal_lt_right hxy) (bisect tail))) =
      half (if y.val - x.val ≤ tail.mesh then tail.mesh else y.val - x.val)
    simp only [Partition.mesh, hw1, hw2, ih]
    by_cases hc : half (y.val - x.val) ≤ half tail.mesh
    · have hm := max_half (y.val - x.val) tail.mesh
      simp only [hc, if_true] at hm ⊢
      exact hm
    · have hrefl : half (y.val - x.val) ≤ half (y.val - x.val) := le_refl _
      have hm := max_half (y.val - x.val) tail.mesh
      simp only [hc, if_false, hrefl, if_true] at hm ⊢
      exact hm

def iterateBisect {a b : Point} : Nat → Partition a b → Partition a b
  | 0, p => p
  | n + 1, p => bisect (iterateBisect n p)

def basePartition (a b : Point) (hle : a.val ≤ b.val) : Partition a b :=
  if hEq : a.val = b.val then
    Subtype.ext hEq ▸ Partition.nil a
  else
    Partition.cons (WitnessedDifference.ConstructiveOrderedField.lt_of_le_of_ne hle hEq)
      (Partition.nil b)

/-- Level-n dyadic partition of [a,b] inside [0,1]. -/
def dyadicPartition (a b : Point) (hle : a.val ≤ b.val) (n : Nat) : Partition a b :=
  iterateBisect n (basePartition a b hle)

theorem iterateBisect_nil (a : Point) (n : Nat) :
    iterateBisect n (.nil a) = .nil a := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterateBisect, ih, bisect]

theorem basePartition_eq_nil {a b : Point} (hle : a.val ≤ b.val) (hEq : a = b) :
    basePartition a b hle = hEq ▸ .nil a := by
  subst hEq
  unfold basePartition
  simp only [dite_true]

theorem basePartition_of_lt {a b : Point} (hle : a.val ≤ b.val) (hab : a.val < b.val) :
    basePartition a b hle = .cons hab (.nil b) := by
  unfold basePartition
  have hne : a.val ≠ b.val := Preorder.ne_of_lt hab
  simp only [hne, dite_false]

theorem dyadicPartition_self (a : Point) (n : Nat) :
    dyadicPartition a a (le_refl a.val) n = .nil a := by
  unfold dyadicPartition
  rw [basePartition_eq_nil (le_refl a.val) rfl]
  exact iterateBisect_nil a n

theorem dyadicPartition_size_eq {a b : Point} (hle : a.val ≤ b.val)
    (hEq : a.val = b.val) (n : Nat) :
    (dyadicPartition a b hle n).size = 0 := by
  have hab : a = b := Subtype.ext hEq
  subst hab
  rw [dyadicPartition_self]
  rfl

theorem dyadicPartition_size_lt {a b : Point} (hle : a.val ≤ b.val)
    (hab : a.val < b.val) (n : Nat) :
    (dyadicPartition a b hle n).size = order n := by
  unfold dyadicPartition
  rw [basePartition_of_lt hle hab]
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterateBisect, bisect_size, ih, order]

theorem dyadic_refines (a b : Point) (hle : a.val ≤ b.val) (n : Nat) :
    Refines (dyadicPartition a b hle (n + 1)) (dyadicPartition a b hle n) :=
  bisect_refines (dyadicPartition a b hle n)

theorem basePartition_mesh (a b : Point) (hle : a.val ≤ b.val) :
    (basePartition a b hle).mesh = b.val - a.val := by
  by_cases hEq : a.val = b.val
  · have hab : a = b := Subtype.ext hEq
    subst hab
    rw [basePartition_eq_nil hle rfl, Partition.mesh, AddCommGroup.sub_self]
  · have hab : a.val < b.val :=
      WitnessedDifference.ConstructiveOrderedField.lt_of_le_of_ne hle hEq
    rw [basePartition_of_lt hle hab]
    have hpos : 0 < b.val - a.val := sub_pos_iff.mpr hab
    have hnle : ¬ b.val - a.val ≤ 0 := fun h0 => not_lt_of_le h0 hpos
    simp only [Partition.mesh, hnle, if_false]

theorem dyadic_mesh (a b : Point) (hle : a.val ≤ b.val) (n : Nat) :
    (dyadicPartition a b hle n).mesh = (b.val - a.val) / (order n : R) := by
  unfold dyadicPartition
  induction n with
  | zero =>
    simp only [iterateBisect, basePartition_mesh, order_cast_zero,
      Field.div_eq_mul_inv]
    have h1 : (1 : R)⁻¹ = 1 := by
      have hne : (1 : R) ≠ 0 := Preorder.ne_of_gt OrderedRing.zero_lt_one
      calc
        (1 : R)⁻¹ = 1 * (1 : R)⁻¹ := (Semiring.one_mul _).symm
        _ = 1 := Field.mul_inv_cancel hne
    rw [h1, Semiring.mul_one]
  | succ n ih =>
    simp only [iterateBisect, bisect_mesh, ih, order_cast_succ,
      div_two_mul _ _ (order_cast_ne_zero n)]

theorem dyadic_fine (a b : Point) (hle : a.val ≤ b.val) (n : Nat) :
    (dyadicPartition a b hle n).Fine ((b.val - a.val) / (order n : R)) := by
  rw [← dyadic_mesh a b hle n]
  exact fine_mesh _

/-- Ordered cut-point list of a partition, including both endpoints. -/
def partitionCuts {a b : Point} : Partition a b → List R
  | .nil a => [a.val]
  | .cons (a := x) _ tail => x.val :: partitionCuts tail

def bisectCuts : List R → List R
  | [] => []
  | [x] => [x]
  | x :: y :: rest => x :: midVal x y :: bisectCuts (y :: rest)

theorem cuts_head_tail {a b : Point} (p : Partition a b) :
    ∃ rest, partitionCuts p = a.val :: rest := by
  cases p with
  | nil a => exact ⟨[], rfl⟩
  | cons _ tail => exact ⟨partitionCuts tail, rfl⟩

theorem bisect_cuts {a b : Point} (p : Partition a b) :
    partitionCuts (bisect p) = bisectCuts (partitionCuts p) := by
  induction p with
  | nil a => rfl
  | @cons x y z hxy tail ih =>
    obtain ⟨rest, hrest⟩ := cuts_head_tail tail
    change x.val :: midVal x.val y.val :: partitionCuts (bisect tail) =
      bisectCuts (x.val :: partitionCuts tail)
    rw [ih, hrest]
    rfl

def gridCuts (f : Nat → R) (start : Nat) : Nat → List R
  | 0 => [f start]
  | m + 1 => f start :: gridCuts f (start + 1) m

theorem gridCuts_append_last (f : Nat → R) (start m : Nat) :
    gridCuts f start (m + 1) = gridCuts f start m ++ [f (start + m + 1)] := by
  induction m generalizing start with
  | zero =>
    simp only [gridCuts, Nat.add_zero]
    rfl
  | succ m ih =>
    rw [gridCuts, ih (start + 1), gridCuts, List.cons_append]
    have hidx : start + 1 + m + 1 = start + (m + 1) + 1 := by omega
    rw [hidx]

theorem gridCuts_eq_range (f : Nat → R) (start m : Nat) :
    gridCuts f start m = (List.range (m + 1)).map (fun j => f (start + j)) := by
  induction m with
  | zero =>
    simp [gridCuts, List.range_succ]
  | succ m ih =>
    have hr : List.range (m + 1 + 1) = List.range (m + 1) ++ [m + 1] := List.range_succ
    rw [gridCuts_append_last, ih, hr, List.map_append]
    simp [Nat.add_assoc]

theorem bisectCuts_dyadicGrid (u v : R) (n k m : Nat) :
    bisectCuts (gridCuts (dyadicGrid u v n) k m) =
      gridCuts (dyadicGrid u v (n + 1)) (2 * k) (2 * m) := by
  induction m generalizing k with
  | zero =>
    simp only [gridCuts, bisectCuts, dyadicGrid_even]
  | succ m ih =>
    have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
    have hk2 : 2 * k + 2 = 2 * (k + 1) := by omega
    rw [h2]
    change bisectCuts (dyadicGrid u v n k :: gridCuts (dyadicGrid u v n) (k + 1) m) =
      dyadicGrid u v (n + 1) (2 * k) ::
        dyadicGrid u v (n + 1) (2 * k + 1) ::
        gridCuts (dyadicGrid u v (n + 1)) (2 * k + 2) (2 * m)
    rw [hk2, ← ih (k + 1), dyadicGrid_even, dyadicGrid_odd]
    cases m <;> rfl

theorem dyadicPartition_cuts_self (a : Point) (n : Nat) :
    partitionCuts (dyadicPartition a a (le_refl a.val) n) = [a.val] := by
  rw [dyadicPartition_self]
  rfl

theorem dyadicPartition_cuts_lt {a b : Point} (hle : a.val ≤ b.val)
    (hab : a.val < b.val) (n : Nat) :
    partitionCuts (dyadicPartition a b hle n) =
      (List.range (order n + 1)).map (dyadicGrid a.val b.val n) := by
  have hgrid : partitionCuts (dyadicPartition a b hle n) =
      gridCuts (dyadicGrid a.val b.val n) 0 (order n) := by
    unfold dyadicPartition
    rw [basePartition_of_lt hle hab]
    induction n with
    | zero =>
      simp only [iterateBisect, partitionCuts, order, gridCuts, Nat.zero_add, dyadicGrid_zero]
      exact congrArg (a.val :: ·) (congrArg (· :: []) (dyadicGrid_end a.val b.val 0).symm)
    | succ n ih =>
      rw [iterateBisect, bisect_cuts, ih, bisectCuts_dyadicGrid, Nat.mul_zero, order]
  rw [hgrid, gridCuts_eq_range]
  apply List.map_congr_left
  intro j _
  rw [Nat.zero_add]

theorem dyadicPartition_endpoints (a b : Point) (n : Nat) :
    dyadicGrid a.val b.val n 0 = a.val ∧
    dyadicGrid a.val b.val n (order n) = b.val :=
  ⟨dyadicGrid_zero a.val b.val n, dyadicGrid_end a.val b.val n⟩

/-- Signed finite dyadic sum supporting arbitrary endpoint order on [0,1]. -/
def orientedDyadicSum (g : Point → R) (x y : Point) (n : Nat) : R :=
  if h : x.val ≤ y.val then (dyadicPartition x y h n).sum (linear g)
  else -(dyadicPartition y x (le_of_not_le h) n).sum (linear g)

theorem orientedDyadicSum_self (g : Point → R) (x : Point) (n : Nat) :
    orientedDyadicSum g x x n = 0 := by
  unfold orientedDyadicSum
  simp only [le_refl, dite_true, dyadicPartition_self, Partition.sum]

theorem orientedDyadicSum_forward (g : Point → R) {x y : Point}
    (hxy : x.val ≤ y.val) (n : Nat) :
    orientedDyadicSum g x y n = (dyadicPartition x y hxy n).sum (linear g) := by
  unfold orientedDyadicSum
  simp only [hxy, dite_true]

theorem orientedDyadicSum_reverse (g : Point → R) (x y : Point) (n : Nat) :
    orientedDyadicSum g y x n = -orientedDyadicSum g x y n := by
  by_cases hEq : x.val = y.val
  · have hxy : x = y := Subtype.ext hEq
    subst hxy
    simp only [orientedDyadicSum_self, AddCommGroup.neg_zero]
  · by_cases hle : x.val ≤ y.val
    · have hlt : x.val < y.val :=
        WitnessedDifference.ConstructiveOrderedField.lt_of_le_of_ne hle hEq
      have hnle : ¬ y.val ≤ x.val := fun hyx => not_lt_of_le hyx hlt
      unfold orientedDyadicSum
      simp only [hle, hnle, dite_true, dite_false]
    · have hyx : y.val ≤ x.val := le_of_not_le hle
      unfold orientedDyadicSum
      simp only [hle, hyx, dite_true, dite_false, AddCommGroup.neg_neg]

/-- Explicit Prop-valued Archimedean law: never smuggled into ordered-field instances. -/
def Archimedean (R : Type u) [Field R] [LT R] : Prop :=
  ∀ x : R, ∃ n : Nat, x < ((n : Nat) : R)

/-- Distinct Type-valued level selector when computational witness data is required. -/
structure ArchimedeanSelector (R : Type u) [Field R] [LT R] : Type u where
  select : (x : R) → {n : Nat // x < ((n : Nat) : R)}

theorem selector_archimedean {S : Type u} [Field S] [LT S]
    (sel : ArchimedeanSelector S) : Archimedean S :=
  fun x => ⟨(sel.select x).val, (sel.select x).property⟩

theorem dyadic_step_lt (hArch : Archimedean R) {L d : R} (hd : 0 < d) :
    ∃ N : Nat, ∀ n, N ≤ n → L / (order n : R) < d := by
  obtain ⟨N, hN⟩ := hArch (L / d)
  refine ⟨N, fun n hn => ?_⟩
  have hNo : L / d < (order n : R) :=
    Preorder.lt_of_lt_of_le (Preorder.lt_of_lt_of_le hN (natCast_mono hn))
      (Preorder.le_of_lt (natCast_lt_order n))
  have hm := OrderedRing.mul_lt_mul_of_pos_right hNo hd
  rw [Field.div_mul_cancel (Preorder.ne_of_gt hd)] at hm
  have hinv := inv_pos (order_cast_pos (R := R) n)
  have hm2 := OrderedRing.mul_lt_mul_of_pos_right hm hinv
  rw [← Field.div_eq_mul_inv L (order n : R),
    CommRing.mul_comm (order n : R) d, Semiring.mul_assoc,
    Field.mul_inv_cancel (order_cast_ne_zero n), Semiring.mul_one] at hm2
  exact hm2

theorem dyadic_cofinal (hArch : Archimedean R) (a b : Point) (hle : a.val ≤ b.val) :
    ∀ d, 0 < d → ∃ N, ∀ n, N ≤ n → (dyadicPartition a b hle n).Fine d := by
  intro d hd
  obtain ⟨N, hN⟩ := dyadic_step_lt hArch (L := b.val - a.val) hd
  exact ⟨N, fun n hn => fine_mono _ (dyadic_fine a b hle n) (Preorder.le_of_lt (hN n hn))⟩

/-- Cofinal dyadic schedule constructed from Archimedean R without completeness or choice. -/
def dyadicSchedule (hArch : Archimedean R) (a b : Point) (hle : a.val ≤ b.val) :
    Schedule a b where
  partition := dyadicPartition a b hle
  fine := dyadic_cofinal hArch a b hle

/-- Generic cofinal mesh family from Archimedean R alone. -/
def dyadicMeshFamily (hArch : Archimedean R) : MeshFamily R where
  schedule a b hle := dyadicSchedule hArch a b hle

/-- A fixed positive-length partition cannot form a cofinal schedule. -/
theorem fixed_partition_not_cofinal {a b : Point} (hab : a.val < b.val)
    (p : Partition a b) :
    ¬ (∀ d : R, 0 < d → ∃ N : Nat, ∀ n : Nat, N ≤ n → p.Fine d) := by
  intro hcof
  cases p with
  | nil => exact Preorder.lt_irrefl _ hab
  | @cons _ y _ hxy _ =>
    have hw : 0 < y.val - a.val := sub_pos_iff.mpr hxy
    obtain ⟨N, hN⟩ := hcof (half (y.val - a.val)) (half_pos hw)
    have hf := (hN N (Nat.le_refl N)).1
    exact not_lt_of_le hf (half_lt hw)

/-- Quantitative dyadic error bound L * w(L / 2^n) for forward endpoints. -/
theorem dyadic_error_bound (F g : Point → R) (w : Modulus R)
    (hF : LinearControl F g w) {a b : Point} (hle : a.val ≤ b.val) (n : Nat) :
    mag (F b - F a - (dyadicPartition a b hle n).sum (linear g)) ≤
      (b.val - a.val) * w.value ((b.val - a.val) / (order n : R)) := by
  have hb := finite_error_bound F g w hF (dyadicPartition a b hle n) (dyadic_fine a b hle n)
  simpa only [CommRing.mul_comm] using hb

/-- Quantitative dyadic error bound |y-x| * w(|y-x| / 2^n) for arbitrary endpoint order. -/
theorem oriented_dyadic_error_bound (F g : Point → R) (w : Modulus R)
    (hF : LinearControl F g w) (x y : Point) (n : Nat) :
    mag (increment F x y - orientedDyadicSum g x y n) ≤
      mag (y.val - x.val) * w.value (mag (y.val - x.val) / (order n : R)) := by
  by_cases hxy : x.val ≤ y.val
  · rw [orientedDyadicSum_forward g hxy n, mag_of_nonneg (sub_nonneg_iff.mpr hxy)]
    exact dyadic_error_bound F g w hF hxy n
  · have hyx : y.val ≤ x.val := le_of_not_le hxy
    unfold orientedDyadicSum
    simp only [hxy, dite_false]
    have heq : increment F x y - -(dyadicPartition y x hyx n).sum (linear g) =
        -(F x - F y - (dyadicPartition y x hyx n).sum (linear g)) := by
      unfold increment
      simp only [Ring.sub_eq_add_neg, AddCommGroup.neg_add, AddCommGroup.neg_neg]
      ac_rfl
    rw [heq, mag_neg, mag_sub_swap y.val x.val, mag_of_nonneg (sub_nonneg_iff.mpr hyx)]
    exact dyadic_error_bound F g w hF hyx n

theorem dyadic_affine_exact (c k : R) {a b : Point} (hle : a.val ≤ b.val) (n : Nat) :
    (dyadicPartition a b hle n).sum (linear (fun _ => c)) =
      increment (fun t : Point => c * t.val + k) a b := by
  have h := dyadic_error_bound (fun t : Point => c * t.val + k) (fun _ => c)
    zeroModulus (affine_control c k) hle n
  change mag (increment (fun t : Point => c * t.val + k) a b -
    (dyadicPartition a b hle n).sum (linear (fun _ => c))) ≤
    (b.val - a.val) * 0 at h
  rw [Semiring.mul_zero] at h
  by_cases he : (dyadicPartition a b hle n).sum (linear (fun _ => c)) =
      increment (fun t : Point => c * t.val + k) a b
  · exact he
  · have hne : increment (fun t : Point => c * t.val + k) a b -
        (dyadicPartition a b hle n).sum (linear (fun _ => c)) ≠ 0 :=
      fun hz => he (AddCommGroup.sub_eq_zero_iff.mp hz).symm
    exact False.elim (not_lt_of_le h (mag_pos hne))

theorem oriented_dyadic_affine_exact (c k : R) (x y : Point) (n : Nat) :
    orientedDyadicSum (fun _ => c) x y n =
      increment (fun t : Point => c * t.val + k) x y := by
  by_cases hxy : x.val ≤ y.val
  · rw [orientedDyadicSum_forward _ hxy n, dyadic_affine_exact c k hxy n]
  · have hyx : y.val ≤ x.val := le_of_not_le hxy
    unfold orientedDyadicSum
    simp only [hxy, dite_false]
    rw [dyadic_affine_exact c k hyx n]
    unfold increment
    rw [AddCommGroup.neg_sub]

def cellSq : Point → Point → R := fun x y => (y.val - x.val) * (y.val - x.val)

theorem two_half_sq (w : R) : half w * half w + half w * half w = half (w * w) := by
  have h1 : half w * half w + half w * half w = (1 + 1) * (half w * half w) := by
    rw [Semiring.right_distrib, Semiring.one_mul]
  have h2 : (1 + 1) * (half w * half w) = ((1 + 1) * half w) * half w := by ac_rfl
  have h3 : w * half w = half (w * w) := by
    unfold half
    simp only [Field.div_eq_mul_inv, Semiring.mul_assoc]
  rw [h1, h2, two_mul_half, h3]

theorem bisect_sum_sq {a b : Point} (p : Partition a b) :
    (bisect p).sum cellSq = half (p.sum cellSq) := by
  induction p with
  | nil => simp only [bisect, Partition.sum, half_zero]
  | @cons x y z hxy tail ih =>
    let m := midPoint x y hxy
    have hw1 : m.val - x.val = half (y.val - x.val) := midVal_left_sub x.val y.val
    have hw2 : y.val - m.val = half (y.val - x.val) := midVal_right_sub x.val y.val
    change cellSq x m + (cellSq m y + (bisect tail).sum cellSq) =
      half (cellSq x y + tail.sum cellSq)
    rw [ih]
    dsimp only [cellSq]
    rw [hw1, hw2, ← Semiring.add_assoc, two_half_sq]
    unfold half
    rw [quotient_add]

theorem dyadic_sum_sq (a b : Point) (hle : a.val ≤ b.val) (n : Nat) :
    (dyadicPartition a b hle n).sum cellSq =
      ((b.val - a.val) * (b.val - a.val)) / (order n : R) := by
  unfold dyadicPartition
  induction n with
  | zero =>
    simp only [iterateBisect, order_cast_zero]
    have h1 : ((b.val - a.val) * (b.val - a.val)) / (1 : R) =
        (b.val - a.val) * (b.val - a.val) := by
      have hne : (1 : R) ≠ 0 := Preorder.ne_of_gt OrderedRing.zero_lt_one
      calc
        ((b.val - a.val) * (b.val - a.val)) / (1 : R) =
          (((b.val - a.val) * (b.val - a.val)) / (1 : R)) * 1 := (Semiring.mul_one _).symm
        _ = (b.val - a.val) * (b.val - a.val) := Field.div_mul_cancel hne
    rw [h1]
    by_cases hEq : a.val = b.val
    · have hab : a = b := Subtype.ext hEq
      subst hab
      rw [basePartition_eq_nil hle rfl, Partition.sum, AddCommGroup.sub_self, Semiring.mul_zero]
    · have hab : a.val < b.val :=
        WitnessedDifference.ConstructiveOrderedField.lt_of_le_of_ne hle hEq
      rw [basePartition_of_lt hle hab, Partition.sum, Partition.sum, AddCommMonoid.add_zero]
      rfl
  | succ n ih =>
    rw [iterateBisect, bisect_sum_sq, ih, order_cast_succ,
      div_two_mul _ _ (order_cast_ne_zero n)]

theorem sum_congr_cells {a b : Point} (p : Partition a b) (A B : Point → Point → R)
    (hAB : ∀ x y, A x y = B x y) : p.sum A = p.sum B := by
  induction p with
  | nil => rfl
  | cons _ tail ih => simp only [Partition.sum, hAB, ih]

theorem sum_neg_cells {a b : Point} (p : Partition a b) (A : Point → Point → R) :
    p.sum (fun x y => -A x y) = -p.sum A := by
  induction p with
  | nil => simp only [Partition.sum, AddCommGroup.neg_zero]
  | cons _ tail ih => simp only [Partition.sum, ih, AddCommGroup.neg_add]

theorem dyadic_square_remainder {a b : Point} (hle : a.val ≤ b.val) (n : Nat) :
    (dyadicPartition a b hle n).sum (remainder squareCurve squareSlope) =
      ((b.val - a.val) * (b.val - a.val)) / (order n : R) := by
  rw [sum_congr_cells _ _ cellSq square_remainder, dyadic_sum_sq]

theorem dyadic_bowl_remainder (c : R) {a b : Point} (hle : a.val ≤ b.val) (n : Nat) :
    (dyadicPartition a b hle n).sum (remainder (bowlCurve c) (bowlSlope c)) =
      ((b.val - a.val) * (b.val - a.val)) / (order n : R) := by
  rw [sum_congr_cells _ _ cellSq (bowl_remainder c), dyadic_sum_sq]

theorem dyadic_peak_remainder {a b : Point} (hle : a.val ≤ b.val) (n : Nat) :
    (dyadicPartition a b hle n).sum (remainder peakCurve peakSlope) =
      -(((b.val - a.val) * (b.val - a.val)) / (order n : R)) := by
  rw [sum_congr_cells _ _ (fun x y => -cellSq x y) peak_remainder, sum_neg_cells, dyadic_sum_sq]

theorem mul_div_right_assoc (x y z : R) : x * (y / z) = (x * y) / z := by
  simp only [Field.div_eq_mul_inv, Semiring.mul_assoc]

theorem dyadic_square_error_bound {a b : Point} (hle : a.val ≤ b.val) (n : Nat) :
    mag (squareCurve b - squareCurve a -
      (dyadicPartition a b hle n).sum (linear squareSlope)) ≤
      ((b.val - a.val) * (b.val - a.val)) / (order n : R) := by
  have hb := dyadic_error_bound squareCurve squareSlope identityModulus square_control hle n
  simpa only [identityModulus, mul_div_right_assoc] using hb

theorem dyadic_bowl_error_bound (c : R) {a b : Point} (hle : a.val ≤ b.val) (n : Nat) :
    mag (bowlCurve c b - bowlCurve c a -
      (dyadicPartition a b hle n).sum (linear (bowlSlope c))) ≤
      ((b.val - a.val) * (b.val - a.val)) / (order n : R) := by
  have hb := dyadic_error_bound (bowlCurve c) (bowlSlope c) identityModulus (bowl_control c) hle n
  simpa only [identityModulus, mul_div_right_assoc] using hb

theorem dyadic_peak_error_bound {a b : Point} (hle : a.val ≤ b.val) (n : Nat) :
    mag (peakCurve b - peakCurve a -
      (dyadicPartition a b hle n).sum (linear peakSlope)) ≤
      ((b.val - a.val) * (b.val - a.val)) / (order n : R) := by
  have hb := dyadic_error_bound peakCurve peakSlope identityModulus peak_control hle n
  simpa only [identityModulus, mul_div_right_assoc] using hb

/-- Dyadic sums converge to F(b)-F(a) under Archimedean R + LinearControl, without Completion R. -/
theorem dyadic_converges_to_increment (hArch : Archimedean R)
    (F g : Point → R) (w : Modulus R) (hF : LinearControl F g w)
    {a b : Point} (hle : a.val ≤ b.val) :
    SeqLimit (fun n => (dyadicPartition a b hle n).sum (linear g)) (F b - F a) :=
  sum_limit_sequence (primitive_sum_limit F g w hF a b) (dyadicSchedule hArch a b hle)

theorem seq_neg {s : Nat → R} {l : R} (hl : SeqLimit s l) :
    SeqLimit (fun n => -s n) (-l) := by
  intro e he
  obtain ⟨N, hN⟩ := hl e he
  refine ⟨N, fun n hn => ?_⟩
  have heq : -s n - -l = -(s n - l) := by
    simp only [Ring.sub_eq_add_neg, AddCommGroup.neg_add, AddCommGroup.neg_neg]
  rw [heq, mag_neg]
  exact hN n hn

theorem oriented_dyadic_converges (hArch : Archimedean R)
    (F g : Point → R) (w : Modulus R) (hF : LinearControl F g w)
    (x y : Point) :
    SeqLimit (fun n => orientedDyadicSum g x y n) (F y - F x) := by
  by_cases hxy : x.val ≤ y.val
  · have hconv := dyadic_converges_to_increment hArch F g w hF hxy
    have hfun : (fun n => orientedDyadicSum g x y n) =
        (fun n => (dyadicPartition x y hxy n).sum (linear g)) := by
      funext n; exact orientedDyadicSum_forward g hxy n
    rw [hfun]
    exact hconv
  · have hyx : y.val ≤ x.val := le_of_not_le hxy
    have hconv := seq_neg (dyadic_converges_to_increment hArch F g w hF hyx)
    rw [AddCommGroup.neg_sub] at hconv
    have hfun : (fun n => orientedDyadicSum g x y n) =
        (fun n => -(dyadicPartition y x hyx n).sum (linear g)) := by
      funext n; unfold orientedDyadicSum; simp only [hxy, dite_false]
    rw [hfun]
    exact hconv

theorem dyadic_accumulation_eq (hArch : Archimedean R) (K : Completion R)
    (F g : Point → R) (w v : Modulus R) (hg : Variation g w) (hF : LinearControl F g v)
    {a b : Point} (hle : a.val ≤ b.val) :
    accumulation K (dyadicSchedule hArch a b hle) g w hg = F b - F a :=
  integrate_derivative K (dyadicSchedule hArch a b hle) F g w v hg hF

/-! ### Constructive Archimedean witness and cofinal mesh family on Q -/

open WitnessedDifference.FiniteHermitianization
open WitnessedDifference.ConstructiveRationalHost

def rawUpperNat (a : RawRat) : Nat := (a.num / a.den + 1).toNat

theorem raw_ediv_invariant {a b : RawRat} (hab : RawRat.equiv a b) :
    a.num / a.den = b.num / b.den := by
  dsimp [RawRat.equiv] at hab
  let qa := a.num / a.den
  let ra := a.num % a.den
  let qb := b.num / b.den
  let rb := b.num % b.den
  have ha_div : a.den * qa + ra = a.num := Int.mul_ediv_add_emod a.num a.den
  have hb_div : b.den * qb + rb = b.num := Int.mul_ediv_add_emod b.num b.den
  have hra0 : 0 ≤ ra := Int.emod_nonneg a.num (Int.ne_of_gt a.den_pos)
  have hra1 : ra < a.den := Int.emod_lt_of_pos a.num a.den_pos
  have hrb0 : 0 ≤ rb := Int.emod_nonneg b.num (Int.ne_of_gt b.den_pos)
  have hrb1 : rb < b.den := Int.emod_lt_of_pos b.num b.den_pos
  have ha_pos := a.den_pos
  have hb_pos := b.den_pos
  have hprod_pos : 0 < a.den * b.den := Int.mul_pos ha_pos hb_pos
  have hrab_lt : ra * b.den < a.den * b.den := by
    have hm : (ra + 1) * b.den ≤ a.den * b.den :=
      Int.mul_le_mul_of_nonneg_right hra1 (Int.le_of_lt hb_pos)
    have hd : (ra + 1) * b.den = ra * b.den + b.den := by int_ring
    omega
  have hrba_lt : rb * a.den < a.den * b.den := by
    have hm : (rb + 1) * a.den ≤ b.den * a.den :=
      Int.mul_le_mul_of_nonneg_right hrb1 (Int.le_of_lt ha_pos)
    have hd : (rb + 1) * a.den = rb * a.den + a.den := by int_ring
    have hc : b.den * a.den = a.den * b.den := Int.mul_comm _ _
    omega
  have hrab_nn : 0 ≤ ra * b.den := Int.mul_nonneg hra0 (Int.le_of_lt hb_pos)
  have hrba_nn : 0 ≤ rb * a.den := Int.mul_nonneg hrb0 (Int.le_of_lt ha_pos)
  have heq : (a.den * b.den) * qa + ra * b.den = (a.den * b.den) * qb + rb * a.den := by
    calc
      (a.den * b.den) * qa + ra * b.den = (a.den * qa + ra) * b.den := by int_ring
      _ = a.num * b.den := by rw [ha_div]
      _ = b.num * a.den := hab
      _ = (b.den * qb + rb) * a.den := by rw [← hb_div]
      _ = (a.den * b.den) * qb + rb * a.den := by int_ring
  if hlt : qa < qb then
    have hstep : (a.den * b.den) * (qa + 1) ≤ (a.den * b.den) * qb :=
      Int.mul_le_mul_of_nonneg_left hlt (Int.le_of_lt hprod_pos)
    have hd : (a.den * b.den) * (qa + 1) = (a.den * b.den) * qa + a.den * b.den := by int_ring
    omega
  else if hgt : qb < qa then
    have hstep : (a.den * b.den) * (qb + 1) ≤ (a.den * b.den) * qa :=
      Int.mul_le_mul_of_nonneg_left hgt (Int.le_of_lt hprod_pos)
    have hd : (a.den * b.den) * (qb + 1) = (a.den * b.den) * qb + a.den * b.den := by int_ring
    omega
  else
    omega

theorem rawUpperNat_resp {a b : RawRat} (hab : RawRat.equiv a b) :
    rawUpperNat a = rawUpperNat b := by
  unfold rawUpperNat
  rw [raw_ediv_invariant hab]

def ratUpperNat (x : Q) : Nat :=
  Quotient.lift rawUpperNat (fun _ _ => rawUpperNat_resp) x

theorem int_le_ofNat_toNat (z : Int) : z ≤ Int.ofNat z.toNat := by
  cases z with
  | ofNat n => exact Int.le_refl _
  | negSucc n => exact Int.le_trans (Int.le_of_lt (Int.negSucc_lt_zero n)) (Int.natCast_nonneg 0)

theorem ratUpperNat_spec (x : Q) : x < ((ratUpperNat x : Nat) : Q) := by
  induction x using Quotient.ind
  rename_i a
  change a.num * 1 < Int.ofNat (rawUpperNat a) * a.den
  unfold rawUpperNat
  have hdiv : a.den * (a.num / a.den) + a.num % a.den = a.num :=
    Int.mul_ediv_add_emod a.num a.den
  have hrem : a.num % a.den < a.den := Int.emod_lt_of_pos a.num a.den_pos
  have hpos := a.den_pos
  have htoNat : a.num / a.den + 1 ≤ Int.ofNat (a.num / a.den + 1).toNat :=
    int_le_ofNat_toNat (a.num / a.den + 1)
  have hmul : (a.num / a.den + 1) * a.den ≤ Int.ofNat (a.num / a.den + 1).toNat * a.den :=
    Int.mul_le_mul_of_nonneg_right htoNat (Int.le_of_lt hpos)
  have hexp : (a.num / a.den + 1) * a.den = a.den * (a.num / a.den) + a.den := by int_ring
  omega

/-- Computable Type-valued Archimedean level selector on Q (zero Classical.choice). -/
def ratArchimedeanSelector : ArchimedeanSelector Q where
  select x := ⟨ratUpperNat x, ratUpperNat_spec x⟩

theorem rat_archimedean : Archimedean Q :=
  selector_archimedean ratArchimedeanSelector

def ratDyadicSchedule (a b : UnitPoint Q) (hle : a.val ≤ b.val) : Schedule a b :=
  dyadicSchedule rat_archimedean a b hle

/-- Inhabited cofinal mesh family on Q without constructing Completion Q. -/
def ratMeshFamily : MeshFamily Q :=
  dyadicMeshFamily rat_archimedean

theorem rat_dyadic_converges (F g : UnitPoint Q → Q) (w : Modulus Q)
    (hF : LinearControl F g w) {a b : UnitPoint Q} (hle : a.val ≤ b.val) :
    SeqLimit (fun n => (dyadicPartition a b hle n).sum (linear g)) (F b - F a) :=
  sum_limit_sequence (primitive_sum_limit F g w hF a b) (ratDyadicSchedule a b hle)

theorem rat_oriented_dyadic_converges (F g : UnitPoint Q → Q) (w : Modulus Q)
    (hF : LinearControl F g w) (x y : UnitPoint Q) :
    SeqLimit (fun n => orientedDyadicSum g x y n) (F y - F x) :=
  oriented_dyadic_converges rat_archimedean F g w hF x y

theorem rat_peak_dyadic_converges {a b : UnitPoint Q} (hle : a.val ≤ b.val) :
    SeqLimit (fun n => (dyadicPartition a b hle n).sum (linear peakSlope))
      (peakCurve b - peakCurve a) :=
  rat_dyadic_converges peakCurve peakSlope identityModulus peak_control hle

theorem dyadicMeshFamily_cofinal (hArch : Archimedean R)
    (a b : Point) (hle : a.val ≤ b.val) {d : R} (hd : 0 < d) :
    ∃ N : Nat, ∀ n, N ≤ n → ((dyadicMeshFamily hArch).schedule a b hle |>.partition n).Fine d :=
  ((dyadicMeshFamily hArch).schedule a b hle).fine d hd

theorem ratDyadicSchedule_cofinal (a b : UnitPoint Q) (hle : a.val ≤ b.val) {d : Q} (hd : 0 < d) :
    ∃ N : Nat, ∀ n, N ≤ n → ((ratDyadicSchedule a b hle).partition n).Fine d :=
  (ratDyadicSchedule a b hle).fine d hd

theorem ratMeshFamily_cofinal (a b : UnitPoint Q) (hle : a.val ≤ b.val) {d : Q} (hd : 0 < d) :
    ∃ N : Nat, ∀ n, N ≤ n → ((ratMeshFamily.schedule a b hle).partition n).Fine d :=
  (ratMeshFamily.schedule a b hle).fine d hd

end F2DyadicSchedules
