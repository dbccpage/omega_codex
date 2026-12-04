import MUBFullBridge.MatrixEvidenceShard
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination

/-! An exact certificate for a complex integer matrix product. Encode each row
as a polynomial at a positive integer base. The difference of every proposed
and actual coefficient has magnitude below the base. Successive remainder and
quotient steps then force each coefficient difference to vanish.

The task is equality of every column of one length-`n` Gaussian product row.
The comparison class consists of proposed rows whose real and imaginary
coefficients are bounded by `2*n*c*d`, with input component bounds `c` and `d`.
For the cost measured by the positional radix, `base > 4*n*c*d` suffices. -/
namespace MUBFullBridge.PackedRows
open Finset MatrixEvidence

/-- Positional value for signed integer coefficients in ascending order. -/
def pack (base : Nat) (n : Nat) (f : Nat → Int) : Int :=
  ∑ i ∈ range n, f i * (base : Int)^i

private theorem pack_cons (b n : Nat) (f : Nat → Int) :
    pack b (n+1) f = f 0 + b * pack b n (fun i => f (i+1)) := by
  simp only [pack, sum_range_succ', pow_zero, mul_one, Finset.mul_sum, pow_succ']
  rw [add_comm (f 0)]
  congr 1
  apply sum_congr rfl
  intro i _
  ac_rfl

/-- Positional equality identifies every coefficient when differences fit in one digit. -/
theorem pack_injective (b n : Nat) (hb : 0 < b) (f g : Nat → Int)
    (h : ∀ j < n, (f j-g j).natAbs < b)
    (he : pack b n f = pack b n g) : ∀ j < n, f j = g j := by
  induction n generalizing f g with
  | zero => simp
  | succ n ih =>
    rw [pack_cons, pack_cons] at he
    have hd : (b : Int) ∣ f 0 - g 0 := by
      refine ⟨pack b n (fun j => g (j+1)) - pack b n (fun j => f (j+1)), ?_⟩
      linear_combination he
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using h 0 (by omega))
    have h0 : f 0 = g 0 := sub_eq_zero.mp hz
    rw [h0, add_right_inj] at he
    have tb : (b : Int) ≠ 0 := by omega
    have ht := mul_left_cancel₀ tb he
    intro j hj
    cases j with
    | zero => exact h0
    | succ j => exact ih _ _ (fun i hi => h (i+1) (by omega)) ht j (by omega)

def packG (base n : Nat) (f : Nat → Gauss) : Gauss :=
  (pack base n (fun i => (f i).1), pack base n (fun i => (f i).2))

private theorem packG_add (b n : Nat) (f g : Nat → Gauss) :
    packG b n (fun i => Gauss.add (f i) (g i)) =
      Gauss.add (packG b n f) (packG b n g) := by
  simp [packG, pack, Gauss.add, add_mul, sum_add_distrib]

private theorem packG_mul (b n : Nat) (z : Gauss) (f : Nat → Gauss) :
    packG b n (fun i => Gauss.mul z (f i)) = Gauss.mul z (packG b n f) := by
  simp only [packG, pack, Gauss.mul, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib,
    Finset.mul_sum, mul_assoc]

private theorem add_last (n : Nat) (f : Nat → Gauss) :
    Gauss.sum (n+1) f = Gauss.add (Gauss.sum n f) (f n) := by
  simp [Gauss.sum, List.range_succ, List.foldl_append]

private theorem packG_sum (b n m : Nat) (f : Nat → Nat → Gauss) :
    packG b n (fun j => Gauss.sum m (fun k => f k j)) =
      Gauss.sum m (fun k => packG b n (f k)) := by
  induction m with
  | zero => simp [Gauss.sum, packG, pack]
  | succ m ih => simp only [add_last, packG_add, ih]

theorem pack_product_row (base n m : Nat) (l : Nat → Gauss) (q : Nat → Nat → Gauss) :
    packG base m (fun j => Gauss.sum n (fun k => Gauss.mul (l k) (q k j))) =
      Gauss.sum n (fun k => Gauss.mul (l k) (packG base m (q k))) := by
  rw [packG_sum]
  simp only [packG_mul]

def small (cap : Nat) (z : Gauss) : Prop := z.1.natAbs ≤ cap ∧ z.2.natAbs ≤ cap

private theorem small_mul {x y : Gauss} {c d : Nat} (hx : small c x) (hy : small d y) :
    small (2*(c*d)) (Gauss.mul x y) := by
  have hh {a b : Int} (ha : a.natAbs ≤ c) (hb : b.natAbs ≤ d) :
      (a*b).natAbs ≤ c*d := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul ha hb
  constructor
  · exact (Int.natAbs_sub_le _ _).trans <| (Nat.add_le_add (hh hx.1 hy.1) (hh hx.2 hy.2)).trans
      (by omega)
  · exact (Int.natAbs_add_le _ _).trans <| (Nat.add_le_add (hh hx.1 hy.2) (hh hx.2 hy.1)).trans
      (by omega)

private theorem small_sum (n cap : Nat) (f : Nat → Gauss) (h : ∀ i < n, small cap (f i)) :
    small (n*cap) (Gauss.sum n f) := by
  induction n with
  | zero => simp [Gauss.sum, small]
  | succ n ih =>
    have hn := h n (by omega)
    have hs := ih (fun i hi => h i (by omega))
    rw [add_last, Nat.succ_mul]
    exact ⟨(Int.natAbs_add_le _ _).trans (Nat.add_le_add hs.1 hn.1),
      (Int.natAbs_add_le _ _).trans (Nat.add_le_add hs.2 hn.2)⟩

/-- Certify every column of one proposed product row with a single Gaussian
integer equality and component bounds on its inputs and outputs. -/
theorem row_check (base n m c d : Nat) (l : Nat → Gauss) (q : Nat → Nat → Gauss)
    (proposed : Nat → Gauss) (hl : ∀ k < n, small c (l k))
    (hq : ∀ k < n, ∀ j < m, small d (q k j))
    (hp : ∀ j < m, small (n*(2*(c*d))) (proposed j))
    (capacity : 2*(n*(2*(c*d))) < base)
    (check : packG base m proposed = Gauss.sum n (fun k => Gauss.mul (l k) (packG base m (q k)))) :
    ∀ j < m, proposed j = Gauss.sum n (fun k => Gauss.mul (l k) (q k j)) := by
  let actual := fun j => Gauss.sum n (fun k => Gauss.mul (l k) (q k j))
  have calcPack : packG base m proposed = packG base m actual :=
    check.trans (pack_product_row base n m l q).symm
  have ha (j) (hj : j < m) : small (n*(2*(c*d))) (actual j) :=
    small_sum _ _ _ (fun k hk => small_mul (hl k hk) (hq k hk j hj))
  have diff {x y : Int} (hx : x.natAbs ≤ n*(2*(c*d))) (hy : y.natAbs ≤ n*(2*(c*d))) :
      (x-y).natAbs < base :=
    (Int.natAbs_sub_le _ _).trans_lt <| lt_of_le_of_lt (Nat.add_le_add hx hy) (by omega)
  intro j hj
  apply Prod.ext
  · exact pack_injective _ _ (by omega) _ _ (fun t ht => diff (hp t ht).1 (ha t ht).1)
      (congrArg Prod.fst calcPack) j hj
  · exact pack_injective _ _ (by omega) _ _ (fun t ht => diff (hp t ht).2 (ha t ht).2)
      (congrArg Prod.snd calcPack) j hj

private theorem sum_congr (n : Nat) (f g : Nat → Gauss) (h : ∀ k < n, f k = g k) :
    Gauss.sum n f = Gauss.sum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Gauss.sum, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    congr 1
    · exact ih (fun k hk => h _ (by omega))
    · exact h _ (by omega)

/-- The checked proposed table equals the ordinary Gaussian integer matrix product. -/
theorem verified_product (base c d : Nat) (l q proposed : Dense) (words : Nat → Gauss)
    (hl : ∀ i < l.rows, ∀ k < l.cols, small c (l.get i k))
    (hq : ∀ k < l.cols, ∀ j < q.cols, small d (q.get k j))
    (hp : ∀ i < l.rows, ∀ j < q.cols, small (l.cols*(2*(c*d))) (proposed.get i j))
    (hw : ∀ k < l.cols, words k = packG base q.cols (q.get k))
    (hr : ∀ i < l.rows, packG base q.cols (proposed.get i) =
      Gauss.sum l.cols (fun k => Gauss.mul (l.get i k) (words k)))
    (capacity : 2*(l.cols*(2*(c*d))) < base) :
    Dense.table l.rows q.cols proposed.get = l.product q := by
  unfold Dense.product Dense.table
  apply congrArg (Dense.fromRows _ _)
  apply congrArg List.toArray
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.mp hi
  apply congrArg List.toArray
  apply List.map_congr_left
  intro j hj
  apply row_check base l.cols q.cols c d (l.get i) q.get (proposed.get i) (hl i hi') hq
    (hp i hi') capacity _ j (List.mem_range.mp hj)
  exact (hr i hi').trans <| sum_congr _ _ _ fun k hk => by rw [hw k hk]

structure Evidence where
  product : Dense
  words : List Gauss

open Lean Elab Term Meta

/-- Generate the proposed product and the signed words from one indexed source
record. The numbers acquire their certificate in `verified_product`. -/
elab "packedRows% " file:str arc:num first:num count:num index:num width:num : term => do
  let p ← readAddressed (← getFileName) file.getString arc.getNat first.getNat count.getNat index.getNat
  let ztype := Lean.mkConst ``Int
  let pair := mkApp2 (Lean.mkConst ``Prod [0,0]) ztype ztype
  let base : Int := 2^width.getNat
  let words := (List.range p.q.rows).map fun i =>
    let row := (List.range p.q.cols).map (p.q.get i)
    let encode (xs : List Int) := xs.foldr (fun v acc => v + acc*base) 0
    mkApp4 (Lean.mkConst ``Prod.mk [0,0]) ztype ztype
      (mkIntLit (encode (row.map Prod.fst))) (mkIntLit (encode (row.map Prod.snd)))
  let matrix ← liftM (denseLit (p.l.product p.q))
  let packed ← liftM (mkListLit pair words)
  return mkApp2 (Lean.mkConst ``Evidence.mk) matrix packed

#print axioms verified_product

end MUBFullBridge.PackedRows
