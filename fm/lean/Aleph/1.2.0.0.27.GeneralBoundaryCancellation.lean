/-!
# Aleph.«1.2.0.0.27.GeneralBoundaryCancellation»

Absorbed from `fm/lean/AnomalonCosmos/loose_files/GeneralBoundaryCancellation.lean`.
Declarations keep their source statements and namespaces.
Terms are the hypotheses of each declaration.
The reading address `1.2.0.0.27.GeneralBoundaryCancellation` is a filing address.
-/

/-!
# General signed boundary cancellation on list cells

Source: repository 19L57G1 at revision `217130a`, path
`lean4/Derivation/BoundaryCancellation.lean` (statements
`d2_zero_unrestricted`, `signless_countermodel`,
`signless_countermodel_dim3`, `illformed_countermodel`), together with the
chain calculus `sgn`, `facets`, `bdN`, `pushN`, `coeffN`, `ascB` from
`lean4/Derivation/LadderGeneral.lean` at the same revision.  Only the
smallest piece is reconstructed here, core-only and without imports.

## Layer

Formal distinction.  This is a list-level chain identity: for every list
`σ : List Nat` and every `τ : List Nat`,

    `coeffN τ (pushN (bdN σ)) = 0`        (`d2_zero_unrestricted`).

The argument is the deletion-order pairing.  The composite is a rectangle
of signed terms indexed by ordered position pairs `(i, j)`.  For `a < b`
the pairs `(b, a)` and `(a, b - 1)` name the same codimension-two list
(`eraseIdx_swap`) with opposite signs (`sgn_cancel`); the rectangle is
split at the diagonal and the upper triangle is transposed exactly
(`tri_transpose`), so every term meets its partner.

## Admissions (declared inputs, not derived)

* `S0_lean_core_host` — Lean 4 core as the host logic.
* `M1_carrier_multiplicity` — integer coefficients on chains, collected
  by `coeffN` as a left fold of `Int` addition.
* Declared alternating sign convention `sgn i = (-1)^i`.
* Declared cell encoding: a cell is a `List Nat`; its `i`-th facet is
  `σ.eraseIdx i`.

Nothing here derives the signs: `signless_countermodel` and
`signless_countermodel_dim3` exhibit ascending cells on which the same
composite with every sign replaced by `1` carries coefficient `2`, so the
vanishing is a statement about the declared sign convention over `Int`
(it is not a claim about every coefficient system; characteristic two
changes the signless calculation).

## What strict ascent does not do

`d2_zero_unrestricted` holds for every list, repeated vertices included.
`illformed_countermodel` decides that the pseudo-cell `[0, 0, 1]` still
cancels at every vertex, while two distinct deletion positions give the
same facet and the codimension-two slot `[0]` collects four ordered
terms instead of the two collected for `[0, 1, 2]`.  The legacy
statement `d2_zero_general`, whose ascent and length hypotheses were
unused, and the legacy dimension-2/3/4 conjunction are deliberately not
reproduced.

## Relation to other modules

`LocalGlobalObstruction.boundary_cancellation_tet_signed` carries the
tetrahedron instance on explicit cochains; this module carries the
general list-level case in every dimension.  It does not discharge
IMG-01: no non-abelian presheaf cohomology and no cochain-complex
exactness beyond this chain identity is stated here.

No "minimum" is claimed in this module.
-/

namespace WitnessedDifference.GeneralBoundaryCancellation

/-! ## 1. Declared chain calculus -/

/-- Declared alternating sign `(-1)^i` over `Int`. -/
def sgn (i : Nat) : Int := if i % 2 = 0 then 1 else -1

/-- The facets of a list cell: delete one position. -/
def facets (σ : List Nat) : List (List Nat) :=
  (List.range σ.length).map σ.eraseIdx

/-- Strict ascent of a list cell. -/
def ascB : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => (decide (a < b)) && ascB (b :: t)

/-- The signed boundary of one cell. -/
def bdN (σ : List Nat) : List (Int × List Nat) :=
  (List.range σ.length).map (fun i => (sgn i, σ.eraseIdx i))

/-- Pushforward of a chain one dimension down. -/
def pushN (ch : List (Int × List Nat)) : List (Int × List Nat) :=
  ch.flatMap (fun p => (bdN p.2).map (fun q => (p.1 * q.1, q.2)))

/-- Coefficient of `τ` in a chain. -/
def coeffN (τ : List Nat) (ch : List (Int × List Nat)) : Int :=
  (ch.filter (fun p => p.2 == τ)).foldl (fun acc p => acc + p.1) 0

/-! ## 2. Finite integer sums -/

/-- `sumTo f m = f 0 + ⋯ + f (m - 1)`. -/
def sumTo (f : Nat → Int) : Nat → Int
  | 0 => 0
  | m + 1 => sumTo f m + f m

/-- `sumFrom f a m = f a + ⋯ + f (a + m - 1)`. -/
def sumFrom (f : Nat → Int) (a : Nat) : Nat → Int
  | 0 => 0
  | m + 1 => sumFrom f a m + f (a + m)

theorem sumTo_const_zero (m : Nat) : sumTo (fun _ => (0 : Int)) m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
      show sumTo (fun _ => (0 : Int)) m + 0 = 0
      rw [Int.add_zero, ih]

theorem sumTo_congr (f g : Nat → Int) (m : Nat)
    (h : ∀ t, t < m → f t = g t) : sumTo f m = sumTo g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      show sumTo f m + f m = sumTo g m + g m
      rw [ih (fun t ht => h t (Nat.lt_succ_of_lt ht)), h m (Nat.lt_succ_self m)]

theorem add_add_add_swap (p q r s : Int) :
    (p + q) + (r + s) = (p + r) + (q + s) := by
  rw [Int.add_assoc, Int.add_left_comm q r s, ← Int.add_assoc]

theorem sumTo_add (f g : Nat → Int) (m : Nat) :
    sumTo (fun t => f t + g t) m = sumTo f m + sumTo g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      show sumTo (fun t => f t + g t) m + (f m + g m)
        = sumTo f m + f m + (sumTo g m + g m)
      rw [ih, add_add_add_swap]

theorem sumTo_split (f : Nat → Int) (a m : Nat) :
    sumTo f (a + m) = sumTo f a + sumFrom f a m := by
  induction m with
  | zero => exact (Int.add_zero _).symm
  | succ m ih =>
      show sumTo f (a + m) + f (a + m)
        = sumTo f a + (sumFrom f a m + f (a + m))
      rw [ih, Int.add_assoc]

theorem sumFrom_shift (f : Nat → Int) (a m : Nat) :
    sumFrom f a m = sumFrom (fun b => f (b - 1)) (a + 1) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      show sumFrom f a m + f (a + m)
        = sumFrom (fun b => f (b - 1)) (a + 1) m + f (a + 1 + m - 1)
      rw [ih, Nat.add_right_comm a 1 m, Nat.add_sub_cancel]

/-! ## 3. Transposing a triangular double sum -/

/-- Row-major strict upper triangle `Σ_{a < n} Σ_{a < b < n} F a b`. -/
def rowTri (F : Nat → Nat → Int) (n : Nat) : Int :=
  sumTo (fun a => sumFrom (F a) (a + 1) (n - (a + 1))) n

/-- Column-major strict upper triangle `Σ_{b < n} Σ_{a < b} F a b`. -/
def colTri (F : Nat → Nat → Int) (n : Nat) : Int :=
  sumTo (fun b => sumTo (fun a => F a b) b) n

theorem tri_transpose (F : Nat → Nat → Int) (n : Nat) :
    rowTri F n = colTri F n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hstep : ∀ a, a < n →
          sumFrom (F a) (a + 1) (n + 1 - (a + 1))
            = sumFrom (F a) (a + 1) (n - (a + 1)) + F a n := by
        intro a ha
        rw [Nat.succ_sub (Nat.succ_le_of_lt ha)]
        show sumFrom (F a) (a + 1) (n - (a + 1))
            + F a (a + 1 + (n - (a + 1))) = _
        rw [Nat.add_sub_of_le (Nat.succ_le_of_lt ha)]
      have e1 : rowTri F (n + 1)
          = sumTo (fun a => sumFrom (F a) (a + 1) (n + 1 - (a + 1))) n
            + sumFrom (F n) (n + 1) (n + 1 - (n + 1)) := rfl
      have e2 : sumFrom (F n) (n + 1) (n + 1 - (n + 1)) = 0 := by
        rw [Nat.sub_self]
        rfl
      have e3 : sumTo (fun a => sumFrom (F a) (a + 1) (n + 1 - (a + 1))) n
          = sumTo (fun a => sumFrom (F a) (a + 1) (n - (a + 1))) n
            + sumTo (fun a => F a n) n := by
        rw [sumTo_congr _ _ _ hstep, sumTo_add]
      have e4 : colTri F (n + 1)
          = colTri F n + sumTo (fun a => F a n) n := rfl
      have e5 : rowTri F n
          = sumTo (fun a => sumFrom (F a) (a + 1) (n - (a + 1))) n := rfl
      rw [e1, e2, e3, e4, ← e5, ih]
      exact Int.add_zero _

/-! ## 4. The two deletion orders -/

/-- Deleting position `c + 1` and then `a ≤ c` equals deleting `a` and
then the shifted position `c`. -/
theorem eraseIdx_eraseIdx_succ :
    ∀ (l : List Nat) (a c : Nat), a ≤ c →
      (l.eraseIdx (c + 1)).eraseIdx a = (l.eraseIdx a).eraseIdx c
  | [], _, _, _ => rfl
  | _ :: _, 0, _, _ => rfl
  | _ :: _, _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | x :: t, a + 1, c' + 1, h => by
      show x :: (t.eraseIdx (c' + 1)).eraseIdx a
        = x :: (t.eraseIdx a).eraseIdx c'
      rw [eraseIdx_eraseIdx_succ t a c' (Nat.le_of_succ_le_succ h)]

/-- The pairing identity: for `a < b`, deleting `b` then `a` equals
deleting `a` then `b - 1`. -/
theorem eraseIdx_swap (l : List Nat) (a b : Nat) (h : a < b) :
    (l.eraseIdx b).eraseIdx a = (l.eraseIdx a).eraseIdx (b - 1) :=
  match b, h with
  | c + 1, h => eraseIdx_eraseIdx_succ l a c (Nat.le_of_lt_succ h)

/-! ## 5. The declared sign -/

theorem sgn_add_two (n : Nat) : sgn (n + 2) = sgn n := by
  unfold sgn
  rw [Nat.add_mod_right]

theorem sgn_succ : ∀ c : Nat, sgn (c + 1) = -sgn c
  | 0 => rfl
  | 1 => rfl
  | c + 2 => by
      rw [sgn_add_two (c + 1), sgn_add_two c]
      exact sgn_succ c

/-- The two deletion orders carry opposite signs. -/
theorem sgn_cancel (a b : Nat) (h : 0 < b) :
    sgn b * sgn a + sgn a * sgn (b - 1) = 0 :=
  match b, h with
  | c + 1, _ => by
      show sgn (c + 1) * sgn a + sgn a * sgn c = 0
      rw [sgn_succ, Int.neg_mul, Int.mul_comm (sgn a) (sgn c)]
      exact Int.add_left_neg _

/-! ## 6. Coefficient collection is additive -/

theorem foldl_acc (l : List (Int × List Nat)) (z : Int) :
    l.foldl (fun acc p => acc + p.1) z
      = z + l.foldl (fun acc p => acc + p.1) 0 := by
  induction l generalizing z with
  | nil => exact (Int.add_zero z).symm
  | cons p t ih =>
      show t.foldl _ (z + p.1) = z + t.foldl _ (0 + p.1)
      rw [ih (z + p.1), ih (0 + p.1), Int.zero_add, Int.add_assoc]

theorem foldl_sum_append (a b : List (Int × List Nat)) (z : Int) :
    (a ++ b).foldl (fun acc p => acc + p.1) z
      = b.foldl (fun acc p => acc + p.1) (a.foldl (fun acc p => acc + p.1) z) := by
  induction a generalizing z with
  | nil => rfl
  | cons p t ih => exact ih (z + p.1)

theorem coeffN_append (τ : List Nat) (a b : List (Int × List Nat)) :
    coeffN τ (a ++ b) = coeffN τ a + coeffN τ b := by
  unfold coeffN
  rw [List.filter_append, foldl_sum_append, foldl_acc]

theorem coeffN_singleton (τ : List Nat) (p : Int × List Nat) :
    coeffN τ [p] = if (p.2 == τ) = true then p.1 else 0 := by
  unfold coeffN
  rw [List.filter_cons]
  split
  · exact Int.zero_add p.1
  · rfl

theorem coeffN_map_range (τ : List Nat) (f : Nat → Int × List Nat)
    (m : Nat) :
    coeffN τ ((List.range m).map f)
      = sumTo (fun j => if ((f j).2 == τ) = true then (f j).1 else 0) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_cons, List.map_nil,
        coeffN_append, ih, coeffN_singleton]
      rfl

theorem coeffN_flatMap_range (τ : List Nat)
    (h : Nat → List (Int × List Nat)) (n : Nat) :
    coeffN τ ((List.range n).flatMap h)
      = sumTo (fun i => coeffN τ (h i)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, coeffN_append, ih]
      rfl

/-! ## 7. The composite as a rectangle of signed terms -/

/-- Signed contribution of the ordered deletion pair `(i, j)`. -/
def dterm (σ τ : List Nat) (i j : Nat) : Int :=
  if ((σ.eraseIdx i).eraseIdx j == τ) = true then sgn i * sgn j else 0

theorem coeff_push_bd (σ τ : List Nat) :
    coeffN τ (pushN (bdN σ))
      = sumTo (fun i => sumTo (dterm σ τ i) (σ.eraseIdx i).length)
          σ.length := by
  show coeffN τ (((List.range σ.length).map (fun i => (sgn i, σ.eraseIdx i))).flatMap
      (fun p => (bdN p.2).map (fun q => (p.1 * q.1, q.2)))) = _
  rw [List.flatMap_map, coeffN_flatMap_range]
  refine sumTo_congr _ _ _ (fun i _ => ?_)
  show coeffN τ (((List.range (σ.eraseIdx i).length).map
      (fun j => (sgn j, (σ.eraseIdx i).eraseIdx j))).map
        (fun q => (sgn i * q.1, q.2))) = _
  rw [List.map_map, coeffN_map_range]
  rfl

theorem coeff_rect (σ τ : List Nat) :
    coeffN τ (pushN (bdN σ))
      = sumTo (fun i => sumTo (dterm σ τ i) (σ.length - 1)) σ.length := by
  rw [coeff_push_bd]
  refine sumTo_congr _ _ _ (fun i hi => ?_)
  rw [List.length_eraseIdx_of_lt hi]

theorem ite_pair_cancel (c : Bool) (u v : Int) (h : u + v = 0) :
    (if c = true then u else 0) + (if c = true then v else 0) = 0 := by
  cases c with
  | false => rfl
  | true => exact h

/-- For `a < b` the ordered pairs `(b, a)` and `(a, b - 1)` cancel. -/
theorem dterm_cancel (σ τ : List Nat) (a b : Nat) (h : a < b) :
    dterm σ τ b a + dterm σ τ a (b - 1) = 0 := by
  unfold dterm
  rw [eraseIdx_swap σ a b h]
  exact ite_pair_cancel _ _ _
    (sgn_cancel a b (Nat.lt_of_le_of_lt (Nat.zero_le a) h))

theorem rect_zero (σ τ : List Nat) :
    sumTo (fun i => sumTo (dterm σ τ i) (σ.length - 1)) σ.length = 0 := by
  have hsplit : ∀ i, i < σ.length →
      sumTo (dterm σ τ i) (σ.length - 1)
        = sumTo (dterm σ τ i) i
          + sumFrom (dterm σ τ i) i (σ.length - 1 - i) := by
    intro i hi
    have hs := sumTo_split (dterm σ τ i) i (σ.length - 1 - i)
    have hle : i ≤ σ.length - 1 := Nat.le_pred_of_lt hi
    rw [Nat.add_sub_of_le hle] at hs
    exact hs
  rw [sumTo_congr _ _ _ hsplit, sumTo_add]
  have hupper :
      sumTo (fun i => sumFrom (dterm σ τ i) i (σ.length - 1 - i))
          σ.length
        = rowTri (fun a b => dterm σ τ a (b - 1)) σ.length := by
    refine sumTo_congr _ _ _ (fun i _ => ?_)
    rw [sumFrom_shift, Nat.sub_sub, Nat.add_comm 1 i]
  rw [hupper, tri_transpose]
  unfold colTri
  rw [← sumTo_add]
  have hzero : ∀ b, b < σ.length →
      sumTo (dterm σ τ b) b + sumTo (fun a => dterm σ τ a (b - 1)) b
        = 0 := by
    intro b _
    rw [← sumTo_add,
      sumTo_congr _ (fun _ => (0 : Int)) b
        (fun a ha => dterm_cancel σ τ a b ha)]
    exact sumTo_const_zero b
  rw [sumTo_congr _ (fun _ => (0 : Int)) _ hzero]
  exact sumTo_const_zero _

/-! ## 8. Signed boundary cancellation in every dimension -/

/-- For every list `σ` and every `τ`, the composite signed boundary has
coefficient zero at `τ`.  No well-formedness hypothesis appears. -/
theorem d2_zero_unrestricted (σ τ : List Nat) :
    coeffN τ (pushN (bdN σ)) = 0 := by
  rw [coeff_rect]
  exact rect_zero σ τ

/-! ## 9. Negative fixture: the signs are load-bearing -/

/-- The signless boundary: the same facets, every coefficient `1`. -/
def bdNoSign (σ : List Nat) : List (Int × List Nat) :=
  (List.range σ.length).map (fun i => ((1 : Int), σ.eraseIdx i))

/-- The signless pushforward. -/
def pushNoSign (ch : List (Int × List Nat)) : List (Int × List Nat) :=
  ch.flatMap (fun p => (bdNoSign p.2).map (fun q => (p.1 * q.1, q.2)))

/-- On the ascending 2-cell `[0, 1, 2]` the signless composite carries
coefficient `2` at every vertex, the signed composite `0`. -/
theorem signless_countermodel :
    ascB [0, 1, 2] = true ∧
    coeffN [0] (pushNoSign (bdNoSign [0, 1, 2])) = 2 ∧
    coeffN [1] (pushNoSign (bdNoSign [0, 1, 2])) = 2 ∧
    coeffN [2] (pushNoSign (bdNoSign [0, 1, 2])) = 2 ∧
    coeffN [0] (pushN (bdN [0, 1, 2])) = 0 ∧
    coeffN [1] (pushN (bdN [0, 1, 2])) = 0 ∧
    coeffN [2] (pushN (bdN [0, 1, 2])) = 0 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩

set_option maxRecDepth 8192 in
/-- On the ascending 3-cell `[0, 1, 2, 3]` the signless composite
carries coefficient `2` at the edge `[0, 1]`, the signed composite `0`. -/
theorem signless_countermodel_dim3 :
    ascB [0, 1, 2, 3] = true ∧
    coeffN [0, 1] (pushNoSign (bdNoSign [0, 1, 2, 3])) = 2 ∧
    coeffN [0, 1] (pushN (bdN [0, 1, 2, 3])) = 0 := by
  refine ⟨by decide, by decide, by decide⟩

/-! ## 10. Negative fixture: the pseudo-cell cancels, its facets collide -/

/-- The repeated-vertex list `[0, 0, 1]` is not ascending; positions `0`
and `1` give the same facet; the facet `[0, 1]` has boundary coefficient
`0`; the slot `[0]` collects four ordered terms (two for `[0, 1, 2]`);
and the composite still cancels at `[0]` and `[1]`. -/
theorem illformed_countermodel :
    ascB [0, 0, 1] = false ∧
    ([0, 0, 1] : List Nat).eraseIdx 0
      = ([0, 0, 1] : List Nat).eraseIdx 1 ∧
    [0, 1] ∈ facets [0, 0, 1] ∧
    coeffN [0, 1] (bdN [0, 0, 1]) = 0 ∧
    ((pushN (bdN [0, 0, 1])).filter (fun p => p.2 == [0])).length = 4 ∧
    ((pushN (bdN [0, 1, 2])).filter (fun p => p.2 == [0])).length = 2 ∧
    coeffN [0] (pushN (bdN [0, 0, 1])) = 0 ∧
    coeffN [1] (pushN (bdN [0, 0, 1])) = 0 := by
  refine ⟨by decide, by decide, List.mem_cons_self, by decide, by decide,
    by decide, by decide, by decide⟩

end WitnessedDifference.GeneralBoundaryCancellation
