import Aleph.«0.4.1.13.4.FiniteObstruction»

/-!
# Residual distance on integer lists

AuthorityEffect: None. A zero residual is not a grant.

`IsResidualDistance x M c` is the attained value
`inf { l1 (addList x m) | m ∈ M, m.length = x.length }`, attained by some
equal-length `m`, not an unattained infimum. `addList` keeps the common prefix
when the lengths differ (`addList [1, 2] [3] = [4]`), so a shorter or longer
member is excluded by the length conjunct, not by the value of `l1`.
`cancels` requires that same length. `IsWeightedResidual` uses the same length
guard on `m` and `x`. `dx` in the raw and repair lemmas is a supplied list.
This file does not construct `d₁`.

`IsPhi` stays the edge-list owner. Strong duality stays external.
`zero_weight_invisible` and `edgeCost_eq_zero` are not rewritten.
-/

namespace Aleph.ResidualDistance

open Aleph.Discovery.Pfp

/-- Componentwise prefix sum. A length mismatch keeps the shared prefix and
drops the leftover tail. `addList [1, 2] [3] = [4]`, not `[]`. -/
def addList : List Int → List Int → List Int
  | x :: xs, y :: ys => (x + y) :: addList xs ys
  | _, _ => []

def negList : List Int → List Int
  | [] => []
  | x :: xs => (-x) :: negList xs

def subList (x y : List Int) : List Int :=
  addList x (negList y)

def zeroList : Nat → List Int
  | 0 => []
  | n + 1 => 0 :: zeroList n

def l1 : List Int → Nat
  | [] => 0
  | x :: xs => x.natAbs + l1 xs

/-- Weighted ℓ¹ of the shared prefix. A missing weight or coordinate contributes `0`. -/
def weightedL1 : List Nat → List Int → Nat
  | w :: ws, x :: xs => w * x.natAbs + weightedL1 ws xs
  | _, _ => 0

theorem zeroList_length (n : Nat) : (zeroList n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (zeroList n).length + 1 = n + 1
    rw [ih]

theorem negList_length (v : List Int) : (negList v).length = v.length := by
  induction v with
  | nil => rfl
  | cons _ xs ih =>
    show (negList xs).length + 1 = xs.length + 1
    rw [ih]

theorem negList_negList (v : List Int) : negList (negList v) = v := by
  induction v with
  | nil => rfl
  | cons x xs ih =>
    have hx : - -x = x := by omega
    show (- -x) :: negList (negList xs) = x :: xs
    rw [hx, ih]

theorem negList_inj {a b : List Int} (h : negList a = negList b) : a = b := by
  have := congrArg negList h
  rw [negList_negList, negList_negList] at this
  exact this

theorem addList_zero_right (v : List Int) : addList v (zeroList v.length) = v := by
  induction v with
  | nil => rfl
  | cons x xs ih =>
    have hx : x + 0 = x := by omega
    show (x + 0) :: addList xs (zeroList xs.length) = x :: xs
    rw [hx, ih]

theorem addList_negList (v : List Int) : addList v (negList v) = zeroList v.length := by
  induction v with
  | nil => rfl
  | cons x xs ih =>
    have hx : x + -x = 0 := by omega
    show (x + -x) :: addList xs (negList xs) = 0 :: zeroList xs.length
    rw [hx, ih]

theorem addList_length {x y : List Int} (h : x.length = y.length) :
    (addList x y).length = x.length := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons => cases h
  | cons _ xs ih =>
    cases y with
    | nil => cases h
    | cons _ ys =>
      have hys : xs.length = ys.length := by
        have : xs.length + 1 = ys.length + 1 := by simpa [List.length] using h
        omega
      show (addList xs ys).length + 1 = xs.length + 1
      rw [ih hys]

theorem l1_zeroList (n : Nat) : l1 (zeroList n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show zeroList (n + 1) = 0 :: zeroList n from rfl, l1, Int.natAbs_zero,
      Nat.zero_add, ih]

/-- List ℓ¹ is faithful: zero iff every coordinate is zero. -/
theorem l1_eq_zero_iff (v : List Int) : l1 v = 0 ↔ v = zeroList v.length := by
  induction v with
  | nil =>
    constructor
    · intro _; rfl
    · intro _; rfl
  | cons x xs ih =>
    constructor
    · intro h
      have hsum : x.natAbs + l1 xs = 0 := h
      have hx0 : x = 0 := Int.natAbs_eq_zero.mp (by omega)
      have hxs : xs = zeroList xs.length := ih.mp (by omega)
      have hform : zeroList (x :: xs).length = 0 :: zeroList xs.length := rfl
      rw [hform, hx0, hxs, zeroList_length]
    · intro h
      have hform : zeroList (x :: xs).length = 0 :: zeroList xs.length := rfl
      rw [hform] at h
      injection h with hx hxs
      rw [l1, hx, Int.natAbs_zero, Nat.zero_add]
      exact ih.mpr hxs

theorem addList_eq_negList {x m : List Int} (hlen : m.length = x.length) :
    addList x m = zeroList x.length ↔ m = negList x := by
  induction x generalizing m with
  | nil =>
    cases m with
    | nil =>
      constructor
      · intro _; rfl
      · intro _; rfl
    | cons => cases hlen
  | cons a xs ih =>
    cases m with
    | nil => cases hlen
    | cons b ms =>
      have hlen' : ms.length = xs.length := by
        have : ms.length + 1 = xs.length + 1 := by simpa [List.length] using hlen
        omega
      constructor
      · intro heq
        have hform : zeroList (a :: xs).length = 0 :: zeroList xs.length := rfl
        rw [hform] at heq
        injection heq with hab hrest
        have hms : ms = negList xs := (ih hlen').mp hrest
        have hb : b = -a := by omega
        rw [hb, hms]
        rfl
      · intro heq
        have hformn : negList (a :: xs) = -a :: negList xs := rfl
        rw [hformn] at heq
        injection heq with hb hms
        have hab : a + b = 0 := by omega
        have hrest : addList xs ms = zeroList xs.length := (ih hlen').mpr hms
        have hform : zeroList (a :: xs).length = 0 :: zeroList xs.length := rfl
        rw [hform]
        show (a + b) :: addList xs ms = 0 :: zeroList xs.length
        rw [hab, hrest]

/-- Attained residual distance to equal-length members:
`inf { l1 (addList x m) | m ∈ M, m.length = x.length }`.
Both conjuncts require `m.length = x.length`. A shorter or longer list is not a witness. -/
def IsResidualDistance (x : List Int) (M : List Int → Prop) (c : Nat) : Prop :=
  (∃ m, M m ∧ m.length = x.length ∧ l1 (addList x m) = c) ∧
    ∀ m, M m → m.length = x.length → c ≤ l1 (addList x m)

/-- Weighted attained residual to equal-length members.
`m.length = x.length` is required in both conjuncts. -/
def IsWeightedResidual (w : List Nat) (x : List Int) (M : List Int → Prop) (c : Nat) : Prop :=
  (∃ m, M m ∧ m.length = x.length ∧ weightedL1 w (addList x m) = c) ∧
    ∀ m, M m → m.length = x.length → c ≤ weightedL1 w (addList x m)

/-- ℓ¹ of a supplied list. Read as a supplied value of `d₁x`, not a differential built here. -/
def gammaRaw (dx : List Int) : Nat :=
  l1 dx

/-- `gammaRaw dx` is the attained distance from `dx` to `{ zeroList dx.length }`. -/
theorem gammaRaw_is_residual (dx : List Int) :
    IsResidualDistance dx (fun m => m = zeroList dx.length) (gammaRaw dx) := by
  refine ⟨⟨zeroList dx.length, rfl, zeroList_length dx.length, ?_⟩, ?_⟩
  · rw [addList_zero_right]
    rfl
  · intro m hm _
    rw [hm, addList_zero_right, gammaRaw]
    exact Nat.le_refl _

/-- If `zeroList dx.length` lies in `M` and `g` is an attained equal-length residual,
then `g ≤ ‖dx‖`. That zero list has length `dx.length`, so it is a legal witness.
No finite-dimensional hypothesis: membership of that zero list and attainment
are the hypotheses used. -/
theorem gammaRepair_le_gammaRaw {dx : List Int} {M : List Int → Prop} {g : Nat}
    (h0 : M (zeroList dx.length)) (hg : IsResidualDistance dx M g) :
    g ≤ gammaRaw dx := by
  have h := hg.2 (zeroList dx.length) h0 (zeroList_length dx.length)
  rw [addList_zero_right] at h
  exact h

/-- Equal-length cancellation. A longer list whose prefix is `-x` is not a witness:
`addList` would drop that tail and could still sum to zero. -/
def cancels (M : List Int → Prop) (x : List Int) : Prop :=
  ∃ m, M m ∧ m.length = x.length ∧ addList x m = zeroList x.length

def NegClosed (M : List Int → Prop) : Prop :=
  ∀ m, M m → M (negList m)

/-- An attained residual of `0` is membership of `-x`.
`IsResidualDistance` requires `m.length = x.length`, so a member of another
length cannot witness residual 0. -/
theorem residual_zero_iff_neg_mem (x : List Int) (M : List Int → Prop) :
    IsResidualDistance x M 0 ↔ M (negList x) := by
  constructor
  · intro h
    obtain ⟨m, hm, hlenm, hz⟩ := h.1
    have hzero : addList x m = zeroList x.length := by
      have hz' := (l1_eq_zero_iff (addList x m)).mp hz
      rw [addList_length hlenm.symm] at hz'
      exact hz'
    have hmneg : m = negList x := (addList_eq_negList hlenm).mp hzero
    exact hmneg ▸ hm
  · intro hm
    refine ⟨⟨negList x, hm, negList_length x, ?_⟩, fun _ _ _ => Nat.zero_le _⟩
    rw [addList_negList]
    exact l1_zeroList x.length

theorem cancels_iff_neg_mem (x : List Int) (M : List Int → Prop) :
    cancels M x ↔ M (negList x) := by
  constructor
  · rintro ⟨m, hm, hlen, heq⟩
    have hmneg : m = negList x := (addList_eq_negList hlen).mp heq
    exact hmneg ▸ hm
  · intro hm
    exact ⟨negList x, hm, negList_length x, addList_negList x⟩

theorem cancels_iff_mem_of_negClosed {y : List Int} {M : List Int → Prop}
    (hneg : NegClosed M) :
    cancels M y ↔ M y := by
  constructor
  · intro h
    have hm : M (negList y) := (cancels_iff_neg_mem y M).mp h
    have hmy : M (negList (negList y)) := hneg _ hm
    rw [negList_negList] at hmy
    exact hmy
  · intro hy
    exact (cancels_iff_neg_mem y M).mpr (hneg _ hy)

def InImage (d1 : List Int → List Int) (v : List Int) : Prop :=
  ∃ x, d1 x = v

/-- Zero tests on a supplied `d1` of constant output length.
Left: equal-length cancellation by `M` agrees with `l1 (d1 x) = 0`.
Right: `im d1 ∩ M ⊆ { zeroList n }`.
Hypotheses: output length `n`, `zeroList n ∈ M`, and `M` negation-closed.
`cancels` already requires the witness length. This is not a finite-dimensional real norm, and it is not FOC-T1. -/
theorem zero_tests_on_image_iff (d1 : List Int → List Int) (n : Nat)
    (M : List Int → Prop) (hout : ∀ x, (d1 x).length = n) (h0 : M (zeroList n))
    (hneg : NegClosed M) :
    (∀ x, cancels M (d1 x) ↔ l1 (d1 x) = 0) ↔
      (∀ v, InImage d1 v → M v → v = zeroList n) := by
  constructor
  · intro hL v hv hMv
    obtain ⟨x, hx⟩ := hv
    have hMd : M (d1 x) := hx ▸ hMv
    have hcan : cancels M (d1 x) :=
      (cancels_iff_mem_of_negClosed (y := d1 x) hneg).mpr hMd
    have hz : l1 (d1 x) = 0 := (hL x).mp hcan
    have hzero : d1 x = zeroList n := by
      rw [(l1_eq_zero_iff (d1 x)).mp hz, hout x]
    exact hx.symm.trans hzero
  · intro hR x
    constructor
    · intro hcan
      have hmem : M (d1 x) := (cancels_iff_mem_of_negClosed (y := d1 x) hneg).mp hcan
      have hz : d1 x = zeroList n := hR (d1 x) ⟨x, rfl⟩ hmem
      rw [hz]
      exact l1_zeroList n
    · intro hz
      have hx0 : d1 x = zeroList n := by
        rw [(l1_eq_zero_iff (d1 x)).mp hz, hout x]
      refine ⟨zeroList n, h0, (zeroList_length n).trans (hout x).symm, ?_⟩
      rw [hx0]
      have hsum := addList_zero_right (zeroList n)
      rw [zeroList_length] at hsum
      rw [hsum, zeroList_length]

/-- If zero is also hit by `d1`, the intersection in `zero_tests_on_image_iff` equals `{ zeroList n }`. -/
theorem intersection_eq_zero_of_hit (d1 : List Int → List Int) (n : Nat)
    (M : List Int → Prop)
    (hsub : ∀ v, InImage d1 v → M v → v = zeroList n) (h0 : M (zeroList n))
    (hhit : InImage d1 (zeroList n)) (v : List Int) :
    (InImage d1 v ∧ M v) ↔ v = zeroList n := by
  constructor
  · intro h
    exact hsub v h.1 h.2
  · intro hv
    exact ⟨hv ▸ hhit, hv ▸ h0⟩

def weights (edges : List Edge) : List Nat :=
  edges.map fun e => e.weight

def reports (edges : List Edge) : List Int :=
  edges.map fun e => e.report

/-- Coboundary coordinate `s src - s tgt`, so `report + coboundary = report - (s tgt - s src)`. -/
def coboundary (edges : List Edge) (s : Nat → Int) : List Int :=
  edges.map fun e => s e.src - s e.tgt

def Coboundaries (edges : List Edge) (m : List Int) : Prop :=
  ∃ s : Nat → Int, m = coboundary edges s

theorem reports_length (edges : List Edge) : (reports edges).length = edges.length := by
  induction edges with
  | nil => rfl
  | cons _ es ih =>
    show (reports es).length + 1 = es.length + 1
    rw [ih]

theorem coboundary_zero (edges : List Edge) :
    coboundary edges (fun _ => 0) = zeroList edges.length := by
  induction edges with
  | nil => rfl
  | cons _ es ih =>
    have hz : (0 : Int) - 0 = 0 := by omega
    show ((0 : Int) - 0) :: coboundary es (fun _ => 0) = 0 :: zeroList es.length
    rw [hz, ih]

theorem edgeCost_eq_weighted (edges : List Edge) (s : Nat → Int) :
    edgeCost edges s =
      weightedL1 (weights edges) (addList (reports edges) (coboundary edges s)) := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    have hsum : e.report - (s e.tgt - s e.src) = e.report + (s e.src - s e.tgt) := by
      omega
    show e.weight * (e.report - (s e.tgt - s e.src)).natAbs + edgeCost es s =
      e.weight * (e.report + (s e.src - s e.tgt)).natAbs +
        weightedL1 (weights es) (addList (reports es) (coboundary es s))
    rw [hsum, ih]

/-- Cost at the zero potential is the weighted ℓ¹ of the report list.
This is not the minimum over potentials and not a distance to a repair image. -/
theorem edgeCost_zero_potential_is_weighted_raw (edges : List Edge) :
    edgeCost edges (fun _ => 0) = weightedL1 (weights edges) (reports edges) := by
  rw [edgeCost_eq_weighted, coboundary_zero, ← reports_length, addList_zero_right]

/-- `IsPhi edges p` is the attained weighted residual of the report list to coboundaries
of the same length. A coboundary of `edges` has length `edges.length`.
This is the edge-list form of `Φ₁` for this cost. It is not an infimum over a real subspace. -/
theorem isPhi_iff_residual_to_coboundaries (edges : List Edge) (p : Nat) :
    IsPhi edges p ↔
      IsWeightedResidual (weights edges) (reports edges) (Coboundaries edges) p := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · obtain ⟨s, hs⟩ := h.1
      refine ⟨coboundary edges s, ⟨s, rfl⟩, ?_, ?_⟩
      · simp [coboundary, reports, List.length_map]
      · rw [← edgeCost_eq_weighted]
        exact hs
    · intro m hm _
      obtain ⟨s, hs⟩ := hm
      rw [hs, ← edgeCost_eq_weighted]
      exact h.2 s
  · intro h
    refine ⟨?_, ?_⟩
    · obtain ⟨m, hm, _, hc⟩ := h.1
      obtain ⟨s, hs⟩ := hm
      refine ⟨s, ?_⟩
      rw [edgeCost_eq_weighted, ← hs]
      exact hc
    · intro s
      have hc : Coboundaries edges (coboundary edges s) := ⟨s, rfl⟩
      have hlen : (coboundary edges s).length = (reports edges).length := by
        simp [coboundary, reports, List.length_map]
      have hle := h.2 (coboundary edges s) hc hlen
      rw [← edgeCost_eq_weighted] at hle
      exact hle

/-- `IsPhi` is at most the cost at the zero potential.
Same pattern as `gammaRepair_le_gammaRaw` for the coboundary set: the zero list is a coboundary.
Not a comparison of two next-defect norms. -/
theorem isPhi_le_cost_at_zero {edges : List Edge} {p : Nat} (h : IsPhi edges p) :
    p ≤ edgeCost edges (fun _ => 0) :=
  h.2 (fun _ => 0)

/-- On `e = ⟨0, 1, 5, 0⟩` at the zero potential: weight 0, residual
`e.report - (s e.tgt - s e.src) = 5`, cost 0, and `IsPhi [e] 0`.
`singleton_always_exact` already says every one-edge report is `IsPhi _ 0`, including weight 0.
This does not separate `IsPhi _ 0` from exactness. -/
theorem zero_weight_invisible_not_exactness_split :
    let e : Edge := ⟨0, 1, 5, 0⟩
    let s : Nat → Int := fun _ => 0
    e.weight = 0 ∧
      e.report - (s e.tgt - s e.src) = 5 ∧
      edgeCost [e] s = 0 ∧
      IsPhi [e] 0 := by
  refine ⟨rfl, ?_, ?_, singleton_always_exact 5 0⟩
  · rfl
  · decide

/-- The positive-weight hypothesis fails on `⟨0, 1, 5, 0⟩`.
This does not show that `edgeCost_eq_zero` needs positive weights.
`zero_weight_invisible` is the separate exactness countermodel. -/
theorem positive_weight_hypothesis_fails_on_0_1_5_0 :
    ¬ (∀ e ∈ [(⟨0, 1, 5, 0⟩ : Edge)], 0 < e.weight) := by
  intro h
  exact Nat.lt_irrefl 0 (h (⟨0, 1, 5, 0⟩ : Edge) (by simp))

def projResidual (C : List Int → List Int) (x : List Int) : List Int :=
  subList x (C x)

theorem subList_length {x y : List Int} (hlen : y.length = x.length) :
    (subList x y).length = x.length :=
  addList_length (show x.length = (negList y).length from by
    rw [negList_length]
    exact hlen.symm)

theorem subList_eq_zero_iff {x y : List Int} (hlen : y.length = x.length) :
    subList x y = zeroList x.length ↔ y = x := by
  constructor
  · intro h
    have hm : negList y = negList x :=
      (addList_eq_negList (show (negList y).length = x.length from by
        rw [negList_length]; exact hlen)).mp (by simpa [subList] using h)
    exact negList_inj hm
  · intro h
    rw [h, subList, addList_negList]

/-- Projection residual zero iff `x` is fixed by `C`, when lengths agree.
This is a fixed point, not the equation `C x = 0`. -/
theorem proj_residual_zero_iff_fixed (C : List Int → List Int) (x : List Int)
    (hlen : (C x).length = x.length) :
    l1 (projResidual C x) = 0 ↔ C x = x := by
  constructor
  · intro h
    rw [projResidual] at h
    have hzero := (l1_eq_zero_iff (subList x (C x))).mp h
    rw [subList_length hlen] at hzero
    exact (subList_eq_zero_iff hlen).mp hzero
  · intro heq
    rw [heq] at hlen
    rw [projResidual, heq, (subList_eq_zero_iff hlen).mpr rfl]
    exact l1_zeroList x.length

/-- Repair distance zero iff `-x` is fixed by `C`, when `M` agrees with the fixed points of `C`
on lists of length `x.length`. Members of another length do not count.
Fixed-set membership of `-x` does not give `C x = x`. -/
theorem repair_zero_iff_neg_fixed (C : List Int → List Int) (x : List Int)
    (M : List Int → Prop)
    (hfix : ∀ v, v.length = x.length → (M v ↔ C v = v)) :
    IsResidualDistance x M 0 ↔ C (negList x) = negList x := by
  rw [residual_zero_iff_neg_mem x M]
  exact hfix (negList x) (negList_length x)

/-- Repair distance zero agrees with zero projection residual when `M` agrees with the
fixed points of `C` on this length, `(C x).length = x.length`, and `C` commutes with
negation at this `x`.
`C (negList x) = negList (C x)` is required: the repair zero test is the fixed point of `-x`. -/
theorem repair_zero_iff_proj_residual_zero (C : List Int → List Int) (x : List Int)
    (M : List Int → Prop)
    (hfix : ∀ v, v.length = x.length → (M v ↔ C v = v))
    (hodd : C (negList x) = negList (C x)) (hlenC : (C x).length = x.length) :
    IsResidualDistance x M 0 ↔ l1 (projResidual C x) = 0 := by
  rw [repair_zero_iff_neg_fixed C x M hfix, hodd]
  constructor
  · intro h
    exact (proj_residual_zero_iff_fixed C x hlenC).mpr (negList_inj h)
  · intro h
    rw [(proj_residual_zero_iff_fixed C x hlenC).mp h]

/-- `[-1]` lies in `M` and cancels `[1]`, so the distance to `M` is 0 while
`C` does not fix `[1]`. `C` constantly `[0]` is odd at `[1]`. Repair distance
0 and projection residual 1. -/
theorem unrelated_projection_not_repair_zero :
    let C : List Int → List Int := fun _ => [0]
    let M : List Int → Prop := fun v => v.length = 1
    let x : List Int := [1]
    IsResidualDistance x M 0 ∧ l1 (projResidual C x) = 1 ∧
      C (negList x) = negList (C x) ∧ M x ∧ C x ≠ x := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨[-1], rfl, rfl, ?_⟩, fun _ _ _ => Nat.zero_le _⟩
    rfl
  · rfl
  · rfl
  · rfl
  · intro h
    cases h

/-- One attained pair `(g, gammaRaw dx)`, split by the inequality `g ≤ gammaRaw dx`.
Not FOC-T1, not Theorem 4.1, and not WDP-CH04-P05. No chain law and no positive-weight hypothesis. -/
theorem list_l1_attained_split {dx : List Int} {M : List Int → Prop} {g : Nat}
    (h0 : M (zeroList dx.length)) (hg : IsResidualDistance dx M g) :
    (g = 0 ∧ gammaRaw dx = 0) ∨ (g = 0 ∧ gammaRaw dx ≠ 0) ∨
      (0 < g ∧ 0 < gammaRaw dx) := by
  have hle : g ≤ gammaRaw dx := gammaRepair_le_gammaRaw h0 hg
  cases Nat.eq_zero_or_pos g with
  | inl hz =>
    cases Nat.eq_zero_or_pos (gammaRaw dx) with
    | inl hzraw => exact Or.inl ⟨hz, hzraw⟩
    | inr hpos => exact Or.inr (Or.inl ⟨hz, Nat.ne_of_gt hpos⟩)
  | inr hpos =>
    exact Or.inr (Or.inr ⟨hpos, Nat.lt_of_lt_of_le hpos hle⟩)

#print axioms gammaRaw_is_residual
#print axioms gammaRepair_le_gammaRaw
#print axioms residual_zero_iff_neg_mem
#print axioms zero_tests_on_image_iff
#print axioms isPhi_iff_residual_to_coboundaries
#print axioms zero_weight_invisible_not_exactness_split
#print axioms repair_zero_iff_proj_residual_zero
#print axioms unrelated_projection_not_repair_zero
#print axioms list_l1_attained_split

end Aleph.ResidualDistance
