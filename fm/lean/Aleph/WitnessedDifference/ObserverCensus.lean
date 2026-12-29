/-
Observer census on carriers of size 2, 3 and 4 (DER-11021; discharges OWE-3634).

Core only, no imports. Source of the claim: the recorded output of the legacy script
`obs_factor.py` (CW at eb1089653539), kept in this repository as
`dag/derivations/cw_migration/source/atlas/archive/007_mathematics_without_a_human_container/receipts/obs_factor_output.json`.
No legacy code is copied.

An observer on a carrier `0..n` matters only through its kernel, so the census runs over the
set partitions of the carrier, written as restricted growth strings. Every statement below is
a finite check closed by `decide`. The statement for every carrier is
`nonconstant_common_iff_join_not_total` in `WitnessedDifference.KernelJoin` (DER-158); this
module does not import it and restates nothing of it.

No minimum is claimed.
-/

namespace WitnessedDifference.ObserverCensus

/-- Value of the readout `q` at the point `i`. -/
def val (q : List Nat) (i : Nat) : Nat := q.getD i 0

/-- `a` is at least as fine as `b`: equal `a` values give equal `b` values. -/
def refines (a b : List Nat) : Bool :=
  (List.range a.length).all fun s => (List.range a.length).all fun t =>
    !(val a s == val a t) || val b s == val b t

def constant (q : List Nat) : Bool := q.all fun x => x == val q 0

/-- One step of the join: the two points agree under `a` or under `b`. -/
def link (a b : List Nat) (s t : Nat) : Bool := val a s == val a t || val b s == val b t

/-- Two steps. -/
def link2 (a b : List Nat) (s t : Nat) : Bool :=
  (List.range a.length).any fun m => link a b s m && link a b m t

/-- Four steps. On a carrier of at most four points this is the join of the two kernels. -/
def link4 (a b : List Nat) (s t : Nat) : Bool :=
  (List.range a.length).any fun m => link2 a b s m && link2 a b m t

/-- The join of the two kernels is total: every two points are joined. -/
def joinTotal (a b : List Nat) : Bool :=
  (List.range a.length).all fun s => (List.range a.length).all fun t => link4 a b s t

/-- Some listed non-constant readout is determined by `a` and by `b`. -/
def hasCommon (ps : List (List Nat)) (a b : List Nat) : Bool :=
  ps.any fun r => !constant r && refines a r && refines b r

/-- The pair read together separates every two different points. -/
def jointInjective (a b : List Nat) : Bool :=
  (List.range a.length).all fun s => (List.range a.length).all fun t =>
    s == t || !(val a s == val a t && val b s == val b t)

def pairs (ps : List (List Nat)) : List (List Nat × List Nat) :=
  ps.foldr (fun a acc => ps.map (fun b => (a, b)) ++ acc) []

/-- Ordered pairs with both members non-constant. -/
def nonconstantPairs (ps : List (List Nat)) : List (List Nat × List Nat) :=
  (pairs ps).filter fun p => !constant p.1 && !constant p.2

/-- The five numbers of the recorded census for one carrier size: partitions, pairs with both
members non-constant, of those with a total join, with neither member determining the other,
and of the last those with the pair read together injective. -/
def census (ps : List (List Nat)) : Nat × Nat × Nat × Nat × Nat :=
  let nc := nonconstantPairs ps
  let loss := nc.filter fun p => !refines p.1 p.2 && !refines p.2 p.1
  (ps.length, nc.length, (nc.filter fun p => joinTotal p.1 p.2).length, loss.length,
    (loss.filter fun p => jointInjective p.1 p.2).length)

/-- On every listed pair: a non-constant common invariant is listed exactly when the join is
not total. -/
def iffHolds (ps : List (List Nat)) : Bool :=
  (pairs ps).all fun p => hasCommon ps p.1 p.2 == !joinTotal p.1 p.2

def parts2 : List (List Nat) := [[0, 0], [0, 1]]

def parts3 : List (List Nat) := [[0, 0, 0], [0, 0, 1], [0, 1, 0], [0, 1, 1], [0, 1, 2]]

def parts4 : List (List Nat) :=
  [[0, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0], [0, 0, 1, 1], [0, 0, 1, 2],
   [0, 1, 0, 0], [0, 1, 0, 1], [0, 1, 0, 2], [0, 1, 1, 0], [0, 1, 1, 1],
   [0, 1, 1, 2], [0, 1, 2, 0], [0, 1, 2, 1], [0, 1, 2, 2], [0, 1, 2, 3]]

/-- No two listed partitions of four points have the same kernel. -/
theorem parts4_distinct_kernels :
    ((pairs parts4).filter fun p => refines p.1 p.2 && refines p.2 p.1).length = 15 := by
  decide

theorem census2 : census parts2 = (2, 1, 0, 0, 0) := by decide

theorem census3 : census parts3 = (5, 16, 6, 6, 6) := by decide

set_option maxRecDepth 100000 in
theorem census4 : census parts4 = (15, 196, 90, 120, 84) := by decide

theorem iff2 : iffHolds parts2 = true := by decide

theorem iff3 : iffHolds parts3 = true := by decide

set_option maxRecDepth 100000 in
theorem iff4 : iffHolds parts4 = true := by decide

/-- The first listed pair on three points with only constant common invariants: classes
`{0,1}|{2}` and `{0,2}|{1}`, the example of the recorded output. -/
theorem example_no_common :
    constant [0, 0, 1] = false ∧ constant [0, 1, 0] = false ∧
    joinTotal [0, 0, 1] [0, 1, 0] = true ∧ hasCommon parts3 [0, 0, 1] [0, 1, 0] = false := by
  decide

/-- The same pair read together separates all three points. -/
theorem example_joint_injective : jointInjective [0, 0, 1] [0, 1, 0] = true := by decide

end WitnessedDifference.ObserverCensus
