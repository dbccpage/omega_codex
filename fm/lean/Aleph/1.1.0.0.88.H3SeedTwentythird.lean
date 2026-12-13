/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/H3SeedTwentythird.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
# Twenty-third seed: ordered-window cost and the map-back readings

Pin: `dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
Sources: `lean4_core/Twentythird/Map.lean`, `paper/twentythird/paper.md`.

Task: compare the ordered-window shift sum on the forward triangle with the cycle holonomy,
and record the map-back costs of the two-term images.
Comparison class: the triangle claims `(1, -1, 0)`, the images arb-twice, bra, raised, and once,
and the gauge `g(0) = 0`, `g(1) = 1` on the raised pair.
Cost measure: `n +` the least ordered shift sum.
Equality with Phi_1 is not stated.
Core Lean only. Mathlib stays out. Each proof is closed.
-/

set_option autoImplicit false

namespace WitnessedDifference.H3SeedTwentythird

def excessTri (x y : Nat) : Int :=
  if x = 0 ∧ y = 1 then 1 else if x = 1 ∧ y = 2 then -1 else 0

def g3 (g1 g2 : Int) (i : Nat) : Int :=
  if i = 0 then 0 else if i = 1 then g1 else g2

def absTerm (z : Int) : Nat := z.natAbs

def shiftSum (g1 g2 : Int) : Nat :=
  absTerm (excessTri 0 0 + g3 g1 g2 0 - g3 g1 g2 0) +
    absTerm (excessTri 0 1 + g3 g1 g2 0 - g3 g1 g2 1) +
    absTerm (excessTri 0 2 + g3 g1 g2 0 - g3 g1 g2 2) +
    absTerm (excessTri 1 0 + g3 g1 g2 1 - g3 g1 g2 0) +
    absTerm (excessTri 1 1 + g3 g1 g2 1 - g3 g1 g2 1) +
    absTerm (excessTri 1 2 + g3 g1 g2 1 - g3 g1 g2 2) +
    absTerm (excessTri 2 0 + g3 g1 g2 2 - g3 g1 g2 0) +
    absTerm (excessTri 2 1 + g3 g1 g2 2 - g3 g1 g2 1) +
    absTerm (excessTri 2 2 + g3 g1 g2 2 - g3 g1 g2 2)

def phi1Ordered : Nat := shiftSum 0 0

def triOpposite : Int × Int × Int := (1, -1, 0)

def triCycleClaims (e : Nat) : Int :=
  match e with
  | 0 => 1
  | 1 => -1
  | _ => 0

def cyclePhi : Nat := (triCycleClaims 0 + triCycleClaims 1 + triCycleClaims 2).natAbs

def cost3 (n least : Nat) : Nat := n + least

theorem phi1Ordered_eq_shiftSum : phi1Ordered = shiftSum 0 0 ∧ phi1Ordered = 2 := by
  refine ⟨rfl, ?_⟩
  decide

theorem shiftSum_three_ge_residual : 2 ≤ shiftSum 0 0 := by
  decide

/-- The zero gauge is a least ordered shift sum over all gauges:
`phi1Ordered = 2` and every gauge has `shiftSum g1 g2 ≥ 2`. The two
disjoint triangle bounds are `|1 - g1| + |g1| ≥ 1` and
`|-1 + g1 - g2| + |g2 - g1| ≥ 1`. -/
theorem phi1Ordered_le_shiftSum (g1 g2 : Int) :
    phi1Ordered ≤ shiftSum g1 g2 := by
  have h1 : 1 ≤ (1 - g1).natAbs + g1.natAbs := by
    have h := Int.natAbs_add_le (1 - g1) g1
    simp only [show (1 - g1) + g1 = 1 from by omega] at h
    simpa using h
  have h2 : 1 ≤ (-1 + g1 - g2).natAbs + (g2 - g1).natAbs := by
    have h := Int.natAbs_add_le (-1 + g1 - g2) (g2 - g1)
    simp only [show (-1 + g1 - g2) + (g2 - g1) = -1 from by omega] at h
    simpa using h
  have hsum : shiftSum g1 g2 = (1 - g1).natAbs + g2.natAbs + g1.natAbs +
      (-1 + g1 - g2).natAbs + g2.natAbs + (g2 - g1).natAbs := by
    unfold shiftSum excessTri g3 absTerm
    simp
  have hphi : phi1Ordered = 2 := by decide
  rw [hphi, hsum]
  omega

theorem cost_eq_n_plus_ordered_phi1 : cost3 3 phi1Ordered = 5 := by
  decide

theorem ordered_phi1_ne_cycle_phi1 : phi1Ordered ≠ cyclePhi ∧ cyclePhi = 0 := by
  refine ⟨?_, ?_⟩
  · decide
  · decide

def excessRaised (x y : Nat) : Int :=
  if x = 0 ∧ y = 1 then 1 else if x = 1 ∧ y = 0 then -1 else 0

def shiftRaised (g1 : Int) : Nat :=
  absTerm (excessRaised 0 0) +
    absTerm (excessRaised 0 1 + 0 - g1) +
    absTerm (excessRaised 1 0 + g1 - 0) +
    absTerm (excessRaised 1 1)

theorem raised_gauge : shiftRaised 1 = 0 := by
  decide

structure St7 where
  n : Nat
  tag : Nat
  deriving DecidableEq, Repr

def arbTwice : St7 := ⟨2, 0⟩
def braPair : St7 := ⟨2, 2⟩
def raisedPair : St7 := ⟨2, 1⟩
def onceSt : St7 := ⟨2, 3⟩

def costOf (s : St7) : Nat :=
  if s.tag = 0 then 4 else if s.tag = 2 then 4 else if s.tag = 1 then 2 else 3

namespace ReadBack3

end ReadBack3

def ReadBack3 (s : St7) : Option Nat :=
  if s.tag = 1 then some 0 else if s.tag = 3 then some 1 else none

theorem ReadBack3.functional (s : St7) (a b : Nat)
    (h1 : ReadBack3 s = some a) (h2 : ReadBack3 s = some b) : a = b := by
  rw [h1] at h2
  injection h2

theorem ReadBack3.congr (s t : St7) (h : s = t) : ReadBack3 s = ReadBack3 t := by
  subst h
  rfl

theorem readBack3_raisedPair : ReadBack3 raisedPair = some 0 := by
  decide

theorem readBack3_none : ReadBack3 arbTwice = none := by
  decide

theorem readBack3_arb : ReadBack3 onceSt = some 1 := by
  decide

/-- Bounds the returned read-back value `c`, not a cost. -/
theorem readBack3_some_of_cost_le_three (s : St7) (c : Nat)
    (h : ReadBack3 s = some c) : c ≤ 3 := by
  unfold ReadBack3 at h
  by_cases h1 : s.tag = 1
  · simp [h1] at h
    subst h
    decide
  · by_cases h3 : s.tag = 3
    · simp [h3] at h
      subst h
      decide
    · simp [h1, h3] at h

theorem cost3_arbTwice : costOf arbTwice = 4 ∧ cost3 2 2 = 4 := by
  refine ⟨?_, rfl⟩
  decide

theorem seventh_pair_apart : arbTwice ≠ braPair := by
  decide

theorem seventh_pair_merge : costOf arbTwice = costOf braPair := by
  decide

theorem twentysecond_pair_apart : arbTwice.tag ≠ braPair.tag := by
  decide

theorem ninth_pair_apart : arbTwice ≠ braPair :=
  seventh_pair_apart

theorem first_pair_states : (0, 1) ≠ (1, 0) := by
  decide

theorem first_pair_apart : (0, 1) ≠ (1, 0) :=
  first_pair_states

theorem first_pair_merge : cost3 2 0 = 2 ∧ shiftRaised 1 = 0 := by
  refine ⟨rfl, raised_gauge⟩

theorem carried_additions_merge3 :
    costOf arbTwice = 4 ∧ costOf raisedPair = 2 ∧ costOf onceSt = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · decide

def ofR (s : St7) : Nat × Nat := (s.n, s.tag)

theorem ofR_same_iff (s t : St7) : ofR s = ofR t ↔ s = t := by
  constructor
  · intro h
    cases s with
    | mk n tag =>
      cases t with
      | mk n' tag' =>
        simp [ofR] at h
        rcases h with ⟨hn, ht⟩
        subst hn
        subst ht
        rfl
  · intro h
    subst h
    rfl

theorem ofR_sameW_iff (s t : St7) : (s.n = t.n ∧ s.tag = t.tag) ↔ s = t := by
  constructor
  · intro h
    cases s with
    | mk n tag =>
      cases t with
      | mk n' tag' =>
        rcases h with ⟨hn, ht⟩
        subst hn
        subst ht
        rfl
  · intro h
    subst h
    simp

end WitnessedDifference.H3SeedTwentythird
