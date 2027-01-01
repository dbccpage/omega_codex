/- Imported so that this repository carries its own Lean evidence.
   Original sha256: 1007879d5728f97c65ca140855bede768e585e9de405f5d8bf7e45cb6f7301a4 (bytes as found)
   Imported on    : 2027-01-01
   Source         : fm/lean/Math/Reasoning/EncounterClocks.lean
   Module         : Reasoning.EncounterClocks
   Changes        : the one local import line rewritten to Reasoning.WalkHolonomy (the atlas copy of the same owner, namespace OmegaCodex.Reasoning.WalkHolonomy unchanged); no declaration, proof or comment edited.
   AuthorityEffect: None. -/
import Reasoning.WalkHolonomy

namespace Reasoning.EncounterClocks

open OmegaCodex.Reasoning.WalkHolonomy

/-- A physical itinerary follows recorded forward legs. A return journey has
its own forward records. The formal backward edges subtract prior records. -/
def Forward {G : Graph n m} : {u v : Fin n} → Walk G u v → Prop
  | _, _, .nil _ => True
  | _, _, .fwd _ tail => Forward tail
  | _, _, .bwd _ _ => False

/-- Both clocks use D equal parts per second and H parts per tick, H,D > 0.
After taking a common denominator this covers any finite rational calibration.
Readings are independently supplied integers in those parts. -/
structure ClockUnit where
  partsPerSecond : Nat
  partsPerTick : Nat
  positiveDenominator : 0 < partsPerSecond
  positiveTick : 0 < partsPerTick

theorem calibrated_iff_forward_elapsed (G : Graph n m)
    (reading : Fin n → Int) (unit : ClockUnit) :
    (∀ e, 0 < G.w e ∧ reading (G.src e) + (unit.partsPerTick : Int) * G.w e = reading (G.tgt e)) ↔
    ((∀ e, 0 < G.w e) ∧ ∀ {u v} (p : Walk G u v), Forward p →
      reading u + (unit.partsPerTick : Int) * p.tally = reading v) := by
  constructor
  · intro localCal
    refine ⟨fun e => (localCal e).1, ?_⟩
    intro u v p
    induction p with
    | nil v => intro _; simp [Walk.tally]
    | fwd e p ih =>
      intro forward
      simp only [Walk.tally, Int.mul_add, ← Int.add_assoc, (localCal e).2]
      exact ih forward
    | bwd e p ih => intro h; exact False.elim h
  · rintro ⟨positive, pathCal⟩ e
    refine ⟨positive e, ?_⟩
    simpa [Walk.tally] using pathCal (Walk.fwd e (.nil _)) trivial

abbrev Signals := Nat × Nat
def home : List Signals := [(5,5), (5,5)]
def traveler : List Signals := [(2,8), (8,2)]

def total (read : Signals → Nat) (legs : List Signals) : Nat := (legs.map read).sum
def low (s : Signals) := min s.1 s.2
def twiceMean (s : Signals) := s.1 + s.2
def high (s : Signals) := max s.1 s.2

theorem twin_same_signals :
    (total Prod.fst home, total Prod.snd home) = (10,10) ∧
    (total Prod.fst traveler, total Prod.snd traveler) = (10,10) := by decide

theorem twin_three_orderings :
    (total low home, total low traveler) = (10,4) ∧
    (total twiceMean home, total twiceMean traveler) = (20,20) ∧
    (total high home, total high traveler) = (10,16) := by decide

theorem balanced_leg_agreement (k : Nat) :
    low (k,k) = k ∧ twiceMean (k,k) = 2*k ∧ high (k,k) = k := by
  simp [low, high, twiceMean, Nat.two_mul]

/-- The optional product rule requires an exact nonnegative square root on each leg. -/
def productLeg (s : Signals) (ticks : Nat) : Bool := ticks*ticks == s.1*s.2

theorem twin_product_choice :
    home.zipWith productLeg [5,5] = [true,true] ∧
    traveler.zipWith productLeg [4,4] = [true,true] ∧
    productLeg (2,8) (low (2,8)) = false ∧ productLeg (10,10) 10 = true := by decide

/-- Exact whole-second witness for the supplied exterior Schwarzschild rate.
Radius in Schwarzschild radii is r/d; speed magnitude in units of c is p/q.
The guards select an exterior radius and subluminal motion. Squaring and
clearing denominators gives dtau² r q² = dt² (r-d) (q²-p²). -/
def elapsedFits (r d p q dt dtau : Nat) : Bool :=
  0 < d && d < r && p < q &&
    dtau^2 * r * q^2 == dt^2 * (r-d) * (q^2-p^2)

def wholeSeconds (r d p q dt : Nat) : List Nat :=
  (List.range (dt+1)).filter (elapsedFits r d p q dt)

theorem twin_supplied_rate :
    wholeSeconds 4 3 0 1 10 = [5] ∧
    wholeSeconds 4 3 3 5 10 = [4] ∧
    wholeSeconds 25 9 0 1 10 = [8] ∧
    wholeSeconds 3 3 0 1 10 = [] := by decide

end Reasoning.EncounterClocks
