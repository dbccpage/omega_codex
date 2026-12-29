import Aleph.«0.0.2.1.4.OccurrenceSupport»
import Aleph.«0.0.0.0.4.FiberObstruction»

/-!
# Finite readings of a supplied ladder

The one-constructor mark and the two-symbol raw stream are different carriers. An
interpretation supplies a carrier for the stream. The finite controls and the pointed
homomorphism use their stated observations, rules and budgets.
-/

namespace Aleph.FiniteLadderReadings

/-! ## Floor — two constructors, difference read off them

Nothing numeric precedes `dif_irrefl`. No host arithmetic, no clock.
-/

inductive Mark where
  | lo
  | hi

/-- Difference read off the two constructors. -/
def dif (a b : Mark) : Bool :=
  match a, b with
  | .lo, .lo => false
  | .hi, .hi => false
  | .lo, .hi => true
  | .hi, .lo => true

/-- No mark differs from itself. -/
theorem dif_irrefl (a : Mark) : dif a a = false := by
  cases a <;> rfl

/-! ## Raw stream — two readings, license unproved

The channel yields two atom constructors. A reading attaches a mark.
OWE-05 stays open: the stream does not license a carrier.
-/

inductive Atom where
  | lt
  | gt

def RawStream : Type := List Atom

def pairStream : RawStream := [Atom.lt, Atom.gt]

/-- A reading interprets a raw stream by attaching a carrier mark.
The observation is the stream itself, before interpretation. -/
structure Reading where
  stream : RawStream
  carrier : Mark

def observe : Reading → RawStream := fun r => r.stream

/-- T-02: the same raw stream admits two readings with opposite carriers.
The carrier is a supply-side choice. OWE-05 stays open: this theorem
does not prove a license from the bytes to a reading. -/
theorem carrier_underspecified :
    ∃ r₁ r₂ : Reading,
      observe r₁ = observe r₂ ∧ dif r₁.carrier r₂.carrier = true :=
  ⟨⟨pairStream, Mark.lo⟩, ⟨pairStream, Mark.hi⟩, rfl, rfl⟩

/-! ## Clock/measurement purchase

Host arithmetic is purchased here. Numeric nearness, disagreement, and
the endpoint countermodel are stated only after this purchase.
-/

/-- Agreement on measured items: equal up to one unit. -/
def near (x y : Nat) : Bool := (x - y).ble 1 && (y - x).ble 1

/-- Disagreement over the purchased measurement: the complement of `near`. -/
def D (x y : Nat) : Bool := !near x y

/-- Disagreement stays irreflexive after the clock/measurement purchase. -/
theorem D_irrefl (x : Nat) : D x x = false := by
  have h : x - x = 0 := by omega
  have e : D x x = !((x - x).ble 1 && (x - x).ble 1) := rfl
  rw [e, h]
  rfl

/-- G3 obstacle: neighboring agreement does not force agreement of the endpoints. Disagreement refuses to chain. -/
theorem g3_not_transitive :
    D 10 11 = false ∧ D 11 12 = false ∧ D 10 12 = true := by
  unfold D near
  decide

/-! ## Counting — four carriers into three symbols, then a team of ten -/

/-- Minimal core: four carriers into three symbols force a repeat. -/
theorem collision4into3 (f : Nat → Nat) (h3 : ∀ n, f n < 3) :
    ∃ i j : Nat, i < 4 ∧ j < 4 ∧ i ≠ j ∧ f i = f j := by
  by_cases h01 : f 0 = f 1
  · exact ⟨0, 1, by omega, by omega, by omega, h01⟩
  by_cases h02 : f 0 = f 2
  · exact ⟨0, 2, by omega, by omega, by omega, h02⟩
  by_cases h03 : f 0 = f 3
  · exact ⟨0, 3, by omega, by omega, by omega, h03⟩
  by_cases h12 : f 1 = f 2
  · exact ⟨1, 2, by omega, by omega, by omega, h12⟩
  by_cases h13 : f 1 = f 3
  · exact ⟨1, 3, by omega, by omega, by omega, h13⟩
  by_cases h23 : f 2 = f 3
  · exact ⟨2, 3, by omega, by omega, by omega, h23⟩
  exfalso
  have h0 := h3 0
  have h1 := h3 1
  have h2 := h3 2
  have h3v := h3 3
  omega

/-- Ten observers is a purchased instance of `collision4into3`. -/
theorem pigeon10into3 (f : Nat → Nat) (h3 : ∀ n, f n < 3) :
    ∃ i j : Nat, i < 10 ∧ j < 10 ∧ i ≠ j ∧ f i = f j := by
  obtain ⟨i, j, hi, hj, hne, heq⟩ := collision4into3 f h3
  exact ⟨i, j, by omega, by omega, hne, heq⟩

/-! ## Shared ancestry -/

/-- Two kernels disagree on item `x` when their reports differ. -/
def disagree (k₁ k₂ : Nat → Bool) (x : Nat) : Bool := !(k₁ x == k₂ x)

/-- Shared ancestry (pointwise-equal kernels) gives zero internal
disagreement on every item. -/
theorem same_ancestry_zero_disagreement
    (k₁ k₂ : Nat → Bool) (same : ∀ n, k₁ n = k₂ n) (x : Nat) :
    disagree k₁ k₂ x = false := by
  simp [disagree, same x]

/-- Zero internal disagreement while every clone is wrong on every item.
The ground-truth map `truth` is a witness device, not a party purchase. -/
theorem zero_disagreement_with_all_wrong
    (k truth : Nat → Bool) (wrong : ∀ n, k n = !truth n) (x : Nat) :
    disagree k k x = false ∧ k x ≠ truth x := by
  constructor
  · simp [disagree]
  · intro h
    rw [wrong x] at h
    cases hb : truth x with
    | false => rw [hb] at h; simp at h
    | true => rw [hb] at h; simp at h

/-! ## Zero-veto rule and the escalation condition -/

/-- Faction utilities on the two collective proposals. Each faction
strictly prefers its own. -/
def uF1 : Nat → Nat := fun p => if p = 1 then 1 else 0
def uF2 : Nat → Nat := fun p => if p = 1 then 0 else 1

/-- Rule 224, the zero-veto rule: a proposal passes only when both
factions rate it acceptable. Any other voting rule is a different purchase. -/
def passes (p : Nat) : Bool := uF1 p == 1 && uF2 p == 1

/-- Deadlock under the zero-veto rule only. Orthogonal utilities veto both
proposals when passage requires zero vetoes. This is not a deadlock under
every voting rule. -/
theorem veto_deadlock : passes 1 = false ∧ passes 2 = false := by
  constructor <;> rfl

/-- Closed-regime flags: abstain, cheap exit, probe, audit. -/
structure Regime where
  abstainAllowed : Bool
  exitCheap : Bool
  probeOpen : Bool
  auditWindow : Bool

/-- Escalation condition, not a physical transition.
The Bool is exactly the conjunction of the four negated flags:
abstain withheld, exit not cheap, probe closed, and audit closed.
All four closed makes it true. Opening any one flag makes it false.
The physical event, if any, lives in the operational layer. -/
def escalation (r : Regime) : Bool :=
  !r.abstainAllowed && !r.exitCheap && !r.probeOpen && !r.auditWindow

/-- All four flags closed: the escalation condition holds. -/
theorem escalation_closed :
    escalation ⟨false, false, false, false⟩ = true := rfl

/-- Opening abstain makes the escalation condition false. -/
theorem control1_peace (r : Regime) (h : r.abstainAllowed = true) :
    escalation r = false := by
  simp [escalation, h]

/-- Opening cheap exit makes the escalation condition false. -/
theorem control2_peace (r : Regime) (h : r.exitCheap = true) :
    escalation r = false := by
  simp [escalation, h]

/-- Opening the probe makes the escalation condition false. -/
theorem control3_peace (r : Regime) (h : r.probeOpen = true) :
    escalation r = false := by
  simp [escalation, h]

/-- Opening the audit window makes the escalation condition false. -/
theorem control4_peace (r : Regime) (h : r.auditWindow = true) :
    escalation r = false := by
  simp [escalation, h]

/-! ## Injury — an inequality on the existing witnesses -/

/-- Injury is the inequality `budget j < cost`. -/
def injured (budget : Nat → Nat) (cost : Nat) (j : Nat) : Prop :=
  budget j < cost

/-- Conflict cost witness. Not retuned. -/
def conflictCost : Nat := 7

/-- Body budgets: index 7 carries 6, every other index carries 8. -/
def bodyBudget : Nat → Nat := fun i => if i = 7 then 6 else 8

/-- The weakest declared budget sits strictly under the conflict cost. -/
theorem weakest_injured : injured bodyBudget conflictCost 7 :=
  Nat.lt_succ_self 6

/-- A strong declared budget is not under the conflict cost. -/
theorem strong_uninjured : ¬ injured bodyBudget conflictCost 1 :=
  fun h => Nat.not_lt.mpr (Nat.le_succ 7) h


/-- Pointed witnessed relation housing for `_root_.Aleph.FiniteLadderReadings.Mark`. -/
def markPtdRel : Aleph.PointedRelations.PtdRel where
  X := Mark
  r := fun a b => a = .lo ∧ b = .hi
  a := .lo
  b := .hi
  w := ⟨rfl, rfl⟩

/-- `markPtdRel` satisfies `WitnessedDifference.Beginning.beginningBill` without `Classical.choice`. -/
theorem markPtdRel_bill : WitnessedDifference.Beginning.beginningBill markPtdRel := by
  intro x hx
  cases x
  · exact Mark.noConfusion hx.2
  · exact Mark.noConfusion hx.1

/-- Bridge between PR #1147 and GLM §0.4: `_root_.Aleph.FiniteLadderReadings.Mark` receives the unique
injective morphism from `WitnessedDifference.Beginning.oneOcc`, showing the
two-constructor housing embeds after the unglued one-occurrence floor rather than
preceding it. -/
theorem cosmosLadder_mark_is_oneOcc_hom :
    ∃ h : Aleph.PointedRelations.Hom
        WitnessedDifference.Beginning.oneOcc markPtdRel,
      (∀ h' : Aleph.PointedRelations.Hom
          WitnessedDifference.Beginning.oneOcc markPtdRel, h' = h) ∧
      (∀ x y : WitnessedDifference.Beginning.oneOcc.X, h.f x = h.f y → x = y) := by
  obtain ⟨h, hunique⟩ := WitnessedDifference.Beginning.oneOcc_initial markPtdRel
  refine ⟨h, hunique, ?_⟩
  exact WitnessedDifference.Beginning.beginning_embeds markPtdRel markPtdRel_bill h


/-- Bridge from the pre-arithmetic `_root_.Aleph.FiniteLadderReadings` carrier ambiguity to `TheAleph.Collision`:
two `Reading`s with identical observed raw stream `[atomLT, atomGT]` and opposite `Mark`
carriers form an irreflexive witnessed collision. -/
theorem cosmos_carrier_underspecified_is_collision :
    ∃ r₁ r₂ : _root_.Aleph.FiniteLadderReadings.Reading,
      _root_.Aleph.Obstruction.O _root_.Aleph.FiniteLadderReadings.observe _root_.Aleph.FiniteLadderReadings.Reading.carrier r₁ r₂ :=
  ⟨⟨_root_.Aleph.FiniteLadderReadings.pairStream, _root_.Aleph.FiniteLadderReadings.Mark.lo⟩,
   ⟨_root_.Aleph.FiniteLadderReadings.pairStream, _root_.Aleph.FiniteLadderReadings.Mark.hi⟩,
   rfl, fun h => _root_.Aleph.FiniteLadderReadings.Mark.noConfusion h⟩

#print axioms carrier_underspecified
#print axioms g3_not_transitive
#print axioms cosmosLadder_mark_is_oneOcc_hom
#print axioms cosmos_carrier_underspecified_is_collision

end Aleph.FiniteLadderReadings
