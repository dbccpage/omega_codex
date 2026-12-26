import Aleph.«0.2.5.0.2.ContactHandoff»
import Aleph.«1.2.0.0.14.CorrectionOrigins»

/-!
# Aleph.«0.2.5.0.7.FixedCueResponse»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U1/FixedCueResponse.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
-/

/-!
# One private tab switch at a fixed public cue

The tester changes its tab once. The other tab and public cue stay fixed. A grip
can compare the ordered force returns only when it has received both samples.
At each grip the stable comparison tests one fixed law of its own outgoing tab.
Only the tester varies that input. The controls allow slot-dependent playback
and independent force delivery. The people, ports and comparison slots are supplied.
-/

set_option autoImplicit false

namespace OmegaCodex.Genesis.FixedCueResponse

open OmegaCodex.Cosmos.EncounterPerformance
open OmegaCodex.Cosmos.TwoSidedCorrection (Driver reply atPair)
open OmegaCodex.Cosmos.CorrectionOrigins (Mechanics manual)
open OmegaCodex.Genesis.LocalContactWarrant (Port Contacts ownContact)
open OmegaCodex.Genesis.ContactHandoff (fromPeer)

universe u

/-- Two specified laws: an opposing correction tracks either the private choice
or the known public cue. The Boolean index names the peer-tracking law. -/
def knownReturn (cue choice : Bool) (tracksChoice : Bool) : Bool :=
  if tracksChoice then !choice else !cue

theorem single_switch_known_rules_iff (cue choice : Bool) :
    WarrantsAt (knownReturn cue choice) (fun tracks => tracks = true) true ↔ choice ≠ cue := by
  refine (warrantsAt_iff _ _ _).trans ?_
  constructor
  · intro sound same
    subst choice
    exact Bool.noConfusion (sound false rfl)
  · intro differs tracks same
    cases tracks with
    | true => rfl
    | false =>
      cases choice <;> cases cue <;> first | exact (differs rfl).elim | exact Bool.noConfusion same

def returns {A : Type u} (a b : Bool) (f : Bool → A) : A × A := (f a, f b)

/-- Across all stable laws, one sample always fits a constant law. -/
theorem single_return_underdetermines {A : Type u} (choice : Bool) (f : Bool → A) :
    ¬ WarrantsAt (fun g : Bool → A => g choice) (fun g => g false ≠ g true) f := by
  intro warrant
  exact ((warrantsAt_iff _ _ _).mp warrant (fun _ => f choice) rfl) rfl

/-- The local two-sample record warrants a nonconstant binary-input law exactly
when the two returns differ. The response alphabet needs no equality procedure. -/
theorem paired_returns_iff {A : Type u} (a b : Bool) (f : Bool → A) :
    WarrantsAt (returns a b) (fun g => g false ≠ g true) f ↔ f a ≠ f b := by
  refine (warrantsAt_iff _ _ _).trans ?_
  constructor
  · intro sound same
    exact (sound (fun _ => f a) (Prod.ext rfl same)) rfl
  · intro different g same flat
    have first : g a = f a := congrArg Prod.fst same
    have second : g b = f b := congrArg Prod.snd same
    have equalInputsReturn : g a = g b := by
      cases a <;> cases b <;> first | rfl | exact flat | exact flat.symm
    exact different (first.symm.trans (equalInputsReturn.trans second))

def other : Port → Port
  | .left => .right
  | .right => .left

/-- In the first slot both tabs equal the cue. Only the tester changes in slot two. -/
def tabs (tester : Port) (cue second : Bool) : Contacts :=
  let chosen := if second then !cue else cue
  match tester with
  | .left => (chosen, cue)
  | .right => (cue, chosen)

/-- Each grip sees the cue, chosen tab, arriving peer tab, an accurate indication
of its own movement, and the incoming force. -/
structure Grip (A : Type u) where
  cue : Bool
  chosen : Bool
  arriving : Bool
  moved : Bool
  force : A

def gripSample {A : Type u} (who tester : Port) (cue second moved : Bool) (force : A) : Grip A :=
  let choices := tabs tester cue second
  ⟨cue, ownContact who choices, fromPeer who id choices, moved, force⟩

def withHeaders {A : Type u} (who tester : Port) (cue : Bool) (motion : Bool × Bool)
    (force : A × A) : Grip A × Grip A :=
  (gripSample who tester cue false motion.1 force.1, gripSample who tester cue true motion.2 force.2)

/-- The cue, tab display, and own movement reports are fixed across the stable
comparison. Only the tester sends both tab values to its incoming return law. -/
theorem stable_at_grip_iff {A : Type u} (who tester : Port) (cue : Bool)
    (motion : Bool × Bool) (f : Bool → A) :
    WarrantsAt (fun g => withHeaders who tester cue motion
      (returns cue (ownContact who (tabs tester cue true)) g)) (fun g => g false ≠ g true) f ↔
      who = tester ∧ f false ≠ f true := by
  let observe := returns (A := A) cue (ownContact who (tabs tester cue true))
  have same :
      WarrantsAt (fun g => withHeaders who tester cue motion (observe g)) (fun g => g false ≠ g true) f ↔
        WarrantsAt observe (fun g => g false ≠ g true) f := by
    constructor
    · rintro ⟨accept, yes, sound⟩
      exact ⟨fun pair => accept (withHeaders who tester cue motion pair), yes, sound⟩
    · rintro ⟨accept, yes, sound⟩
      exact ⟨fun records => accept (records.1.force, records.2.force), yes, sound⟩
  refine same.trans ((paired_returns_iff _ _ _).trans ?_)
  cases who <;> cases tester <;> cases cue <;> simp [tabs, ownContact, ne_comm]

def driverAtPeer (who : Port) (m : Mechanics) : Driver :=
  match who with
  | .left => m.ports.right.driver
  | .right => m.ports.left.driver

def ownMoved (who : Port) (m : Mechanics) : Bool :=
  match who with | .left => m.leftMoved | .right => m.rightMoved

structure Run where
  baseline : Mechanics
  switched : Mechanics

def inSlot (r : Run) (second : Bool) : Mechanics := if second then r.switched else r.baseline

def genuine (cue : Bool) : Run := ⟨manual cue cue, manual cue cue⟩

def atGrip (who tester : Port) (cue : Bool) (r : Run) : Grip Bool × Grip Bool :=
  let chosen := ownContact who (tabs tester cue true)
  withHeaders who tester cue (ownMoved who r.baseline, ownMoved who r.switched)
    (reply (driverAtPeer who r.baseline) false cue, reply (driverAtPeer who r.switched) true chosen)

def pool (tester : Port) (cue : Bool) (r : Run) :=
  (atGrip .left tester cue r, atGrip .right tester cue r)

theorem manual_records (tester : Port) (cue : Bool) :
    atGrip tester tester cue (genuine cue) =
      (⟨cue,cue,cue,true,!cue⟩, ⟨cue,!cue,cue,true,cue⟩) ∧
    atGrip (other tester) tester cue (genuine cue) =
      (⟨cue,cue,cue,true,!cue⟩, ⟨cue,cue,!cue,true,!cue⟩) := by
  cases tester <;> cases cue <;> exact ⟨rfl, rfl⟩

/-- Throughout the full run family each grip can certify the force comparison
it actually received. The tester saw a change and the other grip saw a repeat. -/
theorem warrants_return_comparison (who tester : Port) (cue : Bool) :
    WarrantsAt (atGrip who tester cue) (fun r =>
      ((atGrip who tester cue r).1.force ≠ (atGrip who tester cue r).2.force) ↔ who = tester)
      (genuine cue) := by
  apply (warrantsAt_iff _ _ _).mpr
  intro r same
  rw [same]
  cases who <;> cases tester <;> cases cue <;> decide

/-- At the grip's actual sample each party can warrant its own movement on
the supplied accurate movement indication. -/
theorem warrants_own_motion (who tester : Port) (cue slot : Bool) :
    WarrantsAt (atGrip who tester cue) (fun r => ownMoved who (inSlot r slot) = true) (genuine cue) := by
  apply (warrantsAt_iff _ _ _).mpr
  intro r same
  have first := congrArg (fun v : Grip Bool × Grip Bool => v.1.moved) same
  have second := congrArg (fun v : Grip Bool × Grip Bool => v.2.moved) same
  cases who <;> cases slot <;> first | exact first | exact second

/-- Replace the mechanism delivering to the selected grip. Both humans move. -/
def replaced (receiver : Port) (cue : Bool) (replacement : Driver) : Mechanics :=
  match receiver with
  | .left => ⟨atPair cue cue .person replacement, true, true⟩
  | .right => ⟨atPair cue cue replacement .person, true, true⟩

def replaceAt (receiver : Port) (cue slot : Bool) (d : Driver) : Run :=
  if slot then ⟨manual cue cue, replaced receiver cue d⟩ else ⟨replaced receiver cue d, manual cue cue⟩

/-- The counterfactual keeps this slot fixed and varies only the private input. -/
def sensitiveAt (receiver : Port) (slot : Bool) (r : Run) : Prop :=
  let d := driverAtPeer receiver (inSlot r slot)
  reply d slot false ≠ reply d slot true

/-- This prearranged tape fits the specified order. At neither slot does its
force depend on the tab supplied in that slot. -/
theorem tape_control (tester : Port) (cue : Bool) :
    let m := replaced tester cue (.tape (!cue))
    pool tester cue ⟨m,m⟩ = pool tester cue (genuine cue) ∧
      ∀ slot, ¬ sensitiveAt tester slot ⟨m,m⟩ := by
  cases tester <;> cases cue <;>
    exact ⟨rfl, fun slot different => by cases slot <;> exact different rfl⟩

/-- The other slot is genuine. A constant return chosen for this receiver and
slot reproduces both complete grip records. -/
theorem held_slot_control (receiver tester : Port) (cue slot : Bool) :
    let input := ownContact receiver (tabs tester cue slot)
    let alt := replaceAt receiver cue slot (.held (!input))
    inSlot alt (!slot) = manual cue cue ∧ pool tester cue alt = pool tester cue (genuine cue) ∧
      ¬ sensitiveAt receiver slot alt := by
  cases receiver <;> cases tester <;> cases cue <;> cases slot <;>
    exact ⟨rfl, rfl, fun different => different rfl⟩

/-- Replace just the selected receiver's force source at the selected slot.
A responsive servo gives the genuine returns while both humans honestly move. -/
theorem servo_control (receiver tester : Port) (cue slot : Bool) :
    let alt := replaceAt receiver cue slot .standIn
    let m := inSlot alt slot
    inSlot alt (!slot) = manual cue cue ∧ m.leftMoved = true ∧ m.rightMoved = true ∧
      pool tester cue alt = pool tester cue (genuine cue) ∧
      sensitiveAt receiver slot alt ∧ driverAtPeer receiver m ≠ .person := by
  cases receiver <;> cases tester <;> cases cue <;> cases slot <;>
    exact ⟨rfl, rfl, rfl, rfl, Bool.noConfusion, Driver.noConfusion⟩

/-- Either grip, or even the whole pool, admits the fitted constant and the
responsive servo. The receiver whose peer is under test can be either party
in the very same run, independently of who changed the tab. -/
theorem source_limits {V : Type u} (receiver tester : Port) (cue slot : Bool)
    (read : (Grip Bool × Grip Bool) × (Grip Bool × Grip Bool) → V) :
    ¬ WarrantsAt (fun r => read (pool tester cue r)) (sensitiveAt receiver slot) (genuine cue) ∧
    ¬ WarrantsAt (fun r => read (pool tester cue r))
      (fun r => driverAtPeer receiver (inSlot r slot) = .person) (genuine cue) := by
  constructor
  · intro warrant
    obtain ⟨_, same, fails⟩ := held_slot_control receiver tester cue slot
    exact fails ((warrantsAt_iff _ _ _).mp warrant _ (congrArg read same))
  · intro warrant
    obtain ⟨_, _, _, same, _, fails⟩ := servo_control receiver tester cue slot
    exact fails ((warrantsAt_iff _ _ _).mp warrant _ (congrArg read same))

end OmegaCodex.Genesis.FixedCueResponse
