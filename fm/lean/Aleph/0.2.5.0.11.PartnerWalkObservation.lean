import Aleph.«1.2.0.0.38.PartnerOrbitCoverage»

/-!
# Aleph.«0.2.5.0.11.PartnerWalkObservation»

AuthorityEffect: None.

Restates `fm/lean/AnomalonCosmos/U1/PartnerWalkObservation.lean`.
Each declaration keeps that source statement and that source name.
Terms are the hypotheses of each declaration.
This module does not support an inference the source does not prove.
One example in the source stays one example.
The reading address is a filing address. It is not a parent, not a value of S(n), and not a dimension.
This module is not imported from Aleph.lean. PartnerOrbitCoverage is not a lake root. The declarations in this file stay.
-/

/-! OWE-05: what two walkers can report about the carrier from inside one orbit. -/
namespace OmegaCodex.Cosmos.PartnerWalkObservation

open PartnerOrbitCoverage
open WitnessedDifference.BoundaryReceipt WitnessedDifference.ReceiptAdmission
open OmegaCodex.Cosmos.EncounterPerformance

inductive Command where
  | readLeft | readRight | stepLeft | stepRight | samePosition
  deriving DecidableEq, Repr

/-- A step moves one cursor and reports its new endpoint. Reads and comparison leave both still. -/
def answer {X : Type} [DecidableEq X] (partner : X → X) (report : X → Bool)
    (s : X × X) : Command → Bool × (X × X)
  | .readLeft => (report s.1, s)
  | .readRight => (report s.2, s)
  | .stepLeft => (report (partner s.1), (partner s.1, s.2))
  | .stepRight => (report (partner s.2), (s.1, partner s.2))
  | .samePosition => (decide (s.1 = s.2), s)

/-- The next command and returned value can depend on every answer so far. -/
inductive Protocol (R : Type) where
  | done (result : R)
  | ask (command : Command) (next : Bool → Protocol R)

def run {X R : Type} [DecidableEq X] (partner : X → X) (report : X → Bool)
    (s : X × X) : Protocol R → List (Command × Bool) × R
  | .done r => ([], r)
  | .ask c k =>
    let (b, t) := answer partner report s c
    let (log, r) := run partner report t (k b)
    ((c, b) :: log, r)

/-- Both parties start in the first component. Each may start at either end. -/
def embed (s : Bool × Bool) : (Bool × Bool) × (Bool × Bool) :=
  ((false, s.1), (false, s.2))

theorem same_answer (s : Bool × Bool) (c : Command) :
    answer flipWithinCycle Prod.snd (embed s) c =
      ((answer Bool.not id s c).1, embed (answer Bool.not id s c).2) := by
  obtain ⟨l, r⟩ := s
  cases c <;> cases l <;> cases r <;> rfl

/-- Full transcripts and returned values agree, even if both records are pooled. -/
theorem same_run {R : Type} (q : Protocol R) (s : Bool × Bool) :
    run flipWithinCycle Prod.snd (embed s) q = run Bool.not id s q := by
  induction q generalizing s with
  | done r => rfl
  | ask c k ih =>
    simp only [run, same_answer]
    exact congrArg (fun out : List (Command × Bool) × R =>
      ((c, (answer Bool.not id s c).1) :: out.1, out.2))
      (ih (answer Bool.not id s c).1 (answer Bool.not id s c).2)

inductive World where | single | double

def view {R : Type} (q : Protocol R) (s : Bool × Bool) : World → List (Command × Bool) × R
  | .single => run Bool.not id s q
  | .double => run flipWithinCycle Prod.snd (embed s) q

/-- Same scoped mark, with the rank-19 anchoring and binding on each original carrier. -/
def licensedHere (scope : Nat) : World → Prop
  | .single => Licensed markBytes scope scope (reading id false)
  | .double => Licensed markBytes scope scope (reading Prod.snd (false, false))

theorem opposite_verdicts (scope : Nat) :
    licensedHere scope .single ∧ ¬ licensedHere scope .double :=
  (two_cycles_control scope).2.2

/-- Any party reading any function of the pooled record must allow the two-pair history. -/
theorem no_local_warrant {R V : Type} (q : Protocol R) (s : Bool × Bool)
    (localView : List (Command × Bool) × R → V) (scope : Nat) :
    ¬ WarrantsAt (localView ∘ view q s) (licensedHere scope) .single := by
  intro warrant
  have equal : (localView ∘ view q s) .double = (localView ∘ view q s) .single :=
    congrArg localView (same_run q s)
  exact (opposite_verdicts scope).2 ((warrantsAt_iff ..).1 warrant .double equal)

/-- Starting at opposite ends, compare, step left, compare again, and consult the right end. -/
private def meetingTest : Protocol Bool :=
  .ask .samePosition fun together =>
    if together then .done false else
    .ask .stepLeft fun bit =>
      .ask .samePosition fun meet =>
        if meet then .ask .readRight fun other => .done (bit == other) else .done false

private def meetingRecord : List (Command × Bool) × Bool :=
  ([(.samePosition, false), (.stepLeft, true), (.samePosition, true), (.readRight, true)], true)

#guard run Bool.not id (false, true) meetingTest == meetingRecord
#guard run flipWithinCycle Prod.snd (embed (false, true)) meetingTest == meetingRecord

#print axioms same_answer
#print axioms same_run
#print axioms opposite_verdicts
#print axioms no_local_warrant

end OmegaCodex.Cosmos.PartnerWalkObservation
