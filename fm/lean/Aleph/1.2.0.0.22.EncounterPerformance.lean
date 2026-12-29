import Aleph.«0.2.4.0.24.EncounterWarrants»
/-!
# Aleph.«1.2.0.0.22.EncounterPerformance»

Absorbed from `fm/lean/AnomalonCosmos/loose_files/EncounterPerformance.lean`.
Declarations keep their source statements and namespaces.
Terms are the hypotheses of each declaration.
The reading address `1.2.0.0.22.EncounterPerformance` is a filing address.
-/

/-!
# What can a party warrant about this encounter?

Fix the histories allowed by the parties' terms. A view contains everything
available to one party for this claim. Histories and views are supplied for
this comparison. Neither is a definition of the origin of an encounter.
-/

namespace OmegaCodex.Cosmos.EncounterPerformance

universe u v w

/-- A sound reading of this party's view accepts the claim at this history.
It may decline to give a verdict elsewhere. -/
abbrev WarrantsAt := @Aleph.EncounterWarrants.WarrantsAt
theorem warrantsAt_iff {H : Type u} {V : Type v}
    (view : H → V) (claim : H → Prop) (h : H) :
    WarrantsAt view claim h ↔ ∀ k, view k = view h → claim k :=
  Aleph.EncounterWarrants.warrantsAt_iff view claim h

/-- The same proposed act can ground the two readings if each party can
warrant it locally and the parties supply its link to both performances. -/
theorem shared_act_suffices {H : Type u} {L : Type v} {R : Type w}
    {left : H → L} {right : H → R} {shared leftAct rightAct : H → Prop} {h : H}
    (leftWarrant : WarrantsAt left shared h) (rightWarrant : WarrantsAt right shared h)
    (binding : ∀ k, shared k → leftAct k ∧ rightAct k) :
    WarrantsAt left (fun k => leftAct k ∧ rightAct k) h ∧
    WarrantsAt right (fun k => rightAct k ∧ leftAct k) h := by
  constructor
  · apply (warrantsAt_iff _ _ _).2
    intro k same
    exact binding k ((warrantsAt_iff _ _ _).1 leftWarrant k same)
  · apply (warrantsAt_iff _ _ _).2
    intro k same
    exact (binding k ((warrantsAt_iff _ _ _).1 rightWarrant k same)).symm

namespace Replay

/-- Keep the parties and the encounter being discussed fixed across the
three alternatives. The constructor names describe the modeler's cases. -/
inductive History where
  | live
  | replayLeft
  | replayRight

def transcript (_ : History) : Bool × Bool := (true, true)

/-- These indicators describe which responses were made here. Treating an
indicator as a party's accessible view in a test explicitly adds that term. -/
def leftHere : History → Bool
  | .replayLeft => false
  | _ => true

def rightHere : History → Bool
  | .replayRight => false
  | _ => true

def BothHere (h : History) : Prop := leftHere h = true ∧ rightHere h = true

/-- Within these three histories, a view warrants the live claim exactly
when its live value differs from the value on each one-sided replay. -/
theorem warrants_live_iff {V : Type v} (view : History → V) :
    WarrantsAt view BothHere .live ↔
      view .replayLeft ≠ view .live ∧ view .replayRight ≠ view .live := by
  refine (warrantsAt_iff view BothHere .live).trans ?_
  constructor
  · intro all
    exact ⟨fun same => Bool.noConfusion (all .replayLeft same).1,
           fun same => Bool.noConfusion (all .replayRight same).2⟩
  · rintro ⟨noLeft, noRight⟩ k same
    cases k with
    | live => exact ⟨rfl, rfl⟩
    | replayLeft => exact (noLeft same).elim
    | replayRight => exact (noRight same).elim

/-- Even a reader given both affirmative answers cannot warrant the live
conjunction from this transcript. -/
theorem transcript_cannot_warrant : ¬ WarrantsAt transcript BothHere .live :=
  fun warrant => ((warrants_live_iff transcript).1 warrant).2 rfl

/-- Even granting each party an accurate indicator for its own performance
leaves the other party's replay compatible with its view. -/
theorem own_indicators :
    (WarrantsAt leftHere (fun h => leftHere h = true) .live ∧
     WarrantsAt rightHere (fun h => rightHere h = true) .live) ∧
    (¬ WarrantsAt leftHere BothHere .live ∧ ¬ WarrantsAt rightHere BothHere .live) := by
  constructor
  · exact ⟨⟨fun bit => bit = true, rfl, fun _ accepted => accepted⟩,
           ⟨fun bit => bit = true, rfl, fun _ accepted => accepted⟩⟩
  · exact ⟨fun w => ((warrants_live_iff leftHere).1 w).2 rfl,
           fun w => ((warrants_live_iff rightHere).1 w).1 rfl⟩

end Replay
end OmegaCodex.Cosmos.EncounterPerformance

namespace OmegaCodex.Cosmos.PrimitiveVocabulary

/-- The same affirmative transcript can come from either one-sided replay. -/
theorem transcript_cannot_witness_both :
    ¬ Witness EncounterPerformance.Replay.transcript
      (fun k => EncounterPerformance.Replay.leftHere k = true)
      (fun k => EncounterPerformance.Replay.rightHere k = true) .live :=
  EncounterPerformance.Replay.transcript_cannot_warrant

#print axioms transcript_cannot_witness_both

end OmegaCodex.Cosmos.PrimitiveVocabulary
