import Aleph.«0.0.2.2.0.DifferenceVocabulary»
import Aleph.«0.2.5.0.5.EncounterAlignment»
import Aleph.«1.2.0.0.22.EncounterPerformance»

/-!
# Encounter vocabulary (`Witness` and `Togetherness`)

AuthorityEffect: None.

Split out of `0.0.2.2.1.PrimitiveVocabulary.lean` to eliminate the R0 → R4
(`0.2.5.0.5.EncounterAlignment`) and Root-0 → Root-1
(`1.2.0.0.22.EncounterPerformance`) upward import violation. Keeps the
`OmegaCodex.Cosmos.PrimitiveVocabulary` namespace so downstream callers
(`0.2.5.0.3.ContextProgram`, `1.2.0.0.21.EncounterAttestation`) require only
an import update.

Terms: the supplied party view, attestation predicate, claim, and matching rules.
-/

set_option autoImplicit false

namespace OmegaCodex.Cosmos.PrimitiveVocabulary

universe u v

/-- One party's warrant that it made this attestation here and that its claim holds.
The party supplies its own view and what counts as its attestation of this particular claim. -/
def Witness {H : Type u} {V : Type v} (view : H → V) (attestedHere claim : H → Prop)
    (here : H) : Prop :=
  EncounterPerformance.WarrantsAt view (fun k => attestedHere k ∧ claim k) here

theorem witness_iff {H : Type u} {V : Type v} (view : H → V)
    (attestedHere claim : H → Prop) (here : H) :
    Witness view attestedHere claim here ↔
      ∀ k, view k = view here → attestedHere k ∧ claim k :=
  EncounterPerformance.warrantsAt_iff _ _ _

/-- The same affirmative transcript can come from either one-sided replay. -/
theorem transcript_cannot_witness_both :
    ¬ Witness EncounterPerformance.Replay.transcript
      (fun k => EncounterPerformance.Replay.leftHere k = true)
      (fun k => EncounterPerformance.Replay.rightHere k = true) .live :=
  EncounterPerformance.Replay.transcript_cannot_warrant

/-- Each party's matching terms relate its own local entry to the other's entry. -/
def Togetherness {L : Type u} {M : Type v} (fromLeft : L → M → Prop)
    (fromRight : M → L → Prop) (l : L) (r : M) : Prop :=
  fromLeft l r ∧ fromRight r l

/-- Both matching rules accept two different right entries for one left entry. -/
theorem togetherness_can_leave_encounter_ambiguous :
    let pairing := Togetherness (fun (_ : Unit) (_ : Bool) => True) (fun _ _ => True)
    pairing () false ∧ pairing () true ∧ ¬ Eschaton.Encounter.RecognizedAt pairing () false := by
  refine ⟨⟨True.intro, True.intro⟩, ⟨True.intro, True.intro⟩, ?_⟩
  intro unique
  exact Bool.noConfusion (unique.2.1 true ⟨True.intro, True.intro⟩)

#print axioms witness_iff
#print axioms transcript_cannot_witness_both
#print axioms togetherness_can_leave_encounter_ambiguous

end OmegaCodex.Cosmos.PrimitiveVocabulary

