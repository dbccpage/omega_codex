/-!
# Warrant on a report fiber

AuthorityEffect: None.

A witness supplies both attestation and truth throughout the reported class.
-/

set_option autoImplicit false

namespace Aleph.EncounterWarrants

universe u v

def WarrantsAt {H : Type u} {V : Type v}
    (view : H → V) (claim : H → Prop) (h : H) : Prop :=
  ∃ accepts : V → Prop, accepts (view h) ∧ ∀ k, accepts (view k) → claim k

/-- Exact criterion for a propositional warrant at one supplied history. -/
theorem warrantsAt_iff {H : Type u} {V : Type v}
    (view : H → V) (claim : H → Prop) (h : H) :
    WarrantsAt view claim h ↔ ∀ k, view k = view h → claim k := by
  constructor
  · rintro ⟨accepts, accepted, sound⟩ k same
    apply sound
    rw [same]
    exact accepted
  · intro survives
    exact ⟨fun record => record = view h, rfl, survives⟩

#print axioms warrantsAt_iff

end Aleph.EncounterWarrants

namespace OmegaCodex.Cosmos.PrimitiveVocabulary

universe u v

/-- One party's warrant that it made this attestation here and that its claim holds.
The party supplies its own view and what counts as its attestation of this particular claim. -/
def Witness {H : Type u} {V : Type v} (view : H → V) (attestedHere claim : H → Prop)
    (here : H) : Prop :=
  Aleph.EncounterWarrants.WarrantsAt view (fun k => attestedHere k ∧ claim k) here

theorem witness_iff {H : Type u} {V : Type v} (view : H → V)
    (attestedHere claim : H → Prop) (here : H) :
    Witness view attestedHere claim here ↔
      ∀ k, view k = view here → attestedHere k ∧ claim k :=
  Aleph.EncounterWarrants.warrantsAt_iff _ _ _

/-- Each party's matching terms relate its own local entry to the other's entry. -/
def Togetherness {L : Type u} {M : Type v} (fromLeft : L → M → Prop)
    (fromRight : M → L → Prop) (l : L) (r : M) : Prop :=
  fromLeft l r ∧ fromRight r l

#print axioms witness_iff

end OmegaCodex.Cosmos.PrimitiveVocabulary
