import Aleph.«1.2.0.0.38.PartnerOrbitCoverage»

/-!
# Aleph.«1.2.0.0.37.PartnerNameWarrant»

Absorbed from `fm/lean/AnomalonCosmos/loose_files/PartnerNameWarrant.lean`.
Declarations keep their source statements and namespaces.
Terms are the hypotheses of each declaration.
The reading address `1.2.0.0.37.PartnerNameWarrant` is a filing address.
-/


/-! OWE-05. Keep rank 19's covered Boolean orbit fixed. Vary who is at each
end, giving each party only the observations specified in its own view. -/

namespace OmegaCodex.Cosmos.PartnerNameWarrant

open WitnessedDifference BoundaryReceipt MarkBytePositions
open EncounterPerformance PartnerOrbitCoverage

/-- A history assigns distinct names to the two occupied ends. The type of
possible names can include people absent from this occurrence. -/
structure Seating (Name : Type) where
  left : Name
  right : Name
  distinct : left ≠ right

def occupant {Name : Type} (h : Seating Name) : Bool → Name
  | false => h.left
  | true => h.right

private theorem other_ne {Name : Type} (h : Seating Name) (side : Bool) :
    occupant h (!side) ≠ occupant h side := by
  cases side
  · exact Ne.symm h.distinct
  · exact h.distinct

/-- All histories share the accepted handoff and even the entire anchored
report trace. Names are assigned to positions independently of that trace. -/
def handoff (scope : Nat) :=
  (markBytes, receive markBytes, receiveEvent markBytes, scope, offeredBits,
    fun n => reading id false (walk Bool.not false n))

theorem accepted_and_licensed (scope : Nat) :
    receive markBytes = some .mark ∧
    ReceiptAdmission.Licensed markBytes scope scope (reading id false) := by
  refine ⟨rfl, (licensed_iff_reaches Bool.not false id rfl (by decide) scope).2 ?_⟩
  intro x
  cases x
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

/-- On this family, anything warranted from the common record must hold for
every assignment of distinct names, including assignments omitting a candidate. -/
theorem handoff_iff {Name : Type} (scope : Nat) (P : Seating Name → Prop) (here : Seating Name) :
    WarrantsAt (fun _ => handoff scope) P here ↔ ∀ h, P h := by
  rw [warrantsAt_iff]
  exact ⟨fun all h => all h rfl, fun all h _ => all h⟩

/-- The party is given its position, its own actual name and a reading bound
to the actual opposite occupant. Use a constant reading for no extra evidence. -/
def localView {Name S : Type} (scope : Nat) (side : Bool) (readPeer : Name → S)
    (h : Seating Name) :=
  (handoff scope, side, occupant h side, readPeer (occupant h (!side)))

/-- Exact class of claims about the other person that this party can warrant.
All distinct-name assignments are allowed. No equality test on names is used. -/
theorem peer_warrant_iff {Name S : Type} (scope : Nat) (side : Bool) (readPeer : Name → S)
    (here : Seating Name) (P : Name → Prop) :
    WarrantsAt (localView scope side readPeer) (fun h => P (occupant h (!side))) here ↔
      ∀ candidate, candidate ≠ occupant here side →
        readPeer candidate = readPeer (occupant here (!side)) → P candidate := by
  rw [warrantsAt_iff]
  constructor
  · intro all candidate different same
    cases side
    · exact all ⟨here.left, candidate, Ne.symm different⟩ (by
        unfold localView; simp only [occupant, Bool.not_false] at same ⊢; rw [same])
    · exact all ⟨candidate, here.right, different⟩ (by
        unfold localView; simp only [occupant, Bool.not_true] at same ⊢; rw [same])
  · intro all h same
    have own : occupant h side = occupant here side := congrArg (fun v => v.2.2.1) same
    have readingEq := congrArg (fun v => v.2.2.2) same
    apply all (occupant h (!side)) _ readingEq
    rw [← own]
    exact other_ne h side

/-- One extra binary answer suffices for this named yes/no question when its
positive verdict is faithfully bound to the other person's identity. -/
theorem named_match_suffices {Name : Type} (scope : Nat) (side : Bool) (target : Name)
    (testName : Name → Bool) (sound : ∀ n, testName n = true → n = target)
    (here : Seating Name) (hit : testName (occupant here (!side)) = true) :
    WarrantsAt (localView scope side testName) (fun h => occupant h (!side) = target) here := by
  apply (peer_warrant_iff scope side testName here (· = target)).2
  intro n _ same
  exact sound n (same.trans hit)

/-- If the entire roster is the two Boolean names, truthful self-identification
already fixes the other name at either end. -/
theorem two_name_roster (scope : Nat) (side : Bool) (here : Seating Bool) :
    WarrantsAt (localView scope side (fun _ => ()))
      (fun h => occupant h (!side) = !(occupant here side)) here := by
  apply (peer_warrant_iff scope side (fun _ => ()) here (· = !(occupant here side))).2
  intro candidate different _
  cases name : occupant here side <;> cases candidate <;> simp_all

/-- With A and B live and a third possible name C, each party can be right
about itself while its record also fits C in the other place. -/
theorem third_name_control (scope : Nat) (side : Bool) :
    let live : Seating (Fin 3) := ⟨0, 1, by decide⟩
    ¬ WarrantsAt (localView scope side (fun _ => ()))
      (fun h => occupant h (!side) = occupant live (!side)) live := by
  intro live w
  have bad := (peer_warrant_iff scope side (fun _ => ()) live (· = occupant live (!side))).1 w
  have diff : (2 : Fin 3) ≠ occupant live side := by cases side <;> decide
  have impossible := bad 2 diff rfl
  exact (show (2 : Fin 3) ≠ occupant live (!side) by cases side <;> decide) impossible

end OmegaCodex.Cosmos.PartnerNameWarrant
