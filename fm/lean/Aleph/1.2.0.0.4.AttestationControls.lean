import Aleph.«0.0.2.3.1.PrimitiveCore»
import Aleph.«0.2.5.0.5.EncounterAlignment»
import Aleph.«1.2.0.0.21.EncounterAttestation»

/-!
# Aleph.«1.2.0.0.4.AttestationControls»

Absorbed from `fm/lean/AnomalonCosmos/loose_files/AttestationControls.lean`.
Declarations keep their source statements and namespaces.
Terms are the hypotheses of each declaration.
The reading address `1.2.0.0.4.AttestationControls` is a filing address.
-/


/-! Finite checks for the §1 readings. The requests below name two different
occurrences and two separately identified contents that both happen to be true. -/

set_option autoImplicit false

namespace OmegaCodex.Cosmos.AttestationControls

open PrimitiveVocabulary EncounterPerformance EncounterAttestation

/-- One indistinguishable replay changes only the allowed histories. The
attestation predicate is true throughout. The proposed claim fails in the replay. -/
theorem restriction_changes_warrant :
    let view := fun _ : Unit ⊕ Unit => ()
    let act := fun _ : Unit ⊕ Unit => True
    let claim := Sum.elim (fun _ : Unit => True) (fun _ : Unit => False)
    Witness (view ∘ Sum.inl) (act ∘ Sum.inl) (claim ∘ Sum.inl) () ∧
      ¬ Witness view act claim (.inl ()) := by
  constructor
  · exact (warrantsAt_constant_iff () _ ()).mpr (fun _ => ⟨True.intro, True.intro⟩)
  · intro w
    exact (((witness_on_extension _ _ _ ()).mp w).2 () rfl).2

/-- Both rules select just one pair, but an erased right token makes that choice
unreadable to Left when Right proposes its other entry. -/
theorem unique_match_can_be_unreadable :
    let pairing := Togetherness (fun (_ : Unit) r => r = false) (fun (r : Bool) _ => r = false)
    Eschaton.Encounter.RecognizedAt pairing () false ∧
      ¬ Eschaton.Encounter.BothCanCheck pairing (fun _ => ()) (fun _ => ()) := by
  refine ⟨⟨⟨rfl, rfl⟩, fun _ accepted => accepted.1, fun _ _ => rfl⟩, ?_⟩
  intro checks
  have stable := (Eschaton.Encounter.bothCanCheck_iff _ _ _).mp checks
  have wrong := (stable.1 () false true rfl).mp ⟨rfl, rfl⟩
  exact Bool.noConfusion wrong.1

inductive Occurrence where
  | requested | other

inductive Content where
  | red | round

abbrev Q := Request Occurrence Content Bool Bool

def request (o : Occurrence) (c : Content) : Q := ⟨o, c, false, true⟩
def target := request .requested .red

def terms : EntryTerms Bool Bool Bool (Bool × Bool) where
  fromLeft l r := r = !l
  fromRight r l := l = !r
  leftInput := id
  rightInput := id
  difference := (Eschaton.kernelObs id).delta
  zero := (Eschaton.kernelObs id).Zero

/-- With the full entry bits as tokens the requested pair is unique and both
sides can check the match. The same entries and tokens occur on the copy. -/
theorem target_match_recognized_and_checkable :
    let pairing := Togetherness terms.fromLeft terms.fromRight
    Eschaton.Encounter.RecognizedAt pairing target.leftEntry target.rightEntry ∧
      Eschaton.Encounter.BothCanCheck pairing (@id Bool) (@id Bool) := by
  refine ⟨⟨⟨rfl, rfl⟩, fun _ h => h.1, fun _ h => h.2⟩, ?_⟩
  exact ⟨⟨Togetherness terms.fromLeft terms.fromRight, fun _ _ => Iff.rfl⟩,
    ⟨Togetherness terms.fromLeft terms.fromRight, fun _ _ => Iff.rfl⟩⟩

/-- Both contents are true. The content name still specifies which assertion was made. -/
def reading {H : Type} (q : Q) (k : H) : Prop :=
  terms.Claim (fun _ _ => True) q k

private theorem facts {H : Type} (o : Occurrence) (c : Content) (k : H) :
    reading (request o c) k :=
  ⟨⟨rfl, rfl⟩, (fun equal => Bool.noConfusion equal), True.intro⟩

inductive Original where
  | live | otherOccurrence | otherContent

def issued : Original → Q
  | .live => target
  | .otherOccurrence => request .other .red
  | .otherContent => request .requested .round

/-- In the added history the old tag is copied. The separate performance
record below leaves Left's act absent and keeps Right's act present. -/
abbrev History := Original ⊕ Unit
def copied : History := .inr ()
def live : History := .inl .live
def shown : History → Q := Sum.elim issued (fun _ => target)
def leftAct : History → Option Q := Sum.elim (some ∘ issued) (fun _ => none)
def rightAct : History → Option Q := some ∘ shown

/-- Each party has its own local entry, the other party's token, and the displayed tag. -/
def leftToken (k : History) := (shown k).leftEntry
def rightToken (k : History) := (shown k).rightEntry
def leftView (k : History) := ((shown k).leftEntry, rightToken k, shown k)
def rightView (k : History) := (shown k, leftToken k, (shown k).rightEntry)

def left : Party (reading (H := History)) (Bool × Bool × Q) :=
  ⟨leftView, fun q k => leftAct k = some q⟩
def right : Party (reading (H := History)) (Q × Bool × Bool) :=
  ⟨rightView, fun q k => rightAct k = some q⟩

/-- Pull back exactly the old views and performances along the inclusion. -/
def oldLeft : Party (reading (H := Original)) (Bool × Bool × Q) :=
  ⟨left.view ∘ Sum.inl, fun q => left.performed q ∘ Sum.inl⟩
def oldRight : Party (reading (H := Original)) (Q × Bool × Bool) :=
  ⟨right.view ∘ Sum.inl, fun q => right.performed q ∘ Sum.inl⟩

/-- In these original histories Left actually made the displayed request. The
signal is read from Left's own view. The fact about performance is separate. -/
theorem old_left_witness_iff (o : Occurrence) (c : Content) (h : Original) :
    oldLeft.Witnesses (request o c) h ↔ issued h = request o c := by
  constructor
  · intro w
    exact Option.some.inj (((witness_iff _ _ _ _).mp w h rfl).1)
  · intro issuedHere
    apply witnesses_of_local_signal oldLeft (request o c) h
      (fun record => record.2.2 = request o c) issuedHere
    · exact fun _ _ accepted => congrArg some accepted
    · exact (warrantsAt_iff _ _ _).mpr (fun k _ => facts o c k)

/-- One occurrence of the joint issuing act in the original domain supplies
both performances. The two signal readings use different local projections. -/
theorem original_both_warrant :
    let whole := fun k => oldLeft.performed target k ∧ oldRight.performed target k ∧ reading target k
    WarrantsAt oldLeft.view whole .live ∧ WarrantsAt oldRight.view whole .live := by
  apply both_warrant_request_of_shared oldLeft oldRight target .live (fun k => issued k = target)
  · exact ⟨fun record => record.2.2 = target, rfl, fun _ accepted => accepted⟩
  · exact ⟨fun record => record.1 = target, rfl, fun _ accepted => accepted⟩
  · exact fun k actual => ⟨congrArg some actual, congrArg some actual, facts .requested .red k⟩

/-- The matching entries, nonzero verdict, and truth of target are retained.
Left made and can warrant the other occurrence, with the original content. -/
theorem occurrence_substitution :
    reading target Original.otherOccurrence ∧
    oldLeft.Witnesses (request .other .red) .otherOccurrence ∧
    ¬ oldLeft.Witnesses target .otherOccurrence := by
  refine ⟨facts _ _ _, (old_left_witness_iff _ _ _).mpr rfl, ?_⟩
  intro w
  exact Occurrence.noConfusion (congrArg Request.occurrence ((old_left_witness_iff _ _ _).mp w))

/-- Left can warrant that the requested claim is true and that it attested to the
other content here. Left cannot warrant that it attested to the requested content here. -/
theorem content_substitution :
    reading target Original.otherContent ∧
    oldLeft.Witnesses (request .requested .round) .otherContent ∧
    Witness oldLeft.view (oldLeft.performed (request .requested .round)) (reading target) .otherContent ∧
    ¬ oldLeft.Witnesses target .otherContent := by
  have other := (old_left_witness_iff .requested .round .otherContent).mpr rfl
  refine ⟨facts _ _ _, other, (witness_iff _ _ _ _).mpr ?_, ?_⟩
  · intro k same
    exact ⟨((witness_iff _ _ _ _).mp other k same).1, facts _ _ k⟩
  · intro w
    exact Content.noConfusion (congrArg Request.content ((old_left_witness_iff _ _ _).mp w))

private theorem left_absent_on_copy : ¬ left.performed target copied := by
  change ¬ ((none : Option Q) = some target)
  intro eq
  cases eq

/-- This comparison fixes the target, both entry tokens, both views, and the
matching and nonzero judgment. Only Left's performance is missing on the copy. -/
theorem copied_record :
    shown copied = target ∧ shown live = target ∧
    leftToken copied = leftToken live ∧ rightToken copied = rightToken live ∧
    left.view copied = left.view live ∧ right.view copied = right.view live ∧
    reading target live ∧ reading target copied ∧
    left.performed target live ∧ ¬ left.performed target copied ∧
    right.performed target live ∧ right.performed target copied :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, facts _ _ _, facts _ _ _, rfl, left_absent_on_copy, rfl, rfl⟩

/-- Each can still read the tag at live. Right can warrant its own performance
under these terms. Left must withhold there, and neither can warrant the whole. -/
theorem copied_tag_verdicts :
    let tagged := fun k => shown k = target
    let whole := fun k => left.performed target k ∧ right.performed target k ∧ reading target k
    WarrantsAt left.view tagged live ∧ WarrantsAt right.view tagged live ∧
    right.Witnesses target live ∧ ¬ left.Witnesses target live ∧
    ¬ WarrantsAt left.view whole live ∧ ¬ WarrantsAt right.view whole live := by
  refine ⟨⟨fun v => v.2.2 = target, rfl, fun _ accepted => accepted⟩,
          ⟨fun v => v.1 = target, rfl, fun _ accepted => accepted⟩, ?_, ?_, ?_, ?_⟩
  · apply witnesses_of_local_signal right target live (fun v => v.1 = target) rfl
    · exact fun _ _ seen => congrArg some seen
    · exact (warrantsAt_iff _ _ _).mpr (fun k _ => facts _ _ k)
  · exact fun w => left_absent_on_copy (((witness_iff _ _ _ _).mp w copied rfl).1)
  · exact fun w => left_absent_on_copy (((warrantsAt_iff _ _ _).mp w copied rfl).1)
  · exact fun w => left_absent_on_copy (((warrantsAt_iff _ _ _).mp w copied rfl).1)

end OmegaCodex.Cosmos.AttestationControls
