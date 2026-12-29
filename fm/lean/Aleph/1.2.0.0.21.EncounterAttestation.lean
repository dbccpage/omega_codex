import Aleph.«0.0.2.2.0.DifferenceVocabulary»
import Aleph.«0.2.4.0.24.EncounterWarrants»
import Aleph.«1.2.0.0.51.WarrantHistories»

/-!
# Aleph.«1.2.0.0.21.EncounterAttestation»

Absorbed from `fm/lean/AnomalonCosmos/loose_files/EncounterAttestation.lean`.
Declarations keep their source statements and namespaces.
Terms are the hypotheses of each declaration.
The reading address `1.2.0.0.21.EncounterAttestation` is a filing address.
-/


/-! An attestation has a requested occurrence, content, and local entries.
The reading of the request and what constitutes its performance are terms supplied by the parties. -/

set_option autoImplicit false

namespace OmegaCodex.Cosmos.EncounterAttestation

open PrimitiveVocabulary EncounterPerformance

universe u v w z
variable {H : Type u} {E : Type v} {V : Type w}

theorem witness_on_extension (view : H ⊕ E → V) (act claim : H ⊕ E → Prop) (h : H) :
    Witness view act claim (.inl h) ↔
      Witness (view ∘ Sum.inl) (act ∘ Sum.inl) (claim ∘ Sum.inl) h ∧
      ∀ e, view (.inr e) = view (.inl h) → act (.inr e) ∧ claim (.inr e) :=
  warrantsAt_sum_iff view (fun k => act k ∧ claim k) h

theorem witness_iff_of_injective (view : H → V) (act claim : H → Prop) (h : H)
    (injective : ∀ {i j}, view i = view j → i = j) :
    Witness view act claim h ↔ act h ∧ claim h :=
  warrantsAt_iff_of_identifies view _ h (fun _ same => injective same)

structure Request (Occurrence Content Left Right : Type u) where
  occurrence : Occurrence
  content : Content
  leftEntry : Left
  rightEntry : Right

/-- Each reading and each comparison takes its inputs from the same requested entries. -/
structure EntryTerms (L R X S : Type u) where
  fromLeft : L → R → Prop
  fromRight : R → L → Prop
  leftInput : L → X
  rightInput : R → X
  difference : Difference X S
  zero : ZeroRelation S

/-- Content truth reads content and history. The occurrence name indexes the
requested performance. The generic reading for Party can depend on the whole request. -/
def EntryTerms.Claim {O C L R X S : Type u} (t : EntryTerms L R X S)
    (meaning : C → H → Prop) (q : Request O C L R) (k : H) : Prop :=
  Togetherness t.fromLeft t.fromRight q.leftEntry q.rightEntry ∧
  NoSameness t.difference t.zero (t.leftInput q.leftEntry) (t.rightInput q.rightEntry) ∧
  meaning q.content k

variable {Q : Type v} {reading : Q → H → Prop}

/-- Each party supplies its own view and what counts as its performance of each
named request on this reading. Distinct requests can express equally true propositions. -/
structure Party {Q : Type v} {H : Type u} (reading : Q → H → Prop) (View : Type w) where
  view : H → View
  performed : Q → H → Prop

def Party.Witnesses (p : Party reading V) (q : Q) (here : H) : Prop :=
  Witness p.view (p.performed q) (reading q) here

/-- The signal comes from this party's view. The supplied implication need only
hold among the histories compatible with the view here. The claim has its own warrant. -/
theorem witnesses_of_local_signal (p : Party reading V) (q : Q) (here : H)
    (signal : V → Prop) (seen : signal (p.view here))
    (binds : ∀ k, p.view k = p.view here → signal (p.view k) → p.performed q k)
    (facts : WarrantsAt p.view (reading q) here) : p.Witnesses q here := by
  apply (witness_iff _ _ _ _).mpr
  intro k same
  exact ⟨binds k same (same.symm ▸ seen), (warrantsAt_iff _ _ _).mp facts k same⟩

/-- Either party can warrant the same full utterance when it can warrant the
shared act from its own view and that act binds to both performances and this reading. -/
theorem both_warrant_request_of_shared {W : Type z} (left : Party reading V)
    (right : Party reading W) (q : Q) (here : H) (shared : H → Prop)
    (fromLeft : WarrantsAt left.view shared here) (fromRight : WarrantsAt right.view shared here)
    (binds : ∀ k, shared k → left.performed q k ∧ right.performed q k ∧ reading q k) :
    WarrantsAt left.view (fun k => left.performed q k ∧ right.performed q k ∧ reading q k) here ∧
    WarrantsAt right.view (fun k => left.performed q k ∧ right.performed q k ∧ reading q k) here := by
  obtain ⟨lw, rwarrant⟩ := shared_act_suffices fromLeft fromRight binds
  refine ⟨lw, (warrantsAt_iff _ _ _).mpr ?_⟩
  intro k same
  exact ((warrantsAt_iff _ _ _).mp rwarrant k same).symm

end OmegaCodex.Cosmos.EncounterAttestation
