import Aleph.«1.1.0.0.125.OccurrenceChartGluing»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/MarkBytePositions.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


namespace WitnessedDifference.MarkBytePositions

open BoundaryReceipt ReceiptAdmission OmegaCodex.AdmissionReplay

abbrev BytePosition := Fin 2

/-- A received mark fixes both raw positions and hands DER-33 one literal event. -/
theorem accepted_byte_trace (frame : List UInt8) (accepted : receive frame = some .mark) :
    frame.length = 2 ∧ frame[0]? = some 0x3C ∧ frame[1]? = some 0x3E ∧
    frame[2]? = none ∧ receiveEvent frame = some (.supply "<>") := by
  obtain rfl := (receive_exact frame).mp accepted
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem byte_positions_apart :
    markBytes.get (0 : BytePosition) ≠ markBytes.get (1 : BytePosition) ∧
    ∀ i : BytePosition, i = 0 ∨ i = 1 := by decide

/-- A proposed convention for testing the bridge. The receiver returns an
event; this function, introduced here, assigns a bit to a byte. -/
def byteBit (byte : UInt8) : Bool := decide (byte = 0x3E)

def offeredBits : List Bool := markBytes.map byteBit

theorem offer_and_missing_offer (scope : Nat) :
    offeredBits = [false, true] ∧
    acceptsIndexed markBytes scope (some (scope, offeredBits)) = true ∧
    acceptsIndexed markBytes scope none = false := by
  refine ⟨rfl, ?_, rfl⟩
  apply (check_indexed_iff_licensed _ _ _ _).mpr
  exact ⟨rfl, rfl, by unfold UniqueFibers; decide⟩

/-- Positions are raw byte indices. Their bounds agree definitionally with
the two-entry offered table for this concrete frame. -/
def Binds {X : Type} (index : BytePosition → X) (report : X → Bool) : Prop :=
  ∀ i, report (index i) = offeredBits.get i

def Covers {X : Type} (index : BytePosition → X) : Prop := ∀ x, ∃ i, index i = x

/-- In the two rival interpretations, the anchor names the first occupant.
Both interpretations return the same reading along each indexed position. -/
def occupantAt (anchor : Bool) (i : BytePosition) : Bool := anchor ^^ byteBit (markBytes.get i)

def reportFrom (anchor occupant : Bool) : Bool := anchor ^^ occupant

theorem rivals_meet_terms (scope : Nat) (anchor : Bool) :
    Binds (occupantAt anchor) (reportFrom anchor) ∧ Covers (occupantAt anchor) ∧
    Licensed markBytes scope scope (reportFrom anchor) := by
  have finite : ∀ a, Binds (occupantAt a) (reportFrom a) ∧ Covers (occupantAt a) := by
    intro a
    constructor
    · intro i
      rcases byte_positions_apart.2 i with rfl | rfl <;> cases a <;> rfl
    · intro x
      cases a <;> cases x
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
  obtain ⟨binds, covers⟩ := finite anchor
  exact ⟨binds, covers, (OccurrenceChartGluing.bound_license_iff_coverage
    (offer_and_missing_offer scope).2.1 (occupantAt anchor) (reportFrom anchor) binds).mpr covers⟩

/-- On the named Boolean carrier, binding the two reported positions forces
the rest of the index and report once the occupant at position zero is given. -/
theorem bound_pair_from_position_zero (index : BytePosition → Bool) (report : Bool → Bool)
    (binds : Binds index report) :
    (∀ i, index i = occupantAt (index 0) i) ∧ (∀ x, report x = reportFrom (index 0) x) := by
  have low : report (index 0) = false := binds 0
  have high : report (index 1) = true := binds 1
  have apart : index 0 ≠ index 1 := by
    intro same
    exact Bool.noConfusion (low.symm.trans ((congrArg report same).trans high))
  constructor
  · intro i
    rcases byte_positions_apart.2 i with rfl | rfl
    · change index 0 = (index 0 ^^ false)
      cases index 0 <;> rfl
    · change index 1 = (index 0 ^^ true)
      cases a : index 0 <;> cases b : index 1 <;> simp_all
  · intro x
    cases a : index 0 <;> cases b : index 1 <;> cases x <;> simp_all [reportFrom]

/-- Even a decoder handed the raw frame, the actual receipt and event, the
scope and the offered list cannot name the first occupant across all bound,
covering and licensed interpretations. -/
theorem handoff_cannot_name_first (scope : Nat) :
    ¬ ∃ pick : List UInt8 → Option Receipt → Option PresentedEvent → Nat → List Bool → Bool,
      ∀ (index : BytePosition → Bool) (report : Bool → Bool), Binds index report →
        Covers index → Licensed markBytes scope scope report →
        pick markBytes (receive markBytes) (receiveEvent markBytes) scope offeredBits = index 0 := by
  rintro ⟨pick, correct⟩
  have result (a : Bool) :
      pick markBytes (receive markBytes) (receiveEvent markBytes) scope offeredBits = a := by
    obtain ⟨binds, covers, licensed⟩ := rivals_meet_terms scope a
    have h := correct (occupantAt a) (reportFrom a) binds covers licensed
    exact h.trans (by cases a <;> rfl)
  exact Bool.noConfusion ((result false).symm.trans (result true))

/-- Coverage and report binding can each survive the loss of the other,
even though the same byte-derived offered list still passes DER-9149. -/
theorem separate_transfer_terms :
    (Covers (occupantAt false) ∧ ¬ Binds (occupantAt false) (fun _ => false)) ∧
    (Binds (fun i => some (occupantAt false i))
      (OccurrenceChartGluing.extendReport (reportFrom false) false) ∧
      ¬ Covers (fun i => some (occupantAt false i))) := by
  refine ⟨⟨(rivals_meet_terms 0 false).2.1, ?_⟩, ⟨?_, ?_⟩⟩
  · intro binds
    exact Bool.noConfusion (binds 1)
  · exact (rivals_meet_terms 0 false).1
  · intro covers
    obtain ⟨i, impossible⟩ := covers none
    cases impossible

end WitnessedDifference.MarkBytePositions

#print axioms WitnessedDifference.MarkBytePositions.accepted_byte_trace
#print axioms WitnessedDifference.MarkBytePositions.byte_positions_apart
#print axioms WitnessedDifference.MarkBytePositions.offer_and_missing_offer
#print axioms WitnessedDifference.MarkBytePositions.rivals_meet_terms
#print axioms WitnessedDifference.MarkBytePositions.bound_pair_from_position_zero
#print axioms WitnessedDifference.MarkBytePositions.handoff_cannot_name_first
#print axioms WitnessedDifference.MarkBytePositions.separate_transfer_terms
