import Aleph.«1.1.0.0.144.ReceiptPartnerIncidence»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/OccurrenceCoverage.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


namespace WitnessedDifference.OccurrenceCoverage

open BoundaryReceipt ReceiptAdmission
open OmegaCodex.IncidenceIdentity

/-- A received frame and its two scope labels are visible. The carrier, report and
licence verdict are outside this observation. Even the exact frame with matching
labels cannot classify existence of an unordered occurrence. -/
theorem frame_and_scopes_do_not_classify (scope : Nat) :
    ¬ ∃ classify : List UInt8 → Nat → Nat → Bool,
      ∀ X : Type, classify markBytes scope scope = true ↔
        Nonempty (Aleph.Unpointed.UnorderedOccurrence X) := by
  rintro ⟨classify, correct⟩
  have yes := (correct Bool).mpr (Aleph.Unpointed.occurrence_iff_ends.mpr ⟨Aleph.Unpointed.boolModel.ends⟩)
  obtain ⟨ends⟩ := Aleph.Unpointed.occurrence_iff_ends.mp ((correct Unit).mp yes)
  exact ends.free () (Subsingleton.elim _ _)

/-- Exposing the full licence verdict separates two expansions of the shared
frame and scope. A singleton does not satisfy the two-fiber premise. -/
theorem visible_license_separates (scope : Nat) :
    Licensed markBytes scope scope (id : Bool → Bool) ∧
      ¬ Licensed markBytes scope scope (fun _ : Unit => false) := by
  constructor
  · exact ⟨rfl, rfl, fun bit => ⟨bit, rfl, fun _ h => h⟩⟩
  · intro h
    obtain ⟨_, impossible, _⟩ := h.2.2 true
    exact Bool.noConfusion impossible

/-- A scoped indexed table certifies the separate carrier when the supplier
covers all intended occupants and binds every indexed entry to its report. -/
theorem accepted_index_transfers_license {X : Type} {frame : List UInt8}
    {receiptScope reportScope : Nat} {bits : List Bool}
    (accepted : acceptsIndexed frame receiptScope (some (reportScope, bits)) = true)
    (index : Fin bits.length → X) (report : X → Bool)
    (covers : ∀ x, ∃ i, index i = x)
    (binds : ∀ i, report (index i) = bits.get i) :
    Licensed frame receiptScope reportScope report := by
  obtain ⟨received, scopes, indexed⟩ :=
    (check_indexed_iff_licensed frame receiptScope reportScope bits).mp accepted
  refine ⟨received, scopes, fun bit => ?_⟩
  obtain ⟨i, yes, unique⟩ := indexed bit
  refine ⟨index i, (binds i).trans yes, ?_⟩
  intro x observed
  obtain ⟨j, rfl⟩ := covers x
  exact congrArg index (unique j ((binds j).symm.trans observed))

/-- Both unit fibers from DER-9149 and its receipt conditions survive the transfer.
The occurrence is a proposition of existence and uniqueness. -/
theorem covered_index_has_unique_occurrence {X : Type} {frame : List UInt8}
    {receiptScope reportScope : Nat} {bits : List Bool}
    (accepted : acceptsIndexed frame receiptScope (some (reportScope, bits)) = true)
    (index : Fin bits.length → X) (report : X → Bool)
    (covers : ∀ x, ∃ i, index i = x)
    (binds : ∀ i, report (index i) = bits.get i) :
    ∃ occurrence : Aleph.Unpointed.UnorderedOccurrence X, FirstThings.Denotes FirstThings.inscription occurrence ∧
      ∀ other, FirstThings.Denotes FirstThings.inscription other → other = occurrence :=
  licensed_has_unique_occurrence (accepted_index_transfers_license accepted index report covers binds)

/-- S1 may name one directed off-diagonal edge on an irreflexive relation
without exhausting the original carrier. Occupant 2 is outside that pair. -/
theorem oriented_edge_does_not_cover :
    let r : Fin 3 → Fin 3 → Prop := fun x y => x = 0 ∧ y = 1
    OmegaCodex.PrimitiveDifference.Irrefl r ∧ r 0 1 ∧ (0 : Fin 3) ≠ 1 ∧
      (¬ r 1 0) ∧ (2 : Fin 3) ≠ 0 ∧ (2 : Fin 3) ≠ 1 ∧
      ¬ FirstThings.TwoPointCarrier (Fin 3) := by
  unfold OmegaCodex.PrimitiveDifference.Irrefl Aleph.Relation.Irrefl FirstThings.TwoPointCarrier
  decide

/-- A per-occupant partial report is present, with just one defined occupant
per bit. Its third occupant has no reading. No covering table or total
two-fiber report follows from uniqueness among the reported occupants. -/
theorem partial_report_omits_third :
    let partialRead : Fin 3 → Option Bool := fun x =>
      if x = 0 then some false else if x = 1 then some true else none
    (∀ b, ∃ a, partialRead a = some b ∧ ∀ x, partialRead x = some b → x = a) ∧
      partialRead 2 = none ∧ (¬ ∀ x, ∃ b, partialRead x = some b) ∧
      ¬ FirstThings.TwoPointCarrier (Fin 3) := by
  unfold FirstThings.TwoPointCarrier
  decide

/-- Omitting coverage leaves the report on occupant 2 unchecked. Both bit values
occur on X and all indexed reports agree, but false occurs twice on X. -/
theorem omitted_occupant :
    let bits := [false, true]
    let index : Fin bits.length → Fin 3 := fun i => i.castLE (by decide)
    let report : Fin 3 → Bool := fun x => decide (x = 1)
    acceptsIndexed markBytes 0 (some (0, bits)) = true ∧
      (∀ i, report (index i) = bits.get i) ∧
      (∀ b, ∃ x, report x = b) ∧
      (¬ ∃ i, index i = 2) ∧ ¬ UniqueFibers report := by
  unfold UniqueFibers
  decide

/-- A surjective enumeration of two occupants can misbind an accepted table.
Here both actual reports are false. -/
theorem misbound_report :
    let bits := [false, true]
    let index : Fin bits.length → Fin 2 := id
    let report : Fin 2 → Bool := fun _ => false
    acceptsIndexed markBytes 0 (some (0, bits)) = true ∧
      (∀ x, ∃ i, index i = x) ∧ (¬ ∀ i, report (index i) = bits.get i) ∧
      ¬ UniqueFibers report := by
  unfold UniqueFibers
  decide

/-- The occurrence of a two-entry table does not remove the frame, scope or
availability tests in the checker. -/
theorem rejected_offers :
    acceptsIndexed [] 0 (some (0, [false, true])) = false ∧
    acceptsIndexed markBytes 0 (some (1, [false, true])) = false ∧
    acceptsIndexed markBytes 0 none = false ∧
    acceptsIndexed markBytes 0 (some (0, [false])) = false ∧
    acceptsIndexed markBytes 0 (some (0, [false, true, false])) = false := by
  decide

/-- A *labelled* finite table and index permit computation of each endpoint.
The proof that the finite search succeeds is erased from execution. -/
def indexedEndpoint {X : Type} (bits : List Bool) (index : Fin bits.length → X)
    (fibers : UniqueFibers bits.get) (bit : Bool) : X :=
  let indices := List.finRange bits.length
  let hit := indices.find? (fun i => bits.get i == bit)
  have ok : hit.isSome := by
    obtain ⟨i, eq, _⟩ := fibers bit
    exact List.find?_isSome.mpr ⟨i, List.mem_finRange i, beq_iff_eq.mpr eq⟩
  index (hit.get ok)

theorem indexedEndpoint_reports {X : Type} {frame : List UInt8} {receiptScope reportScope : Nat}
    {bits : List Bool} (accepted : acceptsIndexed frame receiptScope (some (reportScope, bits)) = true)
    (index : Fin bits.length → X) (report : X → Bool) (binds : ∀ i, report (index i) = bits.get i)
    (bit : Bool) :
    report (indexedEndpoint bits index
      ((check_indexed_iff_licensed frame receiptScope reportScope bits).mp accepted).2.2 bit) = bit := by
  unfold indexedEndpoint
  rw [binds]
  apply eq_of_beq
  exact List.find?_some (p := fun i : Fin bits.length => bits.get i == bit)
    (l := List.finRange bits.length) (Option.some_get _).symm

/-- Swapping the two endpoint labels fixes the actual quotient value. An
endpoint picked equivariantly on that input would change to its Boolean
complement. This fails even on the pair (false,true). -/
theorem no_swap_equivariant_selector :
    ¬ ∃ choose : Aleph.Unpointed.UnorderedOccurrence Bool → Bool,
      ∀ p q : Aleph.Unpointed.PairLabel Bool, q.a = !p.a → q.b = !p.b →
        choose (Quot.mk Aleph.Unpointed.SamePair q) = !(choose (Quot.mk Aleph.Unpointed.SamePair p)) := by
  rintro ⟨choose, equivariant⟩
  let p : Aleph.Unpointed.PairLabel Bool := ⟨false, true, by decide, fun x => by cases x <;> simp⟩
  have fixed := (congrArg choose (Aleph.Unpointed.occurrence_forgets_labels p)).trans (equivariant p p.swapped rfl rfl)
  cases h : choose (Quot.mk Aleph.Unpointed.SamePair p) <;> simp [h] at fixed

/-- Incidences 0, 1 and 2 present the three directed edges of a triangle. -/
def triangleFill (p : Pole (Fin 3)) : Fin 3 := if p.2 then p.1 + 1 else p.1

theorem triangle_distinct : LocallyDistinct triangleFill := by
  unfold LocallyDistinct
  decide

theorem triangle_no_local_collapse :
    NoLocalCollapse (fun p q => triangleFill p = triangleFill q) :=
  (completion_iff_no_local_collapse _).mp
    ⟨Fin 3, triangleFill, triangle_distinct, fun ⦃_ _⦄ h => h⟩

theorem triangle_has_no_boolean_coloring :
    ¬ ∃ color : Fin 3 → Bool, LocallyDistinct (color ∘ triangleFill) := by
  rintro ⟨color, separates⟩
  have ab : color 0 ≠ color 1 := separates 0
  have bc : color 1 ≠ color 2 := separates 1
  have ca : color 2 ≠ color 0 := separates 2
  cases h0 : color 0 <;> cases h1 : color 1 <;> cases h2 : color 2 <;>
    simp_all

theorem triangle_partners_do_not_descend :
    ¬ ∃ partner : Fin 3 → Fin 3, ∀ (i : Fin 3) (b : Bool),
      partner (triangleFill (i, b)) = triangleFill (i, !b) := by
  rintro ⟨partner, swaps⟩
  have ab : partner 0 = 1 := swaps 0 false
  have ac : partner 0 = 2 := swaps 2 true
  exact (by decide : (1 : Fin 3) ≠ 2) (ab.symm.trans ac)

end WitnessedDifference.OccurrenceCoverage

#print axioms WitnessedDifference.OccurrenceCoverage.frame_and_scopes_do_not_classify
#print axioms WitnessedDifference.OccurrenceCoverage.visible_license_separates
#print axioms WitnessedDifference.OccurrenceCoverage.accepted_index_transfers_license
#print axioms WitnessedDifference.OccurrenceCoverage.covered_index_has_unique_occurrence
#print axioms WitnessedDifference.OccurrenceCoverage.oriented_edge_does_not_cover
#print axioms WitnessedDifference.OccurrenceCoverage.partial_report_omits_third
#print axioms WitnessedDifference.OccurrenceCoverage.indexedEndpoint_reports
#print axioms WitnessedDifference.OccurrenceCoverage.omitted_occupant
#print axioms WitnessedDifference.OccurrenceCoverage.misbound_report
#print axioms WitnessedDifference.OccurrenceCoverage.rejected_offers
#print axioms WitnessedDifference.OccurrenceCoverage.no_swap_equivariant_selector
#print axioms WitnessedDifference.OccurrenceCoverage.triangle_distinct
#print axioms WitnessedDifference.OccurrenceCoverage.triangle_no_local_collapse
#print axioms WitnessedDifference.OccurrenceCoverage.triangle_has_no_boolean_coloring
#print axioms WitnessedDifference.OccurrenceCoverage.triangle_partners_do_not_descend
