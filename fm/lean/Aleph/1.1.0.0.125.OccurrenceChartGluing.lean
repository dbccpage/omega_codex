import Aleph.«1.1.0.0.126.OccurrenceCoverage»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/OccurrenceChartGluing.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


namespace WitnessedDifference.OccurrenceChartGluing

open OmegaCodex.IncidenceIdentity
open BoundaryReceipt ReceiptAdmission

/-- Preserve all old report values and add one occupant with a chosen bit. -/
def extendReport {X : Type} (report : X → Bool) (extra : Bool) : Option X → Bool
  | some x => report x
  | none => extra

theorem extension_breaks_unique_fibers {X : Type} {report : X → Bool}
    (fibers : UniqueFibers report) (extra : Bool) :
    ¬ UniqueFibers (extendReport report extra) := by
  intro extended
  obtain ⟨x, hx, _⟩ := fibers extra
  obtain ⟨y, _, unique⟩ := extended extra
  have h : (some x : Option X) = none :=
    (unique (some x) hx).trans (unique none rfl).symm
  cases h

/-- The table may reveal both indexed bits and equality of any two indexed
occupants. Adjoining an unseen occupant preserves both families of observations. -/
theorem extension_preserves_indexed_observations {X I : Type} (index : I → X)
    (report : X → Bool) (extra : Bool) :
    (∀ i, extendReport report extra (some (index i)) = report (index i)) ∧
    (∀ i j, some (index i) = some (index j) ↔ index i = index j) ∧
    ¬ (∃ i, some (index i) = (none : Option X)) := by
  exact ⟨fun _ => rfl, fun _ _ => ⟨Option.some.inj, congrArg some⟩,
    fun ⟨_, impossible⟩ => nomatch impossible⟩

/-- For any accepted frame, scopes and bit table, even a predicate of the
entire indexed report and indexed equality relation cannot classify the
licence on all intended carriers. Both models satisfy the report binding. -/
theorem no_indexed_observation_license {frame : List UInt8} {receiptScope reportScope : Nat}
    {bits : List Bool}
    (accepted : acceptsIndexed frame receiptScope (some (reportScope, bits)) = true) :
    ¬ ∃ classify : (Fin bits.length → Bool) →
        (Fin bits.length → Fin bits.length → Prop) → Prop,
      ∀ (X : Type) (index : Fin bits.length → X) (report : X → Bool),
        (∀ i, report (index i) = bits.get i) →
        (classify (fun i => report (index i)) (fun i j => index i = index j) ↔
          Licensed frame receiptScope reportScope report) := by
  rintro ⟨classify, correct⟩
  have licensed := (check_indexed_iff_licensed frame receiptScope reportScope bits).mp accepted
  have yes := (correct (Fin bits.length) id bits.get (fun _ => rfl)).mpr licensed
  have lifted := correct (Option (Fin bits.length)) some (extendReport bits.get false)
    (fun _ => rfl)
  have bad : Licensed frame receiptScope reportScope (extendReport bits.get false) :=
    lifted.mp (by simpa only [extendReport, id_eq, Option.some.injEq] using yes)
  exact extension_breaks_unique_fibers licensed.2.2 false bad.2.2

/-- Once all indexed values bind, coverage exactly characterizes the
remaining term for the full license on the intended carrier. -/
theorem bound_license_iff_coverage {X : Type} {frame : List UInt8}
    {receiptScope reportScope : Nat} {bits : List Bool}
    (accepted : acceptsIndexed frame receiptScope (some (reportScope, bits)) = true)
    (index : Fin bits.length → X) (report : X → Bool)
    (binds : ∀ i, report (index i) = bits.get i) :
    Licensed frame receiptScope reportScope report ↔ ∀ x, ∃ i, index i = x := by
  constructor
  · intro license x
    have indexed := (check_indexed_iff_licensed frame receiptScope reportScope bits).mp accepted
    obtain ⟨i, observed, _⟩ := indexed.2.2 (report x)
    obtain ⟨_, _, unique⟩ := license.2.2 (report x)
    exact ⟨i, (unique (index i) ((binds i).trans observed)).trans (unique x rfl).symm⟩
  · intro covers
    exact OccurrenceCoverage.accepted_index_transfers_license accepted index report covers binds

/-- The extra occupant also defeats the unordered occurrence itself when
two old occupants are distinct, regardless of how the new one is reported. -/
theorem extension_has_no_occurrence {X : Type} {x y : X} (distinct : x ≠ y) :
    ¬ Nonempty (Aleph.Unpointed.UnorderedOccurrence (Option X)) := by
  rintro ⟨occurs⟩
  refine Quot.inductionOn occurs ?_
  rintro ⟨a, b, _, cover⟩
  rcases cover none with ha | hb
  · subst a
    exact distinct (Option.some.inj
      (((cover (some x)).resolve_left (by simp)).trans ((cover (some y)).resolve_left (by simp)).symm))
  · subst b
    exact distinct (Option.some.inj
      (((cover (some x)).resolve_right (by simp)).trans ((cover (some y)).resolve_right (by simp)).symm))

theorem no_indexed_observation_occurrence {frame : List UInt8} {receiptScope reportScope : Nat}
    {bits : List Bool}
    (accepted : acceptsIndexed frame receiptScope (some (reportScope, bits)) = true) :
    ¬ ∃ classify : (Fin bits.length → Bool) →
        (Fin bits.length → Fin bits.length → Prop) → Prop,
      ∀ (X : Type) (index : Fin bits.length → X) (report : X → Bool),
        (∀ i, report (index i) = bits.get i) →
        (classify (fun i => report (index i)) (fun i j => index i = index j) ↔
          Nonempty (Aleph.Unpointed.UnorderedOccurrence X)) := by
  rintro ⟨classify, correct⟩
  have licensed := (check_indexed_iff_licensed frame receiptScope reportScope bits).mp accepted
  obtain ⟨occurs, _, _⟩ := licensed_has_unique_occurrence licensed
  have yes := (correct (Fin bits.length) id bits.get (fun _ => rfl)).mpr ⟨occurs⟩
  have lifted := correct (Option (Fin bits.length)) some (extendReport bits.get false)
    (fun _ => rfl)
  obtain ⟨x, hx, _⟩ := licensed.2.2 false
  obtain ⟨y, hy, _⟩ := licensed.2.2 true
  have distinct : x ≠ y := by
    rintro rfl
    exact Bool.noConfusion (hx.symm.trans hy)
  apply extension_has_no_occurrence distinct
  apply lifted.mp
  simpa only [extendReport, id_eq, Option.some.injEq] using yes

/-- Swap the two endpoints within a supplied chart. -/
def opposite {I : Type} (p : Pole I) : Pole I := (p.1, !p.2)

theorem opposite_twice {I : Type} (p : Pole I) : opposite (opposite p) = p := by
  rcases p with ⟨i, b⟩
  cases b <;> rfl

/-- DER-9150's executable partner on each supplied carrier is exactly the
opposite pole transported through its certified endpoints. -/
theorem certified_partner_is_opposite {I : Type} {X : I → Type}
    (sites : ∀ i, ReceiptPartnerIncidence.CertifiedPair (X i)) (i : I) (x : X i) :
    ReceiptPartnerIncidence.endpointAt sites (opposite (ReceiptPartnerIncidence.poleAt sites ⟨i, x⟩)) =
      ⟨i, ReceiptPartnerIncidence.partner (sites i) x⟩ := rfl

/-- Linked local occupants must have identified opposite endpoints. Testing
generating links suffices because the existing quotient closes them. -/
def CompatiblePartners {I : Type} (links : Pole I → Pole I → Prop) : Prop :=
  ∀ ⦃p q⦄, links p q → Identified links (opposite p) (opposite q)

theorem unique_partner_iff_compatible {I : Type} (links : Pole I → Pole I → Prop) :
    (∃ partner : QuotientOccupants links → QuotientOccupants links,
      (∀ p, partner (quotientFill links p) = quotientFill links (opposite p)) ∧
      ∀ other : QuotientOccupants links → QuotientOccupants links,
        (∀ p, other (quotientFill links p) = quotientFill links (opposite p)) →
        other = partner) ↔ CompatiblePartners links := by
  constructor
  · rintro ⟨partner, acts, _⟩ p q linked
    apply (quotient_fill_eq_iff links _ _).mp
    exact (acts p).symm.trans ((congrArg partner (quotient_fill_respects links linked)).trans (acts q))
  · intro compatible
    exact quotient_factorization (fun p => quotientFill links (opposite p))
      (fun {_ _} h => (quotient_fill_eq_iff links _ _).mpr (compatible h))

theorem descended_partner_involutive {I : Type} {links : Pole I → Pole I → Prop}
    (partner : QuotientOccupants links → QuotientOccupants links)
    (acts : ∀ p, partner (quotientFill links p) = quotientFill links (opposite p))
    (x : QuotientOccupants links) : partner (partner x) = x := by
  refine Quotient.inductionOn x ?_
  intro p
  change partner (partner (quotientFill links p)) = quotientFill links p
  rw [acts, acts, opposite_twice]

theorem descended_partner_free_iff {I : Type} {links : Pole I → Pole I → Prop}
    (partner : QuotientOccupants links → QuotientOccupants links)
    (acts : ∀ p, partner (quotientFill links p) = quotientFill links (opposite p)) :
    (∀ x, partner x ≠ x) ↔ NoLocalCollapse links := by
  constructor
  · intro free i collapsed
    apply free (quotientFill links (i, true))
    exact (acts (i, true)).trans ((quotient_fill_eq_iff links _ _).mpr collapsed)
  · intro distinct x
    refine Quotient.inductionOn x ?_
    rintro ⟨i, b⟩ fixed
    have eq := (acts (i, b)).symm.trans fixed
    cases b with
    | false => exact distinct i ((quotient_fill_eq_iff links _ _).mp eq.symm)
    | true => exact distinct i ((quotient_fill_eq_iff links _ _).mp eq)

/-- A chart may reverse its local labels using a bit per chart. A global
two-coloring exists exactly when one such choice agrees on linked poles. -/
theorem coloring_iff_chart_bits {I : Type} (links : Pole I → Pole I → Prop) :
    (∃ color : QuotientOccupants links → Bool,
      LocallyDistinct (color ∘ quotientFill links)) ↔
    ∃ orientation : I → Bool, RespectsLinks links
      (fun p => Bool.xor (orientation p.1) p.2) := by
  constructor
  · rintro ⟨color, distinct⟩
    let orientation := fun i => color (quotientFill links (i, false))
    have label (p : Pole I) : Bool.xor (orientation p.1) p.2 = color (quotientFill links p) := by
      rcases p with ⟨i, b⟩
      cases b with
      | false => simp [orientation]
      | true =>
        have h : color (quotientFill links (i, false)) ≠ color (quotientFill links (i, true)) := distinct i
        cases a : color (quotientFill links (i, false)) <;>
          cases b : color (quotientFill links (i, true)) <;> simp_all [orientation]
    refine ⟨orientation, fun {p q} h => ?_⟩
    exact (label p).trans ((congrArg color (quotient_fill_respects links h)).trans (label q).symm)
  · rintro ⟨orientation, agree⟩
    obtain ⟨color, law, _⟩ := quotient_factorization _ agree
    refine ⟨color, fun i => ?_⟩
    change color (quotientFill links (i, false)) ≠ color (quotientFill links (i, true))
    rw [law, law]
    change (Bool.xor (orientation i) false) ≠ (Bool.xor (orientation i) true)
    cases orientation i <;> decide

/-- A four-cycle glues with an alternating color, although the two copies of
vertex zero demand different partners. -/
def squareFill (p : Pole (Fin 4)) : Fin 4 := if p.2 then p.1 + 1 else p.1

theorem square_coloring_and_competing_partners :
    LocallyDistinct squareFill ∧
    (∃ color : Fin 4 → Bool, LocallyDistinct (color ∘ squareFill)) ∧
    ¬ ∃ partner : Fin 4 → Fin 4, ∀ i b,
      partner (squareFill (i, b)) = squareFill (i, !b) := by
  constructor
  · unfold LocallyDistinct
    decide
  constructor
  · exact ⟨fun n => decide (n.val % 2 = 1), by unfold LocallyDistinct; decide⟩
  · rintro ⟨partner, acts⟩
    have right : partner 0 = 1 := acts 0 false
    have left : partner 0 = 3 := acts 3 true
    exact (by decide : (1 : Fin 4) ≠ 3) (right.symm.trans left)

/-- When links are declared by a reported vertex, a common vertex with unequal
opposite images refutes descent already at the generating links. -/
theorem competing_opposites {I A : Type} (fill : Pole I → A) {p q : Pole I}
    (shared : fill p = fill q) (apart : fill (opposite p) ≠ fill (opposite q)) :
    ¬ CompatiblePartners (fun u v => fill u = fill v) := by
  intro compatible
  have respects : RespectsLinks (fun u v => fill u = fill v) fill := fun {_ _} h => h
  exact apart (respects_generated_identity respects (compatible shared))

theorem cycle_partner_conflicts :
    ¬ CompatiblePartners (fun p q => OccurrenceCoverage.triangleFill p = OccurrenceCoverage.triangleFill q) ∧
    ¬ CompatiblePartners (fun p q => squareFill p = squareFill q) := by
  exact ⟨competing_opposites OccurrenceCoverage.triangleFill (p := (0, false)) (q := (2, true))
      (by decide) (by decide),
    competing_opposites squareFill (p := (0, false)) (q := (3, true)) (by decide) (by decide)⟩

theorem cycle_controls :
    (NoLocalCollapse (fun p q => OccurrenceCoverage.triangleFill p = OccurrenceCoverage.triangleFill q) ∧
      ¬ ∃ color : Fin 3 → Bool, LocallyDistinct (color ∘ OccurrenceCoverage.triangleFill)) ∧
    (NoLocalCollapse (fun p q => squareFill p = squareFill q) ∧
      ∃ color : Fin 4 → Bool, LocallyDistinct (color ∘ squareFill)) := by
  exact ⟨⟨OccurrenceCoverage.triangle_no_local_collapse, OccurrenceCoverage.triangle_has_no_boolean_coloring⟩,
    ⟨(completion_iff_no_local_collapse _).mp
      ⟨Fin 4, squareFill, square_coloring_and_competing_partners.1, fun {_ _} h => h⟩,
      square_coloring_and_competing_partners.2.1⟩⟩

/-- When every reported vertex has a supplied representative, testing a
color on the vertex carrier agrees with testing it on the generated quotient. -/
theorem vertex_coloring_iff_quotient {I A : Type} (fill : Pole I → A)
    (represent : A → Pole I) (covers : ∀ x, fill (represent x) = x) :
    (∃ color : A → Bool, LocallyDistinct (color ∘ fill)) ↔
    ∃ color : QuotientOccupants (fun p q => fill p = fill q) → Bool,
      LocallyDistinct (color ∘ quotientFill (fun p q => fill p = fill q)) := by
  let links := fun p q => fill p = fill q
  constructor
  · rintro ⟨color, distinct⟩
    have agree : RespectsLinks links (color ∘ fill) := fun {_ _} h => congrArg color h
    obtain ⟨global, law, _⟩ := quotient_factorization _ agree
    refine ⟨global, fun i => ?_⟩
    change global (quotientFill links (i, false)) ≠ global (quotientFill links (i, true))
    rw [law, law]
    exact distinct i
  · rintro ⟨global, distinct⟩
    let color := global ∘ quotientFill links ∘ represent
    have bound (p : Pole I) : color (fill p) = global (quotientFill links p) :=
      congrArg global (quotient_fill_respects links (p := represent (fill p)) (q := p) (covers (fill p)))
    refine ⟨color, fun i => ?_⟩
    change color (fill (i, false)) ≠ color (fill (i, true))
    rw [bound, bound]
    exact distinct i

theorem cycle_quotient_color_controls :
    let tri := fun p q => OccurrenceCoverage.triangleFill p = OccurrenceCoverage.triangleFill q
    let square := fun p q => squareFill p = squareFill q
    (¬ ∃ color : QuotientOccupants tri → Bool, LocallyDistinct (color ∘ quotientFill tri)) ∧
      (∃ color : QuotientOccupants square → Bool, LocallyDistinct (color ∘ quotientFill square)) := by
  exact ⟨fun h => OccurrenceCoverage.triangle_has_no_boolean_coloring
      ((vertex_coloring_iff_quotient OccurrenceCoverage.triangleFill (fun x => (x, false)) (fun _ => rfl)).mpr h),
    (vertex_coloring_iff_quotient squareFill (fun x => (x, false)) (fun _ => rfl)).mp
      square_coloring_and_competing_partners.2.1⟩

end WitnessedDifference.OccurrenceChartGluing

#print axioms WitnessedDifference.OccurrenceChartGluing.extension_breaks_unique_fibers
#print axioms WitnessedDifference.OccurrenceChartGluing.extension_preserves_indexed_observations
#print axioms WitnessedDifference.OccurrenceChartGluing.no_indexed_observation_license
#print axioms WitnessedDifference.OccurrenceChartGluing.unique_partner_iff_compatible
#print axioms WitnessedDifference.OccurrenceChartGluing.descended_partner_involutive
#print axioms WitnessedDifference.OccurrenceChartGluing.descended_partner_free_iff
#print axioms WitnessedDifference.OccurrenceChartGluing.coloring_iff_chart_bits
#print axioms WitnessedDifference.OccurrenceChartGluing.square_coloring_and_competing_partners
#print axioms WitnessedDifference.OccurrenceChartGluing.cycle_controls
#print axioms WitnessedDifference.OccurrenceChartGluing.competing_opposites
#print axioms WitnessedDifference.OccurrenceChartGluing.cycle_partner_conflicts
#print axioms WitnessedDifference.OccurrenceChartGluing.bound_license_iff_coverage
#print axioms WitnessedDifference.OccurrenceChartGluing.extension_has_no_occurrence
#print axioms WitnessedDifference.OccurrenceChartGluing.no_indexed_observation_occurrence
#print axioms WitnessedDifference.OccurrenceChartGluing.certified_partner_is_opposite
#print axioms WitnessedDifference.OccurrenceChartGluing.opposite_twice
#print axioms WitnessedDifference.OccurrenceChartGluing.vertex_coloring_iff_quotient
#print axioms WitnessedDifference.OccurrenceChartGluing.cycle_quotient_color_controls
