import Aleph.«0.0.0.0.0.Mark»
import Aleph.«0.0.0.0.1.Relation»
import Aleph.«0.0.0.0.2.Reports»
import Aleph.«0.0.0.0.3.Obstruction»

/-!
# Aleph.Teaching — single-carrier teaching aliases

AuthorityEffect: None.

Teaching names for one comparison and one sameness predicate.

`Aleph.Obstruction.O` still allows a report codomain and a need codomain
in independent universes. `Aleph.Obstruction.RelWitness` still takes one
relation on each. The definitions below are the single-carrier special case.

Note: the previous R0 → R4 upward import of `Aleph.«0.2.1.0.0.Collision»` has
been removed; `equality_postprocess_is_removal` is proved directly.

Terms: the supplied carriers, comparison, sameness predicate, report, and need.
-/

namespace Aleph.Teaching

universe u v w z

/-- Comparison of two elements into a result carrier. -/
abbrev Comparison (X : Type u) (R : Type v) := X → X → R

/-- Criterion on comparison results. Not assumed to be equality. -/
abbrev Sameness (R : Type v) := R → Prop

def related {X : Type u} {R : Type v}
    (comparison : Comparison X R) (sameness : Sameness R) : Aleph.Relation.On X :=
  Aleph.Relation.ofComparison comparison sameness

def eqComparison (X : Type u) : Comparison X (X × X) := fun x y => (x, y)

def eqSameness (X : Type u) : Sameness (X × X) := fun p => p.1 = p.2

theorem related_eq (X : Type u) (x y : X) :
    related (eqComparison X) (eqSameness X) x y ↔ x = y := Iff.rfl

/-- Both arguments are discarded. The criterion holds of the only result. -/
def alwaysUnit (_ _ : Bool) : Unit := ()

def unitHolds (_ : Unit) : Prop := True

theorem sameness_does_not_yield_equality :
    related alwaysUnit unitHolds false true ∧ false ≠ true :=
  ⟨trivial, Bool.false_ne_true⟩

/-- The mark relation holds for every pair and still supplies no witnessed endpoints. -/
theorem trivial_mark_relation_is_not_a_witness :
    (∀ a b, Aleph.Relation.trivialOnMark a b) ∧
      ¬ Nonempty (Aleph.Relation.Witnessed Aleph.Mark.Presentation) :=
  ⟨Aleph.Relation.trivialOnMark_holds, Aleph.Relation.mark_no_witnessed⟩

/-- Report and need land in one carrier, and comparison is equality-shaped. -/
structure SameCarrier (A X : Type u) where
  report : A → X
  need : A → X
  comparison : Comparison X (X × X)
  sameness : Sameness (X × X)

def equalityInterface {A X : Type u} (report need : A → X) : SameCarrier A X where
  report := report
  need := need
  comparison := eqComparison X
  sameness := eqSameness X

def obstruction {A X : Type u} (iface : SameCarrier A X) (a b : A) : Prop :=
  related iface.comparison iface.sameness (iface.report a) (iface.report b) ∧
    ¬ related iface.comparison iface.sameness (iface.need a) (iface.need b)

theorem equality_obstruction_iff_O {A X : Type u} (report need : A → X) (a b : A) :
    obstruction (equalityInterface report need) a b ↔
      Aleph.Obstruction.O report need a b := Iff.rfl

theorem separate_codomains_fit_relWitness
    {A : Type u} {R : Type v} {Q : Type w}
    (pi : Aleph.Report.Report A R) (need : Aleph.Report.Demand A Q) (a b : A) :
    Aleph.Obstruction.RelWitness
        (related (eqComparison R) (eqSameness R))
        (related (eqComparison Q) (eqSameness Q))
        pi need a b ↔
      Aleph.Obstruction.O pi need a b :=
  Aleph.Obstruction.relWitness_eq_iff (pi := pi) (need := need) (a := a) (b := b)

/-- A map of the old report that preserves sameness keeps the report conjunct.
The need is not changed, so this is not a repair. -/
theorem postprocess_keeps_obstruction
    {A X : Type u} (iface : SameCarrier A X) (encode : X → X) (a b : A)
    (preserves : Aleph.Relation.Preserves
      (related iface.comparison iface.sameness)
      (related iface.comparison iface.sameness) encode)
    (h : obstruction iface a b) :
    related iface.comparison iface.sameness
        (encode (iface.report a)) (encode (iface.report b)) ∧
      ¬ related iface.comparison iface.sameness (iface.need a) (iface.need b) :=
  ⟨preserves _ _ h.1, h.2⟩

theorem equality_postprocess_is_removal
    {A : Type u} {R : Type v} {Q : Type w} {R' : Type z}
    (encode : R → R') (pi : A → R) (need : A → Q) (a b : A)
    (h : Aleph.Obstruction.O pi need a b) :
    Aleph.Obstruction.O (fun x => encode (pi x)) need a b :=
  ⟨congrArg encode h.1, h.2⟩

theorem mark_has_no_equality_obstruction
    {Q : Type u} (need : Aleph.Mark.Presentation → Q) (a b : Aleph.Mark.Presentation) :
    ¬ Aleph.Obstruction.O (fun _ => Aleph.Mark.token) need a b :=
  Aleph.Obstruction.mark_source_no_obstruction (fun _ => Aleph.Mark.token) need a b

/-- No source element obstructs, and there is still no decoder `Unit → Empty`. -/
theorem absent_obstruction_does_not_supply_factors :
    (¬ ∃ a b,
        Aleph.Obstruction.O Aleph.Obstruction.emptyReport Aleph.Obstruction.emptyAnswer a b) ∧
      ¬ Aleph.Obstruction.Factors Aleph.Obstruction.emptyReport Aleph.Obstruction.emptyAnswer :=
  ⟨Aleph.Obstruction.empty_source_no_pair, Aleph.Obstruction.empty_source_no_factors⟩

#print axioms related_eq
#print axioms sameness_does_not_yield_equality
#print axioms trivial_mark_relation_is_not_a_witness
#print axioms equality_obstruction_iff_O
#print axioms separate_codomains_fit_relWitness
#print axioms postprocess_keeps_obstruction
#print axioms equality_postprocess_is_removal
#print axioms mark_has_no_equality_obstruction
#print axioms absent_obstruction_does_not_supply_factors

end Aleph.Teaching

