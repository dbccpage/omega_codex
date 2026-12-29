import Aleph.«0.0.0.0.2.Relation»

/-!
# Aleph.Report — reports and demands

AuthorityEffect: None.

`Admission` and `Report` are the map from an already supplied case to a
reported value. `Demand` assigns one required answer to each case. Declaring
a demand does not declare that a report supplies that answer.

`Occasion` supplies two distinct cases. `pi` sends both to the mark token.
That one-valued report identifies cases the mark presentation does not itself
supply. This is one supplied source, not a claim about every report.

`constant_demand_decodes` states that one fixed answer is recovered by a
constant decoder.

The reading address `0.0.0.0.2` is not a parent, not a value of S(n), and not
a dimension.

Terms: the source, the report codomain, and the answer type are supplied.
-/

set_option autoImplicit false

namespace Aleph.Report

universe u v w

/-- What is reported from each supplied case. Legacy synonym for `Report`
retained for downstream compatibility; prefer `Report`. -/
abbrev Admission (X : Type u) (R : Type v) := X → R

/-- Canonical report map from supplied cases to reported values. -/
abbrev Report (X : Type u) (R : Type v) := Admission X R

/-- One required answer for each case. -/
abbrev Demand (X : Type u) (Q : Type w) := X → Q

def SameByReport {X : Type u} {R : Type v} {A : Type w}
    (report : Report X R) (judge : A → R → R → Prop) (criterion : A) (a b : X) : Prop :=
  Relation.SameAt (fun x y => (report x, report y))
    (fun k pair => judge k pair.1 pair.2) criterion a b

theorem sameByReport_eq {X : Type u} {R : Type v} (report : Report X R) (a b : X) :
    SameByReport report (fun _ x y => x = y) () a b ↔ report a = report b := by
  simp [SameByReport, Relation.SameAt]

/-- Two supplied cases. The mark presentation does not contain this distinction. -/
inductive Occasion where
  | alpha
  | omega
  deriving DecidableEq

theorem cases_distinct : Occasion.alpha ≠ Occasion.omega := by
  intro h
  cases h

/-- One-valued report: each supplied case is sent to the mark token. -/
def pi : Report Occasion Aleph.Mark.Presentation := fun _ => Aleph.Mark.token

/-- Demand that keeps the supplied case. -/
def keepCase : Demand Occasion Occasion := id

theorem report_identifies : pi .alpha = pi .omega := rfl

/-- This report identifies two cases that differ as occasions. -/
theorem pi_erases_occasion :
    Occasion.alpha ≠ Occasion.omega ∧ pi Occasion.alpha = pi Occasion.omega :=
  ⟨cases_distinct, report_identifies⟩

/-- Report equality, read through `ofComparison` on the reported pair. -/
theorem report_eq_through_relation (a b : Occasion) :
    Aleph.Relation.ofComparison (fun x y => (pi x, pi y))
      (fun p : Aleph.Mark.Presentation × Aleph.Mark.Presentation => p.1 = p.2) a b
      ↔ pi a = pi b :=
  ⟨fun h => h, fun h => h⟩

/-- A constant required answer is recovered without inspecting the report value. -/
theorem constant_demand_decodes {H : Type u} {R : Type v} {A : Type w} (report : Report H R) (answer : A) :
    ∃ decode : R → A, ∀ h, decode (report h) = answer :=
  ⟨fun _ => answer, fun _ => rfl⟩

#print axioms sameByReport_eq
#print axioms cases_distinct
#print axioms report_identifies
#print axioms pi_erases_occasion
#print axioms report_eq_through_relation
#print axioms constant_demand_decodes

end Aleph.Report

