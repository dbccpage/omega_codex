import Aleph.«0.0.0.0.2.Relation»
import Aleph.«0.0.0.0.4.FiberObstruction»
import Aleph.«0.0.1.0.0.PointedRelations»
import Aleph.«0.1.3.1.0.GrammarMinimum»
import Aleph.«0.1.5.0.0.ReportCapacity»
import Aleph.«0.4.0.0.0.CyclePeriod»
import Aleph.«0.4.2.1.0.LicensedFrames»
import Aleph.«0.4.2.1.1.FiniteLadderReadings»

/-!
Paper-facing specializations. Each theorem is an application of a canonical
Aleph declaration. None of these restates a proof body from a paper package.
-/

namespace Anomalon.ANA000

open Aleph.LicensedFrames

def boolDirectedWitness : Aleph.Relation.Witnessed Bool where
  r := Aleph.Relation.directed
  irrefl := Aleph.Relation.directed_irrefl
  left := false
  right := true
  holds := Aleph.Relation.directed_holds

/-- A witnessed directed pair and a constant Boolean report are different contracts.
`UniqueFibers` is a statement about a report, not a field of `Witnessed`. -/
theorem directed_witness_and_constant_report_are_different_contracts :
    boolDirectedWitness.left ≠ boolDirectedWitness.right ∧
      ¬ UniqueFibers (fun _ : Bool => false) :=
  ⟨Aleph.Relation.witnessed_endpoints_ne boolDirectedWitness, fun h => by
    obtain ⟨_endPoint, he, _⟩ := h true
    cases he⟩

end Anomalon.ANA000

namespace Anomalon.ANA001

/-- Empty expressions admit no lawful lift onto a Unit expression stage.
This is the forgetful-map contract, not a glyph-cost lower bound. -/
abbrev empty_expr_boundary := Aleph.ReportCapacity.empty_expr_no_lawful_lift_to_unit

/-- One counting stage, one repertoire map, capacity `HasCapacity id`.
The exhibited minimal lift has added glyph count 1. Not every policy does. -/
abbrev counting_forces_one_under_capacity :=
  Aleph.ReportCapacity.ch03_counting_forces_minimal_lift

/-- Item-count 2 is attained for the declared L task. The value is data, not a Prop. -/
abbrev L_item_minimum := Aleph.GrammarMinimum.L_item_minimum

abbrev F_item_minimum := Aleph.GrammarMinimum.F_item_minimum

abbrev L_lex_minimum := Aleph.GrammarMinimum.L_lex_minimum

abbrev F_lex_minimum := Aleph.GrammarMinimum.F_lex_minimum

/-- Every positive form arity attains item-count 2. Distinct arities are not isomorphic. -/
abbrev positive_arity_item_tie := Aleph.GrammarMinimum.L_tied_minimum

end Anomalon.ANA001

namespace Anomalon.ANA002

theorem coboundary_period_zero (f : Aleph.CyclePeriod.C0) :
    Aleph.CyclePeriod.period (Aleph.CyclePeriod.d0 f) = 0 :=
  Aleph.CyclePeriod.period_comp_d0_zero f

/-- Edge 0 carries 1 and the other two edges carry 0. Period 1, not exact.
This is the three-edge integer cycle, not a license for an MSS row. -/
theorem unit_flux_not_exact :
    Aleph.CyclePeriod.period Aleph.CyclePeriod.twistedOneCochain ≠ 0 ∧
      ¬ Aleph.CyclePeriod.IsExact Aleph.CyclePeriod.twistedOneCochain :=
  Aleph.CyclePeriod.nonzero_period_not_exact

end Anomalon.ANA002

namespace Anomalon.ANA003

/-- Neighboring natural numbers agree under the purchased `near` test.
The endpoints 10 and 12 do not. This is that finite test, not a quotient. -/
theorem three_point_nearness_fails_to_chain :
    Aleph.FiniteLadderReadings.D 10 11 = false ∧
      Aleph.FiniteLadderReadings.D 11 12 = false ∧
      Aleph.FiniteLadderReadings.D 10 12 = true :=
  Aleph.FiniteLadderReadings.g3_not_transitive

end Anomalon.ANA003

#print axioms Aleph.PointedRelations.receive_exact
#print axioms Aleph.Obstruction.O
#print axioms Anomalon.ANA000.directed_witness_and_constant_report_are_different_contracts
#print axioms Anomalon.ANA001.empty_expr_boundary
#print axioms Anomalon.ANA001.counting_forces_one_under_capacity
#print axioms Anomalon.ANA001.L_item_minimum
#print axioms Anomalon.ANA002.coboundary_period_zero
#print axioms Anomalon.ANA002.unit_flux_not_exact
#print axioms Anomalon.ANA003.three_point_nearness_fails_to_chain
