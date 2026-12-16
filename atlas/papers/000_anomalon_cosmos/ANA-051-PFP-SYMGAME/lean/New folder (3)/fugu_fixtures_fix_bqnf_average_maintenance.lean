import Mathlib

namespace BQNF

abbrev Value := ℚ
abbrev Count := ℕ

structure ExtendedState where
  sum : Value
  count : Count
  deriving Repr, DecidableEq

namespace ExtendedState

def mean (s : ExtendedState) : Value :=
  s.sum / (s.count : Value)

def insertValue (s : ExtendedState) (v : Value) : ExtendedState :=
  { sum := s.sum + v, count := s.count + 1 }

def updateValue (s : ExtendedState) (old new : Value) : ExtendedState :=
  { sum := s.sum - old + new, count := s.count }

def deleteValue (s : ExtendedState) (v : Value) : ExtendedState :=
  { sum := s.sum - v, count := s.count - 1 }

end ExtendedState

structure ScalarReport where
  mean : Value
  deriving Repr, DecidableEq

def ExtendedState.scalarReport (s : ExtendedState) : ScalarReport :=
  { mean := s.mean }

def historyA : ExtendedState := { sum := 6, count := 2 }
def historyB : ExtendedState := { sum := 9, count := 3 }

theorem historyA_mean : historyA.mean = 3 := by
  norm_num [historyA, ExtendedState.mean]

theorem historyB_mean : historyB.mean = 3 := by
  norm_num [historyB, ExtendedState.mean]

theorem histories_same_scalar_report :
    historyA.scalarReport = historyB.scalarReport := by
  simp [ExtendedState.scalarReport, historyA_mean, historyB_mean]

theorem insert_9_historyA_mean :
    (historyA.insertValue 9).mean = 5 := by
  norm_num [historyA, ExtendedState.insertValue, ExtendedState.mean]

theorem insert_9_historyB_mean :
    (historyB.insertValue 9).mean = 9 / 2 := by
  norm_num [historyB, ExtendedState.insertValue, ExtendedState.mean]

theorem unextended_scalar_mean_insufficient :
    ∃ s₁ s₂ : ExtendedState,
      s₁.mean = s₂.mean ∧
      (s₁.insertValue 9).mean ≠ (s₂.insertValue 9).mean := by
  refine ⟨historyA, historyB, ?_, ?_⟩
  · rw [historyA_mean, historyB_mean]
  · rw [insert_9_historyA_mean, insert_9_historyB_mean]
    norm_num

theorem extended_insert_historyA_exact_repair :
    (historyA.insertValue 9).sum = 15 ∧
    (historyA.insertValue 9).count = 3 ∧
    (historyA.insertValue 9).mean = 5 := by
  constructor
  · norm_num [historyA, ExtendedState.insertValue]
  constructor
  · norm_num [historyA, ExtendedState.insertValue]
  · norm_num [historyA, ExtendedState.insertValue, ExtendedState.mean]

theorem extended_insert_historyB_exact_repair :
    (historyB.insertValue 9).sum = 18 ∧
    (historyB.insertValue 9).count = 4 ∧
    (historyB.insertValue 9).mean = 9 / 2 := by
  constructor
  · norm_num [historyB, ExtendedState.insertValue]
  constructor
  · norm_num [historyB, ExtendedState.insertValue]
  · norm_num [historyB, ExtendedState.insertValue, ExtendedState.mean]

def updateExample : ExtendedState := { sum := 15, count := 3 }

theorem extended_cdc_update_exact_repair :
    (updateExample.updateValue 1 4).sum = 18 ∧
    (updateExample.updateValue 1 4).count = 3 ∧
    (updateExample.updateValue 1 4).mean = 6 := by
  constructor
  · norm_num [updateExample, ExtendedState.updateValue]
  constructor
  · norm_num [updateExample, ExtendedState.updateValue]
  · norm_num [updateExample, ExtendedState.updateValue, ExtendedState.mean]

def deleteExample : ExtendedState := { sum := 18, count := 3 }

theorem extended_cdc_delete_exact_repair :
    (deleteExample.deleteValue 9).sum = 9 ∧
    (deleteExample.deleteValue 9).count = 2 ∧
    (deleteExample.deleteValue 9).mean = 9 / 2 := by
  constructor
  · norm_num [deleteExample, ExtendedState.deleteValue]
  constructor
  · norm_num [deleteExample, ExtendedState.deleteValue]
  · norm_num [deleteExample, ExtendedState.deleteValue, ExtendedState.mean]

inductive Decision
| repair
| preserve
| invalidate
| unsupported
deriving Repr, DecidableEq

inductive ObstructionClass
| zero
| missingEvidence
| nonZeroLimitOfSubstrate
deriving Repr, DecidableEq

inductive CDCOp
| insert
| update
| delete
deriving Repr, DecidableEq

structure Row where
  dataset_id : String
  value : Option Value := none
  updated_at : Option String := none
  deriving Repr, DecidableEq

structure CDCEvent where
  op : CDCOp
  relation : String
  old : Option Row
  new : Option Row
  deriving Repr, DecidableEq

structure Boundary where
  relations : List String
  attributes : List String
  predicates : List String
  groups : List String
  aggregates : List String
  retained_structure : List String
  deriving Repr, DecidableEq

def datasetAvgBoundaryUnextended : Boundary :=
  { relations := ["Dataset"]
    attributes := ["dataset_id", "value"]
    predicates := []
    groups := ["dataset_id"]
    aggregates := ["AVG(value)"]
    retained_structure := ["AVG(value)"] }

def datasetAvgBoundaryExtended : Boundary :=
  { relations := ["Dataset"]
    attributes := ["dataset_id", "value"]
    predicates := []
    groups := ["dataset_id"]
    aggregates := ["AVG(value)"]
    retained_structure := ["SUM(value)", "COUNT(value)"] }

structure CanonicalStateExtensionContract where
  required_carrier_tuple : List String
  quotient_descent_preserved : Bool
  fail_closed_unextended_scalar : Bool
  unextended_terminal_route : Decision
  deriving Repr, DecidableEq

def canonicalContract : CanonicalStateExtensionContract :=
  { required_carrier_tuple := ["SUM(value)", "COUNT(value)"]
    quotient_descent_preserved := true
    fail_closed_unextended_scalar := true
    unextended_terminal_route := Decision.unsupported }

theorem canonical_contract_carrier :
    canonicalContract.required_carrier_tuple = ["SUM(value)", "COUNT(value)"] := rfl

theorem canonical_contract_quotient_descent :
    canonicalContract.quotient_descent_preserved = true := rfl

theorem canonical_contract_fail_closed :
    canonicalContract.fail_closed_unextended_scalar = true := rfl

theorem canonical_contract_unextended_route :
    canonicalContract.unextended_terminal_route = Decision.unsupported := rfl

structure RepairInfo where
  group_key : String
  delta_sum : Value
  delta_count : ℤ
  new_sum : Value
  new_count : Count
  new_mean : Value
  deriving Repr, DecidableEq

structure FixtureExpected where
  decision : Decision
  terminal_route : Decision
  obstruction_class : ObstructionClass
  certified : Bool
  evidence_sufficient : Bool
  repair : Option RepairInfo
  deriving Repr, DecidableEq

inductive InitialState
| scalar (mean : Value)
| extended (sum : Value) (count : Count) (mean : Value)
deriving Repr, DecidableEq

structure Fixture where
  fixture_id : String
  description : String
  view : String
  boundary : Boundary
  initial_state : InitialState
  event : CDCEvent
  expected : FixtureExpected
  deriving Repr, DecidableEq

def fix_bqnf_avg_01_unextended_history_a_insufficiency : Fixture :=
  { fixture_id := "fix_bqnf_avg_01_unextended_history_a_insufficiency"
    description := "Unextended regime: History A {1, 5} with scalar mean 3 receives INSERT 9. Exposes report insufficiency."
    view := "dataset_avg_view"
    boundary := datasetAvgBoundaryUnextended
    initial_state := InitialState.scalar 3
    event :=
      { op := CDCOp.insert
        relation := "Dataset"
        old := none
        new := some ({ dataset_id := "hist_a", value := some 9, updated_at := none } : Row) }
    expected :=
      { decision := Decision.unsupported
        terminal_route := Decision.unsupported
        obstruction_class := ObstructionClass.nonZeroLimitOfSubstrate
        certified := false
        evidence_sufficient := true
        repair := none } }

def fix_bqnf_avg_02_unextended_history_b_insufficiency : Fixture :=
  { fixture_id := "fix_bqnf_avg_02_unextended_history_b_insufficiency"
    description := "Unextended regime: History B {2, 3, 4} with scalar mean 3 receives INSERT 9. Exposes report insufficiency."
    view := "dataset_avg_view"
    boundary := datasetAvgBoundaryUnextended
    initial_state := InitialState.scalar 3
    event :=
      { op := CDCOp.insert
        relation := "Dataset"
        old := none
        new := some ({ dataset_id := "hist_b", value := some 9, updated_at := none } : Row) }
    expected :=
      { decision := Decision.unsupported
        terminal_route := Decision.unsupported
        obstruction_class := ObstructionClass.nonZeroLimitOfSubstrate
        certified := false
        evidence_sufficient := true
        repair := none } }

def fix_bqnf_avg_03_extended_history_a_exact_repair : Fixture :=
  { fixture_id := "fix_bqnf_avg_03_extended_history_a_exact_repair"
    description := "Extended regime B': History A {1, 5} with (SUM=6, COUNT=2) receives INSERT 9. Exact coboundary repair to mean 5.0."
    view := "dataset_avg_view"
    boundary := datasetAvgBoundaryExtended
    initial_state := InitialState.extended 6 2 3
    event :=
      { op := CDCOp.insert
        relation := "Dataset"
        old := none
        new := some ({ dataset_id := "hist_a", value := some 9, updated_at := none } : Row) }
    expected :=
      { decision := Decision.repair
        terminal_route := Decision.repair
        obstruction_class := ObstructionClass.zero
        certified := true
        evidence_sufficient := true
        repair := some ({ group_key := "hist_a"
                          delta_sum := 9
                          delta_count := 1
                          new_sum := 15
                          new_count := 3
                          new_mean := 5 } : RepairInfo) } }

def fix_bqnf_avg_04_extended_history_b_exact_repair : Fixture :=
  { fixture_id := "fix_bqnf_avg_04_extended_history_b_exact_repair"
    description := "Extended regime B': History B {2, 3, 4} with (SUM=9, COUNT=3) receives INSERT 9. Exact coboundary repair to mean 4.5."
    view := "dataset_avg_view"
    boundary := datasetAvgBoundaryExtended
    initial_state := InitialState.extended 9 3 3
    event :=
      { op := CDCOp.insert
        relation := "Dataset"
        old := none
        new := some ({ dataset_id := "hist_b", value := some 9, updated_at := none } : Row) }
    expected :=
      { decision := Decision.repair
        terminal_route := Decision.repair
        obstruction_class := ObstructionClass.zero
        certified := true
        evidence_sufficient := true
        repair := some ({ group_key := "hist_b"
                          delta_sum := 9
                          delta_count := 1
                          new_sum := 18
                          new_count := 4
                          new_mean := 9 / 2 } : RepairInfo) } }

def fix_bqnf_avg_05_extended_cdc_update : Fixture :=
  { fixture_id := "fix_bqnf_avg_05_extended_cdc_update"
    description := "Extended regime B': Update value 1 to 4 on dataset {1, 5, 9}. Exact coboundary repair delta_sum=3, delta_count=0."
    view := "dataset_avg_view"
    boundary := datasetAvgBoundaryExtended
    initial_state := InitialState.extended 15 3 5
    event :=
      { op := CDCOp.update
        relation := "Dataset"
        old := some ({ dataset_id := "hist_a", value := some 1, updated_at := none } : Row)
        new := some ({ dataset_id := "hist_a", value := some 4, updated_at := none } : Row) }
    expected :=
      { decision := Decision.repair
        terminal_route := Decision.repair
        obstruction_class := ObstructionClass.zero
        certified := true
        evidence_sufficient := true
        repair := some ({ group_key := "hist_a"
                          delta_sum := 3
                          delta_count := 0
                          new_sum := 18
                          new_count := 3
                          new_mean := 6 } : RepairInfo) } }

def fix_bqnf_avg_06_extended_cdc_delete : Fixture :=
  { fixture_id := "fix_bqnf_avg_06_extended_cdc_delete"
    description := "Extended regime B': Delete value 9 from {4, 5, 9}. Exact coboundary repair delta_sum=-9, delta_count=-1."
    view := "dataset_avg_view"
    boundary := datasetAvgBoundaryExtended
    initial_state := InitialState.extended 18 3 6
    event :=
      { op := CDCOp.delete
        relation := "Dataset"
        old := some ({ dataset_id := "hist_a", value := some 9, updated_at := none } : Row)
        new := none }
    expected :=
      { decision := Decision.repair
        terminal_route := Decision.repair
        obstruction_class := ObstructionClass.zero
        certified := true
        evidence_sufficient := true
        repair := some ({ group_key := "hist_a"
                          delta_sum := -9
                          delta_count := -1
                          new_sum := 9
                          new_count := 2
                          new_mean := 9 / 2 } : RepairInfo) } }

def fix_bqnf_avg_07_non_boundary_update_preserve : Fixture :=
  { fixture_id := "fix_bqnf_avg_07_non_boundary_update_preserve"
    description := "Extended regime B': updated_at change only. Non-boundary attribute routes to Preserve."
    view := "dataset_avg_view"
    boundary := datasetAvgBoundaryExtended
    initial_state := InitialState.extended 9 2 (9 / 2)
    event :=
      { op := CDCOp.update
        relation := "Dataset"
        old := some ({ dataset_id := "hist_a"
                       value := some 4
                       updated_at := some "2026-10-14T10:00:00Z" } : Row)
        new := some ({ dataset_id := "hist_a"
                       value := some 4
                       updated_at := some "2026-10-14T10:05:00Z" } : Row) }
    expected :=
      { decision := Decision.preserve
        terminal_route := Decision.preserve
        obstruction_class := ObstructionClass.zero
        certified := true
        evidence_sufficient := true
        repair := none } }

def fix_bqnf_avg_08_missing_evidence_invalidate : Fixture :=
  { fixture_id := "fix_bqnf_avg_08_missing_evidence_invalidate"
    description := "Extended regime B': UPDATE event missing required attribute value fails closed to Invalidate."
    view := "dataset_avg_view"
    boundary := datasetAvgBoundaryExtended
    initial_state := InitialState.extended 9 2 (9 / 2)
    event :=
      { op := CDCOp.update
        relation := "Dataset"
        old := some ({ dataset_id := "hist_a" } : Row)
        new := some ({ dataset_id := "hist_a" } : Row) }
    expected :=
      { decision := Decision.invalidate
        terminal_route := Decision.invalidate
        obstruction_class := ObstructionClass.missingEvidence
        certified := false
        evidence_sufficient := false
        repair := none } }

theorem fix01_expected_unsupported :
    fix_bqnf_avg_01_unextended_history_a_insufficiency.expected.decision =
      Decision.unsupported := rfl

theorem fix01_expected_terminal_route :
    fix_bqnf_avg_01_unextended_history_a_insufficiency.expected.terminal_route =
      Decision.unsupported := rfl

theorem fix01_expected_obstruction :
    fix_bqnf_avg_01_unextended_history_a_insufficiency.expected.obstruction_class =
      ObstructionClass.nonZeroLimitOfSubstrate := rfl

theorem fix02_expected_unsupported :
    fix_bqnf_avg_02_unextended_history_b_insufficiency.expected.decision =
      Decision.unsupported := rfl

theorem fix02_expected_terminal_route :
    fix_bqnf_avg_02_unextended_history_b_insufficiency.expected.terminal_route =
      Decision.unsupported := rfl

theorem fix02_expected_obstruction :
    fix_bqnf_avg_02_unextended_history_b_insufficiency.expected.obstruction_class =
      ObstructionClass.nonZeroLimitOfSubstrate := rfl

theorem fix03_expected_repair :
    fix_bqnf_avg_03_extended_history_a_exact_repair.expected.repair =
      some ({ group_key := "hist_a"
              delta_sum := 9
              delta_count := 1
              new_sum := 15
              new_count := 3
              new_mean := 5 } : RepairInfo) := rfl

theorem fix04_expected_repair :
    fix_bqnf_avg_04_extended_history_b_exact_repair.expected.repair =
      some ({ group_key := "hist_b"
              delta_sum := 9
              delta_count := 1
              new_sum := 18
              new_count := 4
              new_mean := 9 / 2 } : RepairInfo) := rfl

theorem fix05_expected_repair :
    fix_bqnf_avg_05_extended_cdc_update.expected.repair =
      some ({ group_key := "hist_a"
              delta_sum := 3
              delta_count := 0
              new_sum := 18
              new_count := 3
              new_mean := 6 } : RepairInfo) := rfl

theorem fix06_expected_repair :
    fix_bqnf_avg_06_extended_cdc_delete.expected.repair =
      some ({ group_key := "hist_a"
              delta_sum := -9
              delta_count := -1
              new_sum := 9
              new_count := 2
              new_mean := 9 / 2 } : RepairInfo) := rfl

theorem fix07_expected_preserve :
    fix_bqnf_avg_07_non_boundary_update_preserve.expected.decision =
      Decision.preserve := rfl

theorem fix07_expected_repair_none :
    fix_bqnf_avg_07_non_boundary_update_preserve.expected.repair = none := rfl

theorem fix07_boundary_value_unchanged :
    Option.map (fun r => r.value)
      fix_bqnf_avg_07_non_boundary_update_preserve.event.old =
    Option.map (fun r => r.value)
      fix_bqnf_avg_07_non_boundary_update_preserve.event.new := by
  simp [fix_bqnf_avg_07_non_boundary_update_preserve]

theorem fix07_non_boundary_changed :
    Option.map (fun r => r.updated_at)
      fix_bqnf_avg_07_non_boundary_update_preserve.event.old ≠
    Option.map (fun r => r.updated_at)
      fix_bqnf_avg_07_non_boundary_update_preserve.event.new := by
  decide

theorem fix08_expected_invalidate :
    fix_bqnf_avg_08_missing_evidence_invalidate.expected.decision =
      Decision.invalidate := rfl

theorem fix08_expected_terminal_route :
    fix_bqnf_avg_08_missing_evidence_invalidate.expected.terminal_route =
      Decision.invalidate := rfl

theorem fix08_expected_obstruction :
    fix_bqnf_avg_08_missing_evidence_invalidate.expected.obstruction_class =
      ObstructionClass.missingEvidence := rfl

theorem fix08_expected_evidence_insufficient :
    fix_bqnf_avg_08_missing_evidence_invalidate.expected.evidence_sufficient =
      false := rfl

theorem fix08_missing_value :
    Option.map (fun r => r.value)
      fix_bqnf_avg_08_missing_evidence_invalidate.event.old = some none ∧
    Option.map (fun r => r.value)
      fix_bqnf_avg_08_missing_evidence_invalidate.event.new = some none := by
  simp [fix_bqnf_avg_08_missing_evidence_invalidate]

end BQNF
