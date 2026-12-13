/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/WolandFirstBindingMismatch.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/

/-!
Pinned source: Anomalon `063b897e8bd41368c808b0ea7af3033c87079144`,
teamwork/verdict.py, current_acceptance_mismatch and check_binding_mismatch.
Checker and task IDs are abstract tokens. Commands are ordered token lists.
Optional sources preserve the difference between absence and a supplied string.
-/

namespace WitnessedDifference.WolandFirstBindingMismatch

inductive Field where
  | checkerId
  | command
  | initialTask
  | source
  deriving DecidableEq

structure AcceptanceBinding where
  checker : Nat
  command : List Nat
  source : Option String

structure ReceiptBinding where
  acceptance : AcceptanceBinding
  initialTask : Nat

def firstMismatch : List (Field × Bool) → Option Field
  | [] => none
  | (field, true) :: _ => some field
  | (_, false) :: rest => firstMismatch rest

def acceptanceMismatch (action current : AcceptanceBinding) : Option Field :=
  firstMismatch [
    (.checkerId, decide (action.checker ≠ current.checker)),
    (.command, decide (action.command ≠ current.command)),
    (.source, decide (action.source.getD "" ≠ current.source.getD ""))]

def receiptSourceMismatch (expected actual : Option String) : Bool :=
  decide (expected.getD "" ≠ "") && decide (expected ≠ actual)

def receiptMismatch (action receipt : ReceiptBinding) : Option Field :=
  firstMismatch [
    (.checkerId, decide (action.acceptance.checker ≠ receipt.acceptance.checker)),
    (.command, decide (action.acceptance.command ≠ receipt.acceptance.command)),
    (.initialTask, decide (action.initialTask ≠ receipt.initialTask)),
    (.source, receiptSourceMismatch action.acceptance.source receipt.acceptance.source)]

theorem acceptance_first_iff (action current : AcceptanceBinding) (field : Field) :
    acceptanceMismatch action current = some field ↔
      (match field with
       | .checkerId => action.checker ≠ current.checker
       | .command => action.checker = current.checker ∧ action.command ≠ current.command
       | .initialTask => False
       | .source => action.checker = current.checker ∧ action.command = current.command ∧
           action.source.getD "" ≠ current.source.getD "") := by
  cases field <;>
    by_cases checker : action.checker = current.checker <;>
    by_cases command : action.command = current.command <;>
    by_cases source : action.source.getD "" = current.source.getD "" <;>
    simp [acceptanceMismatch, firstMismatch, checker, command, source]

theorem receipt_first_iff (action receipt : ReceiptBinding) (field : Field) :
    receiptMismatch action receipt = some field ↔
      (match field with
       | .checkerId => action.acceptance.checker ≠ receipt.acceptance.checker
       | .command => action.acceptance.checker = receipt.acceptance.checker ∧
           action.acceptance.command ≠ receipt.acceptance.command
       | .initialTask => action.acceptance.checker = receipt.acceptance.checker ∧
           action.acceptance.command = receipt.acceptance.command ∧
           action.initialTask ≠ receipt.initialTask
       | .source => action.acceptance.checker = receipt.acceptance.checker ∧
           action.acceptance.command = receipt.acceptance.command ∧
           action.initialTask = receipt.initialTask ∧
           (action.acceptance.source.getD "" ≠ "" ∧
             action.acceptance.source ≠ receipt.acceptance.source)) := by
  cases field <;>
    by_cases checker : action.acceptance.checker = receipt.acceptance.checker <;>
    by_cases command : action.acceptance.command = receipt.acceptance.command <;>
    by_cases task : action.initialTask = receipt.initialTask <;>
    by_cases supplied : action.acceptance.source.getD "" = "" <;>
    by_cases source : action.acceptance.source = receipt.acceptance.source <;>
    simp [receiptMismatch, firstMismatch, receiptSourceMismatch, checker, command, task, supplied, source]

theorem acceptance_none_iff (action current : AcceptanceBinding) :
    acceptanceMismatch action current = none ↔
      action.checker = current.checker ∧ action.command = current.command ∧
        action.source.getD "" = current.source.getD "" := by
  by_cases checker : action.checker = current.checker <;>
    by_cases command : action.command = current.command <;>
    by_cases source : action.source.getD "" = current.source.getD "" <;>
    simp [acceptanceMismatch, firstMismatch, checker, command, source]

theorem receipt_none_iff (action receipt : ReceiptBinding) :
    receiptMismatch action receipt = none ↔
      action.acceptance.checker = receipt.acceptance.checker ∧
        action.acceptance.command = receipt.acceptance.command ∧
        action.initialTask = receipt.initialTask ∧
        (action.acceptance.source.getD "" = "" ∨ action.acceptance.source = receipt.acceptance.source) := by
  by_cases checker : action.acceptance.checker = receipt.acceptance.checker <;>
    by_cases command : action.acceptance.command = receipt.acceptance.command <;>
    by_cases task : action.initialTask = receipt.initialTask <;>
    by_cases supplied : action.acceptance.source.getD "" = "" <;>
    by_cases source : action.acceptance.source = receipt.acceptance.source <;>
    simp [receiptMismatch, firstMismatch, receiptSourceMismatch, checker, command, task, supplied, source]

theorem absent_acceptance_source_matches_empty (checker : Nat) (command : List Nat) :
    acceptanceMismatch ⟨checker, command, none⟩ ⟨checker, command, some ""⟩ = none :=
  (acceptance_none_iff _ _).mpr ⟨rfl, rfl, rfl⟩

theorem unbound_receipt_source_ignored (expected actual : Option String)
    (unbound : expected.getD "" = "") :
    receiptSourceMismatch expected actual = false := by
  simp [receiptSourceMismatch, unbound]

/-- Exact optional-source comparison, for callers where absence and an
empty supplied source are operationally distinct. The default-string
semantics above (`acceptanceMismatch`, `receiptSourceMismatch`) collapse
`none` and `some ""` by design (`absent_acceptance_source_matches_empty`,
`unbound_receipt_source_ignored`). -/
def sourceExactMismatch (expected actual : Option String) : Bool :=
  decide (expected ≠ actual)

theorem sourceExactMismatch_distinguishes_absent_empty :
    sourceExactMismatch none (some "") = true ∧
    sourceExactMismatch none none = false ∧
    sourceExactMismatch (some "") (some "") = false := by
  decide

end WitnessedDifference.WolandFirstBindingMismatch
