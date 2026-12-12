import Aleph.«1.1.0.0.194.WolandNewestRecheck»
import Aleph.«1.1.0.0.196.WolandSuccessorRecheck»

/-!
Absorbed from `fm/lean/AnomalonCosmos/WitnessedDifference/WolandSelectedRecheckVerdict.lean` at `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4`.
Declarations keep their statements. Imports of retired modules name the current owner.
-/


/-!
# Woland verdict from the selected replay pair

Source: Anomalon `063b897e8bd41368c808b0ea7af3033c87079144`, teamwork
`verdict.py`, recheck_pairs and checker_verdict. A producer and an effective
acceptance are given. Acceptance IDs represent the bound checker, command
and source tuple. Host receipt lookup and historical prefix replay are supplied.
-/

namespace WitnessedDifference.WolandSelectedRecheckVerdict

open WolandNewestRecheck (Action Observation Continuation ReplayRow chronologicalRows eligible select)
open WolandFinalCandidate (Manifest)
open WolandSuccessorRecheck (Exit)

structure Receipt where
  bindingMatches : Bool
  manifest : Manifest
  exit : Exit

inductive Outcome where
  | noHostCheckOnRecord
  | checked (verdict : WolandSuccessorRecheck.Verdict)

abbrev Replay := List Observation → List Continuation → Option Action

def verdictForRow (current : Nat) (finalManifest : Manifest)
    (row : ReplayRow) (hostReceipt : Option Receipt) : Outcome :=
  match row.action with
  | none => .noHostCheckOnRecord
  | some action =>
    if action.acceptance ≠ current then .checked .currentAcceptanceUnchecked
    else if row.observation.blocked then .checked .lastRecheckBlocked
    else
      match hostReceipt with
      | none => .noHostCheckOnRecord
      | some receipt => .checked (WolandSuccessorRecheck.verdict .zero
          (some (.completed receipt.bindingMatches receipt.manifest receipt.exit)) finalManifest)

def selectedVerdict (current : Nat) (finalManifest : Manifest)
    (receiptAt : Nat → Option Receipt) : Option ReplayRow → Outcome
  | none => .noHostCheckOnRecord
  | some row => verdictForRow current finalManifest row (receiptAt row.index)

def runVerdict (replay : Replay) (history : List Observation) (points : List Continuation)
    (current : Nat) (finalManifest : Manifest) (receiptAt : Nat → Option Receipt) : Outcome :=
  selectedVerdict current finalManifest receiptAt (select replay history points)

theorem newest_pair_determines_verdict (replay : Replay) (history : List Observation)
    (points : List Continuation) (current : Nat) (finalManifest : Manifest)
    (receiptAt : Nat → Option Receipt) (row : ReplayRow) (older newer : List ReplayRow)
    (split : chronologicalRows replay history points = older ++ row :: newer)
    (valid : eligible row = true) (noNewer : ∀ later ∈ newer, eligible later = false) :
    runVerdict replay history points current finalManifest receiptAt =
      selectedVerdict current finalManifest receiptAt (some row) := by
  unfold runVerdict
  rw [(WolandNewestRecheck.select_newest_iff replay history points row).mpr
    ⟨older, newer, split, valid, noNewer⟩]

theorem stale_precedes_blocking_and_receipt (row : ReplayRow) (action : Action)
    (current : Nat) (finalManifest : Manifest) (receiptAt : Nat → Option Receipt)
    (actionAt : row.action = some action) (stale : action.acceptance ≠ current) :
    selectedVerdict current finalManifest receiptAt (some row) =
      .checked .currentAcceptanceUnchecked := by
  simp only [selectedVerdict, verdictForRow, actionAt, if_pos stale]

theorem current_blocked_precedes_receipt (row : ReplayRow) (action : Action)
    (current : Nat) (finalManifest : Manifest) (receiptAt : Nat → Option Receipt)
    (actionAt : row.action = some action) (fresh : action.acceptance = current)
    (blocked : row.observation.blocked = true) :
    selectedVerdict current finalManifest receiptAt (some row) =
      .checked .lastRecheckBlocked := by
  simp only [selectedVerdict, verdictForRow, actionAt, fresh, ne_self_iff_false, if_false, blocked, if_true]

theorem current_completed_uses_selected_receipt (row : ReplayRow) (action : Action)
    (current : Nat) (finalManifest : Manifest) (receiptAt : Nat → Option Receipt)
    (receipt : Receipt) (actionAt : row.action = some action) (fresh : action.acceptance = current)
    (unblocked : row.observation.blocked = false) (atIndex : receiptAt row.index = some receipt) :
    selectedVerdict current finalManifest receiptAt (some row) =
      .checked (WolandSuccessorRecheck.verdict .zero
        (some (.completed receipt.bindingMatches receipt.manifest receipt.exit)) finalManifest) := by
  simp only [selectedVerdict, verdictForRow, actionAt, fresh, ne_self_iff_false, if_false, unblocked,
    Bool.false_eq_true, atIndex]

theorem other_receipts_irrelevant (current : Nat) (finalManifest : Manifest)
    (row : ReplayRow) (first second : Nat → Option Receipt)
    (agree : first row.index = second row.index) :
    selectedVerdict current finalManifest first (some row) =
      selectedVerdict current finalManifest second (some row) := by
  exact congrArg (verdictForRow current finalManifest row) agree

theorem no_selected_pair_no_host_check (current : Nat) (finalManifest : Manifest)
    (receiptAt : Nat → Option Receipt) :
    selectedVerdict current finalManifest receiptAt none = .noHostCheckOnRecord := rfl

theorem selected_completed_outcome (row : ReplayRow) (action : Action)
    (current : Nat) (finalManifest : Manifest) (receiptAt : Nat → Option Receipt)
    (receipt : Receipt) (actionAt : row.action = some action) (fresh : action.acceptance = current)
    (unblocked : row.observation.blocked = false) (atIndex : receiptAt row.index = some receipt) :
    selectedVerdict current finalManifest receiptAt (some row) =
      (if receipt.bindingMatches = false then .checked .checkBindingMismatch
       else if receipt.manifest ≠ finalManifest then .checked .checkNotOnFinalCandidate
       else match receipt.exit with
        | .zero => .checked .checkPassed
        | .nonzero => .checked .checkFailed) := by
  rw [current_completed_uses_selected_receipt row action current finalManifest receiptAt
    receipt actionAt fresh unblocked atIndex]
  cases receipt with
  | mk binding checkedManifest exit =>
    cases binding <;> cases checkedManifest <;> cases finalManifest <;> cases exit <;> rfl

end WitnessedDifference.WolandSelectedRecheckVerdict
