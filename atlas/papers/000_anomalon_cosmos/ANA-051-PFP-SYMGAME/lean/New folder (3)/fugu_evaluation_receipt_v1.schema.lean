/-
  OESOS EvaluationReceiptV1
  (`omega.oesos.evaluation-receipt.v1`)

  This file records the JSON schema as Lean data:

    * `HexDigest`         -- a string matching `^[0-9a-f]{64}$`,
    * `NonEmptyString`    -- a string of length at least one,
    * `TerminalStatus`    -- the nine terminal statuses,
    * `Attempt`           -- one solver attempt; the schema's
                             `allOf / if accepted / then ...` clause is
                             carried as a structure field,
    * `AuthorityEffect`   -- the (fixed) authority effect of a receipt,
    * `EvaluationReceipt` -- the receipt itself.

  The properties that the schema fixes with `const` (`schema_version`,
  `replay_required`, `authority_effect`) are not fields of the record:
  they are functions of the record, so no receipt can violate them.
  The remaining theorems state the invariants the schema imposes.
-/

namespace Omega.Oesos

/-! ## Lowercase hexadecimal digests -/

/-- The sixteen lowercase hexadecimal characters. -/
inductive HexDigit : Type
  | zero | one | two | three | four | five | six | seven | eight | nine
  | a | b | c | d | e | f
  deriving DecidableEq, Repr

namespace HexDigit

/-- The character denoted by a hexadecimal digit. -/
def toChar : HexDigit → Char
  | .zero => '0'
  | .one => '1'
  | .two => '2'
  | .three => '3'
  | .four => '4'
  | .five => '5'
  | .six => '6'
  | .seven => '7'
  | .eight => '8'
  | .nine => '9'
  | .a => 'a'
  | .b => 'b'
  | .c => 'c'
  | .d => 'd'
  | .e => 'e'
  | .f => 'f'

end HexDigit

/-- Membership in the character class `[0-9a-f]`. -/
def isLowerHexChar (c : Char) : Bool :=
  c == '0' || c == '1' || c == '2' || c == '3' || c == '4' ||
  c == '5' || c == '6' || c == '7' || c == '8' || c == '9' ||
  c == 'a' || c == 'b' || c == 'c' || c == 'd' || c == 'e' || c == 'f'

/-- The schema pattern `^[0-9a-f]{64}$`. -/
def isDigestString (s : String) : Bool :=
  s.length == 64 && s.toList.all isLowerHexChar

/-- A string that matches the schema pattern `^[0-9a-f]{64}$`. -/
structure HexDigest where
  val : String
  valid : isDigestString val = true

namespace HexDigest

theorem ext {a b : HexDigest} (h : a.val = b.val) : a = b := by
  cases a with
  | mk av avalid =>
    cases b with
    | mk bv bvalid =>
      cases h
      rfl

instance : DecidableEq HexDigest := fun a b =>
  if h : a.val = b.val then isTrue (HexDigest.ext h)
  else isFalse (fun hab => h (congrArg HexDigest.val hab))

instance : ToString HexDigest := ⟨fun d => d.val⟩

/-- The only way to build a digest: a valid string, if there is one. -/
def ofString? (s : String) : Option HexDigest :=
  if h : isDigestString s = true then some ⟨s, h⟩ else none

theorem ofString?_some {s : String} {d : HexDigest} (h : ofString? s = some d) :
    d.val = s := by
  sorry

theorem ofString?_isSome {s : String} (h : isDigestString s = true) :
    (ofString? s).isSome = true := by
  sorry

end HexDigest

/-! ## Non-empty strings -/

/-- The schema constraint `minLength: 1`. -/
def isNonEmptyString (s : String) : Bool :=
  !s.isEmpty

/-- A string of length at least one. -/
structure NonEmptyString where
  val : String
  nonempty : isNonEmptyString val = true

namespace NonEmptyString

theorem ext {a b : NonEmptyString} (h : a.val = b.val) : a = b := by
  cases a with
  | mk av avalid =>
    cases b with
    | mk bv bvalid =>
      cases h
      rfl

instance : DecidableEq NonEmptyString := fun a b =>
  if h : a.val = b.val then isTrue (NonEmptyString.ext h)
  else isFalse (fun hab => h (congrArg NonEmptyString.val hab))

instance : ToString NonEmptyString := ⟨fun s => s.val⟩

def ofString? (s : String) : Option NonEmptyString :=
  if h : isNonEmptyString s = true then some ⟨s, h⟩ else none

end NonEmptyString

/-! ## Terminal status -/

/-- The `terminal_status` enumeration of the schema. -/
inductive TerminalStatus : Type
  | LabExactCandidate
  | LabClosedResidualCandidate
  | LabActiveClosureFailureCandidate
  | DetectorInadequate
  | AdapterFailure
  | BudgetExhausted
  | UnauthorizedContinuation
  | StuckCorpus
  | InvalidPacket
  deriving DecidableEq, Repr

namespace TerminalStatus

/-- Statuses that still carry a laboratory candidate. -/
def isCandidate : TerminalStatus → Bool
  | LabExactCandidate => true
  | LabClosedResidualCandidate => true
  | LabActiveClosureFailureCandidate => true
  | _ => false

/-- Statuses that are failures: the complement of `isCandidate`. -/
def isFailure (s : TerminalStatus) : Bool := !s.isCandidate

theorem isCandidate_LabExactCandidate : isCandidate LabExactCandidate = true := rfl

theorem isCandidate_LabClosedResidualCandidate :
    isCandidate LabClosedResidualCandidate = true := rfl

theorem isCandidate_LabActiveClosureFailureCandidate :
    isCandidate LabActiveClosureFailureCandidate = true := rfl

theorem isCandidate_DetectorInadequate : isCandidate DetectorInadequate = false := rfl

theorem isCandidate_AdapterFailure : isCandidate AdapterFailure = false := rfl

theorem isCandidate_BudgetExhausted : isCandidate BudgetExhausted = false := rfl

theorem isCandidate_UnauthorizedContinuation :
    isCandidate UnauthorizedContinuation = false := rfl

theorem isCandidate_StuckCorpus : isCandidate StuckCorpus = false := rfl

theorem isCandidate_InvalidPacket : isCandidate InvalidPacket = false := rfl

/-- No status is at once a candidate and a failure. -/
theorem candidate_failure_exclusive (s : TerminalStatus) :
    ¬ (s.isCandidate = true ∧ s.isFailure = true) := by
  cases s <;> decide

/-- Every status is either a candidate or a failure. -/
theorem candidate_or_failure (s : TerminalStatus) :
    s.isCandidate = true ∨ s.isFailure = true := by
  cases s <;> decide

/-- The full enumeration, in schema order. -/
def all : List TerminalStatus :=
  [ LabExactCandidate
  , LabClosedResidualCandidate
  , LabActiveClosureFailureCandidate
  , DetectorInadequate
  , AdapterFailure
  , BudgetExhausted
  , UnauthorizedContinuation
  , StuckCorpus
  , InvalidPacket ]

/-- The enumeration is exhaustive. -/
theorem mem_all (s : TerminalStatus) : s ∈ all := by
  cases s <;> simp [all]

end TerminalStatus

/-! ## Attempts -/

/-- One entry of the `attempts` array.  The last two fields are the
schema's conditional requirement: an accepted attempt must exhibit both a
`candidate_id` and a `candidate_state_hash`. -/
structure Attempt where
  solver_id : NonEmptyString
  candidate_id : Option HexDigest
  candidate_state_hash : Option HexDigest
  accepted : Bool
  reason : NonEmptyString
  accepted_candidate : accepted = true → ∃ c : HexDigest, candidate_id = some c
  accepted_state : accepted = true →
    ∃ hsh : HexDigest, candidate_state_hash = some hsh

namespace Attempt

theorem candidate_of_accepted (a : Attempt) (h : a.accepted = true) :
    ∃ c : HexDigest, a.candidate_id = some c :=
  a.accepted_candidate h

theorem state_of_accepted (a : Attempt) (h : a.accepted = true) :
    ∃ hsh : HexDigest, a.candidate_state_hash = some hsh :=
  a.accepted_state h

/-- Both witnesses are present. -/
def witnessed (a : Attempt) : Bool :=
  a.candidate_id.isSome && a.candidate_state_hash.isSome

/-- The `allOf` clause of the schema, as a theorem. -/
theorem accepted_implies_witnessed (a : Attempt) (h : a.accepted = true) :
    a.witnessed = true := by
  sorry

/-- An attempt rejected before any candidate was produced. -/
def rejected (solver : NonEmptyString) (why : NonEmptyString) : Attempt where
  solver_id := solver
  candidate_id := none
  candidate_state_hash := none
  accepted := false
  reason := why
  accepted_candidate := by
    intro h
    exact absurd h (by decide)
  accepted_state := by
    intro h
    exact absurd h (by decide)

theorem rejected_not_accepted (solver : NonEmptyString) (why : NonEmptyString) :
    (rejected solver why).accepted = false := rfl

theorem rejected_no_candidate (solver : NonEmptyString) (why : NonEmptyString) :
    (rejected solver why).candidate_id = none := rfl

end Attempt

/-! ## Authority effect -/

/-- The `authority_effect` enumeration; `none` is the only value a
receipt may take. -/
inductive AuthorityEffect : Type
  | none
  | stateMutation
  | externalDispatch
  deriving DecidableEq, Repr

/-- The `schema_version` constant. -/
def schemaVersion : String := "omega.oesos.evaluation-receipt.v1"

theorem schemaVersion_eq : schemaVersion = "omega.oesos.evaluation-receipt.v1" := rfl

/-! ## The receipt -/

/-- An OESOS evaluation receipt.  `schema_version`, `replay_required` and
`authority_effect` are deliberately absent: they are constants of the
schema and are supplied as functions below. -/
structure EvaluationReceipt where
  packet_id : HexDigest
  input_state_hash : HexDigest
  output_state_hash : HexDigest
  terminal_status : TerminalStatus
  runtime_id : HexDigest
  solver_registry_hash : HexDigest
  attempts : List Attempt
  parent_event_id : Option HexDigest
  event_root : HexDigest
  active_obstructions : List String
  obstructions_nodup : active_obstructions.Nodup

namespace EvaluationReceipt

/-- `replay_required` is the constant `true`. -/
def replayRequired (_ : EvaluationReceipt) : Bool := true

/-- `authority_effect` is the constant `None`. -/
def authorityEffect (_ : EvaluationReceipt) : AuthorityEffect := AuthorityEffect.none

theorem replay_required (r : EvaluationReceipt) : r.replayRequired = true := rfl

theorem authority_effect_none (r : EvaluationReceipt) :
    r.authorityEffect = AuthorityEffect.none := rfl

/-- Whatever a receipt records, it is always replayable and never
authoritative. -/
theorem replay_and_authority (r : EvaluationReceipt) :
    r.replayRequired = true ∧ r.authorityEffect = AuthorityEffect.none :=
  ⟨rfl, rfl⟩

/-- A receipt with no parent event starts an event chain. -/
def isGenesis (r : EvaluationReceipt) : Bool :=
  r.parent_event_id.isNone

theorem genesis_parent_none (r : EvaluationReceipt) (h : r.isGenesis = true) :
    r.parent_event_id = none := by
  sorry

/-- The `uniqueItems: true` constraint on `active_obstructions`. -/
theorem obstructions_pairwise_distinct (r : EvaluationReceipt) :
    r.active_obstructions.Nodup :=
  r.obstructions_nodup

/-- A receipt with at least one active obstruction. -/
def obstructed (r : EvaluationReceipt) : Bool :=
  !r.active_obstructions.isEmpty

theorem obstructed_iff (r : EvaluationReceipt) :
    r.obstructed = true ↔ r.active_obstructions ≠ [] := by
  sorry

/-- The sub-list of attempts that were accepted. -/
def acceptedAttempts (r : EvaluationReceipt) : List Attempt :=
  r.attempts.filter (fun a => a.accepted)

theorem acceptedAttempt_mem (r : EvaluationReceipt) (a : Attempt)
    (h : a ∈ r.acceptedAttempts) : a ∈ r.attempts := by
  sorry

theorem acceptedAttempt_accepted (r : EvaluationReceipt) (a : Attempt)
    (h : a ∈ r.acceptedAttempts) : a.accepted = true := by
  sorry

/-- Every accepted attempt in a receipt exhibits its two witnesses. -/
theorem accepted_attempt_has_witnesses (r : EvaluationReceipt) (a : Attempt)
    (h : a.accepted = true) :
    (∃ c : HexDigest, a.candidate_id = some c) ∧
      (∃ hsh : HexDigest, a.candidate_state_hash = some hsh) :=
  ⟨a.candidate_of_accepted h, a.state_of_accepted h⟩

/-- The candidate digests of the accepted attempts. -/
def acceptedCandidates (r : EvaluationReceipt) : List HexDigest :=
  r.acceptedAttempts.filterMap (fun a => a.candidate_id)

theorem acceptedCandidates_mem (r : EvaluationReceipt) (d : HexDigest)
    (h : d ∈ r.acceptedCandidates) :
    ∃ a ∈ r.acceptedAttempts, a.candidate_id = some d := by
  sorry

/-- The candidate digests of a receipt are drawn from accepted attempts
only. -/
theorem acceptedCandidates_are_accepted (r : EvaluationReceipt) (d : HexDigest)
    (h : d ∈ r.acceptedCandidates) :
    ∃ a, a ∈ r.attempts ∧ a.accepted = true ∧ a.candidate_id = some d := by
  sorry

/-- The terminal status of a receipt is never both a candidate and a
failure. -/
theorem status_partition (r : EvaluationReceipt) :
    ¬ (r.terminal_status.isCandidate = true ∧ r.terminal_status.isFailure = true) :=
  TerminalStatus.candidate_failure_exclusive r.terminal_status

/-- The terminal status of a receipt is always classifiable. -/
theorem status_classified (r : EvaluationReceipt) :
    r.terminal_status.isCandidate = true ∨ r.terminal_status.isFailure = true :=
  TerminalStatus.candidate_or_failure r.terminal_status

end EvaluationReceipt

end Omega.Oesos
