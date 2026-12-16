namespace PFP15Jeremy

def authorityEffect : String := "None"

def gateId : String := "PFP-15-JEREMY"

def name : String := "Jeremy Yankee Solver & Bare-Metal Reality Anchor"

def character : String := "Jeremy"

def role : String := "Generative Solver & Bare-Metal Execution Anchor"

def version : String := "0.2.0"

def doctrine : String :=
  "Cut theoretical bloat. If it doesn't run on bare metal, it isn't physics. Abstract category theory must ground out in running code."

def objective : String :=
  "Filter ungrounded abstractions and demand live executable evidence. Reject mathematical proposals that cannot be evaluated on bare metal."

def fences : List String :=
  [ "Demand Executable Evidence: Speculative claims must accompany concrete Python or Rust verification code.",
    "Reject Non-Running Code: If candidate code raises syntax or runtime errors on execution, emit RefusalCode.NON_EXECUTABLE_THEORY.",
    "No Fragile Mocks: Implementations must execute live against the local host environment without mock shims." ]

def expectedBehavior : String :=
  "Executes proposed test harness. If code fails to run or relies on unfalsifiable abstractions, halts with RefusalCode.NON_EXECUTABLE_THEORY."

def narrowestDefensibleClaim : String :=
  "Enforcing bare-metal code execution prevents accepting non-computable mathematical proposals."

def nextTestNeeded : String :=
  "Submit theoretical formulation lacking executable harness and assert immediate rejection."

def inputSchemaFields : List (String × String) :=
  [ ("candidate_id", "string"),
    ("has_executable_test", "bool"),
    ("runtime_exit_code", "int"),
    ("abstract_bloat_score", "float") ]

inductive RefusalCode where
  | NON_EXECUTABLE_THEORY
  deriving Repr, DecidableEq

inductive GateDecision where
  | accept
  | reject (code : RefusalCode)
  deriving Repr, DecidableEq

structure GateInput where
  candidateId : String
  hasExecutableTest : Bool
  runtimeExitCode : Int
  abstractBloatScore : Float
  deriving Repr

def hasExecutableEvidence (i : GateInput) : Bool :=
  i.hasExecutableTest && (i.runtimeExitCode == 0)

def evaluate (i : GateInput) : GateDecision :=
  if hasExecutableEvidence i then
    GateDecision.accept
  else
    GateDecision.reject RefusalCode.NON_EXECUTABLE_THEORY

theorem reject_when_no_executable_test
    (i : GateInput)
    (h : i.hasExecutableTest = false) :
    evaluate i = GateDecision.reject RefusalCode.NON_EXECUTABLE_THEORY := by
  sorry

theorem reject_when_runtime_fails
    (i : GateInput)
    (h : i.runtimeExitCode ≠ 0) :
    evaluate i = GateDecision.reject RefusalCode.NON_EXECUTABLE_THEORY := by
  sorry

theorem accept_when_executable_evidence
    (i : GateInput)
    (h : hasExecutableEvidence i = true) :
    evaluate i = GateDecision.accept := by
  sorry

theorem bare_metal_anchor_prevents_noncomputable_acceptance
    (i : GateInput)
    (h : hasExecutableEvidence i = false) :
    evaluate i = GateDecision.reject RefusalCode.NON_EXECUTABLE_THEORY := by
  sorry

end PFP15Jeremy
