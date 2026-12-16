inductive RefusalCode where
  | RESOURCE_LIMIT_EXCEEDED
  | NONE
  deriving Repr, DecidableEq

inductive Action where
  | CONTINUE
  | HARD_TERMINATE
  deriving Repr, DecidableEq

structure ResourceMetrics where
  task_pid : Int
  elapsed_seconds : Float
  timeout_ceiling_seconds : Float
  resident_memory_bytes : Int
  memory_limit_bytes : Int
  deriving Repr

def timeoutExceeded (m : ResourceMetrics) : Bool :=
  m.elapsed_seconds > m.timeout_ceiling_seconds

def memoryExceeded (m : ResourceMetrics) : Bool :=
  m.resident_memory_bytes > m.memory_limit_bytes

def resourceLimitExceeded (m : ResourceMetrics) : Bool :=
  timeoutExceeded m || memoryExceeded m

structure GateDecision where
  action : Action
  refusal_code : RefusalCode
  deriving Repr

def decideGate (m : ResourceMetrics) : GateDecision :=
  if resourceLimitExceeded m then
    { action := Action.HARD_TERMINATE,
      refusal_code := RefusalCode.RESOURCE_LIMIT_EXCEEDED }
  else
    { action := Action.CONTINUE,
      refusal_code := RefusalCode.NONE }

theorem resource_limit_triggers_termination (m : ResourceMetrics)
    (h : resourceLimitExceeded m = true) :
    (decideGate m).action = Action.HARD_TERMINATE ∧
    (decideGate m).refusal_code = RefusalCode.RESOURCE_LIMIT_EXCEEDED := by
  simp [decideGate, h]

theorem timeout_exceeded_triggers_termination (m : ResourceMetrics)
    (h : timeoutExceeded m = true) :
    (decideGate m).action = Action.HARD_TERMINATE := by
  have h' : resourceLimitExceeded m = true := by
    simp [resourceLimitExceeded, h]
  exact (resource_limit_triggers_termination m h').1

theorem memory_exceeded_triggers_termination (m : ResourceMetrics)
    (h : memoryExceeded m = true) :
    (decideGate m).action = Action.HARD_TERMINATE := by
  have h' : resourceLimitExceeded m = true := by
    simp [resourceLimitExceeded, h]
  exact (resource_limit_triggers_termination m h').1

theorem no_limit_continues (m : ResourceMetrics)
    (h : resourceLimitExceeded m = false) :
    (decideGate m).action = Action.CONTINUE ∧
    (decideGate m).refusal_code = RefusalCode.NONE := by
  simp [decideGate, h]

def HardwareCeilingEnforced (m : ResourceMetrics) : Prop :=
  resourceLimitExceeded m = true → (decideGate m).action = Action.HARD_TERMINATE

theorem hardware_ceiling_enforced : ∀ m, HardwareCeilingEnforced m := by
  intro m h
  exact (resource_limit_triggers_termination m h).1

theorem hardware_ceiling_prevents_runaway_exhaustion :
    ∀ m, resourceLimitExceeded m = true → (decideGate m).action = Action.HARD_TERMINATE := by
  intro m h
  exact (resource_limit_triggers_termination m h).1

structure GateMetadata where
  gate_id : String
  name : String
  character : String
  role : String
  authority_effect : String
  version : String
  doctrine : String
  objective : String
  fences : List String
  expected_behavior : String
  narrowest_defensible_claim : String
  next_test_needed : String
  deriving Repr

def ratslayerGate : GateMetadata :=
  { gate_id := "PFP-22-RATSLAYER",
    name := "Centurion Mark Ratslayer Brute Hardware & Resource Constraint",
    character := "Centurion Mark Ratslayer",
    role := "Hardware Constraint & Resource Ceiling Executioner",
    authority_effect := "None",
    version := "0.2.0",
    doctrine :=
      "The Centurion obeys orders and enforces physical limits without emotion. " ++
      "When memory leaks or time runs out, the blade falls. Zero leniency for resource exhaustion.",
    objective :=
      "Enforce brute physical hardware bounds, execution timeouts, and memory ceilings. " ++
      "Terminate runaway loops, unbounded allocations, and frozen child processes.",
    fences :=
      [ "Execution Timeout: Individual solver stages must not exceed their declared timeout limits (e.g. 60s).",
        "Memory Cap Enforcement: Resident memory footprint must remain strictly within declared envelope.",
        "Hard Process Termination: Runaway or unresponsive threads are terminated with SIGKILL." ],
    expected_behavior :=
      "Monitors physical resource metrics. If elapsed time or memory exceeds declared ceiling, " ++
      "instantly triggers hard termination and emits RefusalCode.RESOURCE_LIMIT_EXCEEDED.",
    narrowest_defensible_claim :=
      "Hardware ceiling enforcement prevents runaway recursive search from exhausting host system resources.",
    next_test_needed :=
      "Launch an infinite loop mock solver and verify hard process termination at timeout boundary." }

structure MockSolver where
  pid : Int
  elapsed : Float
  timeout : Float
  memory : Int
  memory_limit : Int
  deriving Repr

def mockInfiniteLoop : MockSolver :=
  { pid := 1,
    elapsed := 61.0,
    timeout := 60.0,
    memory := 0,
    memory_limit := 1000 }

def mockInfiniteLoopMetrics : ResourceMetrics :=
  { task_pid := mockInfiniteLoop.pid,
    elapsed_seconds := mockInfiniteLoop.elapsed,
    timeout_ceiling_seconds := mockInfiniteLoop.timeout,
    resident_memory_bytes := mockInfiniteLoop.memory,
    memory_limit_bytes := mockInfiniteLoop.memory_limit }

theorem next_test_needed :
    ∃ (m : ResourceMetrics),
      timeoutExceeded m = true ∧
      (decideGate m).action = Action.HARD_TERMINATE := by
  sorry
