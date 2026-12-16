inductive AuthorityEffect where
  | noEffect
  | advisory
  | binding
  deriving DecidableEq, Repr

inductive RefusalCode where
  | unresolvedObligation
  deriving DecidableEq, Repr

inductive GateDecision where
  | pass
  | halt (code : RefusalCode)
  deriving DecidableEq, Repr

inductive ObligationStatus where
  | pending
  | closed
  deriving DecidableEq, Repr

structure Obligation where
  id : String
  status : ObligationStatus
  receipt : Option String
  dependencies : List String
  deriving Repr

structure GateInput where
  taskListId : String
  openObligationsCount : Nat
  certifiedReceipts : List String
  deriving Repr

structure GateSpec where
  gateId : String
  name : String
  character : String
  role : String
  authorityEffect : AuthorityEffect
  version : String
  doctrine : String
  objective : String
  fences : List String
  inputSchema : List (String × String)
  expectedBehavior : String
  narrowestDefensibleClaim : String
  nextTestNeeded : String
  deriving Repr

def gateSpec : GateSpec :=
  { gateId := "PFP-18-YAROSLAVA"
    name := "Yaroslava Methodical Precision & Punchlist Discipline"
    character := "Yaroslava"
    role := "Punctual Discipline & Structured Execution Delegate"
    authorityEffect := AuthorityEffect.noEffect
    version := "0.2.0"
    doctrine :=
      "Punctual precision, methodical closure. Every obligation must be accounted for.\nNo step is complete until every item on the punchlist is certified."
    objective :=
      "Enforce rigorous punchlist tracking, milestone fidelity, and structured execution. Ensure zero unclosed obligations remain before handoff to terminal verification."
    fences :=
      [ "Punchlist Totality: All tasks declared in an obligation register must transition to closed states with receipts."
      , "No Premature Closure: Tasks marked complete without artifact links or exit receipts are rejected."
      , "Milestone Fidelity: Execution order must follow declared dependencies without skipping intermediate verification."
      ]
    inputSchema :=
      [ ("task_list_id", "string")
      , ("open_obligations_count", "int")
      , ("certified_receipts", "list[string]")
      ]
    expectedBehavior :=
      "Audits open obligations. If open_obligations_count > 0 or receipts are unverified, halts with RefusalCode.UNRESOLVED_OBLIGATION."
    narrowestDefensibleClaim :=
      "Systematic punchlist gating prevents silent omission of declared delivery requirements."
    nextTestNeeded :=
      "Declare 5 tasks, close 4, and assert that attempting final gate passage halts closed."
  }

def PunchlistTotality (tasks : List Obligation) : Prop :=
  ∀ t ∈ tasks, t.status = ObligationStatus.closed ∧ t.receipt ≠ none

def NoPrematureClosure (tasks : List Obligation) : Prop :=
  ∀ t ∈ tasks, t.status = ObligationStatus.closed → t.receipt ≠ none

def MilestoneFidelity (tasks : List Obligation) : Prop :=
  ∀ t ∈ tasks, ∀ d ∈ t.dependencies,
    ∃ u ∈ tasks, u.id = d ∧ u.status = ObligationStatus.closed

def receiptsVerified : List String → Bool
  | [] => true
  | r :: rs => decide (r ≠ "") && receiptsVerified rs

def audit (i : GateInput) : GateDecision :=
  if i.openObligationsCount > 0 then
    GateDecision.halt RefusalCode.unresolvedObligation
  else if receiptsVerified i.certifiedReceipts then
    GateDecision.pass
  else
    GateDecision.halt RefusalCode.unresolvedObligation

theorem punchlist_totality_closed (tasks : List Obligation)
    (h : PunchlistTotality tasks) :
    ∀ t ∈ tasks, t.status = ObligationStatus.closed := by
  intro t ht
  exact (h t ht).1

theorem punchlist_totality_receipts (tasks : List Obligation)
    (h : PunchlistTotality tasks) :
    ∀ t ∈ tasks, t.receipt ≠ none := by
  intro t ht
  exact (h t ht).2

theorem no_premature_closure_rejects_missing_receipt (tasks : List Obligation)
    (h : NoPrematureClosure tasks) (t : Obligation) (ht : t ∈ tasks)
    (hclosed : t.status = ObligationStatus.closed) :
    t.receipt ≠ none := by
  exact h t ht hclosed

theorem milestone_fidelity_dependencies_closed (tasks : List Obligation)
    (h : MilestoneFidelity tasks) (t : Obligation) (ht : t ∈ tasks)
    (d : String) (hd : d ∈ t.dependencies) :
    ∃ u ∈ tasks, u.id = d ∧ u.status = ObligationStatus.closed := by
  exact h t ht d hd

theorem audit_open_obligations_halts (i : GateInput)
    (h : i.openObligationsCount > 0) :
    audit i = GateDecision.halt RefusalCode.unresolvedObligation := by
  sorry

theorem audit_unverified_receipts_halts (i : GateInput)
    (hopen : ¬ i.openObligationsCount > 0)
    (hrec : receiptsVerified i.certifiedReceipts = false) :
    audit i = GateDecision.halt RefusalCode.unresolvedObligation := by
  sorry

theorem audit_zero_open_verified_passes (i : GateInput)
    (hopen : i.openObligationsCount = 0)
    (hrec : receiptsVerified i.certifiedReceipts = true) :
    audit i = GateDecision.pass := by
  sorry

theorem audit_halts_on_unresolved_obligation (i : GateInput)
    (h : i.openObligationsCount > 0 ∨ receiptsVerified i.certifiedReceipts = false) :
    audit i = GateDecision.halt RefusalCode.unresolvedObligation := by
  sorry

theorem audit_pass_requires_zero_open_and_verified (i : GateInput)
    (h : audit i = GateDecision.pass) :
    i.openObligationsCount = 0 ∧ receiptsVerified i.certifiedReceipts = true := by
  sorry

def fiveTaskPunchlist : List Obligation :=
  [ { id := "T1", status := ObligationStatus.closed, receipt := some "R1", dependencies := [] }
  , { id := "T2", status := ObligationStatus.closed, receipt := some "R2", dependencies := ["T1"] }
  , { id := "T3", status := ObligationStatus.closed, receipt := some "R3", dependencies := ["T2"] }
  , { id := "T4", status := ObligationStatus.closed, receipt := some "R4", dependencies := ["T3"] }
  , { id := "T5", status := ObligationStatus.pending, receipt := none, dependencies := ["T4"] }
  ]

theorem next_test_halts_closed :
    audit { taskListId := "five-task-test"
            openObligationsCount := 1
            certifiedReceipts := ["R1", "R2", "R3", "R4"] } =
      GateDecision.halt RefusalCode.unresolvedObligation := by
  sorry
