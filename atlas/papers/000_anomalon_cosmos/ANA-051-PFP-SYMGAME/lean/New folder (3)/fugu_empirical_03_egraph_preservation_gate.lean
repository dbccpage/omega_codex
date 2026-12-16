/-!
  Empirical Benchmark Gate -- PFP-EMP-GATE-003
  E-Graph Equational Constraint Preservation Gate

  Formal record of the gate specification: metrics, fences, input schema,
  expected behavior, and the narrowest defensible claim. Proofs that are not
  supplied in the source artifact are left as `sorry`.
-/

namespace PFP.EGraphPreservationGate

/-! ## Core data model -/

/-- A declared constraint span in a prompt AST. -/
structure ConstraintSpan where
  id : Nat
  startPos : Nat
  endPos : Nat
  deriving Repr, DecidableEq

/-- A prompt AST carrying its declared constraint spans. -/
structure PromptAST where
  spans : List ConstraintSpan
  deriving Repr

/-- Input schema of the gate. -/
structure GateInput where
  totalRewrites : Nat
  droppedConstraints : Nat
  constraintLossRate : Float
  deriving Repr

/-- Status emitted by the gate. -/
inductive Status where
  | pass
  | refuse
  deriving Repr, DecidableEq

/-- Refusal codes the gate may emit. -/
inductive RefusalCode where
  | egraphConstraintLoss
  deriving Repr, DecidableEq

/-- Receipt emitted by the gate. -/
structure EmpiricalGateReceipt where
  status : Status
  code : Option RefusalCode
  gateId : String
  deriving Repr

/-! ## Gate metadata -/

def gateId : String := "PFP-EMP-GATE-003"
def gateKind : String := "EmpiricalBenchmarkGate"
def suiteId : String := "PFP-PILOT-004"
def gateName : String := "E-Graph Equational Constraint Preservation Gate"
def gateVersion : String := "0.1.0"
def authorityEffect : String := "None"

def metric : String := "constraint_preservation_rate"
def targetAssertionText : String := "constraint_loss == 0"
def threshold : Float := 0.0
def comparisonOperator : String := "EQ"

def fences : List String := [
  "Zero Constraint Loss: No constraint span may be dropped during equational rewrite.",
  "Semantic Isomorphism: Rewritten prompts must preserve exact operational semantics."
]

def objective : String :=
  "Verify that Egglog e-graph equality saturation preserves 100% of constraint spans across multi-stage prompt rewrites without semantic loss."

def expectedBehavior : String :=
  "If dropped_constraints == 0, emits EmpiricalGateReceipt(status='PASS'). Otherwise emits RefusalCode.EGRAPH_CONSTRAINT_LOSS."

def narrowestDefensibleClaim : String :=
  "Equational saturation via e-graphs optimizes prompt representations while preserving 100% of declared constraint spans."

def nextTestNeeded : String :=
  "Pass 50 complex multi-constraint prompts through Egglog rewriter and audit output ASTs for span completeness."

/-! ## Semantics -/

/-- The measured quantity: number of constraint spans dropped by rewriting. -/
def constraintLoss (i : GateInput) : Nat := i.droppedConstraints

/-- Preservation rate derived from the loss rate and rewrite count. -/
def constraintPreservationRate (i : GateInput) : Float :=
  if i.totalRewrites == 0 then 1.0 else 1.0 - i.constraintLossRate

/-- The target assertion: zero constraint loss. -/
def targetAssertion (i : GateInput) : Prop := constraintLoss i = 0

/-- Fence: rewriting preserves exact operational semantics via span equality. -/
def PreservesSemantics (before after : PromptAST) : Prop :=
  before.spans = after.spans

/-- Fence: no constraint span is dropped during equational rewrite. -/
def ZeroConstraintLoss (before after : PromptAST) : Prop :=
  before.spans.length = after.spans.length

/-- The gate's decision procedure. -/
def evaluateGate (i : GateInput) : EmpiricalGateReceipt :=
  if constraintLoss i == 0 then
    { status := Status.pass, code := none, gateId := gateId }
  else
    { status := Status.refuse, code := some RefusalCode.egraphConstraintLoss, gateId := gateId }

/-! ## Theorems -/

/-- The gate passes exactly when no constraint has been lost. -/
theorem pass_iff_zero_loss (i : GateInput) :
    (evaluateGate i).status = Status.pass ↔ constraintLoss i = 0 := by
  sorry

/-- The gate refuses exactly when at least one constraint has been lost. -/
theorem refuse_iff_loss (i : GateInput) :
    (evaluateGate i).status = Status.refuse ↔ constraintLoss i ≠ 0 := by
  sorry

/-- Passing entails the target assertion. -/
theorem target_assertion_of_pass (i : GateInput)
    (h : (evaluateGate i).status = Status.pass) : targetAssertion i := by
  sorry

/-- On loss, the gate emits the dedicated refusal code. -/
theorem refusal_code_of_loss (i : GateInput)
    (h : constraintLoss i ≠ 0) :
    (evaluateGate i).code = some RefusalCode.egraphConstraintLoss := by
  sorry

/-- Zero dropped constraints implies zero constraint loss. -/
theorem zero_loss_of_no_dropped (i : GateInput)
    (h : i.droppedConstraints = 0) : constraintLoss i = 0 := by
  exact h

/-- Zero dropped constraints implies a preservation rate of one minus the loss rate. -/
theorem preservation_rate_of_no_dropped (i : GateInput)
    (h : constraintLoss i = 0) :
    constraintPreservationRate i = 1.0 - i.constraintLossRate := by
  simp [constraintPreservationRate, constraintLoss] at *

/-- Semantic isomorphism is reflexive, witnessing preservation under no-op rewrites. -/
theorem preservesSemantics_refl (p : PromptAST) : PreservesSemantics p p := by
  rfl

/-- Semantic isomorphism implies no constraint span is dropped. -/
theorem zero_loss_of_preservesSemantics (before after : PromptAST)
    (h : PreservesSemantics before after) : ZeroConstraintLoss before after := by
  sorry

/-- Declared narrowest claim as a named proposition over a rewriting relation. -/
def NarrowestClaim (rewrite : PromptAST → PromptAST → Prop) : Prop :=
  ∀ before after, rewrite before after → ZeroConstraintLoss before after

/-- The gate's narrowest claim holds for any semantics-preserving rewrite. -/
theorem narrowest_claim_of_semantic_isomorphism
    (rewrite : PromptAST → PromptAST → Prop)
    (h : ∀ before after, rewrite before after → PreservesSemantics before after) :
    NarrowestClaim rewrite := by
  sorry

end PFP.EGraphPreservationGate
