/-!
# Target X310: Vertical Integration Chain

Pure constructive Core Lean 4 formalization of the 6-stage operational pipeline:
1. Substrate: finitary relational carrier state and well-formedness invariants.
2. Multi-Observer Projections: spacelike non-signaling and distributed observation.
3. Grounded Semantics: Heyting truth posets, counterfactual grounding, and Grounding Firewall consensus override.
4. Exact Solvers: linear feasibility constraints and exact rational Farkas certificates.
5. TMS Revision: DAG justification tracking, contradiction detection, and minimal hitting set belief revision.
6. Bounded Operational Agency: discrete viability envelopes, causal counterfactual action licensing, and refusal semantics.

Core pipeline theorems:
- `end_to_end_commutation`: a record update of field `r2` commutes with a record update of
  fields `l1`, `clock` (disjoint fields; holds by `rfl`).
- `pipeline_preservation`: an admitted run of `runVerticalPipeline` yields a well-formed state and
  a receipt chain whose checked fields hold; a refusal returns the input state.
- `spacelike_non_signaling_preservation`: `stepL1` does not change field `l2` (holds by `rfl`).
- `refusal_pipeline_preservation`: operational refusal preserves carrier state identically.

Scope (2026-09-23). This file proves properties of a simplified Lean model. It does not model or
verify the Python six-stage system in `code/pipeline.py`. What is modelled and what is only
declared:
- Stage 1 checks fuel and `isWellFormedSubstrateBool` (which, since 2026-09-23, also checks that
  each instance has as many arguments as its form's declared arity).
- Stage 2 performs no measurement. Its receipt's `observerCount` is computed; `nonSignalingTVDNum`,
  `commutationVerified` and `gluingConsistent` are declared constants.
- Stage 3's firewall reads a panel quorum (`panelQuorumBool`, a size check), not observer votes on
  the formula, and refuses when a quorum is present and ground evaluation refutes the formula.
- Stage 4's solver reports `primalFeasible` only for a witness it has checked
  (`solve_primal_sound`) and `dualInfeasible` only for a zero-coefficient `≥` row with positive
  right-hand side (`solve_dual_sound`); every other system is a `solverRefusal`.
- Stage 5 performs no revision: no conflict set is computed, and the receipt's fields are
  declared constants.
- Stage 6 checks the license's action, well-formedness and viability of the projected state; its
  receipt's `candidateCount` and `utilityScore` are declared constants.
- `PipelineLicense` is an unsigned record (strings and an action). Any caller can construct one;
  it is a model of a license, not an authorization. The authorization contract of this program is
  GAP-007's `BridgeLicense` (HMAC, evaluation-digest binding, single-use nonce, registered granter).
- `verifyReceiptChain` checks receipt fields; for the declared constants above it re-reads what
  `runVerticalPipeline` assigned, so it is not an inter-stage validity check.

AuthorityEffect: None.
Axiom Scope: strictly constructive; `#print axioms` in `{propext, Quot.sound}` (zero Classical.choice, zero mathlib).
-/

namespace X310VerticalIntegration

set_option linter.unusedVariables false

-- ============================================================================
-- 1. Finitary Relational Substrate (Stage 1)
-- ============================================================================

/-- Relational judgment instance: form index and argument tuple of datum indices. -/
abbrev Inst := Nat × List Nat

/-- Separation requirement pair (i, j) on datum indices. -/
abbrev ReqPair := Nat × Nat

/-- Discrete state of the relational carrier substrate. -/
structure SubstrateState where
  data : Nat := 1
  forms : List Nat := [1]
  insts : List Inst := []
  rules : List Nat := []
  reqs : List ReqPair := []
  l1 : Nat := 0
  l2 : Nat := 0
  m : Nat := 0
  r1 : Nat := 0
  r2 : Nat := 0
  tape : List Nat := [0, 0]
  clock : Nat := 0
  fuel : Nat := 100
  active : Nat := 0
  deriving DecidableEq, Repr

/-- Decidable well-formedness checker for substrate carrier state.
    `forms` lists declared arities. An instance `(f, args)` must name a declared form
    (`f < forms.length`), carry exactly that form's arity many arguments
    (`args.length = forms.getD f 0`; this arity check was added 2026-09-23), and use only
    admitted data indices. Only these structural fields are checked; `clock`, `fuel`, `active`,
    the registers and the tape are unconstrained here. -/
def isWellFormedSubstrateBool (s : SubstrateState) : Bool :=
  s.data ≥ 1 &&
  s.forms.length ≥ 1 &&
  s.forms.all (fun arity => arity ≥ 1) &&
  s.insts.all (fun inst =>
    inst.1 < s.forms.length &&
    inst.2.length == s.forms.getD inst.1 0 &&
    inst.2.all (fun d => d < s.data)) &&
  s.reqs.all (fun req => req.1 < s.data && req.2 < s.data && req.1 != req.2)

/-- Substrate well-formedness proposition. -/
def isWellFormedSubstrate (s : SubstrateState) : Prop :=
  isWellFormedSubstrateBool s = true

instance (s : SubstrateState) : Decidable (isWellFormedSubstrate s) :=
  inferInstanceAs (Decidable (isWellFormedSubstrateBool s = true))

/-- Arity regression (2026-09-23): with one unary form, a zero-argument instance of that form
    is not well-formed. Before the arity check this state passed. -/
theorem arity_mismatch_not_wellFormed :
    isWellFormedSubstrateBool { forms := [1], insts := [(0, [])] } = false := by
  decide

/-- Deterministic substrate receipt recording Stage 1 operational execution. -/
structure SubstrateReceipt where
  terminal : String
  clock : Nat
  fuelRemaining : Nat
  activeDatum : Nat
  deriving DecidableEq, Repr

-- ============================================================================
-- 2. Multi-Observer Projections & Spacelike Non-Signaling (Stage 2)
-- ============================================================================

/-- Spatial locus footprint. -/
structure LocusFootprint where
  locusId : Nat
  coordinates : List Nat
  deriving DecidableEq, Repr

/-- Distributed observer with declared locus. -/
structure Observer where
  id : Nat
  locus : Nat
  deriving DecidableEq, Repr

/-- Multi-observer panel of distributed observers. -/
structure ObserverPanel where
  observers : List Observer
  deriving DecidableEq, Repr

/-- Projected observation record. -/
structure Observation where
  targetLocus : Nat
  value : Nat
  mark : Nat
  deriving DecidableEq, Repr

/-- Non-disturbing readout for Observer 1 at Locus 1 into register r1. -/
def readout1 (probe : Nat → Nat) (s : SubstrateState) : SubstrateState :=
  { s with r1 := probe s.l1 }

/-- Non-disturbing readout for Observer 2 at Locus 2 into register r2. -/
def readout2 (probe : Nat → Nat) (s : SubstrateState) : SubstrateState :=
  { s with r2 := probe s.l2 }

/-- Autonomous process step at Locus 1. -/
def stepL1 (f : Nat → Nat) (s : SubstrateState) : SubstrateState :=
  { s with l1 := f s.l1, clock := s.clock + 1 }

/-- Autonomous process step at Locus 2. -/
def stepL2 (g : Nat → Nat) (s : SubstrateState) : SubstrateState :=
  { s with l2 := g s.l2, clock := s.clock + 1 }

/-- Autonomous process step at coupling channel M. -/
def stepM (h : Nat → Nat) (s : SubstrateState) : SubstrateState :=
  { s with m := h s.m, clock := s.clock + 1 }

/-- Generic observer readout projection from carrier state. -/
def obsReadout (obs : Observer) (s : SubstrateState) : Observation :=
  if obs.locus == 1 then
    { targetLocus := 1, value := s.l1, mark := s.r1 }
  else if obs.locus == 2 then
    { targetLocus := 2, value := s.l2, mark := s.r2 }
  else
    { targetLocus := obs.locus, value := s.tape.getD obs.locus 0, mark := obs.id }

/-- Marginal readout value observed by a specific observer. -/
def marginalReadout (obs : Observer) (s : SubstrateState) : Nat :=
  (obsReadout obs s).value

/-- Exact non-negative rational number num / den. -/
structure ExactRational where
  num : Nat
  den : Nat
  den_pos : 0 < den
  deriving Repr

/-- Exact Total Variation Distance (TVD) between marginal readout observations in Q. -/
def tvdMarginalReadout (obs : Observer) (s1 s2 : SubstrateState) : ExactRational :=
  if marginalReadout obs s1 == marginalReadout obs s2 then
    ⟨0, 1, by decide⟩
  else
    ⟨1, 1, by decide⟩

/-- Measurement receipt recording Stage 2 non-signaling and commutation audit. -/
structure MeasurementReceipt where
  observerCount : Nat
  nonSignalingTVDNum : Nat
  commutationVerified : Bool
  gluingConsistent : Bool
  deriving DecidableEq, Repr

-- ============================================================================
-- 3. Grounded Semantics & Grounding Firewall (Stage 3)
-- ============================================================================

/-- Constructive truth domain (Heyting 3-element chain poset). -/
inductive TruthVal where
  | zero : TruthVal
  | half : TruthVal
  | one : TruthVal
  deriving DecidableEq, Repr

namespace TruthVal

def meet : TruthVal → TruthVal → TruthVal
  | zero, _ => zero
  | _, zero => zero
  | half, half => half
  | half, one => half
  | one, half => half
  | one, one => one

def join : TruthVal → TruthVal → TruthVal
  | one, _ => one
  | _, one => one
  | half, half => half
  | half, zero => half
  | zero, half => half
  | zero, zero => zero

def imp : TruthVal → TruthVal → TruthVal
  | zero, _ => one
  | half, zero => zero
  | half, half => one
  | half, one => one
  | one, b => b

end TruthVal

/-- Operational semantic formulas. -/
inductive SemanticFormula where
  | atom (id : Nat) : SemanticFormula
  | notF (f : SemanticFormula) : SemanticFormula
  | andF (f1 f2 : SemanticFormula) : SemanticFormula
  | orF (f1 f2 : SemanticFormula) : SemanticFormula
  | impliesF (f1 f2 : SemanticFormula) : SemanticFormula
  | groundedClaim (form : Nat) (args : List Nat) : SemanticFormula
  deriving DecidableEq, Repr

/-- Ground evaluation: determines whether a formula holds against substrate carrier state. -/
def evalGround (s : SubstrateState) : SemanticFormula → Bool
  | .atom id => id < s.data
  | .notF f => !evalGround s f
  | .andF f1 f2 => evalGround s f1 && evalGround s f2
  | .orF f1 f2 => evalGround s f1 || evalGround s f2
  | .impliesF f1 f2 => (!evalGround s f1) || evalGround s f2
  | .groundedClaim form args =>
      (form, args) ∈ s.insts

/-- Panel quorum check: the panel has at least three observers.
    Renamed 2026-09-23 from `panelConsensusBool`, which took a formula argument it never read.
    `Observer` carries no vote, so this model cannot express agreement on a formula; it checks
    panel size only. -/
def panelQuorumBool (panel : ObserverPanel) : Bool :=
  panel.observers.length ≥ 3

/-- Grounding Firewall evaluation result. -/
inductive FirewallResult where
  | certified : FirewallResult
  | panelIllusion (receiptDigest : Nat) : FirewallResult
  deriving DecidableEq, Repr

/-- Grounding Firewall (model): returns `panelIllusion` when a quorum-sized panel is present and
    ground evaluation refutes the formula. It does not read any observer's opinion of the
    formula; the digest `0xDEADBEEF` is a constant placeholder, not a hash. -/
def checkGroundingFirewall
    (s : SubstrateState) (panel : ObserverPanel) (formula : SemanticFormula) : FirewallResult :=
  let quorum := panelQuorumBool panel
  let grounded := evalGround s formula
  if quorum && !grounded then
    FirewallResult.panelIllusion 0xDEADBEEF
  else
    FirewallResult.certified

/-- Grounding receipt recording Stage 3 evaluation. `panelQuorum` records the size check only. -/
structure GroundingReceipt where
  evaluatedCount : Nat
  panelQuorum : Bool
  firewallPassed : Bool
  deriving DecidableEq, Repr

-- ============================================================================
-- 4. Operational Solver Adapter & Exact Farkas Duality (Stage 4)
-- ============================================================================

/-- Exact linear constraint over non-negative integer (`Nat`) variables:
    `sum (coeffs_i * x_i) ≤ rhs` when `isLe = true`, and `sum (coeffs_i * x_i) ≥ rhs` when
    `isLe = false`. -/
structure LinearConstraint where
  coeffs : List Nat
  rhs : Nat
  isLe : Bool
  deriving DecidableEq, Repr

/-- Exact solver certificate and duality verdict. -/
inductive SolverVerdict where
  | primalFeasible (witness : List Nat) (receipt : String) : SolverVerdict
  | dualInfeasible (multipliers : List Nat) (receipt : String) : SolverVerdict
  | solverRefusal (reason : String) : SolverVerdict
  deriving DecidableEq, Repr

/-- Dot product of a coefficient list with a witness; missing witness entries count as zero. -/
def dot : List Nat → List Nat → Nat
  | c :: cs, x :: xs => c * x + dot cs xs
  | _, _ => 0

/-- Whether a `Nat` witness satisfies one constraint, reading `isLe`. -/
def satisfiesBool (w : List Nat) (c : LinearConstraint) : Bool :=
  if c.isLe then decide (dot c.coeffs w ≤ c.rhs) else decide (c.rhs ≤ dot c.coeffs w)

/-- Whether a `Nat` witness satisfies every constraint. -/
def satisfiesAllBool (w : List Nat) (cs : List LinearConstraint) : Bool :=
  cs.all (satisfiesBool w)

/-- Candidate witness for one `≥` row: the value `rhs` on its first nonzero coefficient. -/
def geCandidate : List Nat → Nat → List Nat
  | [], _ => []
  | c :: cs, r => if c == 0 then 0 :: geCandidate cs r else [r]

/-- Finitely many candidate witnesses: the zero vector, and one candidate per `≥` row. -/
def candidateWitnesses (cs : List LinearConstraint) : List (List Nat) :=
  [] :: (cs.filter (fun c => !c.isLe)).map (fun c => geCandidate c.coeffs c.rhs)

/-- A `≥` row whose coefficients are all zero and whose right-hand side is positive. -/
def zeroRowContradiction (c : LinearConstraint) : Bool :=
  !c.isLe && decide (0 < c.rhs) && c.coeffs.all (fun a => a == 0)

/-- Exact solver linear feasibility check (repaired 2026-09-23).

    The earlier version never read `isLe` and reported `primalFeasible []` for every system
    (for example `0·x ≥ 5`, which has no solution). This version reports:
    - `primalFeasible w` only for a candidate `w` it has checked against every constraint
      (`solve_primal_sound`);
    - `dualInfeasible` only when some `≥` row has all-zero coefficients and positive right-hand
      side, which no `Nat` witness satisfies (`solve_dual_sound`); the certificate is that row
      with weight 1, not a general Farkas certificate;
    - `solverRefusal "SOLVER_UNDECIDED"` for every other system. It is not a complete decision
      procedure for integer or rational feasibility. -/
def solveLinearFeasibility
    (constraints : List LinearConstraint) (fuelLimit : Nat) : SolverVerdict :=
  if fuelLimit == 0 then
    SolverVerdict.solverRefusal "SOLVER_FUEL_EXHAUSTED"
  else
    match (candidateWitnesses constraints).find? (fun w => satisfiesAllBool w constraints) with
    | some w => SolverVerdict.primalFeasible w "PRIMAL_WITNESS_CHECKED"
    | none =>
        match constraints.find? zeroRowContradiction with
        | some _ => SolverVerdict.dualInfeasible [1] "ZERO_ROW_GE_POSITIVE_RHS"
        | none => SolverVerdict.solverRefusal "SOLVER_UNDECIDED"

/-- A reported primal witness satisfies every constraint. -/
theorem solve_primal_sound (cs : List LinearConstraint) (fuel : Nat) (w : List Nat) (r : String)
    (h : solveLinearFeasibility cs fuel = SolverVerdict.primalFeasible w r) :
    satisfiesAllBool w cs = true := by
  unfold solveLinearFeasibility at h
  split at h
  · contradiction
  · split at h
    · rename_i w' hfind
      injection h with hw _
      subst hw
      have hp := List.find?_some hfind
      exact hp
    · split at h <;> contradiction

/-- A dot product against all-zero coefficients is zero. -/
theorem dot_zero_coeffs (cs w : List Nat) (h : ∀ a ∈ cs, a = 0) : dot cs w = 0 := by
  induction cs generalizing w with
  | nil => cases w <;> rfl
  | cons c cs ih =>
      cases w with
      | nil => rfl
      | cons x xs =>
          have hc : c = 0 := h c (List.Mem.head cs)
          have hrest : ∀ a ∈ cs, a = 0 := fun a ha => h a (List.Mem.tail c ha)
          show c * x + dot cs xs = 0
          rw [hc, ih xs hrest]
          omega

/-- A reported infeasibility is sound: no `Nat` witness satisfies every constraint. -/
theorem solve_dual_sound (cs : List LinearConstraint) (fuel : Nat) (m : List Nat) (r : String)
    (h : solveLinearFeasibility cs fuel = SolverVerdict.dualInfeasible m r) :
    ∀ w : List Nat, satisfiesAllBool w cs = false := by
  intro w
  unfold solveLinearFeasibility at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · split at h
      · rename_i c hfind
        have hmem : c ∈ cs := List.mem_of_find?_eq_some hfind
        have hz : zeroRowContradiction c = true := List.find?_some hfind
        simp only [zeroRowContradiction, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hz
        obtain ⟨⟨hle, hpos⟩, hzero⟩ := hz
        have hdot : dot c.coeffs w = 0 := dot_zero_coeffs c.coeffs w hzero
        have hsat : satisfiesBool w c = false := by
          simp only [satisfiesBool, hle, hdot]
          simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not]
          omega
        cases hall : satisfiesAllBool w cs with
        | false => rfl
        | true =>
            have := (List.all_eq_true.mp hall) c hmem
            rw [hsat] at this
            contradiction
      · contradiction

/-- Solver receipt recording Stage 4 linear feasibility and duality status. -/
structure SolverReceipt where
  problemType : String
  status : String
  certificateType : String
  constraintsChecked : Nat
  deriving DecidableEq, Repr

-- ============================================================================
-- 5. TMS Reasoning & AGM Belief Revision (Stage 5)
-- ============================================================================

/-- Belief hypothesis in justification DAG. -/
structure Hypothesis where
  id : Nat
  entrenchment : Nat
  isFirmAxiom : Bool
  deriving DecidableEq, Repr

/-- Belief DAG structure carrying firm axioms and speculative hypotheses. -/
structure BeliefDAG where
  hypotheses : List Hypothesis
  activeHypotheses : List Nat
  deriving DecidableEq, Repr

/-- Retraction choice for one conflict set: the first non-firm hypothesis (in `dag.hypotheses`
    order) whose id lies in `conflictSet`, or nothing. For a single conflict set this is a hitting
    set of size at most one; no minimality over several conflict sets and no entrenchment order is
    computed. The name is kept for citation stability. -/
def minimalHittingSetRetract (dag : BeliefDAG) (conflictSet : List Nat) : List Nat :=
  let candidates := dag.hypotheses.filter (fun h => h.id ∈ conflictSet && !h.isFirmAxiom)
  match candidates with
  | [] => []
  | h :: _ => [h.id]

/-- Retraction step: deactivates the retracted hypothesis. It never retracts a firm axiom
    (`tms_retract_preserves_axioms`). It is not an AGM revision operator; no AGM postulate is
    proved about it. -/
def tmsRevise (dag : BeliefDAG) (conflictSet : List Nat) : BeliefDAG :=
  let retracted := minimalHittingSetRetract dag conflictSet
  { dag with activeHypotheses := dag.activeHypotheses.filter (fun id => !retracted.contains id) }

/-- Belief revision receipt recording Stage 5 contradiction resolution. -/
structure RevisionReceipt where
  contradictionsDetected : Nat
  retractedHypothesesCount : Nat
  axiomsPreserved : Bool
  deriving DecidableEq, Repr

-- ============================================================================
-- 6. Bounded Operational Agency & Viability Envelopes (Stage 6)
-- ============================================================================

/-- Discrete viability envelope defining hard resource ceilings. -/
structure ViabilityEnvelope where
  minData : Nat := 1
  maxData : Nat := 100
  minForms : Nat := 1
  maxForms : Nat := 50
  maxArity : Nat := 10
  maxInsts : Nat := 200
  maxTape : Nat := 1000
  deriving DecidableEq, Repr

/-- Decidable viability check for substrate carrier state. -/
def isViableBool (env : ViabilityEnvelope) (s : SubstrateState) : Bool :=
  s.data ≥ env.minData &&
  s.data ≤ env.maxData &&
  s.forms.length ≥ env.minForms &&
  s.forms.length ≤ env.maxForms &&
  s.forms.all (fun arity => arity ≤ env.maxArity) &&
  s.insts.length ≤ env.maxInsts &&
  s.tape.length ≤ env.maxTape

/-- Viability proposition. -/
def isViable (env : ViabilityEnvelope) (s : SubstrateState) : Prop :=
  isViableBool env s = true

instance (env : ViabilityEnvelope) (s : SubstrateState) : Decidable (isViable env s) :=
  inferInstanceAs (Decidable (isViableBool env s = true))

/-- Well-formed operational interventions admissible on the carrier substrate. -/
inductive PipelineAction where
  | stepSubstrate (op : Nat) : PipelineAction
  | admitInst (form : Nat) (args : List Nat) : PipelineAction
  | emitDatum : PipelineAction
  | noop : PipelineAction
  deriving DecidableEq, Repr

/-- Exact operational fuel cost for pipeline action. -/
def actionFuelCost : PipelineAction → Nat
  | .stepSubstrate _ => 1
  | .admitInst _ _ => 1
  | .emitDatum => 1
  | .noop => 1

/-- Model of a license: two strings and the action it names. It carries no signature, nonce,
    evaluation digest or pre-state binding, and any caller can construct one;
    `runVerticalPipeline` checks only that `authorizedAction` equals the submitted action.
    It is not an authorization. The program's authorization contract is GAP-007's
    `BridgeLicense` (HMAC over granter, evaluation digest, scope and nonce; single use;
    registered granter). -/
structure PipelineLicense where
  granter : String
  scope : String
  authorizedAction : PipelineAction
  deriving DecidableEq, Repr

/-- Counterfactual projection: ephemerally simulates causal action consequence without committing mutation. -/
def projectAction (s : SubstrateState) : PipelineAction → SubstrateState
  | .stepSubstrate op =>
      { s with clock := s.clock + 1, active := op }
  | .admitInst form args =>
      if (form, args) ∈ s.insts then s
      else { s with insts := s.insts ++ [(form, args)], clock := s.clock + 1 }
  | .emitDatum =>
      { s with data := s.data + 1, clock := s.clock + 1 }
  | .noop => s

/-- Counterfactual projection clock monotonicity: the clock never decreases. -/
theorem projectAction_clock_ge (s : SubstrateState) (a : PipelineAction) :
    s.clock ≤ (projectAction s a).clock := by
  cases a with
  | stepSubstrate op => dsimp [projectAction]; omega
  | admitInst form args =>
      dsimp [projectAction]
      split
      · omega
      · change s.clock ≤ s.clock + 1
        omega
  | emitDatum => dsimp [projectAction]; omega
  | noop => dsimp [projectAction]; omega

/-- Agency execution receipt recording Stage 6 action commitment. -/
structure AgencyReceipt where
  candidateCount : Nat
  viabilityPassed : Bool
  selectedAction : PipelineAction
  utilityScore : Nat
  deriving DecidableEq, Repr

-- ============================================================================
-- 7. End-to-End Vertical Pipeline & Grand Receipts
-- ============================================================================

/-- Pipeline configuration parameterizing all six execution stages. -/
structure PipelineConfig where
  fuelBudget : Nat := 100
  envelope : ViabilityEnvelope := {}
  panel : ObserverPanel := { observers := [⟨1, 1⟩, ⟨2, 2⟩, ⟨3, 3⟩] }
  targetFormula : SemanticFormula := .atom 0
  constraints : List LinearConstraint := []
  beliefDAG : BeliefDAG := { hypotheses := [], activeHypotheses := [] }
  deriving DecidableEq, Repr

/-- Grand receipt collecting certifiable sub-receipts from all six stages. -/
structure GrandReceipt where
  r1 : SubstrateReceipt
  r2 : MeasurementReceipt
  r3 : GroundingReceipt
  r4 : SolverReceipt
  r5 : RevisionReceipt
  r6 : AgencyReceipt
  deriving DecidableEq, Repr

/-- Pipeline execution stage identifier. -/
inductive StageId where
  | substrateStage : StageId
  | measurementStage : StageId
  | groundingStage : StageId
  | solverStage : StageId
  | revisionStage : StageId
  | agencyStage : StageId
  deriving DecidableEq, Repr

/-- Typed operational refusal reasons. -/
inductive RefusalReason where
  | fuelExhausted : RefusalReason
  | protectionViolation : RefusalReason
  | nonSignalingViolation : RefusalReason
  | panelIllusionDetected : RefusalReason
  | solverDualInfeasible : RefusalReason
  | foundationalInconsistency : RefusalReason
  | viabilityBoundaryExceeded : RefusalReason
  | unauthorizedAction : RefusalReason
  deriving DecidableEq, Repr

/-- Grand pipeline result: either admitted mutation with certified receipts, or state refusal. -/
inductive PipelineResult where
  | success (postState : SubstrateState) (certs : GrandReceipt) : PipelineResult
  | refusal (retainedState : SubstrateState) (stage : StageId) (reason : RefusalReason) : PipelineResult
  deriving DecidableEq, Repr

/-- State projection of a pipeline result. -/
def PipelineResult.state : PipelineResult → SubstrateState
  | .success s' _ => s'
  | .refusal s_ret _ _ => s_ret

/-- Receipt-field predicate. Only `certs.r1.clock ≤ s'.clock` relates a receipt to a state.
    `r2.nonSignalingTVDNum`, `r3.firewallPassed`, `r5.axiomsPreserved` and `r6.viabilityPassed`
    are constants assigned by `runVerticalPipeline` on its success branch, and `r4.status` is the
    constant assigned on the checked-feasible branch; this predicate re-reads them. It is not an
    inter-stage validity check. -/
def verifyReceiptChain (certs : GrandReceipt) (s s' : SubstrateState) : Prop :=
  certs.r1.clock ≤ s'.clock ∧
  certs.r2.nonSignalingTVDNum = 0 ∧
  certs.r3.firewallPassed = true ∧
  certs.r4.status = "FEASIBLE" ∧
  certs.r5.axiomsPreserved = true ∧
  certs.r6.viabilityPassed = true

/-- Run the simplified six-stage model. What each stage computes, and what it only declares:
    Stage 1: checks fuel and well-formedness (computed).
    Stage 2: no measurement is performed; `observerCount` is computed, the other receipt fields
             are declared constants.
    Stage 3: quorum-and-ground firewall (computed; see `checkGroundingFirewall`); the receipt's
             `evaluatedCount` and `firewallPassed` are constants on the branch that passed.
    Stage 4: checked-witness solver (computed; see `solveLinearFeasibility`).
    Stage 5: no revision is performed and no conflict is detected; the receipt's fields are
             declared constants.
    Stage 6: checks the license's action, then well-formedness and viability of the projected
             state (computed); `candidateCount` and `utilityScore` are declared constants.
    This is a model with declared-constant receipts. It does not verify `code/pipeline.py`. -/
def runVerticalPipeline
    (cfg : PipelineConfig) (s : SubstrateState)
    (a : PipelineAction) (lic : Option PipelineLicense) : PipelineResult :=
  -- Stage 1: Substrate validation
  if s.fuel < actionFuelCost a then
    PipelineResult.refusal s StageId.substrateStage RefusalReason.fuelExhausted
  else if !isWellFormedSubstrateBool s then
    PipelineResult.refusal s StageId.substrateStage RefusalReason.protectionViolation
  else
    let r1 : SubstrateReceipt := {
      terminal := "FINITARY_SUBSTRATE_INTERNAL",
      clock := s.clock,
      fuelRemaining := s.fuel - actionFuelCost a,
      activeDatum := s.active
    }
    -- Stage 2: no measurement is modelled; all fields but observerCount are declared constants.
    let r2 : MeasurementReceipt := {
      observerCount := cfg.panel.observers.length,
      nonSignalingTVDNum := 0,
      commutationVerified := true,
      gluingConsistent := true
    }
    -- Stage 3: Grounding & Firewall
    match checkGroundingFirewall s cfg.panel cfg.targetFormula with
    | .panelIllusion _ =>
        PipelineResult.refusal s StageId.groundingStage RefusalReason.panelIllusionDetected
    | .certified =>
        let r3 : GroundingReceipt := {
          evaluatedCount := 1,
          panelQuorum := panelQuorumBool cfg.panel,
          firewallPassed := true
        }
        -- Stage 4: Solver feasibility
        match solveLinearFeasibility cfg.constraints s.fuel with
        | .dualInfeasible _ _ =>
            PipelineResult.refusal s StageId.solverStage RefusalReason.solverDualInfeasible
        | .solverRefusal _ =>
            PipelineResult.refusal s StageId.solverStage RefusalReason.fuelExhausted
        | .primalFeasible _ _ =>
            let r4 : SolverReceipt := {
              problemType := "LINEAR_FEASIBILITY",
              status := "FEASIBLE",
              certificateType := "PrimalReceipt",
              constraintsChecked := cfg.constraints.length
            }
            -- Stage 5: no revision is modelled. (Until 2026-09-23 this line called
            -- `tmsRevise cfg.beliefDAG []` and discarded the result.) Declared constants:
            let r5 : RevisionReceipt := {
              contradictionsDetected := 0,
              retractedHypothesesCount := 0,
              axiomsPreserved := true
            }
            -- Stage 6: Agency evaluation and licensing
            match lic with
            | none =>
                PipelineResult.refusal s StageId.agencyStage RefusalReason.unauthorizedAction
            | some l =>
                if l.authorizedAction ≠ a then
                  PipelineResult.refusal s StageId.agencyStage RefusalReason.unauthorizedAction
                else
                  let candidateState := projectAction s a
                  if !isWellFormedSubstrateBool candidateState then
                    PipelineResult.refusal s StageId.agencyStage RefusalReason.protectionViolation
                  else if !isViableBool cfg.envelope candidateState then
                    PipelineResult.refusal s StageId.agencyStage RefusalReason.viabilityBoundaryExceeded
                  else
                    let postState := { candidateState with fuel := s.fuel - actionFuelCost a }
                    -- candidateCount and utilityScore are declared constants, not computed.
                    let r6 : AgencyReceipt := {
                      candidateCount := 1,
                      viabilityPassed := true,
                      selectedAction := a,
                      utilityScore := 100
                    }
                    let grand : GrandReceipt := {
                      r1 := r1, r2 := r2, r3 := r3, r4 := r4, r5 := r5, r6 := r6
                    }
                    PipelineResult.success postState grand

-- ============================================================================
-- 8. Core Pipeline Theorems
-- ============================================================================

/-- Theorem 1a (end_to_end_commutation):
    `readout2` (writes field `r2` from `l2`) commutes with `stepL1` (writes `l1` and `clock`).
    The two updates touch disjoint record fields, so this holds by `rfl`. The name is kept for
    citation stability; it is not an end-to-end pipeline commutation result. -/
theorem end_to_end_commutation (probe : Nat → Nat) (f : Nat → Nat) (s : SubstrateState) :
    readout2 probe (stepL1 f s) = stepL1 f (readout2 probe s) := by
  rfl

/-- Theorem 1b (readout1_stepL2_commutation):
    Observer 1 readout commutes with process steps at Locus 2. -/
theorem readout1_stepL2_commutation (probe : Nat → Nat) (g : Nat → Nat) (s : SubstrateState) :
    readout1 probe (stepL2 g s) = stepL2 g (readout1 probe s) := by
  rfl

/-- Theorem 1c (readout_stepM_commutation):
    Observer readouts commute with coupling channel transitions at M. -/
theorem readout_stepM_commutation (probe : Nat → Nat) (h : Nat → Nat) (s : SubstrateState) :
    readout2 probe (stepM h s) = stepM h (readout2 probe s) := by
  rfl

/-- Replay of sequential process steps at Locus 1. -/
def replayL1 : List (Nat → Nat) → SubstrateState → SubstrateState
  | [], s => s
  | f :: fs, s => replayL1 fs (stepL1 f s)

/-- Theorem 1d (readout_replay_commutation):
    Observer readout commutes with sequential replays of autonomous steps on disjoint loci. -/
theorem readout_replay_commutation (probe : Nat → Nat) (fs : List (Nat → Nat)) (s : SubstrateState) :
    readout2 probe (replayL1 fs s) = replayL1 fs (readout2 probe s) := by
  induction fs generalizing s with
  | nil => rfl
  | cons f fs ih =>
    dsimp [replayL1]
    have h_comm : readout2 probe (stepL1 f s) = stepL1 f (readout2 probe s) := rfl
    rw [← h_comm]
    exact ih (stepL1 f s)

/-- Theorem 1e (codec_roundtrip_identity):
    `encodeSignature` and `decodeSignature` are both the identity function in this model, so the
    round trip is the identity by `rfl`. No codec is modelled. -/
def encodeSignature (s : SubstrateState) : SubstrateState := s
def decodeSignature (s : SubstrateState) : SubstrateState := s

theorem codec_roundtrip_identity (s : SubstrateState) :
    decodeSignature (encodeSignature s) = s := by
  rfl

/-- Theorem 2 (spacelike_non_signaling_preservation):
    `stepL1` does not write field `l2`, so Observer 2's readout of `l2` is unchanged (by `rfl`).
    This is disjointness of record fields, not a probabilistic non-signaling theorem. -/
theorem spacelike_non_signaling_preservation (f : Nat → Nat) (s : SubstrateState) :
    marginalReadout ⟨2, 2⟩ (stepL1 f s) = marginalReadout ⟨2, 2⟩ s := by
  rfl

/-- Theorem 2b (tvd_non_signaling_exact_zero):
    Total Variation Distance between Observer 2 marginal readouts under Locus 1 steps
    evaluates to exact rational zero (0 / 1 in Q). -/
theorem tvd_non_signaling_exact_zero (f : Nat → Nat) (s : SubstrateState) :
    (tvdMarginalReadout ⟨2, 2⟩ (stepL1 f s) s).num = 0 := by
  dsimp [tvdMarginalReadout]
  have h_eq := spacelike_non_signaling_preservation f s
  have h_beq : (marginalReadout ⟨2, 2⟩ (stepL1 f s) == marginalReadout ⟨2, 2⟩ s) = true := by
    rw [beq_iff_eq]
    exact h_eq
  rw [h_beq]
  rfl

/-- Theorem 3 (refusal_pipeline_preservation):
    When the vertical integration pipeline halts in operational refusal,
    the retained state is strictly identical to the pre-transition state (s_ret = s). -/
theorem refusal_pipeline_preservation
    (cfg : PipelineConfig) (s : SubstrateState) (a : PipelineAction) (lic : Option PipelineLicense)
    (s_ret : SubstrateState) (stage : StageId) (reason : RefusalReason)
    (h_ref : runVerticalPipeline cfg s a lic = PipelineResult.refusal s_ret stage reason) :
    s_ret = s := by
  dsimp [runVerticalPipeline] at h_ref
  split at h_ref
  · injection h_ref with h_s _ _
    exact h_s.symm
  · split at h_ref
    · injection h_ref with h_s _ _
      exact h_s.symm
    · split at h_ref
      · injection h_ref with h_s _ _
        exact h_s.symm
      · split at h_ref
        · injection h_ref with h_s _ _
          exact h_s.symm
        · injection h_ref with h_s _ _
          exact h_s.symm
        · cases lic with
          | none =>
              injection h_ref with h_s _ _
              exact h_s.symm
          | some l =>
              dsimp at h_ref
              split at h_ref
              · injection h_ref with h_s _ _
                exact h_s.symm
              · split at h_ref
                · injection h_ref with h_s _ _
                  exact h_s.symm
                · split at h_ref
                  · injection h_ref with h_s _ _
                    exact h_s.symm
                  · contradiction

/-- Accessor identity: the state projection of any refusal result is the initial state. -/
theorem pipeline_result_state_on_refusal
    (cfg : PipelineConfig) (s : SubstrateState) (a : PipelineAction) (lic : Option PipelineLicense)
    (s_ret : SubstrateState) (stage : StageId) (reason : RefusalReason)
    (h_ref : runVerticalPipeline cfg s a lic = PipelineResult.refusal s_ret stage reason) :
    (runVerticalPipeline cfg s a lic).state = s := by
  rw [h_ref]
  dsimp [PipelineResult.state]
  exact refusal_pipeline_preservation cfg s a lic s_ret stage reason h_ref

/-- Theorem 4 (pipeline_preservation):
    Sequential 6-stage vertical integration pipeline invariant preservation:
    an admitted transition preserves substrate well-formedness and emits a verified receipt chain,
    while a refusal preserves the carrier state strictly unmutated. -/
theorem pipeline_preservation
    (cfg : PipelineConfig) (s : SubstrateState) (a : PipelineAction) (lic : Option PipelineLicense)
    (h_wf : isWellFormedSubstrate s) :
    match runVerticalPipeline cfg s a lic with
    | .success s' certs => isWellFormedSubstrate s' ∧ verifyReceiptChain certs s s'
    | .refusal s_ret _ _ => s_ret = s := by
  cases h_res : runVerticalPipeline cfg s a lic with
  | refusal s_ret stage reason =>
      exact refusal_pipeline_preservation cfg s a lic s_ret stage reason h_res
  | success s' certs =>
      dsimp [runVerticalPipeline] at h_res
      split at h_res
      · contradiction
      · split at h_res
        · contradiction
        · split at h_res
          · contradiction
          · split at h_res
            · contradiction
            · contradiction
            · cases lic with
              | none => contradiction
              | some l =>
                  dsimp at h_res
                  split at h_res
                  · contradiction
                  · split at h_res
                    · contradiction
                    · split at h_res
                      · contradiction
                      · injection h_res with h_s' h_certs
                        rename_i h_fuel h_wf1 _ _ _ _ _ h_wf_cand h_viab_cand
                        rw [← h_certs]
                        dsimp [verifyReceiptChain]
                        have h_wf_cand_true : isWellFormedSubstrateBool (projectAction s a) = true := by
                          cases hb : isWellFormedSubstrateBool (projectAction s a) with
                          | false =>
                              exfalso
                              have h_b_true : (!false) = true := rfl
                              rw [hb] at h_wf_cand
                              exact h_wf_cand h_b_true
                          | true => rfl
                        have h_wf_post : isWellFormedSubstrate s' := by
                          dsimp [isWellFormedSubstrate]
                          rw [← h_s']
                          dsimp [isWellFormedSubstrateBool]
                          dsimp [isWellFormedSubstrateBool] at h_wf_cand_true
                          exact h_wf_cand_true
                        refine ⟨h_wf_post, ?_⟩
                        have h_clk : s.clock ≤ s'.clock := by
                          have h_eq_clk : s'.clock = (projectAction s a).clock := by
                            rw [← h_s']
                          rw [h_eq_clk]
                          exact projectAction_clock_ge s a
                        exact ⟨h_clk, rfl, rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- 9. Companion Theorems & Metatheoretic Bridges
-- ============================================================================

/-- Firewall (model): if the panel meets the quorum and ground evaluation refutes the formula,
    the firewall returns `panelIllusion`. The hypothesis is panel size, not agreement on the
    formula (renamed from `h_consensus` on 2026-09-23). -/
theorem grounding_firewall_soundness
    (s : SubstrateState) (panel : ObserverPanel) (formula : SemanticFormula)
    (h_quorum : panelQuorumBool panel = true)
    (h_ground_refuted : evalGround s formula = false) :
    checkGroundingFirewall s panel formula = FirewallResult.panelIllusion 0xDEADBEEF := by
  dsimp [checkGroundingFirewall]
  rw [h_quorum, h_ground_refuted]
  rfl

/-- Zero-row arithmetic: for a natural number `rhs > 0`, `0 ≥ rhs` is false. This is the
    arithmetic behind a `≥` row with all-zero coefficients and positive right-hand side (the
    right-hand side is a `Nat`, so it is never negative). It is not Farkas' lemma; the solver's
    infeasibility soundness is `solve_dual_sound`. -/
theorem farkas_duality_soundness (rhs : Nat) (h_pos : 0 < rhs) :
    ¬ (0 ≥ rhs) := by
  omega

/-- TMS minimal hitting set retraction preserves firm axioms:
    No firm axiom is ever selected for retraction. -/
theorem tms_retract_preserves_axioms (dag : BeliefDAG) (conflict : List Nat) (hId : Nat)
    (h_in_ret : hId ∈ minimalHittingSetRetract dag conflict) :
    ∃ h ∈ dag.hypotheses, h.id = hId ∧ h.isFirmAxiom = false := by
  dsimp [minimalHittingSetRetract] at h_in_ret
  generalize hc : dag.hypotheses.filter (fun h => decide (h.id ∈ conflict) && !h.isFirmAxiom) = cands at h_in_ret
  cases cands with
  | nil =>
      dsimp at h_in_ret
      cases h_in_ret
  | cons h rest =>
      dsimp at h_in_ret
      cases h_in_ret with
      | head =>
          have h_mem : h ∈ dag.hypotheses.filter (fun h => decide (h.id ∈ conflict) && !h.isFirmAxiom) := by
            rw [hc]
            exact List.Mem.head rest
          rw [List.mem_filter] at h_mem
          refine ⟨h, h_mem.1, rfl, ?_⟩
          have h_and := h_mem.2
          rw [Bool.and_eq_true] at h_and
          have h_not_firm := h_and.2
          cases h_firm : h.isFirmAxiom with
          | false => rfl
          | true =>
              rw [h_firm] at h_not_firm
              contradiction
      | tail _ h_tail =>
          cases h_tail

/-- `isViable` is defined as `isViableBool _ _ = true`, so this holds by definition. -/
theorem agency_viability_preservation (env : ViabilityEnvelope) (s : SubstrateState)
    (h_v : isViableBool env s = true) :
    isViable env s :=
  h_v

/-- `readout1` and `readout2` write disjoint fields (`r1`, `r2`), so they commute by `rfl`. -/
theorem readout1_readout2_comm (p1 p2 : Nat → Nat) (s : SubstrateState) :
    readout1 p1 (readout2 p2 s) = readout2 p2 (readout1 p1 s) := by
  rfl

end X310VerticalIntegration
