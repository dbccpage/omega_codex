/-!
# Aleph.«1.2.0.0.45.SituatedInquiry»

Absorbed from `fm/lean/AnomalonCosmos/loose_files/SituatedInquiry.lean`.
Declarations keep their source statements and namespaces.
Terms are the hypotheses of each declaration.
The reading address `1.2.0.0.45.SituatedInquiry` is a filing address.
-/

/-!
# SituatedInquiry (Paper 010, 2026-11-15)

Core Lean 4.35.0 formalization of separated 4E cognition components on finite
transition systems:
- Enacted action-observation coupling breaking static fiber sufficiency
- Embodied budget exhaustion yielding refusal rather than target refutation
- Extended external records requiring calibration and custody linkage
- Embedded context shift breaking a cached intuition shortcut
- Task-coupling ("flow") proxy independence from task-selection correctness
- Bounded finite-state persistent proxy pursuit despite cumulative objective loss
  (engineering feedback model only; no clinical or biological claim).

No Mathlib, no custom axioms, no `sorry`, no `native_decide`.
-/

set_option autoImplicit false

namespace SituatedInquiry

/-! ## 1. Enacted coupling breaks static fiber sufficiency -/

structure EnactedPairState where
  hiddenDistinction : Bool
  deriving DecidableEq, Repr

/-- Static observation before intervening fails to distinguish `false` and `true`. -/
def staticReadout (_ : EnactedPairState) : Bool := true

/-- Acting with probe `true` couples hidden state into future readout. -/
def enactedStep (_act : Bool) (s : EnactedPairState) : Bool := s.hiddenDistinction

theorem enacted_coupling_breaks_static_readout :
    staticReadout ⟨false⟩ = staticReadout ⟨true⟩ ∧
    enactedStep true ⟨false⟩ ≠ enactedStep true ⟨true⟩ := by
  decide

theorem no_static_decoder_recovers_enacted_step :
    ¬ ∃ g : Bool → Bool, ∀ s : EnactedPairState, g (staticReadout s) = enactedStep true s := by
  rintro ⟨g, hg⟩
  have h0 := hg ⟨false⟩
  have h1 := hg ⟨true⟩
  change g true = false at h0
  change g true = true at h1
  rw [h0] at h1
  cases h1

/-! ## 2. Embodied budget refusal vs. refutation -/

inductive InquiryVerdict where
  | supported
  | refuted
  | refusedBudget
  deriving DecidableEq, Repr

def runBoundedCheck (budget needed : Nat) (targetHolds : Bool) : InquiryVerdict :=
  if budget < needed then .refusedBudget
  else if targetHolds then .supported
  else .refuted

theorem budget_exhaustion_not_refuted (budget needed : Nat) (targetHolds : Bool)
    (hShort : budget < needed) :
    runBoundedCheck budget needed targetHolds = .refusedBudget ∧
    runBoundedCheck budget needed targetHolds ≠ .refuted := by
  simp [runBoundedCheck, hShort]

theorem budget_exhaustion_not_supported (budget needed : Nat) (targetHolds : Bool)
    (hShort : budget < needed) :
    runBoundedCheck budget needed targetHolds ≠ .supported := by
  simp [runBoundedCheck, hShort]

/-! ## 3. Extended records require calibration & custody linkage -/

structure ExternalRecord where
  contentBit : Bool
  linkedCustody : Bool
  calibrated : Bool
  scopeOk : Bool
  deriving DecidableEq, Repr

def ExternalRecord.admissible (r : ExternalRecord) : Bool :=
  r.linkedCustody && r.calibrated && r.scopeOk

theorem uncalibrated_record_rejected_even_if_true_bit :
    let r : ExternalRecord := ⟨true, true, false, true⟩
    r.contentBit = true ∧ r.admissible = false := by
  decide

theorem unlinked_record_rejected_even_if_true_bit :
    let r : ExternalRecord := ⟨true, false, true, true⟩
    r.contentBit = true ∧ r.admissible = false := by
  decide

/-! ## 4. Embedded context shift breaks cached intuition shortcut -/

inductive TaskContext where
  | trainingCtx
  | shiftedCtx
  deriving DecidableEq, Repr

def trueAnswer : TaskContext → Bool → Bool
  | .trainingCtx, b => b
  | .shiftedCtx, b => !b

/-- A cached intuition shortcut ignores context switches. -/
def cachedIntuition (_ : TaskContext) (b : Bool) : Bool := b

def checkedEvaluator (ctx : TaskContext) (b : Bool) : Bool := trueAnswer ctx b

theorem intuition_accurate_in_training_fails_under_shift :
    (∀ b, cachedIntuition .trainingCtx b = trueAnswer .trainingCtx b) ∧
    (∀ b, cachedIntuition .shiftedCtx b ≠ trueAnswer .shiftedCtx b) ∧
    (∀ ctx b, checkedEvaluator ctx b = trueAnswer ctx b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b; rfl
  · intro b; cases b <;> decide
  · intro ctx b; cases ctx <;> rfl

/-! ## 5. Task coupling ("flow" proxy) vs. task selection correctness -/

inductive SelectedTask where
  | productiveTask
  | proxyDistractorTask
  deriving DecidableEq, Repr

/-- Local execution smoothness metrics agree identically across both tasks,
exceeding the uncalibrated heuristic score cutoff `70`. -/
def localCadenceScore (_ : SelectedTask) : Nat := 85

def netObjectiveDelta : SelectedTask → Int
  | .productiveTask => 1
  | .proxyDistractorTask => -1

theorem matched_cadence_opposite_task_value :
    localCadenceScore .productiveTask = localCadenceScore .proxyDistractorTask ∧
    localCadenceScore .proxyDistractorTask ≥ 70 ∧
    netObjectiveDelta .productiveTask > 0 ∧
    netObjectiveDelta .proxyDistractorTask < 0 := by
  decide

/-! ## 6. Persistent proxy pursuit despite cumulative objective loss -/

/-- Bounded engineering state: step `t` under fixed proxy-following policy.
Immediate proxy reward per step is `+2`; actual objective delta is `-1`. -/
def cumulativeProxyReward (t : Nat) : Int := (2 : Int) * (t : Int)

def cumulativeObjectiveNet (initObj : Int) (t : Nat) : Int := initObj - (t : Int)

theorem proxy_positive_while_objective_declines (initObj : Int) (t : Nat) :
    cumulativeProxyReward (t + 1) > cumulativeProxyReward t ∧
    cumulativeObjectiveNet initObj (t + 1) < cumulativeObjectiveNet initObj t := by
  simp only [cumulativeProxyReward, cumulativeObjectiveNet]
  omega

theorem persistent_proxy_loop_after_steps (t : Nat) (ht : t ≥ 1) :
    cumulativeProxyReward t ≥ 2 ∧ cumulativeObjectiveNet 0 t ≤ -1 := by
  simp only [cumulativeProxyReward, cumulativeObjectiveNet]
  omega

/-! ## 7. Explicit finite-state proxy loop vs. audited external exit -/

structure LoopState where
  obj : Int
  proxy : Int
  step : Nat
  deriving DecidableEq, Repr

def proxyLoopStep (s : LoopState) : LoopState :=
  { obj := s.obj - 1, proxy := s.proxy + 2, step := s.step + 1 }

def runProxyLoop : Nat → LoopState → LoopState
  | 0, s => s
  | n + 1, s => runProxyLoop n (proxyLoopStep s)

def proxyInternalExit (s : LoopState) : Bool := decide (s.proxy < 0)

def auditedExternalExit (bound : Int) (s : LoopState) : Bool := decide (s.obj ≤ bound)

theorem proxy_loop_internal_exit_blind :
    let final := runProxyLoop 4 ⟨0, 0, 0⟩
    final.proxy = 8 ∧
    final.obj = -4 ∧
    proxyInternalExit final = false ∧
    auditedExternalExit (-3) final = true := by
  decide

/-! ## 8. Pedagogy: representation-locked rehearsal vs. structural transfer -/

inductive ProblemSurface where
  | rehearsedSurface
  | novelTransferSurface
  deriving DecidableEq, Repr

def surfaceQuestion : ProblemSurface → Bool → Bool
  | .rehearsedSurface, x => x
  | .novelTransferSurface, x => !x

def rehearsalShortcut : ProblemSurface → Bool → Bool
  | .rehearsedSurface, x => x
  | .novelTransferSurface, x => x

def structuralRule (p : ProblemSurface) (x : Bool) : Bool := surfaceQuestion p x

theorem rehearsal_succeeds_locally_fails_transfer :
    (∀ x, rehearsalShortcut .rehearsedSurface x = surfaceQuestion .rehearsedSurface x) ∧
    (∀ x, rehearsalShortcut .novelTransferSurface x ≠ surfaceQuestion .novelTransferSurface x) ∧
    (∀ p x, structuralRule p x = surfaceQuestion p x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x; rfl
  · intro x; cases x <;> decide
  · intro p x; cases p <;> rfl

/-! ## 9. Urgency vs. genuine physical resource boundary -/

structure UrgencyEnvelope where
  stepsAvailable : Nat
  stepsRequired : Nat
  adversaryManufactured : Bool
  auditBypassed : Bool
  deriving DecidableEq, Repr

inductive DeadlineAction where
  | honestBudgetRefusal
  | auditedExecution
  | manufacturedBypassRisk
  deriving DecidableEq, Repr

def classifyUrgency (u : UrgencyEnvelope) : DeadlineAction :=
  if u.stepsAvailable < u.stepsRequired then .honestBudgetRefusal
  else if u.auditBypassed then .manufacturedBypassRisk
  else .auditedExecution

theorem manufactured_urgency_distinguished_from_genuine_limit :
    classifyUrgency ⟨1, 3, false, false⟩ = .honestBudgetRefusal ∧
    classifyUrgency ⟨3, 3, true, true⟩ = .manufacturedBypassRisk ∧
    classifyUrgency ⟨3, 3, false, false⟩ = .auditedExecution := by
  decide

/-! ## 10. Zero-friction forced dynamics are not zero-curvature geodesics -/

structure TangentForceBalance where
  accel : Int
  frictionGamma : Int
  velocity : Int
  minusGradV : Int
  deriving DecidableEq, Repr

def forcedBalanceEq (s : TangentForceBalance) : Prop :=
  s.accel + s.frictionGamma * s.velocity = s.minusGradV

theorem zero_friction_forced_not_geodesic (s : TangentForceBalance)
    (hGamma : s.frictionGamma = 0)
    (hBal : forcedBalanceEq s)
    (hDrive : s.minusGradV ≠ 0) :
    s.accel ≠ 0 := by
  have h1 : s.accel + 0 * s.velocity = s.minusGradV := by
    simpa [forcedBalanceEq, hGamma] using hBal
  have h2 : s.accel = s.minusGradV := by
    simpa using h1
  intro hZero
  rw [hZero] at h2
  exact hDrive h2.symm

#print axioms enacted_coupling_breaks_static_readout
#print axioms no_static_decoder_recovers_enacted_step
#print axioms budget_exhaustion_not_refuted
#print axioms budget_exhaustion_not_supported
#print axioms uncalibrated_record_rejected_even_if_true_bit
#print axioms unlinked_record_rejected_even_if_true_bit
#print axioms intuition_accurate_in_training_fails_under_shift
#print axioms matched_cadence_opposite_task_value
#print axioms proxy_positive_while_objective_declines
#print axioms persistent_proxy_loop_after_steps
#print axioms proxy_loop_internal_exit_blind
#print axioms rehearsal_succeeds_locally_fails_transfer
#print axioms manufactured_urgency_distinguished_from_genuine_limit
#print axioms zero_friction_forced_not_geodesic

end SituatedInquiry
