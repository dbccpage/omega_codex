import Init

/-!
AuthorityEffect: None.

`Terms` carried by `supplies_terms` are three integers: prior demand, discharged count, and born count.
`holds_on` ties a host step to those Terms.
`Receipt` stores `passedLocally`, `holdsJointly`, `authorized`, and `actuallyRan`.

The witness tower moves are `discharge`, `build`, `enlarge`, and `refuse`.
`demandStep s d b` is `s - d + b` on `Int`.
An `addXrx` change routes to `refuse` and leaves the prior demand.
A `build` with `addTerm` writes `demandStep`.

`HostStep` has one constructor, and that constructor is indexed by `AuthorityEffect.none`.
`no_kernel_host` branches on that constructor. It does not take a premise `eff = AuthorityEffect.none`.

Disk sources for the step, the refusal, and the four bits:
`experiments/myasi/myasi.py`, `experiments/myasi/test_myasi.py`, `experiments/myasi/PROPOSAL.md`.
The premise shape avoided here is `swarm_never_mints_authority` in
`experiments/qm_reasoner/docs/quantum_reasoning_mathlib_sketch.lean`.
-/

namespace WolandSwarmMachine

inductive AuthorityEffect where
  | none
  | kernelCertified
  deriving DecidableEq, Repr

inductive AuthorizedBy where
  | none
  deriving DecidableEq, Repr

inductive Move where
  | discharge
  | build
  | enlarge
  | refuse
  deriving DecidableEq, Repr

inductive Change where
  | identify
  | removeAssertion
  | addTerm
  | addAssertion
  | addXrx
  deriving DecidableEq, Repr

/-- `addXrx` stands for the obstructed change names `xrx` and `add_xrx`. -/
inductive HostCtor where
  | discharge
  | build
  | enlarge
  | refuse
  | xrx
  deriving DecidableEq, Repr

def demandStep (s d b : Int) : Int :=
  s - d + b

theorem demandStep_eq (s d b : Int) : demandStep s d b = s - d + b := rfl

private theorem add_discharge_back (s d b : Int) : (s - d + b) + d = s + b := by
  calc
    (s - d + b) + d = s - d + (b + d) := by rw [Int.add_assoc (s - d) b d]
    _ = s - d + (d + b) := by rw [Int.add_comm b d]
    _ = s - d + d + b := by rw [← Int.add_assoc (s - d) d b]
    _ = s + b := by rw [Int.sub_add_cancel s d]

theorem demandStep_eq_prior_iff (s d b : Int) : demandStep s d b = s ↔ d = b := by
  unfold demandStep
  constructor
  · intro h
    have hsum : (s - d + b) + d = s + d := congrArg (fun x => x + d) h
    rw [add_discharge_back s d b] at hsum
    exact (Int.add_left_cancel hsum).symm
  · intro h
    rw [h]
    exact Int.sub_add_cancel s b

def xrxDemand (s : Int) : Int :=
  s

def buildDemand (s d b : Int) : Int :=
  demandStep s d b

theorem xrxDemand_keeps (s : Int) : xrxDemand s = s := rfl

theorem buildDemand_steps (s d b : Int) : buildDemand s d b = s - d + b := rfl

theorem xrx_differs_from_build (s d b : Int) (h : d ≠ b) : xrxDemand s ≠ buildDemand s d b := by
  intro same
  unfold xrxDemand buildDemand at same
  exact h ((demandStep_eq_prior_iff s d b).mp same.symm)

theorem xrx_concrete_split :
    xrxDemand 1 = 1 ∧ buildDemand 1 0 1 = 2 ∧ xrxDemand 1 ≠ buildDemand 1 0 1 ∧
      xrxDemand 0 = 0 ∧ buildDemand 0 0 1 = 1 ∧ xrxDemand 0 ≠ buildDemand 0 0 1 := by
  decide

structure Receipt where
  passedLocally : Bool
  holdsJointly : Bool
  authorized : Bool
  actuallyRan : Bool
  deriving DecidableEq, Repr

/-- Local discharge bits from `test_local_clear_stays_unauthorized`: local bit set, joint bit unset, authorized unset, execute set. -/
def localClearReceipt : Receipt where
  passedLocally := true
  holdsJointly := false
  authorized := false
  actuallyRan := true

/-- Build with the execute flag unset. The local bit is set. Joint, authorized, and ran stay unset. -/
def buildLocalReceipt : Receipt where
  passedLocally := true
  holdsJointly := false
  authorized := false
  actuallyRan := false

def refusedReceipt : Receipt where
  passedLocally := false
  holdsJointly := false
  authorized := false
  actuallyRan := false

theorem localClearReceipt_bits :
    localClearReceipt.passedLocally = true ∧
      localClearReceipt.holdsJointly = false ∧
        localClearReceipt.authorized = false ∧
          localClearReceipt.actuallyRan = true :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem passedLocally_does_not_force_joint_or_authorized :
    localClearReceipt.passedLocally = true ∧
      localClearReceipt.holdsJointly = false ∧
        localClearReceipt.authorized = false :=
  ⟨rfl, rfl, rfl⟩

theorem actuallyRan_is_its_own_bit :
    localClearReceipt.passedLocally = buildLocalReceipt.passedLocally ∧
      localClearReceipt.holdsJointly = buildLocalReceipt.holdsJointly ∧
        localClearReceipt.authorized = buildLocalReceipt.authorized ∧
          localClearReceipt.actuallyRan ≠ buildLocalReceipt.actuallyRan := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro h
  nomatch h

structure Terms where
  priorDemand : Int
  discharged : Int
  born : Int
  deriving DecidableEq, Repr

def supplies_terms (priorDemand discharged born : Int) : Terms where
  priorDemand := priorDemand
  discharged := discharged
  born := born

def changeIsXrx : Option Change → Bool
  | some .addXrx => true
  | some .identify => false
  | some .removeAssertion => false
  | some .addTerm => false
  | some .addAssertion => false
  | none => false

def demandAfterMove (m : Move) (s d b : Int) : Int :=
  match m with
  | .discharge => demandStep s d b
  | .build => demandStep s d b
  | .enlarge => s
  | .refuse => s

def demandAfterChange (m : Move) (ch : Option Change) (s d b : Int) : Int :=
  if changeIsXrx ch then s else demandAfterMove m s d b

theorem move_four (m : Move) :
    m = .discharge ∨ m = .build ∨ m = .enlarge ∨ m = .refuse := by
  cases m with
  | discharge => exact Or.inl rfl
  | build => exact Or.inr (Or.inl rfl)
  | enlarge => exact Or.inr (Or.inr (Or.inl rfl))
  | refuse => exact Or.inr (Or.inr (Or.inr rfl))

structure TowerState where
  stage : Int
  demand : Int
  deriving DecidableEq, Repr

def applyMove (st : TowerState) (m : Move) (d b : Int) : TowerState where
  stage := match m with
    | .enlarge => st.stage + 1
    | .discharge => st.stage
    | .build => st.stage
    | .refuse => st.stage
  demand := demandAfterMove m st.demand d b

def respond (st : TowerState) (m : Move) (ch : Option Change) (d b : Int) : TowerState where
  stage := if changeIsXrx ch then st.stage else
    match m with
    | .enlarge => st.stage + 1
    | .discharge => st.stage
    | .build => st.stage
    | .refuse => st.stage
  demand := demandAfterChange m ch st.demand d b

theorem refuse_keeps_state (st : TowerState) (d b : Int) :
    applyMove st .refuse d b = st := by
  unfold applyMove demandAfterMove
  rfl

theorem enlarge_advances_stage (st : TowerState) (d b : Int) :
    (applyMove st .enlarge d b).stage = st.stage + 1 ∧
      (applyMove st .enlarge d b).demand = st.demand := by
  unfold applyMove demandAfterMove
  exact ⟨rfl, rfl⟩

theorem build_writes_demand (st : TowerState) (d b : Int) :
    (applyMove st .build d b).demand = demandStep st.demand d b ∧
      (applyMove st .build d b).stage = st.stage := by
  unfold applyMove demandAfterMove demandStep
  exact ⟨rfl, rfl⟩

theorem discharge_writes_demand (st : TowerState) (d b : Int) :
    (applyMove st .discharge d b).demand = demandStep st.demand d b ∧
      (applyMove st .discharge d b).stage = st.stage := by
  unfold applyMove demandAfterMove demandStep
  exact ⟨rfl, rfl⟩

theorem xrx_respond_keeps (st : TowerState) (m : Move) (d b : Int) :
    respond st m (some .addXrx) d b = st := by
  unfold respond changeIsXrx demandAfterChange
  rfl

theorem addTerm_build_writes_step (st : TowerState) (d b : Int) :
    (respond st .build (some .addTerm) d b).demand = demandStep st.demand d b ∧
      (respond st .build (some .addTerm) d b).stage = st.stage := by
  unfold respond changeIsXrx demandAfterChange demandAfterMove demandStep
  exact ⟨rfl, rfl⟩

theorem xrx_respond_differs_from_build (st : TowerState) (d b : Int) (h : d ≠ b) :
    (respond st .build (some .addXrx) d b).demand ≠
      (respond st .build (some .addTerm) d b).demand := by
  unfold respond changeIsXrx demandAfterChange demandAfterMove demandStep
  intro same
  exact xrx_differs_from_build st.demand d b h same

inductive WitnessTower where
  | tip
  | step (m : Move) (earlier : WitnessTower)
  deriving DecidableEq, Repr

def towerDemand (s d b : Int) : WitnessTower → Int
  | .tip => s
  | .step m earlier => demandAfterMove m (towerDemand s d b earlier) d b

def towerAfterChange (m : Move) (ch : Option Change) (earlier : WitnessTower) : WitnessTower :=
  if changeIsXrx ch then .step .refuse earlier else .step m earlier

theorem tower_build_steps (s d b : Int) (earlier : WitnessTower) :
    towerDemand s d b (.step .build earlier) = demandStep (towerDemand s d b earlier) d b := by
  simp [towerDemand, demandAfterMove]

theorem tower_refuse_keeps (s d b : Int) (earlier : WitnessTower) :
    towerDemand s d b (.step .refuse earlier) = towerDemand s d b earlier := by
  simp [towerDemand, demandAfterMove]

theorem tower_enlarge_keeps_demand (s d b : Int) (earlier : WitnessTower) :
    towerDemand s d b (.step .enlarge earlier) = towerDemand s d b earlier := by
  simp [towerDemand, demandAfterMove]

theorem xrx_tower_is_refuse (earlier : WitnessTower) :
    towerAfterChange .build (some .addXrx) earlier = .step .refuse earlier := by
  unfold towerAfterChange changeIsXrx
  rfl

/-- One constructor. Its index is `AuthorityEffect.none`. `authorized` is not a stored bit. -/
inductive HostStep : AuthorityEffect → Type where
  | mk
      (move : Move)
      (change : Option Change)
      (demandAfter : Int)
      (passedLocally : Bool)
      (holdsJointly : Bool)
      (actuallyRan : Bool) :
      HostStep AuthorityEffect.none

def HostStep.move {eff : AuthorityEffect} : HostStep eff → Move
  | .mk m _ _ _ _ _ => m

def HostStep.change {eff : AuthorityEffect} : HostStep eff → Option Change
  | .mk _ c _ _ _ _ => c

def HostStep.demandAfter {eff : AuthorityEffect} : HostStep eff → Int
  | .mk _ _ d _ _ _ => d

def HostStep.receipt {eff : AuthorityEffect} : HostStep eff → Receipt
  | .mk _ _ _ p j ran =>
      { passedLocally := p
        holdsJointly := j
        authorized := false
        actuallyRan := ran }

def HostStep.authorized_by {eff : AuthorityEffect} : HostStep eff → AuthorizedBy
  | .mk _ _ _ _ _ _ => AuthorizedBy.none

def effectTag {eff : AuthorityEffect} (_s : HostStep eff) : AuthorityEffect :=
  eff

def dischargeHost (s d b : Int) : HostStep AuthorityEffect.none :=
  .mk .discharge none (demandAfterChange .discharge none s d b) true false true

def buildHost (s d b : Int) : HostStep AuthorityEffect.none :=
  .mk .build (some .addTerm) (demandAfterChange .build (some .addTerm) s d b) true false false

def enlargeHost (s d b : Int) : HostStep AuthorityEffect.none :=
  .mk .enlarge none (demandAfterChange .enlarge none s d b) true false false

def refuseHost (s d b : Int) : HostStep AuthorityEffect.none :=
  .mk .refuse none (demandAfterChange .refuse none s d b) false false false

def xrxHost (s d b : Int) : HostStep AuthorityEffect.none :=
  .mk .refuse (some .addXrx) (demandAfterChange .refuse (some .addXrx) s d b) false false false

def runHost (c : HostCtor) (s d b : Int) : HostStep AuthorityEffect.none :=
  match c with
  | .discharge => dischargeHost s d b
  | .build => buildHost s d b
  | .enlarge => enlargeHost s d b
  | .refuse => refuseHost s d b
  | .xrx => xrxHost s d b

theorem host_effect_is_none {eff : AuthorityEffect} (s : HostStep eff) : eff = AuthorityEffect.none := by
  cases s
  rfl

theorem no_kernel_host (s : HostStep AuthorityEffect.kernelCertified) : False := by
  nomatch s

theorem runHost_effect (c : HostCtor) (s d b : Int) :
    effectTag (runHost c s d b) = AuthorityEffect.none := rfl

theorem runHost_not_kernel (c : HostCtor) (s d b : Int) :
    effectTag (runHost c s d b) ≠ AuthorityEffect.kernelCertified := by
  intro h
  nomatch h

theorem runHost_authorized_by (c : HostCtor) (s d b : Int) :
    (runHost c s d b).authorized_by = AuthorizedBy.none := by
  cases c <;> rfl

theorem runHost_receipt_authorized (c : HostCtor) (s d b : Int) :
    (runHost c s d b).receipt.authorized = false := by
  cases c <;> rfl

theorem discharge_receipt (s d b : Int) : (dischargeHost s d b).receipt = localClearReceipt := by
  unfold dischargeHost HostStep.receipt localClearReceipt
  rfl

theorem xrx_host_keeps_demand (s d b : Int) : (xrxHost s d b).demandAfter = s := by
  unfold xrxHost HostStep.demandAfter demandAfterChange changeIsXrx
  rfl

theorem build_host_writes_step (s d b : Int) :
    (buildHost s d b).demandAfter = demandStep s d b := by
  unfold buildHost HostStep.demandAfter demandAfterChange changeIsXrx demandAfterMove demandStep
  rfl

theorem xrx_host_differs_from_build (s d b : Int) (h : d ≠ b) :
    (xrxHost s d b).demandAfter ≠ (buildHost s d b).demandAfter := by
  unfold xrxHost buildHost HostStep.demandAfter demandAfterChange changeIsXrx demandAfterMove
  intro same
  exact xrx_differs_from_build s d b h same

theorem xrx_host_concrete :
    (xrxHost 1 0 1).demandAfter = 1 ∧
      (buildHost 1 0 1).demandAfter = 2 ∧
        (xrxHost 1 0 1).demandAfter ≠ (buildHost 1 0 1).demandAfter ∧
          (xrxHost 0 0 1).demandAfter = 0 ∧
            (buildHost 0 0 1).demandAfter = 1 := by
  unfold xrxHost buildHost HostStep.demandAfter demandAfterChange changeIsXrx demandAfterMove demandStep
  decide

def holds_on (t : Terms) {eff : AuthorityEffect} (step : HostStep eff) : Prop :=
  eff = AuthorityEffect.none ∧
    step.authorized_by = AuthorizedBy.none ∧
      step.receipt.authorized = false ∧
        step.demandAfter = demandAfterChange step.move step.change t.priorDemand t.discharged t.born

theorem discharge_holds_on (s d b : Int) :
    holds_on (supplies_terms s d b) (dischargeHost s d b) := by
  unfold holds_on supplies_terms dischargeHost HostStep.authorized_by HostStep.receipt
    HostStep.demandAfter HostStep.move HostStep.change demandAfterChange changeIsXrx demandAfterMove
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem build_holds_on (s d b : Int) :
    holds_on (supplies_terms s d b) (buildHost s d b) := by
  unfold holds_on supplies_terms buildHost HostStep.authorized_by HostStep.receipt
    HostStep.demandAfter HostStep.move HostStep.change demandAfterChange changeIsXrx demandAfterMove
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem enlarge_holds_on (s d b : Int) :
    holds_on (supplies_terms s d b) (enlargeHost s d b) := by
  unfold holds_on supplies_terms enlargeHost HostStep.authorized_by HostStep.receipt
    HostStep.demandAfter HostStep.move HostStep.change demandAfterChange changeIsXrx demandAfterMove
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem refuse_holds_on (s d b : Int) :
    holds_on (supplies_terms s d b) (refuseHost s d b) := by
  unfold holds_on supplies_terms refuseHost HostStep.authorized_by HostStep.receipt
    HostStep.demandAfter HostStep.move HostStep.change demandAfterChange changeIsXrx demandAfterMove
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem xrx_holds_on (s d b : Int) :
    holds_on (supplies_terms s d b) (xrxHost s d b) := by
  unfold holds_on supplies_terms xrxHost HostStep.authorized_by HostStep.receipt
    HostStep.demandAfter HostStep.move HostStep.change demandAfterChange changeIsXrx demandAfterMove
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem runHost_holds_on (c : HostCtor) (s d b : Int) :
    holds_on (supplies_terms s d b) (runHost c s d b) := by
  cases c with
  | discharge => exact discharge_holds_on s d b
  | build => exact build_holds_on s d b
  | enlarge => exact enlarge_holds_on s d b
  | refuse => exact refuse_holds_on s d b
  | xrx => exact xrx_holds_on s d b

theorem local_clear_on_terms :
    (dischargeHost 1 1 0).receipt = localClearReceipt ∧
      holds_on (supplies_terms 1 1 0) (dischargeHost 1 1 0) ∧
        (dischargeHost 1 1 0).demandAfter = 0 := by
  refine ⟨discharge_receipt 1 1 0, discharge_holds_on 1 1 0, ?_⟩
  unfold dischargeHost HostStep.demandAfter demandAfterChange changeIsXrx demandAfterMove demandStep
  decide

#print axioms demandStep_eq_prior_iff
#print axioms xrx_differs_from_build
#print axioms xrx_concrete_split
#print axioms localClearReceipt_bits
#print axioms passedLocally_does_not_force_joint_or_authorized
#print axioms host_effect_is_none
#print axioms no_kernel_host
#print axioms runHost_effect
#print axioms runHost_not_kernel
#print axioms runHost_holds_on
#print axioms local_clear_on_terms

end WolandSwarmMachine
