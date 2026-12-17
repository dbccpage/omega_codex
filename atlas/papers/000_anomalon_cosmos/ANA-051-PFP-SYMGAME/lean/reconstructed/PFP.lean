/- ANA-051 slice 3: PFP. Mined: SymbolGame.CustodyRecord/CustodyTier/
reentryPermitted/permit_reentry_iff_exact_repair_and_dual_witness/OperadMeta/
WorkflowStep/dagClosurePrefix/adversarial_defeat/FailureMode/Budget;
Supplement.LessonReceipt/cyclic_composition_failure; OmegaEngine.PFP stages,
SignedEvidence, channel_independent_replay; GrammarRewriting.Gate/
missingRefuses/Receipt/Refusal; NormalForms.AuthorityEffect/ContractMeta/
authority_firewall. AuthorityEffect: None. CheckedEvidence has a private
constructor; only `check` (recomputing payload) produces it in this module.
Exact integers, Lean core only. -/
namespace Ana051.PFP
/-- The only authority effect this module ever grants. -/
inductive AuthorityEffect where
  | none
  deriving DecidableEq, Repr
/-- Proposal channel: provenance only, never evidence.
    (Mined: `channel_independent_replay`, proposal-channel separation.) -/
inductive Channel where
  | direct | relayed | archived | adversarial
  deriving DecidableEq, Repr
/-- A task-bound claim: the task identity travels with the payload, so a
    check performed for one task cannot be spent on another. -/
structure Claim where
  taskId : Nat
  statementId : Nat
  payload : Int
  deriving DecidableEq, Repr
/-- A receipt merely *claimed* by the proposer. It is data, not proof. -/
structure ClaimedReceipt where
  proposalId : Nat
  digest : Nat
  deriving DecidableEq, Repr
structure Proposal where
  id : Nat
  claim : Claim
  channel : Channel
  claimedReceipt : Option ClaimedReceipt
  authority : AuthorityEffect := .none
  deriving DecidableEq, Repr
/-- Checked evidence. Private constructor: outside this module it cannot
    be assembled from a proposal plus a claimed receipt; it is produced
    only by `check` below. -/
structure CheckedEvidence where
  private mk ::
  proposalId : Nat
  claim : Claim
  channel : Channel
/-- LEGACY / UNBOUND checker. It recomputes against a *caller-supplied*
    `expected` function: whoever supplies `expected` decides what passes
    (see `supplied_expected_can_accept_wrong`).  It binds no source,
    checker, context or epoch, so its output is not authorized evidence.
    Use `checkBound` below.  The claimed receipt is not consulted. -/
def check (expected : Nat → Int) (p : Proposal) : Option CheckedEvidence :=
  if p.claim.payload = expected p.claim.taskId then
    some ⟨p.id, p.claim, p.channel⟩
  else
    none
theorem check_sound {expected : Nat → Int} {p : Proposal} {e : CheckedEvidence}
    (h : check expected p = some e) :
    e.claim.payload = expected e.claim.taskId ∧ e.proposalId = p.id ∧
      e.claim = p.claim ∧ e.channel = p.channel := by
  unfold check at h
  split at h
  · rename_i hp
    injection h with h; subst h
    exact ⟨hp, rfl, rfl, rfl⟩
  · cases h
/-- No self-verification: a wrong payload is refused no matter what
    receipt the proposal claims. -/
theorem claimed_receipt_cannot_verify {expected : Nat → Int} {p : Proposal}
    (h : p.claim.payload ≠ expected p.claim.taskId) :
    check expected p = none := by
  unfold check; rw [if_neg h]
/-- The claimed receipt is inert: attaching or swapping one changes
    nothing about the checking outcome. -/
theorem check_ignores_claimed_receipt (expected : Nat → Int) (p : Proposal)
    (r : Option ClaimedReceipt) :
    (check expected { p with claimedReceipt := r }).map (·.claim) =
      (check expected p).map (·.claim) := by
  unfold check; split <;> simp
theorem check_channel_independent (expected : Nat → Int) (p : Proposal)
    (c : Channel) :
    (check expected { p with channel := c }).map (·.claim) =
      (check expected p).map (·.claim) := by
  unfold check; split <;> simp
/-- Task binding: evidence checked under one task does not satisfy a
    different task's expectation unless the payloads genuinely agree. -/
theorem checked_is_task_bound {expected : Nat → Int} {p : Proposal}
    {e : CheckedEvidence} (h : check expected p = some e) :
    e.claim.taskId = p.claim.taskId :=
  congrArg Claim.taskId (check_sound h).2.2.1

/-! ## Bound checking: task / source / checker / context / epoch
Authority audit repair.  The legacy `check` above trusts a caller-supplied
expected-value function and binds nothing else.  `checkBound` instead
checks a submission against a `Spec` that must occur in an explicit
registry (the trusted input; membership in a caller-invented registry
authorizes nothing -- the registry itself is the trust boundary, named
here rather than hidden), and binds task, statement, source, checker,
context and epoch into the resulting evidence.  A digest is never
consulted as authenticity. -/
/-- An authorized specification: what payload is expected, for which
    task/statement, from which source, by which checker, in which
    context and epoch. -/
structure Spec where
  taskId : Nat
  statementId : Nat
  sourceId : Nat
  checkerId : Nat
  contextId : Nat
  epoch : Nat
  expectedPayload : Int
  deriving DecidableEq, Repr
/-- A submission: a proposal plus its claimed provenance binding.  The
    claimed fields are checked against the spec, never trusted. -/
structure Submission where
  proposal : Proposal
  sourceId : Nat
  checkerId : Nat
  contextId : Nat
  epoch : Nat
  deriving DecidableEq, Repr
/-- Bound checked evidence: private constructor, produced only by
    `checkBound`; every binding field is carried in the evidence. -/
structure CheckedEvidenceBound where
  private mk ::
  proposalId : Nat
  claim : Claim
  channel : Channel
  sourceId : Nat
  checkerId : Nat
  contextId : Nat
  epoch : Nat
def checkBound (registry : List Spec) (spec : Spec) (sub : Submission) :
    Option CheckedEvidenceBound :=
  if spec ∈ registry ∧
      sub.proposal.claim.taskId = spec.taskId ∧
      sub.proposal.claim.statementId = spec.statementId ∧
      sub.sourceId = spec.sourceId ∧
      sub.checkerId = spec.checkerId ∧
      sub.contextId = spec.contextId ∧
      sub.epoch = spec.epoch ∧
      sub.proposal.claim.payload = spec.expectedPayload then
    some ⟨sub.proposal.id, sub.proposal.claim, sub.proposal.channel,
      sub.sourceId, sub.checkerId, sub.contextId, sub.epoch⟩
  else none
theorem checkBound_sound {registry : List Spec} {spec : Spec}
    {sub : Submission} {e : CheckedEvidenceBound}
    (h : checkBound registry spec sub = some e) :
    spec ∈ registry ∧ e.claim.taskId = spec.taskId ∧
      e.claim.statementId = spec.statementId ∧
      e.sourceId = spec.sourceId ∧ e.checkerId = spec.checkerId ∧
      e.contextId = spec.contextId ∧ e.epoch = spec.epoch ∧
      e.claim.payload = spec.expectedPayload ∧
      e.proposalId = sub.proposal.id := by
  unfold checkBound at h
  split at h
  · rename_i hc; injection h with h; subst h
    exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1,
      hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2, rfl⟩
  · cases h
theorem checkBound_refuses_unregistered {registry : List Spec}
    {spec : Spec} {sub : Submission} (h : spec ∉ registry) :
    checkBound registry spec sub = none := by
  unfold checkBound; rw [if_neg (fun hc => h hc.1)]
theorem checkBound_refuses_task_mismatch {registry : List Spec}
    {spec : Spec} {sub : Submission}
    (h : sub.proposal.claim.taskId ≠ spec.taskId) :
    checkBound registry spec sub = none := by
  unfold checkBound; rw [if_neg (fun hc => h hc.2.1)]
theorem checkBound_refuses_source_mismatch {registry : List Spec}
    {spec : Spec} {sub : Submission}
    (h : sub.sourceId ≠ spec.sourceId) :
    checkBound registry spec sub = none := by
  unfold checkBound; rw [if_neg (fun hc => h hc.2.2.2.1)]
theorem checkBound_refuses_checker_mismatch {registry : List Spec}
    {spec : Spec} {sub : Submission}
    (h : sub.checkerId ≠ spec.checkerId) :
    checkBound registry spec sub = none := by
  unfold checkBound; rw [if_neg (fun hc => h hc.2.2.2.2.1)]
theorem checkBound_refuses_context_mismatch {registry : List Spec}
    {spec : Spec} {sub : Submission}
    (h : sub.contextId ≠ spec.contextId) :
    checkBound registry spec sub = none := by
  unfold checkBound; rw [if_neg (fun hc => h hc.2.2.2.2.2.1)]
/-- Stale (or future) epoch is refused: evidence is epoch-bound. -/
theorem checkBound_refuses_stale_epoch {registry : List Spec}
    {spec : Spec} {sub : Submission} (h : sub.epoch ≠ spec.epoch) :
    checkBound registry spec sub = none := by
  unfold checkBound; rw [if_neg (fun hc => h hc.2.2.2.2.2.2.1)]
/-- Forged payload is refused however convincing the claimed receipt. -/
theorem checkBound_refuses_forged_payload {registry : List Spec}
    {spec : Spec} {sub : Submission}
    (h : sub.proposal.claim.payload ≠ spec.expectedPayload) :
    checkBound registry spec sub = none := by
  unfold checkBound; rw [if_neg (fun hc => h hc.2.2.2.2.2.2.2)]
/-- Re-verification in a named context/epoch: replaying bound evidence
    into another context or a later epoch fails verification. -/
def verifyBound (registry : List Spec) (spec : Spec)
    (contextId epoch : Nat) (e : CheckedEvidenceBound) : Bool :=
  decide (spec ∈ registry ∧ e.claim.taskId = spec.taskId ∧
    e.sourceId = spec.sourceId ∧ e.checkerId = spec.checkerId ∧
    e.contextId = spec.contextId ∧ e.epoch = spec.epoch ∧
    e.claim.payload = spec.expectedPayload ∧
    e.contextId = contextId ∧ e.epoch = epoch)
theorem verifyBound_replay_context {registry : List Spec} {spec : Spec}
    {contextId epoch : Nat} {e : CheckedEvidenceBound}
    (h : e.contextId ≠ contextId) :
    verifyBound registry spec contextId epoch e = false := by
  unfold verifyBound
  rw [decide_eq_false (fun hc => h hc.2.2.2.2.2.2.2.1)]
theorem verifyBound_stale_epoch {registry : List Spec} {spec : Spec}
    {contextId epoch : Nat} {e : CheckedEvidenceBound}
    (h : e.epoch ≠ epoch) :
    verifyBound registry spec contextId epoch e = false := by
  unfold verifyBound
  rw [decide_eq_false (fun hc => h hc.2.2.2.2.2.2.2.2)]
theorem verifyBound_of_checkBound {registry : List Spec} {spec : Spec}
    {sub : Submission} {e : CheckedEvidenceBound}
    (h : checkBound registry spec sub = some e) :
    verifyBound registry spec spec.contextId spec.epoch e = true := by
  obtain ⟨hreg, htask, -, hsrc, hchk, hctx, hepoch, hpay, -⟩ :=
    checkBound_sound h
  unfold verifyBound
  exact decide_eq_true ⟨hreg, htask, hsrc, hchk, hctx, hepoch, hpay,
    hctx, hepoch⟩
/-- A supplied expected value is NOT an authorized spec: the legacy
    `check` accepts payload `7` when the caller supplies `expected := 7`,
    while the authorized spec (expected `42`, in the registry) refuses
    the same submission through `checkBound`. -/
theorem supplied_expected_can_accept_wrong :
    ∃ (expected : Nat → Int) (p : Proposal),
      (check expected p).isSome ∧ p.claim.payload ≠ 42 := by
  exact ⟨fun _ => 7,
    ⟨0, ⟨0, 0, 7⟩, .direct, some ⟨0, 999⟩, .none⟩, by decide, by decide⟩
theorem authorized_spec_refuses_wrong_payload :
    checkBound [⟨0, 0, 1, 2, 3, 4, 42⟩] ⟨0, 0, 1, 2, 3, 4, 42⟩
      ⟨⟨0, ⟨0, 0, 7⟩, .direct, some ⟨0, 999⟩, .none⟩, 1, 2, 3, 4⟩ = none :=
  checkBound_refuses_forged_payload (by decide)

/-! ## Detector admission (mined: detector themes, `isCandidate_DetectorInadequate`) -/
structure Detector where
  id : Nat
  threshold : Nat
  deriving DecidableEq, Repr
/-- Admission is likewise produced only by the admission function. -/
structure DetectorAdmission where
  private mk ::
  detectorId : Nat
  score : Nat
def detectorAdmission (d : Detector) (score : Nat) : Option DetectorAdmission :=
  if d.threshold ≤ score then some ⟨d.id, score⟩ else none
theorem admission_sound {d : Detector} {score : Nat} {a : DetectorAdmission}
    (h : detectorAdmission d score = some a) :
    d.threshold ≤ a.score ∧ a.detectorId = d.id := by
  unfold detectorAdmission at h
  split at h
  · rename_i hs; injection h with h; subst h; exact ⟨hs, rfl⟩
  · cases h
theorem admission_refuses_below_threshold {d : Detector} {score : Nat}
    (h : score < d.threshold) : detectorAdmission d score = none := by
  unfold detectorAdmission; rw [if_neg (by omega)]

/-! ## Contracts (mined: `ContractMeta`, `authority_firewall`) -/
structure Contract where
  taskId : Nat
  bound : Int
  authority : AuthorityEffect := .none
  deriving DecidableEq, Repr
/-- A contract is satisfied by checked evidence for its own task whose
    payload is within bound. Contracts grant no authority. -/
def Contract.satisfiedBy (c : Contract) (e : CheckedEvidence) : Bool :=
  decide (e.claim.taskId = c.taskId) && decide (e.claim.payload ≤ c.bound)
theorem Contract.satisfiedBy_iff {c : Contract} {e : CheckedEvidence} :
    c.satisfiedBy e = true ↔
      e.claim.taskId = c.taskId ∧ e.claim.payload ≤ c.bound := by
  simp [Contract.satisfiedBy]
theorem contract_authority_none (c : Contract) :
    c.authority = AuthorityEffect.none := by
  cases c.authority <;> rfl

/-! ## Evidence custody chain and archive replay
    (mined: `CustodyRecord`, `self_forgiveness_and_rejoin_preserve_custody`,
    replay themes) -/
structure CustodyEntry where
  seq : Nat
  digest : Nat
  channel : Channel
  deriving DecidableEq, Repr
abbrev CustodyChain := List CustodyEntry
def IsPrefix (a b : CustodyChain) : Prop := ∃ rest, a ++ rest = b
theorem prefix_refl (a : CustodyChain) : IsPrefix a a := ⟨[], by simp⟩
theorem prefix_trans {a b c : CustodyChain} :
    IsPrefix a b → IsPrefix b c → IsPrefix a c := by
  rintro ⟨r, rfl⟩ ⟨s, hs⟩
  exact ⟨r ++ s, by rw [← hs, List.append_assoc]⟩
/-- Custody append preserves the existing chain as a prefix: history is
    extended, never rewritten. -/
theorem custody_append_preserves_prefix (chain : CustodyChain)
    (e : CustodyEntry) : IsPrefix chain (chain ++ [e]) :=
  ⟨[e], rfl⟩
theorem custody_append_length (chain : CustodyChain) (e : CustodyEntry) :
    (chain ++ [e]).length = chain.length + 1 := by simp
theorem custody_append_keeps_members {chain : CustodyChain} {x e : CustodyEntry}
    (h : x ∈ chain) : x ∈ chain ++ [e] := List.mem_append_left _ h
/-- Archive replay: an exact-integer fold over the custody chain.
    Replay is recomputation from the archive, not trust in a digest
    claimed alongside it. -/
def replay (chain : CustodyChain) : Nat :=
  chain.foldl (fun acc e => acc * 31 + e.digest + e.seq) 0
theorem replay_from (chain : CustodyChain) (seed : Nat) :
    chain.foldl (fun acc e => acc * 31 + e.digest + e.seq) seed =
      seed * 31 ^ chain.length +
        chain.foldl (fun acc e => acc * 31 + e.digest + e.seq) 0 := by
  induction chain generalizing seed with
  | nil => simp
  | cons e rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, ih (seed := 0 * 31 + e.digest + e.seq)]
    simp only [Nat.pow_succ]
    have key : seed * 31 * 31 ^ rest.length =
        seed * (31 ^ rest.length * 31) := by
      rw [Nat.mul_assoc, Nat.mul_comm 31 (31 ^ rest.length)]
    have dist : (seed * 31 + e.digest + e.seq) * 31 ^ rest.length =
        seed * 31 * 31 ^ rest.length +
          (e.digest + e.seq) * 31 ^ rest.length := by
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul]; omega
    simp only [Nat.zero_mul, Nat.zero_add]
    omega
theorem replay_append (a b : CustodyChain) :
    replay (a ++ b) = replay a * 31 ^ b.length + replay b := by
  unfold replay
  rw [List.foldl_append, replay_from]
/-- A claimed replay digest that disagrees with recomputation is refused. -/
def replayGate (chain : CustodyChain) (claimed : Nat) : Bool :=
  decide (replay chain = claimed)
theorem replay_gate_sound {chain : CustodyChain} {claimed : Nat}
    (h : replayGate chain claimed = true) : replay chain = claimed := by
  simpa [replayGate] using h

/-- Digest ≠ authenticity, concretely: two distinct custody chains
    collide under `replay` (seq/digest swapped), and the replay gate
    accepts both.  A matching digest therefore authenticates nothing;
    only recomputation against bound evidence (above) checks anything. -/
theorem replay_collision :
    replay [⟨1, 0, .direct⟩] = replay [⟨0, 1, .direct⟩] ∧
    ([⟨1, 0, .direct⟩] : CustodyChain) ≠ [⟨0, 1, .direct⟩] ∧
    replayGate [⟨1, 0, .direct⟩] 1 = true ∧
    replayGate [⟨0, 1, .direct⟩] 1 = true := by decide
theorem replay_empty_collision :
    replay ([] : CustodyChain) = replay [⟨0, 0, .direct⟩] ∧
    ([] : CustodyChain) ≠ [⟨0, 0, .direct⟩] := by decide
/-! ### Bound custody append: sequence, context and epoch are checked,
    so replayed (sequence-reusing), cross-context or stale entries refuse. -/
structure BoundCustodyEntry where
  seq : Nat
  digest : Nat
  channel : Channel
  taskId : Nat
  contextId : Nat
  epoch : Nat
  deriving DecidableEq, Repr
def appendBound (chain : List BoundCustodyEntry) (e : BoundCustodyEntry)
    (contextId epoch : Nat) : Option (List BoundCustodyEntry) :=
  if e.seq = chain.length ∧ e.contextId = contextId ∧ e.epoch = epoch then
    some (chain ++ [e])
  else none
theorem appendBound_sound {chain : List BoundCustodyEntry}
    {e : BoundCustodyEntry} {contextId epoch : Nat}
    {chain' : List BoundCustodyEntry}
    (h : appendBound chain e contextId epoch = some chain') :
    chain' = chain ++ [e] ∧ e.seq = chain.length ∧
      e.contextId = contextId ∧ e.epoch = epoch := by
  unfold appendBound at h
  split at h
  · rename_i hc; injection h with h; exact ⟨h.symm, hc.1, hc.2.1, hc.2.2⟩
  · cases h
/-- Replay control: reusing an old sequence number refuses. -/
theorem appendBound_refuses_replay {chain : List BoundCustodyEntry}
    {e : BoundCustodyEntry} {contextId epoch : Nat}
    (h : e.seq ≠ chain.length) :
    appendBound chain e contextId epoch = none := by
  unfold appendBound; rw [if_neg (fun hc => h hc.1)]
theorem appendBound_refuses_stale {chain : List BoundCustodyEntry}
    {e : BoundCustodyEntry} {contextId epoch : Nat}
    (h : e.epoch ≠ epoch) :
    appendBound chain e contextId epoch = none := by
  unfold appendBound; rw [if_neg (fun hc => h hc.2.2)]
theorem appendBound_refuses_context {chain : List BoundCustodyEntry}
    {e : BoundCustodyEntry} {contextId epoch : Nat}
    (h : e.contextId ≠ contextId) :
    appendBound chain e contextId epoch = none := by
  unfold appendBound; rw [if_neg (fun hc => h hc.2.1)]

/-! ## Failure memory and lessons
    (mined: `FailureMode`, `LessonReceipt`, failure-memory themes) -/
inductive FailureMode where
  | payloadMismatch | taskMismatch | budgetExhausted | adversarialDefeat
  | custodyGap
  deriving DecidableEq, Repr
structure FailureRecord where
  proposalId : Nat
  mode : FailureMode
  deriving DecidableEq, Repr
abbrev FailureMemory := List FailureRecord
def recordFailure (m : FailureMemory) (f : FailureRecord) : FailureMemory :=
  m ++ [f]
theorem failure_memory_monotone {m : FailureMemory} {f g : FailureRecord}
    (h : f ∈ m) : f ∈ recordFailure m g :=
  List.mem_append_left _ h
theorem failure_memory_records {m : FailureMemory} {f : FailureRecord} :
    f ∈ recordFailure m f := by simp [recordFailure]
/-- A lesson is distilled from a recorded failure; it names the mode to
    guard against and grants no authority. -/
structure Lesson where
  mode : FailureMode
  guardThreshold : Nat
  authority : AuthorityEffect := .none
  deriving DecidableEq, Repr
def lessonOf (f : FailureRecord) : Lesson := ⟨f.mode, 1, .none⟩
theorem lesson_names_failure (f : FailureRecord) :
    (lessonOf f).mode = f.mode := rfl
theorem lesson_authority_none (f : FailureRecord) :
    (lessonOf f).authority = .none := rfl

/-! ## Adversarial gate (mined: `adversarial_defeat`,
    `pass_implies_no_adversarial_defeat`, `missingRefuses`) -/
inductive GateOutcome where
  | accept | refuse
  deriving DecidableEq, Repr
/-- The gate accepts only checked evidence satisfying the contract and
    surviving the adversarial probe. Missing/false probe refuses. -/
def gate (c : Contract) (e : CheckedEvidence) (adversarialPass : Bool) :
    GateOutcome :=
  if adversarialPass && c.satisfiedBy e then .accept else .refuse
theorem gate_sound {c : Contract} {e : CheckedEvidence} {b : Bool}
    (h : gate c e b = .accept) : b = true ∧ c.satisfiedBy e = true := by
  unfold gate at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    exact hc
  · cases h
theorem gate_refuses_adversarial_defeat (c : Contract) (e : CheckedEvidence) :
    gate c e false = .refuse := rfl
theorem gate_refuses_contract_violation {c : Contract} {e : CheckedEvidence}
    (h : c.satisfiedBy e = false) (b : Bool) : gate c e b = .refuse := by
  unfold gate
  rw [if_neg]
  simp [h]

/-! ## Reentry (mined: `permit_reentry_iff_exact_repair_and_dual_witness`) -/
def reentryPermitted (exactRepair dualWitness : Bool) : Bool :=
  exactRepair && dualWitness
theorem permit_reentry_iff {r w : Bool} :
    reentryPermitted r w = true ↔ r = true ∧ w = true := by
  simp [reentryPermitted]
theorem no_exact_repair_blocks_reentry (w : Bool) :
    reentryPermitted false w = false := rfl

/-! ## Agent composition and operadic repair
    (mined: `OperadMeta`, `ColoredOperad`, `cyclic_composition_failure`) -/
structure Agent where
  run : Int → Int
  cost : Nat
  channel : Channel
/-- Sequential composition: costs add exactly, provenance of the outer
    agent is retained. -/
def Agent.compose (outer inner : Agent) : Agent where
  run := outer.run ∘ inner.run
  cost := outer.cost + inner.cost
  channel := outer.channel
theorem compose_run (f g : Agent) (x : Int) :
    (f.compose g).run x = f.run (g.run x) := rfl
theorem compose_cost (f g : Agent) :
    (f.compose g).cost = f.cost + g.cost := rfl
/-- Composition is associative on behaviour and on exact cost. -/
theorem compose_assoc_run (f g h : Agent) (x : Int) :
    ((f.compose g).compose h).run x = (f.compose (g.compose h)).run x := rfl
theorem compose_assoc_cost (f g h : Agent) :
    ((f.compose g).compose h).cost = (f.compose (g.compose h)).cost := by
  simp [Agent.compose, Nat.add_assoc]
/-- An operadic repair step: a named operation with declared arity.
    Repair is a proposal until checked; arity mismatch is refused. -/
structure RepairOp where
  name : Nat
  arity : Nat
  deriving DecidableEq, Repr
def applyRepair (op : RepairOp) (args : List Int) : Option Int :=
  if args.length = op.arity then some (args.foldl (· + ·) 0) else none
theorem repair_refuses_arity_mismatch {op : RepairOp} {args : List Int}
    (h : args.length ≠ op.arity) : applyRepair op args = none := by
  unfold applyRepair; rw [if_neg h]

/-! ## Future faithfulness, bounded form: a checked payload stays the
    checked payload under any later custody extension. -/
theorem checked_stable_under_custody_extension {expected : Nat → Int}
    {p : Proposal} {e : CheckedEvidence} (h : check expected p = some e)
    (chain : CustodyChain) (entry : CustodyEntry) :
    e.claim.payload = expected e.claim.taskId ∧
      IsPrefix chain (chain ++ [entry]) :=
  ⟨(check_sound h).1, custody_append_preserves_prefix chain entry⟩

/-! ## Workflow DAG (mined: `WorkflowStep`, `dagClosurePrefix`) -/
structure WorkflowEdge where
  src : Nat
  dst : Nat
  deriving DecidableEq, Repr
/-- Acyclicity witnessed by a strict ranking: every edge goes upward. -/
def AcyclicByRank (rank : Nat → Nat) (edges : List WorkflowEdge) : Prop :=
  ∀ e ∈ edges, rank e.src < rank e.dst
theorem acyclic_no_self_loop {rank : Nat → Nat} {edges : List WorkflowEdge}
    (h : AcyclicByRank rank edges) {n : Nat} :
    ⟨n, n⟩ ∉ edges := by
  intro hm
  exact Nat.lt_irrefl _ (h _ hm)
theorem acyclic_no_two_cycle {rank : Nat → Nat} {edges : List WorkflowEdge}
    (h : AcyclicByRank rank edges) {a b : Nat}
    (hab : ⟨a, b⟩ ∈ edges) (hba : ⟨b, a⟩ ∈ edges) : False := by
  have h1 := h _ hab
  have h2 := h _ hba
  dsimp only at h1 h2
  omega
/-- A nonempty path following ranked edges strictly increases rank,
    hence cannot return to its start: the workflow is a DAG. -/
inductive RankedPath (rank : Nat → Nat) (edges : List WorkflowEdge) :
    Nat → Nat → Prop where
  | single {a b : Nat} : ⟨a, b⟩ ∈ edges → RankedPath rank edges a b
  | step {a b c : Nat} : ⟨a, b⟩ ∈ edges → RankedPath rank edges b c →
      RankedPath rank edges a c
theorem ranked_path_increases {rank : Nat → Nat} {edges : List WorkflowEdge}
    (h : AcyclicByRank rank edges) {a b : Nat}
    (p : RankedPath rank edges a b) : rank a < rank b := by
  induction p with
  | single hm => exact h _ hm
  | step hm _ ih => exact Nat.lt_trans (h _ hm) ih
theorem ranked_dag_no_cycle {rank : Nat → Nat} {edges : List WorkflowEdge}
    (h : AcyclicByRank rank edges) {a : Nat} :
    ¬ RankedPath rank edges a a :=
  fun p => Nat.lt_irrefl _ (ranked_path_increases h p)
end Ana051.PFP
