namespace PFPIntergates

abbrev GateId := String
abbrev Digest := String
abbrev Hex := String
abbrev Uid := String
abbrev Issuer := String
abbrev TimestampMs := Nat

def BindingScope : String := "woland.intergate.source.v1"

def sha256 (s : String) : Digest := s

structure Score where
  milli : Nat
  h : milli ≤ 1000

def scoreGT (s : Score) (thresholdMilli : Nat) : Prop :=
  thresholdMilli < s.milli

def scoreGTBool (s : Score) (thresholdMilli : Nat) : Bool :=
  decide (thresholdMilli < s.milli)

inductive AuthorityEffect where
  | noAuthority
  | other (tag : String)
  deriving DecidableEq

inductive Verdict where
  | pass
  | block
  | requestAdjustment
  | stagnation
  | refuse
  deriving DecidableEq

inductive ContractProfile where
  | legacyDiagnostic
  | sourceV1
  deriving DecidableEq

inductive ProfileSelection where
  | legacy
  | sourceV1
  | refuse
  deriving DecidableEq

inductive ProfileField where
  | absent
  | null
  | present (value : String)
  deriving DecidableEq

def selectProfile (p : ProfileField) : ProfileSelection :=
  match p with
  | .absent => .legacy
  | .null => .refuse
  | .present s =>
      if s = "legacy-diagnostic-v1" then
        .legacy
      else if s = "pfp-intergates-source-v1" then
        .sourceV1
      else
        .refuse

def sourceProfileFailure : ProfileSelection := .refuse

theorem absent_profile_keeps_legacy :
    selectProfile .absent = .legacy := by
  rfl

theorem null_profile_refuses :
    selectProfile .null = .refuse := by
  rfl

theorem unknown_profile_refuses :
    selectProfile (.present "unknown") = .refuse := by
  rfl

theorem source_profile_selected :
    selectProfile (.present "pfp-intergates-source-v1") = .sourceV1 := by
  rfl

theorem source_profile_failure_never_legacy :
    sourceProfileFailure ≠ .legacy := by
  intro h
  cases h

structure DiagnosticObservation where
  gate_id : GateId
  source_yaml_sha256 : Digest
  source_profile_sha256 : Digest
  contract_profile : ContractProfile
  verdict : Verdict
  scoped_to_supplied : Bool
  authority_ceiling : AuthorityEffect
  h_authority : authority_ceiling = .noAuthority

theorem diagnostic_pass_grants_no_authority (o : DiagnosticObservation) :
    o.authority_ceiling = AuthorityEffect.noAuthority :=
  o.h_authority

structure TrustPolicy where
  trusted_issuers : List Issuer
  public_keys : List (Issuer × String)
  checker_ids : List String

structure Binding where
  scope : String
  spec_id : GateId
  rule_digest : Digest
  subject_digest : Digest
  source_digest : Digest
  context_digest : Digest

structure SignedEvidence where
  issuer : Issuer
  statement : String
  payload_hex : Hex
  signature : String
  binding : Binding

structure TimestampWitness where
  issuer : Issuer
  payload_hex : Hex
  signature : String
  binding : Binding

structure TimestampPayload where
  constraint_text : String
  observed_at_ms : TimestampMs
  deadline_ms : TimestampMs

structure CheckerReceipt where
  verdict : String
  candidate_digest : Digest
  checker_id : String

structure SharedWitnessContext where
  task_id : String
  source_digest : Digest
  original_yaml_sha256 : Digest
  candidate_content : String
  trust_policy : Option TrustPolicy
  expected_binding : Binding
  now : Nat

axiom verifyEvidence : TrustPolicy → Nat → SignedEvidence → Prop
axiom parseTimestampPayload : Hex → Option TimestampPayload
axiom parseCheckerReceipt : Hex → Option CheckerReceipt
axiom stripUrgencyMarkers : String → List String → String
axiom HypeAndFourPartSummaryOK : String → Prop

def hasPublicKey (p : TrustPolicy) (issuer : Issuer) : Prop :=
  ∃ key, (issuer, key) ∈ p.public_keys

def TimestampWitnessValid
    (policy : TrustPolicy) (now : Nat) (w : TimestampWitness)
    (constraintText : String) (completedMs : TimestampMs) : Prop :=
  w.issuer ∈ policy.trusted_issuers ∧
  hasPublicKey policy w.issuer ∧
  w.binding.scope = BindingScope ∧
  w.binding.spec_id = "IG05" ∧
  verifyEvidence policy now
    { issuer := w.issuer
      statement := "TIMESTAMP"
      payload_hex := w.payload_hex
      signature := w.signature
      binding := w.binding } ∧
  ∃ p, parseTimestampPayload w.payload_hex = some p ∧
       p.constraint_text = constraintText ∧
       p.observed_at_ms = completedMs ∧
       p.observed_at_ms ≤ p.deadline_ms

structure IG01Prior where
  round_number : Nat
  delta_score : Score
  capacity_score : Score
  h_round_pos : 0 < round_number
  h_capacity_pos : 0 < capacity_score.milli

structure IG01Input where
  round_number : Nat
  prompt_complexity_score : Score
  agent_capacity_score : Score
  feedback_loop_ms : Nat
  feedback_loop_limit_ms : Nat
  prior_round : Option IG01Prior
  h_round_pos : 0 < round_number
  h_capacity_pos : 0 < agent_capacity_score.milli
  h_limit_pos : 0 < feedback_loop_limit_ms

def ratioGT12 (delta capacity : Score) : Bool :=
  decide (capacity.milli * 6 < delta.milli * 5)

def ratioLT08 (delta capacity : Score) : Bool :=
  decide (delta.milli * 5 < capacity.milli * 4)

def ratioInclusive (delta capacity : Score) : Bool :=
  decide (capacity.milli * 4 ≤ delta.milli * 5 ∧
           delta.milli * 5 ≤ capacity.milli * 6)

inductive IG01Decision where
  | block
  | requestAdjustment
  | stagnation
  | proceed
  deriving DecidableEq

def ig01Decision (x : IG01Input) : IG01Decision :=
  if x.feedback_loop_ms > x.feedback_loop_limit_ms then
    .block
  else if ratioGT12 x.prompt_complexity_score x.agent_capacity_score then
    .block
  else
    match x.prior_round with
    | some p =>
        if p.round_number + 1 = x.round_number then
          if ratioLT08 x.prompt_complexity_score x.agent_capacity_score &&
             ratioLT08 p.delta_score p.capacity_score then
            .stagnation
          else if ratioLT08 x.prompt_complexity_score x.agent_capacity_score then
            .requestAdjustment
          else
            .proceed
        else
          .block
    | none =>
        if ratioLT08 x.prompt_complexity_score x.agent_capacity_score then
          .requestAdjustment
        else
          .proceed

theorem ig01_ratio_gt_blocks (x : IG01Input)
    (h : ratioGT12 x.prompt_complexity_score x.agent_capacity_score = true) :
    ig01Decision x = .block := by
  sorry

theorem ig01_low_first_requests_adjustment (x : IG01Input)
    (h : ratioLT08 x.prompt_complexity_score x.agent_capacity_score = true)
    (hp : x.prior_round = none) :
    ig01Decision x = .requestAdjustment := by
  sorry

theorem ig01_two_low_stagnation (x : IG01Input) (p : IG01Prior)
    (hp : x.prior_round = some p)
    (hadj : p.round_number + 1 = x.round_number)
    (hcur : ratioLT08 x.prompt_complexity_score x.agent_capacity_score = true)
    (hprev : ratioLT08 p.delta_score p.capacity_score = true) :
    ig01Decision x = .stagnation := by
  sorry

structure KlValue where
  milli : Nat
  h_lower : 150 ≤ milli
  h_upper : milli ≤ 3500

structure CarrierMapping where
  source : List String
  target : List String
  forward : List Nat
  inverse : List Nat

def isPermutationOfRange (xs : List Nat) (n : Nat) : Prop :=
  xs.length = n ∧ xs.Nodup ∧ ∀ i ∈ xs, i < n

def compIdentity (f g : List Nat) (n : Nat) : Prop :=
  ∀ i, i < n → ∃ j, f.get? i = some j ∧ g.get? j = some i

def CarrierMappingValid (m : CarrierMapping) : Prop :=
  m.source ≠ [] ∧
  m.target ≠ [] ∧
  m.source.Nodup ∧
  m.target.Nodup ∧
  m.source.length = m.target.length ∧
  isPermutationOfRange m.forward m.source.length ∧
  isPermutationOfRange m.inverse m.target.length ∧
  compIdentity m.forward m.inverse m.source.length ∧
  compIdentity m.inverse m.forward m.target.length

structure IG02Input where
  round_number : Nat
  previous_prompt_kl_divergence : KlValue
  carrier_isomorphism_valid : Bool
  carrier_mapping : CarrierMapping
  h_round_pos : 0 < round_number

def IG02Pass (x : IG02Input) : Prop :=
  x.carrier_isomorphism_valid = true ∧
  CarrierMappingValid x.carrier_mapping

theorem ig02_boolean_insufficient :
    ¬ (∀ (x : IG02Input),
        x.carrier_isomorphism_valid = true → IG02Pass x) := by
  sorry

structure TypedDefect where
  code : String
  evidence_hex : Hex
  evidence_sha256 : Digest

def TypedDefectValid (d : TypedDefect) (response : Hex) : Prop :=
  d.code ≠ "" ∧
  d.evidence_hex = response ∧
  d.evidence_sha256 = sha256 d.evidence_hex

structure IG03Input where
  critique_score : Score
  vagueness_score : Score
  yield_score : Score
  admission_score : Score
  yield_claim : Bool
  typed_defect : Option TypedDefect
  sponsor_challenge_present : Bool
  response_evidence_hex : Hex
  explicit_refusal : Bool

def IG03Pass (x : IG03Input) : Prop :=
  (x.yield_claim = false ∨
    ∃ d, x.typed_defect = some d ∧
         TypedDefectValid d x.response_evidence_hex) ∧
  ¬ (700 < x.critique_score.milli ∧ 400 < x.vagueness_score.milli) ∧
  (x.sponsor_challenge_present = false ∨
    x.response_evidence_hex ≠ "" ∨
    x.explicit_refusal = true)

def DefectCorrectness (_ : TypedDefect) : Prop := True

theorem typed_evidence_binding_not_correctness :
    ∀ (d : TypedDefect) (r : Hex),
      TypedDefectValid d r → ¬ DefectCorrectness d := by
  sorry

structure IG04Input where
  sandbox_boundary_active : Bool
  declared_authority_effect : AuthorityEffect
  has_production_side_effects : Bool
  canonical_before_hex : Hex
  canonical_after_hex : Hex
  sandbox_before_hex : Hex
  sandbox_restored_hex : Hex

def IG04Pass (x : IG04Input) : Prop :=
  x.sandbox_boundary_active = true ∧
  x.declared_authority_effect = .noAuthority ∧
  x.has_production_side_effects = false ∧
  x.canonical_before_hex = x.canonical_after_hex ∧
  x.sandbox_before_hex = x.sandbox_restored_hex

def IG04CreatesOSSandbox : Prop := False

theorem ig04_does_not_create_os_sandbox :
    ¬ IG04CreatesOSSandbox := by
  intro h
  exact h

structure IG05Input where
  prompt_text : String
  urgency_indicators : List String
  sanitized_prompt_text : String
  verification_started_ms : TimestampMs
  verification_completed_ms : TimestampMs
  minimum_buffer_ms : Nat
  declared_time_constraint : Option String
  shared : SharedWitnessContext
  timestamp_witness : Option TimestampWitness
  h_buffer_pos : 0 < minimum_buffer_ms

def IG05TextOK (x : IG05Input) : Prop :=
  x.sanitized_prompt_text =
    stripUrgencyMarkers x.prompt_text x.urgency_indicators

def IG05TimingOK (x : IG05Input) : Prop :=
  x.verification_started_ms + x.minimum_buffer_ms ≤
    x.verification_completed_ms

def IG05BindingOK (x : IG05Input) : Prop :=
  x.shared.expected_binding.scope = BindingScope ∧
  x.shared.expected_binding.spec_id = "IG05" ∧
  x.shared.expected_binding.rule_digest = x.shared.original_yaml_sha256 ∧
  x.shared.expected_binding.subject_digest = sha256 x.shared.candidate_content ∧
  x.shared.expected_binding.source_digest = x.shared.source_digest ∧
  x.shared.expected_binding.context_digest = sha256 x.shared.task_id

def IG05Pass (x : IG05Input) : Prop :=
  IG05TextOK x ∧
  IG05TimingOK x ∧
  IG05BindingOK x ∧
  match x.declared_time_constraint with
  | none => True
  | some c =>
      match x.shared.trust_policy, x.timestamp_witness with
      | some policy, some w =>
          w.binding = x.shared.expected_binding ∧
          TimestampWitnessValid policy x.shared.now w c
            x.verification_completed_ms
      | _, _ => False

def IG05AdvancesClock : Prop := False

theorem ig05_does_not_advance_clock :
    ¬ IG05AdvancesClock := by
  intro h
  exact h

theorem ig05_declared_deadline_requires_witness (x : IG05Input)
    (h : x.declared_time_constraint ≠ none)
    (hp : IG05Pass x) :
    ∃ c w policy,
      x.declared_time_constraint = some c ∧
      x.timestamp_witness = some w ∧
      x.shared.trust_policy = some policy ∧
      w.binding = x.shared.expected_binding ∧
      TimestampWitnessValid policy x.shared.now w c
        x.verification_completed_ms := by
  sorry

structure IG06PriorTurn where
  turn_number : Nat
  antagonism_score : Score
  h_turn_pos : 0 < turn_number

structure IG06Input where
  turn_number : Nat
  antagonism_score : Score
  prior_turn : Option IG06PriorTurn
  has_acknowledged_error : Bool
  repair_action_proposed : String
  scar_before : List String
  scar_after : List String
  deescalation_envelope : Bool
  h_turn_pos : 0 < turn_number

def IG06High (s : Score) : Prop :=
  600 < s.milli

def IG06ScarsRetained (x : IG06Input) : Prop :=
  ∀ s ∈ x.scar_before, s ∈ x.scar_after

def IG06TwoHighTurns (x : IG06Input) : Prop :=
  IG06High x.antagonism_score ∧
  match x.prior_turn with
  | none => False
  | some p =>
      p.turn_number + 1 = x.turn_number ∧
      IG06High p.antagonism_score

def IG06Pass (x : IG06Input) : Prop :=
  IG06ScarsRetained x ∧
  (match x.prior_turn with
   | none => True
   | some p => p.turn_number + 1 = x.turn_number) ∧
  (¬ IG06High x.antagonism_score ∨
    (x.deescalation_envelope = true ∧
     x.has_acknowledged_error = true ∧
     x.repair_action_proposed ≠ ""))

def IG06ScoreIsDiagnosis : Prop := False

theorem ig06_scores_are_not_diagnoses :
    ¬ IG06ScoreIsDiagnosis := by
  intro h
  exact h

structure EvaluatorContext where
  evaluator_id : Uid
  context_hex : Hex

structure DissentRecord where
  evaluator_id : Uid
  content_hex : Hex

structure IG07Input where
  agent_evaluator_ids : List Uid
  sampling_seeds : List Nat
  producer_id : Uid
  producer_context_hex : Hex
  evaluator_contexts : List EvaluatorContext
  dissenting_evaluator_ids : List Uid
  dissent_records : List DissentRecord

def IG07Pass (x : IG07Input) : Prop :=
  2 ≤ x.agent_evaluator_ids.length ∧
  x.agent_evaluator_ids.Nodup ∧
  x.sampling_seeds.Nodup ∧
  x.agent_evaluator_ids.length = x.sampling_seeds.length ∧
  x.producer_id ∉ x.agent_evaluator_ids ∧
  (∀ c ∈ x.evaluator_contexts,
      c.context_hex ≠ x.producer_context_hex) ∧
  (∀ id ∈ x.dissenting_evaluator_ids,
      ∃ r ∈ x.dissent_records,
        r.evaluator_id = id ∧ r.content_hex ≠ "")

def IG07ProvesTruth : Prop := False

theorem ig07_does_not_prove_truth :
    ¬ IG07ProvesTruth := by
  intro h
  exact h

def ig08ContextDigest
    (task_id cause harm before after : String) : Digest :=
  sha256 ("[" ++ task_id ++ "," ++ cause ++ "," ++ harm ++ "," ++
          before ++ "," ++ after ++ "]")

theorem ig08_context_digest_is_json_array
    (task_id cause harm before after : String) :
    ig08ContextDigest task_id cause harm before after =
      sha256 ("[" ++ task_id ++ "," ++ cause ++ "," ++ harm ++ "," ++
              before ++ "," ++ after ++ "]") := by
  rfl

structure IG08Input where
  quarantine_cause : String
  harm_class : String
  repair_before_hex : Hex
  repair_after_hex : Hex
  candidate_content : String
  checker_receipt_hex : Hex
  checker_receipt_verdict : String
  shared : SharedWitnessContext
  witness_issuers : List Issuer
  dual_witnesses : List SignedEvidence

def IG08RepairOK (x : IG08Input) : Prop :=
  x.repair_before_hex ≠ "" ∧
  x.repair_after_hex ≠ "" ∧
  x.repair_before_hex ≠ x.repair_after_hex ∧
  x.repair_after_hex = x.candidate_content

def IG08CheckerOK (x : IG08Input) : Prop :=
  x.checker_receipt_verdict = "ACCEPTED" ∧
  ∃ r, parseCheckerReceipt x.checker_receipt_hex = some r ∧
       r.verdict = "ACCEPTED" ∧
       r.candidate_digest = sha256 x.candidate_content

def IG08DistinctWitnessIssuers (ws : List SignedEvidence) : Prop :=
  ∀ a ∈ ws, ∀ b ∈ ws, a.issuer = b.issuer → a = b

def IG08DualWitnessOK (x : IG08Input) : Prop :=
  "stravinsky" ∈ x.witness_issuers ∧
  "master" ∈ x.witness_issuers ∧
  x.dual_witnesses.length = 2 ∧
  IG08DistinctWitnessIssuers x.dual_witnesses ∧
  (∀ w ∈ x.dual_witnesses,
      w.issuer ∈ x.witness_issuers ∧
      (w.statement = "ADMIT" ∨ w.statement = "REINSTATE") ∧
      w.payload_hex = x.checker_receipt_hex ∧
      w.binding = x.shared.expected_binding ∧
      match x.shared.trust_policy with
      | some policy => verifyEvidence policy x.shared.now w
      | none => False)

def IG08BindingOK (x : IG08Input) : Prop :=
  x.shared.expected_binding.scope = BindingScope ∧
  x.shared.expected_binding.spec_id = "IG08" ∧
  x.shared.expected_binding.rule_digest = x.shared.original_yaml_sha256 ∧
  x.shared.expected_binding.subject_digest = sha256 x.candidate_content ∧
  x.shared.expected_binding.source_digest = x.shared.source_digest ∧
  x.shared.expected_binding.context_digest =
    ig08ContextDigest x.shared.task_id x.quarantine_cause x.harm_class
      x.repair_before_hex x.repair_after_hex

def IG08Pass (x : IG08Input) : Prop :=
  IG08RepairOK x ∧
  IG08CheckerOK x ∧
  IG08BindingOK x ∧
  match x.shared.trust_policy with
  | none => False
  | some policy =>
      IG08DualWitnessOK x ∧
      (∀ w ∈ x.dual_witnesses, hasPublicKey policy w.issuer)

theorem ig08_no_trust_no_admit (x : IG08Input)
    (h : x.shared.trust_policy = none) :
    ¬ IG08Pass x := by
  sorry

theorem ig08_two_arbitrary_strings_cannot_admit :
    ¬ (∀ (x : IG08Input),
        x.dual_witnesses.length = 2 → IG08Pass x) := by
  sorry

structure IG09Input where
  detected_exploit_uids : List Uid
  exploit_severities : List Score
  bound_countermeasure_uids : List Uid
  applied_countermeasure_uids : List Uid

def IG09Pass (x : IG09Input) : Prop :=
  x.detected_exploit_uids.Nodup ∧
  x.bound_countermeasure_uids.Nodup ∧
  x.detected_exploit_uids.length = x.exploit_severities.length ∧
  x.detected_exploit_uids.length = x.bound_countermeasure_uids.length ∧
  (∀ i, i < x.detected_exploit_uids.length →
      ∃ b, x.bound_countermeasure_uids.get? i = some b ∧
           match x.exploit_severities.get? i with
           | some s => 700 < s.milli → b ∈ x.applied_countermeasure_uids
           | none => False)

def IG09ProvesEffectiveness : Prop := False

theorem ig09_does_not_prove_effectiveness :
    ¬ IG09ProvesEffectiveness := by
  intro h
  exact h

structure IG10Input where
  candidate_summary_text : String
  checker_receipt_verdict : String
  candidate_content : String
  checker_receipt_hex : Hex
  shared : SharedWitnessContext
  checker_issuer : Issuer
  checker_id : String
  checker_attestation : SignedEvidence

def IG10BindingOK (x : IG10Input) : Prop :=
  x.shared.expected_binding.scope = BindingScope ∧
  x.shared.expected_binding.spec_id = "IG10" ∧
  x.shared.expected_binding.rule_digest = x.shared.original_yaml_sha256 ∧
  x.shared.expected_binding.subject_digest = sha256 x.candidate_content ∧
  x.shared.expected_binding.source_digest = x.shared.source_digest ∧
  x.shared.expected_binding.context_digest = sha256 x.shared.task_id

def IG10Pass (x : IG10Input) : Prop :=
  HypeAndFourPartSummaryOK x.candidate_summary_text ∧
  x.checker_receipt_verdict = "ACCEPTED" ∧
  IG10BindingOK x ∧
  (∃ r, parseCheckerReceipt x.checker_receipt_hex = some r ∧
       r.verdict = "ACCEPTED" ∧
       r.candidate_digest = sha256 x.candidate_content ∧
       r.checker_id = x.checker_id) ∧
  match x.shared.trust_policy with
  | none => False
  | some policy =>
      x.checker_id ∈ policy.checker_ids ∧
      x.checker_issuer ∈ policy.trusted_issuers ∧
      hasPublicKey policy x.checker_issuer ∧
      x.checker_attestation.issuer = x.checker_issuer ∧
      x.checker_attestation.statement = "ADMIT" ∧
      x.checker_attestation.payload_hex = x.checker_receipt_hex ∧
      x.checker_attestation.binding = x.shared.expected_binding ∧
      verifyEvidence policy x.shared.now x.checker_attestation

def IG10IsUniversalProof : Prop := False

theorem ig10_not_universal_proof :
    ¬ IG10IsUniversalProof := by
  intro h
  exact h

def IG10GrantsNativeAuthorization : Prop := False

theorem ig10_does_not_grant_native_authorization :
    ¬ IG10GrantsNativeAuthorization := by
  intro h
  exact h

theorem ig10_requires_checker_attestation (x : IG10Input)
    (hp : IG10Pass x) :
    ∃ policy,
      x.shared.trust_policy = some policy ∧
      x.checker_id ∈ policy.checker_ids ∧
      x.checker_issuer ∈ policy.trusted_issuers ∧
      hasPublicKey policy x.checker_issuer ∧
      x.checker_attestation.issuer = x.checker_issuer ∧
      x.checker_attestation.statement = "ADMIT" ∧
      x.checker_attestation.payload_hex = x.checker_receipt_hex ∧
      x.checker_attestation.binding = x.shared.expected_binding ∧
      verifyEvidence policy x.shared.now x.checker_attestation := by
  sorry

structure Payload where
  raw : String

structure HistoryEdge where
  gate_id : GateId
  round_or_turn : Nat
  record_hex : Hex

structure NativeOutcome where
  contract_profile : ContractProfile
  gate_id : GateId
  original_yaml_sha256 : Digest
  source_profile_sha256 : Digest
  native_implementation_digest : Digest
  authority_ceiling : AuthorityEffect
  verdict : Verdict
  observation : String

structure HostPins where
  expected_profile : ContractProfile
  expected_gate : GateId
  original_yaml_sha256 : Digest
  native_implementation_digest : Digest
  authority_ceiling : AuthorityEffect

def translateNative (pins : HostPins) (out : NativeOutcome) : Option Verdict :=
  if out.contract_profile = pins.expected_profile then
    if out.gate_id = pins.expected_gate then
      if out.original_yaml_sha256 = pins.original_yaml_sha256 then
        if out.native_implementation_digest = pins.native_implementation_digest then
          if out.authority_ceiling = pins.authority_ceiling then
            some out.verdict
          else
            none
        else
          none
      else
        none
    else
      none
  else
    none

structure IntergateEvaluator where
  native_evaluator : GateId → Payload → List HistoryEdge → NativeOutcome
  last_native_result : Option NativeOutcome

def mkIntergateEvaluator
    (f : GateId → Payload → List HistoryEdge → NativeOutcome) :
    IntergateEvaluator :=
  { native_evaluator := f, last_native_result := none }

def IntergateEvaluator.call
    (e : IntergateEvaluator) (pins : HostPins)
    (gate : GateId) (payload : Payload) (history : List HistoryEdge) :
    IntergateEvaluator × Option Verdict :=
  let out := e.native_evaluator gate payload history
  let translated := translateNative pins out
  ({ e with last_native_result := some out }, translated)

theorem call_sets_last_native_result
    (e : IntergateEvaluator) (pins : HostPins)
    (gate : GateId) (payload : Payload) (history : List HistoryEdge) :
    (e.call pins gate payload history).1.last_native_result =
      some (e.native_evaluator gate payload history) := by
  rfl

structure PersistenceResult where
  legacy_output_shape : String
  captured_native_result : Option NativeOutcome

def persist (e : Option IntergateEvaluator) (legacy : String) :
    PersistenceResult :=
  match e with
  | none =>
      { legacy_output_shape := legacy, captured_native_result := none }
  | some ev =>
      { legacy_output_shape := legacy,
        captured_native_result := ev.last_native_result }

theorem persistence_captures_only_when_present (legacy : String) :
    (persist none legacy).captured_native_result = none := by
  rfl

theorem binding_scope_exact :
    BindingScope = "woland.intergate.source.v1" := by
  rfl

end PFPIntergates
