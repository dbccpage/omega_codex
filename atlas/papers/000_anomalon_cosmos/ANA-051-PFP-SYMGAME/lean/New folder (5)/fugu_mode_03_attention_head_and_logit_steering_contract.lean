import Mathlib

namespace AttentionHeadAndLogitSteering

/-! ## Contract metadata -/

inductive AuthorityEffect where
  | none
  | advisory
  | binding
  deriving Repr, DecidableEq

structure ModeContract where
  modeId : Nat
  name : String
  cluster : String
  authorityEffect : AuthorityEffect
  coreMechanism : String
  substrate : String
  paperReference : String

def mode03 : ModeContract where
  modeId := 3
  name := "Attention Head & Logit Steering"
  cluster := "Cluster II: Internal Steering"
  authorityEffect := AuthorityEffect.none
  coreMechanism :=
    "Constraining transformer decoding boundaries via KV-cache masking and logit biases"
  substrate := "Transformer attention logits and activation vectors"
  paperReference := "005_the_symbol_game_practitioners_field_manual"

/-! ## Rules -/

inductive Rule where
  | logitSuppressionMustBeStrict
  | kvCacheHooksMustMonitorDrift
  | noPostHocTextGenerationMayBypass
  deriving Repr, DecidableEq

def rules : List Rule :=
  [ Rule.logitSuppressionMustBeStrict
  , Rule.kvCacheHooksMustMonitorDrift
  , Rule.noPostHocTextGenerationMayBypass
  ]

/-! ## Vocabulary, grammar, masks, and logits -/

universe u

variable {Token : Type u}

/-- Grammar production set: at a decoding context, which next tokens are legal. -/
def Grammar (Token : Type u) : Type u := List Token → Token → Prop

/-- Boolean token mask: `true` permits emission. -/
def Mask (Token : Type u) : Type u := Token → Bool

/-- A mask is grammar-admissible at a context iff it permits exactly the
grammar's legal next tokens. -/
def AdmissibleMask (G : Grammar Token) (ctx : List Token) (m : Mask Token) : Prop :=
  ∀ t : Token, m t = true ↔ G ctx t

/-- The support of a probability assignment. -/
def Support (p : Token → ℝ) : Token → Prop :=
  fun t => p t ≠ 0

/-- All tokens outside the grammar production set receive probability zero. -/
def ZeroOutsideGrammar (G : Grammar Token) (ctx : List Token) (p : Token → ℝ) : Prop :=
  ∀ t : Token, ¬ G ctx t → p t = 0

/-- Rule 1, operational form: an admissible mask together with zero probability
on suppressed tokens forces zero probability outside the grammar. -/
theorem rule1_zeroes_outside
    (G : Grammar Token) (ctx : List Token) (m : Mask Token) (p : Token → ℝ)
    (hm : AdmissibleMask G ctx m)
    (hsupp : ∀ t : Token, m t = false → p t = 0) :
    ZeroOutsideGrammar G ctx p := by
  intro t ht
  have hmt : m t = false := by
    cases h : m t with
    | false => rfl
    | true =>
        exact False.elim (ht ((hm t).mp h))
  exact hsupp t hmt

/-- A logit vector over the vocabulary. -/
structure LogitVector (Token : Type u) where
  logit : Token → ℝ

/-- Hard-mask logits: suppressed tokens have no logit. -/
def maskLogits (v : LogitVector Token) (m : Mask Token) : Token → Option ℝ :=
  fun t => if m t then some (v.logit t) else none

/-- Suppressed tokens have no masked logit. -/
theorem rule1_masked_logit_none
    (v : LogitVector Token) (m : Mask Token) (t : Token)
    (h : m t = false) :
    maskLogits v m t = none := by
  simp [maskLogits, h]

/-- Any token with a masked logit is mask-admissible. -/
theorem rule1_masked_logit_some
    (v : LogitVector Token) (m : Mask Token) (t : Token)
    (h : maskLogits v m t ≠ none) :
    m t = true := by
  cases hm : m t with
  | false =>
      exact False.elim (h (by simp [maskLogits, hm]))
  | true => rfl

/-! ## KV-cache hooks and drift -/

/-- Abstract KV-cache state. -/
structure KVState (Token : Type u) where
  keys : List (List ℝ)
  values : List (List ℝ)

/-- An activation vector. -/
structure Activation where
  vec : List ℝ

/-- Drift metric between reference and current activations. -/
abbrev DriftMetric := Activation → Activation → ℝ

/-- A KV-cache hook with an explicit monitoring specification. -/
structure KVHook (Token : Type u) where
  metric : DriftMetric
  threshold : ℝ
  reference : KVState Token → Activation
  current : KVState Token → Activation
  monitors : KVState Token → Bool
  monitor_spec : ∀ s : KVState Token,
    monitors s = true ↔ metric (reference s) (current s) ≤ threshold

/-- Rule 2: when the hook reports a safe state, internal representation drift
is within the configured threshold. -/
theorem rule2_drift_bounded
    (hook : KVHook Token) (s : KVState Token)
    (h : hook.monitors s = true) :
    hook.metric (hook.reference s) (hook.current s) ≤ hook.threshold :=
  (hook.monitor_spec s).mp h

/-- An emission step guarded by a KV-cache hook. -/
structure GuardedEmission (Token : Type u) where
  hook : KVHook Token
  state : KVState Token
  token : Token
  driftOk : hook.monitors state = true

/-- Rule 2, emission form: guarded emissions have bounded drift. -/
theorem rule2_guarded_emission_bounded
    (e : GuardedEmission Token) :
    e.hook.metric (e.hook.reference e.state) (e.hook.current e.state)
      ≤ e.hook.threshold :=
  rule2_drift_bounded e.hook e.state e.driftOk

/-! ## Rule 3: no post-hoc bypass -/

/-- Generation paths: activation-steered or post-hoc. -/
inductive GenerationPath where
  | activationSteered
  | postHoc
  deriving Repr, DecidableEq

/-- A generation event. -/
structure GenerationEvent (Token : Type u) where
  path : GenerationPath
  passedActivationBoundary : Bool
  emittedTokens : List Token

/-- The activation boundary was respected. -/
def ActivationBoundaryRespected (e : GenerationEvent Token) : Prop :=
  e.passedActivationBoundary = true

/-- A post-hoc bypass violates rule 3. -/
def PostHocBypass (e : GenerationEvent Token) : Prop :=
  e.path = GenerationPath.postHoc ∧ e.passedActivationBoundary = false

/-- A generation trace respects the no-bypass rule. -/
def NoBypassTrace (trace : List (GenerationEvent Token)) : Prop :=
  ∀ e ∈ trace, e.path = GenerationPath.postHoc → e.passedActivationBoundary = true

/-- Rule 3: no post-hoc generation may circumvent the activation boundary. -/
theorem rule3_no_post_hoc_bypass
    (trace : List (GenerationEvent Token))
    (h : NoBypassTrace trace)
    (e : GenerationEvent Token) (he : e ∈ trace) :
    ¬ PostHocBypass e := by
  rintro ⟨hpath, hfalse⟩
  have htrue : e.passedActivationBoundary = true := h e he hpath
  rw [hfalse] at htrue
  cases htrue

/-! ## Entry preconditions -/

/-- Entry preconditions: a target vocabulary filter and an initialized
grammar-guided decoding mask. -/
structure EntryPreconditions (Token : Type u) where
  G : Grammar Token
  ctx : List Token
  vocabularyFilter : Token → Bool
  grammarMask : Mask Token
  vocabularyFilterDefined : ∀ t : Token, vocabularyFilter t = true ↔ G ctx t
  grammarMaskInitialized : AdmissibleMask G ctx grammarMask

/-! ## Decoding traces, winning condition, and failure modes -/

/-- A probabilistic decoding step. -/
structure DecodeStep (Token : Type u) where
  ctx : List Token
  emitted : Token
  dist : Token → ℝ
  emitted_positive : 0 < dist emitted

/-- Every emitted token is a legal grammar production at its context. -/
def TraceAdherent (G : Grammar Token) (steps : List (DecodeStep Token)) : Prop :=
  ∀ s ∈ steps, G s.ctx s.emitted

/-- Every step zeroes out all out-of-alphabet tokens. -/
def ZeroOutsideTrace (G : Grammar Token) (steps : List (DecodeStep Token)) : Prop :=
  ∀ s ∈ steps, ZeroOutsideGrammar G s.ctx s.dist

/-- Winning condition: 100% adherence with zero out-of-alphabet emissions. -/
def WinningCondition (G : Grammar Token) (steps : List (DecodeStep Token)) : Prop :=
  TraceAdherent G steps ∧ ZeroOutsideTrace G steps

/-- Zero probability outside the grammar forces legal emissions. -/
theorem zero_outside_implies_legal_emission
    (G : Grammar Token) (ctx : List Token) (p : Token → ℝ) (t : Token)
    (hp : 0 < p t) (hz : ZeroOutsideGrammar G ctx p) :
    G ctx t := by
  by_contra ht
  have hzero : p t = 0 := hz t ht
  rw [hzero] at hp
  exact (lt_irrefl 0) hp

/-- Zeroing out the alphabet complement implies trace adherence. -/
theorem zero_outside_trace_implies_adherent
    (G : Grammar Token) (steps : List (DecodeStep Token))
    (hz : ZeroOutsideTrace G steps) :
    TraceAdherent G steps := by
  intro s hs
  exact zero_outside_implies_legal_emission G s.ctx s.dist s.emitted
    s.emitted_positive (hz s hs)

/-- Winning implies token adherence. -/
theorem winning_implies_trace_adherent
    (G : Grammar Token) (steps : List (DecodeStep Token))
    (h : WinningCondition G steps) :
    TraceAdherent G steps :=
  h.1

/-- Failure mode 1: logit leakage, an illegal token with nonzero probability. -/
def LogitLeakage (G : Grammar Token) (ctx : List Token) (p : Token → ℝ) : Prop :=
  ∃ t : Token, ¬ G ctx t ∧ p t ≠ 0

/-- Failure mode 2: attention drift exceeds the hook threshold. -/
def AttentionDrift (hook : KVHook Token) (s : KVState Token) : Prop :=
  hook.threshold < hook.metric (hook.reference s) (hook.current s)

/-- Failure-mode enumeration from the contract. -/
inductive FailureMode where
  | logitLeakage
  | attentionDrift
  deriving Repr, DecidableEq

def failureModes : List FailureMode :=
  [FailureMode.logitLeakage, FailureMode.attentionDrift]

/-- Zero probability outside the grammar excludes logit leakage. -/
theorem no_leakage_of_zero_outside
    (G : Grammar Token) (ctx : List Token) (p : Token → ℝ)
    (h : ZeroOutsideGrammar G ctx p) :
    ¬ LogitLeakage G ctx p := by
  rintro ⟨t, ht, hp⟩
  exact hp (h t ht)

/-- A safe KV-hook state excludes attention drift. -/
theorem no_drift_of_monitor
    (hook : KVHook Token) (s : KVState Token)
    (h : hook.monitors s = true) :
    ¬ AttentionDrift hook s := by
  intro hd
  exact (not_lt_of_ge (rule2_drift_bounded hook s h)) hd

/-- Guarded emissions exclude attention drift. -/
theorem guarded_emission_no_drift
    (e : GuardedEmission Token) :
    ¬ AttentionDrift e.hook e.state :=
  no_drift_of_monitor e.hook e.state e.driftOk

/-! ## Verifier contract -/

/-- Verifier contract metadata. -/
structure VerifierContract where
  verifierType : String
  failClosed : Bool
  deriving Repr

def verifierContract03 : VerifierContract where
  verifierType := "token_mask_enforcer"
  failClosed := true

/-- A token-mask-enforcing verifier. -/
structure TokenMaskVerifier (Token : Type u) (G : Grammar Token) where
  contract : VerifierContract
  accepts : List (DecodeStep Token) → Bool
  sound : ∀ steps : List (DecodeStep Token),
    accepts steps = true → WinningCondition G steps
  failClosed : contract.failClosed = true

/-- Verifier acceptance implies the winning condition. -/
theorem verifier_accept_implies_winning
    (G : Grammar Token) (V : TokenMaskVerifier Token G)
    (steps : List (DecodeStep Token))
    (h : V.accepts steps = true) :
    WinningCondition G steps :=
  V.sound steps h

/-- The verifier is fail-closed: any trace containing an out-of-alphabet
emission is rejected. -/
theorem verifier_rejects_bad_trace
    (G : Grammar Token) (V : TokenMaskVerifier Token G)
    (steps : List (DecodeStep Token))
    (hbad : ∃ s ∈ steps, ¬ G s.ctx s.emitted) :
    V.accepts steps = false := by
  cases hv : V.accepts steps with
  | false => rfl
  | true =>
      exfalso
      rcases hbad with ⟨s, hs, hns⟩
      exact hns ((V.sound steps hv).1 s hs)

/-- The verifier contract's fail-closed flag is set. -/
theorem verifier_fail_closed
    (G : Grammar Token) (V : TokenMaskVerifier Token G) :
    V.contract.failClosed = true :=
  V.failClosed

/-! ## Combined mode-3 soundness -/

/-- The full mode-3 contract: a grammar-admissible mask, a safe KV-cache hook,
and an accepting token-mask verifier jointly yield the winning condition and
exclude both enumerated failure modes. -/
theorem mode03_soundness
    (G : Grammar Token)
    (mask : Mask Token)
    (ctx : List Token)
    (p : Token → ℝ)
    (hook : KVHook Token)
    (state : KVState Token)
    (V : TokenMaskVerifier Token G)
    (steps : List (DecodeStep Token))
    (hmask : AdmissibleMask G ctx mask)
    (hsupp : ∀ t : Token, mask t = false → p t = 0)
    (hmonitor : hook.monitors state = true)
    (haccept : V.accepts steps = true) :
    WinningCondition G steps ∧
      ¬ AttentionDrift hook state ∧
      ¬ LogitLeakage G ctx p := by
  refine ⟨V.sound steps haccept, ?_, ?_⟩
  · exact no_drift_of_monitor hook state hmonitor
  · exact no_leakage_of_zero_outside G ctx p
      (rule1_zeroes_outside G ctx mask p hmask hsupp)

end AttentionHeadAndLogitSteering
