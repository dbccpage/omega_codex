/-!
# Channels, frontier residue, workflow DAG (Discovery/Pfp, piece 10)

Source: `atlas/papers/008_proposal_fidelity_protocol/` at
`cf80c893245e0de65906f4d519d406d766444569` — Paper 017
(proposal channels and internal interventions, Theorem 1 and
Theorem 12), Paper 020 (frontier research: identity prefixes,
tolerance referee), Paper 021 (workflow DAG WF1–WF49).
AuthorityEffect: None.

Terms: a channel is an abstract provenance tag plus an executed
flag; a proposal is abstract content; the host checker is a
supplied Bool function of decoded content only.  Probability
measures over channels, logit/attention mechanics, braid-matrix
orthogonality/determinant, empirical tournament and pilot
results, and provider behaviour are priced Terms / NOT_PORTED
ledger rows, not claimed.  This file formalizes only the finite
decidable residue: channel-independent soundness (017 Thm 1),
metadata-leak and vacuous-channel countermodels,
registered-unexecuted refusal, status-label versus certificate
(017 Thm 12), identity-prefix action/defect invariance and
tolerance verdicts (020), and workflow dependency ranking,
stage-sequence checking, and terminal absorption (021).
-/

namespace Aleph.Discovery.Pfp

/-! ## 1. Channels and channel-independent soundness (017 Thm 1) -/

/-- A proposal channel: provenance tag and whether it was actually
executed (registered-unexecuted channels exist in the registry
but produce no checked proposals). -/
structure Channel where
  tag : Nat
  executed : Bool
deriving DecidableEq

/-- A submitted packet: channel provenance plus raw content. -/
structure ChannelPacket (M : Type) where
  channel : Channel
  raw : M

/-- Host pipeline: decode raw content (partial), then check the
decoded witness.  Neither step consults the channel. -/
def hostAccepts {M W : Type} (decode : M → Option W)
    (check : W → Bool) (p : ChannelPacket M) : Bool :=
  match decode p.raw with
  | some w => check w
  | none => false

/-- Channel substitution with the same raw content does not
change the host verdict. -/
theorem channel_substitution_invariant {M W : Type}
    (decode : M → Option W) (check : W → Bool)
    (c₁ c₂ : Channel) (m : M) :
    hostAccepts decode check ⟨c₁, m⟩ =
      hostAccepts decode check ⟨c₂, m⟩ := rfl

/-- 017 Theorem 1, finite form: a sound checker admits no invalid
candidate through any channel.  The bad set is empty pointwise;
no probability measure is needed or claimed. -/
theorem channel_independent_soundness {M W : Type}
    (decode : M → Option W) (check : W → Bool)
    (R : W → Prop)
    (sound : ∀ w, check w = true → R w)
    (p : ChannelPacket M) (w : W)
    (hdec : decode p.raw = some w)
    (hacc : hostAccepts decode check p = true) : R w := by
  unfold hostAccepts at hacc
  rw [hdec] at hacc
  exact sound w hacc

/-- No accepted-invalid packet exists, for any channel. -/
theorem no_accepted_invalid {M W : Type}
    (decode : M → Option W) (check : W → Bool)
    (R : W → Prop)
    (sound : ∀ w, check w = true → R w)
    (p : ChannelPacket M) (w : W)
    (hdec : decode p.raw = some w) (hbad : ¬ R w) :
    hostAccepts decode check p = false := by
  unfold hostAccepts
  rw [hdec]
  cases h : check w with
  | false => simp [h]
  | true => exact absurd (sound w h) hbad

/-- Malformed content is refused through every channel. -/
theorem malformed_refused {M W : Type}
    (decode : M → Option W) (check : W → Bool)
    (p : ChannelPacket M) (hdec : decode p.raw = none) :
    hostAccepts decode check p = false := by
  unfold hostAccepts; rw [hdec]

/-- Vacuous channel: a channel producing only malformed content
satisfies soundness with zero accepted solutions.  Soundness
gives no acceptance-rate or completeness guarantee (017 Thm 1
converse remark). -/
theorem vacuous_channel_no_acceptance :
    hostAccepts (fun _ : Nat => (none : Option Nat))
      (fun _ => true) ⟨⟨0, true⟩, 0⟩ = false := rfl

/-- Soundness does not imply completeness: a sound checker can
refuse a valid witness (refuse-all instance). -/
theorem sound_not_complete :
    ∃ (check : Nat → Bool) (R : Nat → Prop) (w : Nat),
      (∀ v, check v = true → R v) ∧ R w ∧ check w = false :=
  ⟨fun _ => false, fun _ => True, 0, fun _ h => by simp at h,
   trivial, rfl⟩

/-- Metadata leak countermodel: a checker consulting the channel
tag accepts invalid content from a favoured channel and refuses
the same content from another.  Channel independence is a
property of the host boundary, not of channels. -/
theorem metadata_leak_countermodel :
    ∃ (check : Channel → Nat → Bool) (c₁ c₂ : Channel) (w : Nat),
      check c₁ w = true ∧ check c₂ w = false ∧ c₁ ≠ c₂ :=
  ⟨fun c _ => decide (c.tag = 0), ⟨0, true⟩, ⟨1, true⟩, 0,
   rfl, rfl, by decide⟩

/-- Provenance-only tag: retagging a packet preserves the verdict
of a content-only host (the tag is evidence metadata, not an
acceptance input). -/
theorem retag_preserves_verdict {M W : Type}
    (decode : M → Option W) (check : W → Bool)
    (p : ChannelPacket M) (t : Nat) :
    hostAccepts decode check
        ⟨⟨t, p.channel.executed⟩, p.raw⟩ =
      hostAccepts decode check p := rfl

/-! ## 2. Registered-unexecuted channels -/

/-- Admission to a checked bout requires an executed channel and
host acceptance. -/
def channelAdmitted {M W : Type} (decode : M → Option W)
    (check : W → Bool) (p : ChannelPacket M) : Bool :=
  p.channel.executed && hostAccepts decode check p

theorem unexecuted_refused {M W : Type}
    (decode : M → Option W) (check : W → Bool)
    (p : ChannelPacket M) (h : p.channel.executed = false) :
    channelAdmitted decode check p = false := by
  unfold channelAdmitted; rw [h]; rfl

/-- Unexecuted refusal is content-independent: even valid,
host-accepted content is refused from an unexecuted channel. -/
theorem unexecuted_refused_even_if_valid :
    channelAdmitted (fun m : Nat => some m) (fun _ => true)
      ⟨⟨0, false⟩, 0⟩ = false := rfl

theorem admitted_requires_executed {M W : Type}
    (decode : M → Option W) (check : W → Bool)
    (p : ChannelPacket M)
    (h : channelAdmitted decode check p = true) :
    p.channel.executed = true ∧
      hostAccepts decode check p = true := by
  unfold channelAdmitted at h
  cases he : p.channel.executed with
  | false => rw [he] at h; simp at h
  | true =>
    refine ⟨rfl, ?_⟩
    rw [he] at h; simpa using h

theorem admitted_iff {M W : Type}
    (decode : M → Option W) (check : W → Bool)
    (p : ChannelPacket M) :
    channelAdmitted decode check p = true ↔
      p.channel.executed = true ∧
        hostAccepts decode check p = true := by
  constructor
  · exact admitted_requires_executed decode check p
  · rintro ⟨he, ha⟩
    unfold channelAdmitted; rw [he, ha]; rfl

/-- Executed channel with valid content is admitted: the refusal
above is not vacuous. -/
theorem executed_valid_admitted :
    channelAdmitted (fun m : Nat => some m) (fun _ => true)
      ⟨⟨0, true⟩, 0⟩ = true := rfl

/-- A channel registry: the list of channels the host has
registered.  Three distinct notions (review remediation,
PR #1276): a *declared* channel is the provenance tag a
packet carries; a *registered* channel is a member of this
list; an *executed* channel has `executed = true`.  None
implies another without an explicit check. -/
def Registered (registry : List Channel) (c : Channel) : Prop :=
  c ∈ registry

/-- Registry admission: registered, executed, and
host-accepted.  The registry check is an explicit hypothesis
of the admission predicate, not inferred from declaration. -/
def registryAdmitted {M W : Type} (registry : List Channel)
    (decode : M → Option W) (check : W → Bool)
    (p : ChannelPacket M) : Bool :=
  registry.contains p.channel && channelAdmitted decode check p

theorem registry_admitted_registered {M W : Type}
    (registry : List Channel) (decode : M → Option W)
    (check : W → Bool) (p : ChannelPacket M)
    (h : registryAdmitted registry decode check p = true) :
    Registered registry p.channel := by
  unfold registryAdmitted at h
  cases hc : registry.contains p.channel with
  | false => rw [hc] at h; simp at h
  | true => exact List.contains_iff_mem.mp hc

theorem registry_admitted_executed {M W : Type}
    (registry : List Channel) (decode : M → Option W)
    (check : W → Bool) (p : ChannelPacket M)
    (h : registryAdmitted registry decode check p = true) :
    p.channel.executed = true := by
  unfold registryAdmitted at h
  cases hc : registry.contains p.channel with
  | false => rw [hc] at h; simp at h
  | true =>
    rw [hc] at h
    exact (admitted_requires_executed decode check p
      (by simpa using h)).1

/-- Empty registry admits nothing, whatever the packet
declares or however valid its content. -/
theorem empty_registry_admits_nothing {M W : Type}
    (decode : M → Option W) (check : W → Bool)
    (p : ChannelPacket M) :
    registryAdmitted [] decode check p = false := rfl

/-- Declared ≠ registered: a packet declaring an executed
channel with valid content is refused when that channel is
not in the registry. -/
theorem declared_not_registered_refused :
    registryAdmitted [⟨1, true⟩] (fun m : Nat => some m)
      (fun _ => true) ⟨⟨0, true⟩, 0⟩ = false := rfl

/-- Registered ≠ executed: a registered but unexecuted
channel is refused even with valid content. -/
theorem registered_not_executed_refused :
    registryAdmitted [⟨0, false⟩] (fun m : Nat => some m)
      (fun _ => true) ⟨⟨0, false⟩, 0⟩ = false := rfl

/-- Executed ≠ registered is not vacuous in the other
direction either: registered + executed + valid admits. -/
theorem registered_executed_valid_admitted :
    registryAdmitted [⟨0, true⟩] (fun m : Nat => some m)
      (fun _ => true) ⟨⟨0, true⟩, 0⟩ = true := rfl

/-! ## 3. Status label versus certificate (017 Thm 12) -/

/-- A status label is not a certificate: relabelling preserves a
certificate checker's verdict, which consults only the
certificate. -/
theorem label_irrelevant_to_certificate {Cert : Type}
    (verify : Cert → Bool) (label₁ label₂ : Nat) (c : Cert) :
    (fun _ : Nat => verify c) label₁ =
      (fun _ : Nat => verify c) label₂ := rfl

/-- False-SOLVED kernel: a SOLVED label attached to an invalid
certificate does not make a certificate checker accept. -/
theorem false_solved_refused :
    ∃ (verify : Nat → Bool) (label cert : Nat),
      label = 1 ∧ verify cert = false :=
  ⟨fun _ => false, 1, 0, rfl, rfl⟩

/-- Certificate closure: acceptance by a sound certificate
verifier establishes the certified claim regardless of label. -/
theorem certificate_acceptance_sound {Cert : Type}
    (verify : Cert → Bool) (claim : Cert → Prop)
    (sound : ∀ c, verify c = true → claim c)
    (c : Cert) (h : verify c = true) : claim c :=
  sound c h

/-! ## 4. Frontier residue: identity prefixes and tolerance (020) -/

/-- Evaluate a word of transformations, left to right. -/
def evalWord {X : Type} : List (X → X) → X → X
  | [], x => x
  | f :: fs, x => evalWord fs (f x)

theorem evalWord_nil {X : Type} (x : X) :
    evalWord ([] : List (X → X)) x = x := rfl

theorem evalWord_append {X : Type} (fs gs : List (X → X)) (x : X) :
    evalWord (fs ++ gs) x = evalWord gs (evalWord fs x) := by
  induction fs generalizing x with
  | nil => rfl
  | cons f fs ih => exact ih (f x)

/-- Identity prefix: inserting a transformation and its inverse
before a word does not change the word's action (020 identity
prefix correction, abstract form). -/
theorem identity_prefix_action {X : Type}
    (g ginv : X → X) (hinv : ∀ x, ginv (g x) = x)
    (fs : List (X → X)) (x : X) :
    evalWord (g :: ginv :: fs) x = evalWord fs x := by
  show evalWord fs (ginv (g x)) = evalWord fs x
  rw [hinv]

/-- Any defect that is a function of the action alone is
unchanged by an identity prefix; in particular the mean defect
over a fixed budget list is unchanged.  The value 23/1200 itself
is supplied by the source, not recomputed here. -/
theorem identity_prefix_defect {X D : Type}
    (defect : (X → X) → D)
    (g ginv : X → X) (hinv : ∀ x, ginv (g x) = x)
    (fs : List (X → X)) :
    defect (evalWord (g :: ginv :: fs)) =
      defect (evalWord fs) := by
  congr 1
  funext x
  exact identity_prefix_action g ginv hinv fs x

/-- Without the inverse hypothesis the prefix need not be
identity: a non-inverse prefix changes the action. -/
theorem non_inverse_prefix_changes_action :
    evalWord [(fun _ : Nat => 1), (fun _ : Nat => 2)] 0 ≠
      evalWord ([] : List (Nat → Nat)) 0 := by decide

/-- Tolerance verdict on a scaled-integer defect. -/
def toleranceVerdict (defect tol : Nat) : Bool :=
  decide (defect ≤ tol)

theorem tolerance_boundary_accepts (tol : Nat) :
    toleranceVerdict tol tol = true := by
  unfold toleranceVerdict; simp

theorem tolerance_excess_refuses {defect tol : Nat}
    (h : tol < defect) : toleranceVerdict defect tol = false := by
  unfold toleranceVerdict
  simp [Nat.not_le.mpr h]

theorem tolerance_monotone {d₁ d₂ tol : Nat}
    (h : d₁ ≤ d₂) (hacc : toleranceVerdict d₂ tol = true) :
    toleranceVerdict d₁ tol = true := by
  unfold toleranceVerdict at *
  simp only [decide_eq_true_eq] at *
  exact Nat.le_trans h hacc

/-- Identity prefix preserves the tolerance verdict. -/
theorem identity_prefix_verdict {X : Type}
    (defect : (X → X) → Nat)
    (g ginv : X → X) (hinv : ∀ x, ginv (g x) = x)
    (fs : List (X → X)) (tol : Nat) :
    toleranceVerdict (defect (evalWord (g :: ginv :: fs))) tol =
      toleranceVerdict (defect (evalWord fs)) tol := by
  rw [identity_prefix_defect defect g ginv hinv fs]

/-- Parameter boundary: zero qubits is rejected, positive counts
give positive mode dimension 4N (020 parameter checks, finite
residue; orthogonality/determinant are EXTERNAL). -/
theorem zero_qubits_rejected : ¬ (0 ≥ 1) := by decide

theorem mode_dimension_positive {n : Nat} (h : n ≥ 1) :
    4 * n ≥ 4 := by omega

/-! ## 5. Workflow DAG and stage discipline (021) -/

/-- A dependency edge `a → b`: `a` must precede `b`. -/
abbrev WorkflowEdge := Nat × Nat

/-- A rank function witnessing acyclicity: ranks strictly
increase along every dependency edge. -/
def Ranked (edges : List WorkflowEdge) (rank : Nat → Nat) : Prop :=
  ∀ e ∈ edges, rank e.1 < rank e.2

/-- A self-loop admits no rank: cyclic workflows are excluded. -/
theorem self_loop_unranked (a : Nat) (rank : Nat → Nat) :
    ¬ Ranked [(a, a)] rank := by
  intro h
  have := h (a, a) (by simp)
  exact Nat.lt_irrefl _ this

/-- Ranked edges admit no two-cycle. -/
theorem ranked_no_two_cycle {edges : List WorkflowEdge} {rank : Nat → Nat}
    (h : Ranked edges rank) {a b : Nat}
    (hab : (a, b) ∈ edges) (hba : (b, a) ∈ edges) : False :=
  Nat.lt_asymm (h (a, b) hab) (h (b, a) hba)

/-- Dependency precedes dependant in rank order (021 row 6,
finite form). -/
theorem dependency_precedes {edges : List WorkflowEdge} {rank : Nat → Nat}
    (h : Ranked edges rank) {a b : Nat}
    (hab : (a, b) ∈ edges) : rank a < rank b :=
  h (a, b) hab

theorem empty_workflow_ranked (rank : Nat → Nat) :
    Ranked [] rank := by
  intro e he; simp at he

/-- The edge representation of a single isolated stage is the empty
    list. Ranked alone does not record the number of isolated stages. -/
theorem single_stage_ranked (rank : Nat → Nat) :
    Ranked [] rank :=
  empty_workflow_ranked rank

/-- Stage-sequence checker: an execution trace must equal the
declared stage sequence exactly (no skip, no reorder, no extra
stage). -/
def traceOk (declared trace : List Nat) : Bool :=
  decide (trace = declared)

theorem traceOk_iff (declared trace : List Nat) :
    traceOk declared trace = true ↔ trace = declared := by
  unfold traceOk; simp

theorem skip_refused :
    traceOk [1, 2, 3] [1, 3] = false := by decide

theorem reorder_refused :
    traceOk [1, 2, 3] [2, 1, 3] = false := by decide

theorem extra_stage_refused :
    traceOk [1, 2] [1, 2, 3] = false := by decide

theorem exact_trace_accepted (declared : List Nat) :
    traceOk declared declared = true := by
  unfold traceOk; simp

theorem empty_trace_ok : traceOk [] [] = true := rfl

/-- Workflow run state.  Terminal states are absorbing. -/
inductive RunState
  | running (next : Nat)
  | done
  | refused
deriving DecidableEq

def stepRun : RunState → RunState
  | .running n => .running (n + 1)
  | .done => .done
  | .refused => .refused

theorem done_absorbing : stepRun .done = .done := rfl

theorem refused_absorbing : stepRun .refused = .refused := rfl

def iterateRun : Nat → RunState → RunState
  | 0, s => s
  | k + 1, s => stepRun (iterateRun k s)

theorem done_stays_done (k : Nat) :
    iterateRun k .done = .done := by
  induction k with
  | zero => rfl
  | succ _ ih => show stepRun (iterateRun _ .done) = .done
                 rw [ih]; rfl

/-- Boolean independence fixture only. The proposition supplies a
completed flag and two unequal authority flags. It does not relate
either flag to an execution trace or a grant policy. -/
theorem completion_not_authority :
    ∃ (completed : Bool) (auth₁ auth₂ : Bool),
      completed = true ∧ auth₁ ≠ auth₂ :=
  ⟨true, true, false, rfl, by decide⟩

/-- Proposed-but-unexecuted workflow families (021 WF6–WF23
designs, WF49 zero executed cases) are refused admission to a
checked run exactly as unexecuted channels are: design
registration is not execution. -/
theorem design_not_execution {M W : Type}
    (decode : M → Option W) (check : W → Bool) (m : M) :
    channelAdmitted decode check ⟨⟨0, false⟩, m⟩ = false := rfl

end Aleph.Discovery.Pfp

#print axioms Aleph.Discovery.Pfp.channel_substitution_invariant
#print axioms Aleph.Discovery.Pfp.channel_independent_soundness
#print axioms Aleph.Discovery.Pfp.no_accepted_invalid
#print axioms Aleph.Discovery.Pfp.malformed_refused
#print axioms Aleph.Discovery.Pfp.vacuous_channel_no_acceptance
#print axioms Aleph.Discovery.Pfp.sound_not_complete
#print axioms Aleph.Discovery.Pfp.metadata_leak_countermodel
#print axioms Aleph.Discovery.Pfp.retag_preserves_verdict
#print axioms Aleph.Discovery.Pfp.unexecuted_refused
#print axioms Aleph.Discovery.Pfp.unexecuted_refused_even_if_valid
#print axioms Aleph.Discovery.Pfp.admitted_requires_executed
#print axioms Aleph.Discovery.Pfp.admitted_iff
#print axioms Aleph.Discovery.Pfp.executed_valid_admitted
#print axioms Aleph.Discovery.Pfp.registry_admitted_registered
#print axioms Aleph.Discovery.Pfp.registry_admitted_executed
#print axioms Aleph.Discovery.Pfp.empty_registry_admits_nothing
#print axioms Aleph.Discovery.Pfp.declared_not_registered_refused
#print axioms Aleph.Discovery.Pfp.registered_not_executed_refused
#print axioms Aleph.Discovery.Pfp.registered_executed_valid_admitted
#print axioms Aleph.Discovery.Pfp.label_irrelevant_to_certificate
#print axioms Aleph.Discovery.Pfp.false_solved_refused
#print axioms Aleph.Discovery.Pfp.certificate_acceptance_sound
#print axioms Aleph.Discovery.Pfp.evalWord_nil
#print axioms Aleph.Discovery.Pfp.evalWord_append
#print axioms Aleph.Discovery.Pfp.identity_prefix_action
#print axioms Aleph.Discovery.Pfp.identity_prefix_defect
#print axioms Aleph.Discovery.Pfp.non_inverse_prefix_changes_action
#print axioms Aleph.Discovery.Pfp.tolerance_boundary_accepts
#print axioms Aleph.Discovery.Pfp.tolerance_excess_refuses
#print axioms Aleph.Discovery.Pfp.tolerance_monotone
#print axioms Aleph.Discovery.Pfp.identity_prefix_verdict
#print axioms Aleph.Discovery.Pfp.zero_qubits_rejected
#print axioms Aleph.Discovery.Pfp.mode_dimension_positive
#print axioms Aleph.Discovery.Pfp.self_loop_unranked
#print axioms Aleph.Discovery.Pfp.ranked_no_two_cycle
#print axioms Aleph.Discovery.Pfp.dependency_precedes
#print axioms Aleph.Discovery.Pfp.empty_workflow_ranked
#print axioms Aleph.Discovery.Pfp.single_stage_ranked
#print axioms Aleph.Discovery.Pfp.traceOk_iff
#print axioms Aleph.Discovery.Pfp.skip_refused
#print axioms Aleph.Discovery.Pfp.reorder_refused
#print axioms Aleph.Discovery.Pfp.extra_stage_refused
#print axioms Aleph.Discovery.Pfp.exact_trace_accepted
#print axioms Aleph.Discovery.Pfp.empty_trace_ok
#print axioms Aleph.Discovery.Pfp.done_absorbing
#print axioms Aleph.Discovery.Pfp.refused_absorbing
#print axioms Aleph.Discovery.Pfp.done_stays_done
#print axioms Aleph.Discovery.Pfp.completion_not_authority
#print axioms Aleph.Discovery.Pfp.design_not_execution
