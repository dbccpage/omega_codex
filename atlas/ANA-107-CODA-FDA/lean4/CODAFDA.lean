namespace CODAFDA

universe u v w

structure Regime (P : Type u) (E : Type v) (G : Type w) where
  verifies : P → E → Prop
  recordedGrant : G → P → Prop
  truth : P → Prop
  entitled : G → P → Prop

def Standing {P E G : Type _} (R : Regime P E G) (g : G) (p : P) : Prop :=
  (∃ e, R.verifies p e) ∧ R.recordedGrant g p

/-- FDA-T7: Standing is sound under two extra hypotheses (verifier soundness and grant soundness). -/
theorem standing_sound {P E G : Type _} (R : Regime P E G)
    (verifierSound : ∀ p e, R.verifies p e → R.truth p)
    (grantSound : ∀ g p, R.recordedGrant g p → R.entitled g p)
    {g : G} {p : P} (standing : Standing R g p) : R.truth p ∧ R.entitled g p := by
  obtain ⟨⟨e, he⟩, hg⟩ := standing
  exact ⟨verifierSound p e he, grantSound g p hg⟩

theorem authority_not_observation :
    ¬ CODAFDA.Factors (fun _ : Bool => ()) (fun authorized : Bool => authorized) := by
  exact CODAFDA.collision_obstructs_factor (x := false) (y := true) rfl (by decide)

/-- FDA-T8: Untrusted verifier countermodel — standing holds but truth fails without soundness hypotheses. -/
theorem untrusted_verifier_countermodel :
    ∃ R : Regime Unit Unit Unit, Standing R () () ∧ ¬ R.truth () := by
  exact ⟨⟨fun _ _ => True, fun _ _ => True, fun _ => False, fun _ _ => True⟩,
    ⟨⟨(), trivial⟩, trivial⟩, id⟩

theorem replay_standing {P E G : Type _} (R S : Regime P E G)
    (verify : ∀ p e, R.verifies p e → S.verifies p e)
    (grant : ∀ g p, R.recordedGrant g p → S.recordedGrant g p)
    {p : P} {g : G} (h : Standing R g p) : Standing S g p := by
  obtain ⟨⟨e, he⟩, hg⟩ := h
  exact ⟨⟨e, verify p e he⟩, grant g p hg⟩

/-- Stages are separate supplied maps; the result type exposes refusal. -/
structure Pipeline (P S X E T F : Type _) where
  route : P → Except F S
  descend : S → P → Except F X
  verify : S → X → Except F E
  terminalize : S → X → E → Except F T

def Pipeline.run {P S X E T F : Type _} (R : Pipeline P S X E T F) (p : P) : Except F T :=
  match R.route p with
  | .error f => .error f
  | .ok s => match R.descend s p with
    | .error f => .error f
    | .ok x => match R.verify s x with
      | .error f => .error f
      | .ok e => R.terminalize s x e

/-- FDA-T5: A successful terminal has an intermediate execution history. -/
theorem terminal_has_history {P S X E T F : Type _} (R : Pipeline P S X E T F)
    {p : P} {t : T} (h : R.run p = .ok t) :
    ∃ s x e, R.route p = .ok s ∧ R.descend s p = .ok x ∧
      R.verify s x = .ok e ∧ R.terminalize s x e = .ok t := by
  cases hs : R.route p with
  | error f => simp [Pipeline.run, hs] at h
  | ok s =>
    cases hx : R.descend s p with
    | error f => simp [Pipeline.run, hs, hx] at h
    | ok x =>
      cases he : R.verify s x with
      | error f => simp [Pipeline.run, hs, hx, he] at h
      | ok e =>
        exact ⟨s,x,e,rfl,hx,he,by simpa [Pipeline.run,hs,hx,he] using h⟩

/-- FDA-T6: A routing refusal persists and cannot be overwritten by later stages. -/
theorem routing_refusal_persists {P S X E T F : Type _} (R : Pipeline P S X E T F)
    {p : P} {f : F} (h : R.route p = .error f) : R.run p = .error f := by
  simp [Pipeline.run,h]

end CODAFDA


/-!
CodaReconstruction.Foundations

Self-contained mathematical foundation definitions and theorems for CODA reconstruction.
Zero external dependencies; ordinary Lean 4 kernel only.
AuthorityEffect: None.
-/

namespace CODAFDA

universe u v w

def Factors {X : Type u} {P : Type v} {Y : Type w}
    (p : X → P) (q : X → Y) : Prop :=
  ∃ g : P → Y, ∀ x, g (p x) = q x

def FiberConstant {X : Type u} {P : Type v} {Y : Type w}
    (p : X → P) (q : X → Y) : Prop :=
  ∀ x y, p x = p y → q x = q y

theorem factor_implies_constant {X : Type u} {P : Type v} {Y : Type w}
    {p : X → P} {q : X → Y} (h : Factors p q) : FiberConstant p q := by
  obtain ⟨g, hg⟩ := h
  intro x y hxy
  rw [← hg x, ← hg y, hxy]

theorem collision_obstructs_factor {X : Type u} {P : Type v} {Y : Type w}
    {p : X → P} {q : X → Y} {x y : X}
    (same : p x = p y) (different : q x ≠ q y) : ¬ Factors p q := by
  intro h
  exact different (factor_implies_constant h x y same)

end CODAFDA


/-!
Bounded FDA authority core.

This module defines the authority-facing five-field packet, the seven halt
guards, and the dependent authority witness. It formalizes definitional
firewalls: no packet, no authority-bearing terminalizer path, a refusal path,
or a generated candidate without that path cannot inhabit `Authority`.

It does not model FOC verifier soundness, construct an admissible packet,
derive the full trace-packet projection, or establish a categorical firewall.
-/

namespace GTFDA

universe u

/- Five-field authority-facing descent packet. -/

structure DescentPacket (Terminal : Type u) : Type (u + 1) where
  K : Type u
  E : K -> Type u
  V : (k : K) -> E k -> Type u
  tau : {k : K} -> {e : E k} -> V k e -> Terminal
  Lambda : {k : K} -> (e : E k) -> V k e -> Type u

/-- Countermodel to reading type-level packet emptiness as absent input. -/
def emptyCarrierPacket (Terminal : Type) : DescentPacket Terminal where
  K := Empty
  E := fun _ => Empty
  V := fun _ _ => Empty
  tau := fun {k} {_} _ => Empty.elim k
  Lambda := fun {k} _ _ => Empty.elim k

theorem packet_type_nonempty (Terminal : Type) : Nonempty (DescentPacket Terminal) :=
  ⟨emptyCarrierPacket Terminal⟩

/-
The richer eight-field FOC trace packet remains externally owned and opaque
here. A relationship to the FDA packet exists only when this projection
witness is explicitly supplied; field-name similarity creates no alias.
-/
structure DeclaredTraceProjection
    (TracePacket : Type u)
    (Terminal : Type u) : Type (u + 1) where
  project : TracePacket -> DescentPacket Terminal

/- Seven closed halt guards. -/

structure HaltGuards where
  accepted : Prop
  deterministic : Prop
  zeroResidualMass : Prop
  exhaustive : Prop
  skeletonPreserving : Prop
  noPendingLift : Prop
  noRefusal : Prop

def IsAuth (guards : HaltGuards) : Prop :=
  guards.accepted ∧
    guards.deterministic ∧
    guards.zeroResidualMass ∧
    guards.exhaustive ∧
    guards.skeletonPreserving ∧
    guards.noPendingLift ∧
    guards.noRefusal

abbrev SealedPipeline
    (Proposal Terminal Refusal : Type u) : Type (u + 1) :=
  DescentPacket Terminal -> Proposal -> Sum Terminal Refusal

/-
Authority is a terminal together with the exact pipeline path and the
seven-guard witness. The packet and proposal are indices, not fields that
can be omitted by a caller.
-/
structure Authority
    {Proposal Terminal Refusal : Type u}
    (pipeline : SealedPipeline Proposal Terminal Refusal)
    (guards : Terminal -> HaltGuards)
    (packet : DescentPacket Terminal)
    (proposal : Proposal) : Type (u + 1) where
  terminal : Terminal
  terminalizerPath : pipeline packet proposal = Sum.inl terminal
  isAuth : IsAuth (guards terminal)

/-
A generated candidate may carry a claimed terminal and even a valid guard
witness. It remains definitionally distinct from `Authority` because it has no
pipeline path.
-/
structure GeneratedCandidate
    (Terminal : Type u)
    (guards : Terminal -> HaltGuards) where
  terminal : Terminal
  isAuth : IsAuth (guards terminal)

/- An operational input may omit its packet. This records actual supplied
   input separately from existence of a value of the packet type. -/
structure SuppliedAuthority
    {Proposal Terminal Refusal : Type u}
    (pipeline : SealedPipeline Proposal Terminal Refusal)
    (guards : Terminal -> HaltGuards)
    (input : Option (DescentPacket Terminal))
    (proposal : Proposal) : Type (u + 1) where
  packet : DescentPacket Terminal
  supplied : input = some packet
  authority : Authority pipeline guards packet proposal

theorem missing_supplied_packet_non_creation
    {Proposal Terminal Refusal : Type u}
    (pipeline : SealedPipeline Proposal Terminal Refusal)
    (guards : Terminal -> HaltGuards) (proposal : Proposal) :
    ¬ Nonempty (SuppliedAuthority pipeline guards none proposal) := by
  rintro ⟨standing⟩
  cases standing.supplied

/- Historical type-existence implication. Its premise is never satisfied:
   DescentPacket permits an empty K. It does not model a missing input. -/

theorem uniform_non_creation
    {Proposal Terminal Refusal : Type u}
    (pipeline : SealedPipeline Proposal Terminal Refusal)
    (guards : Terminal -> HaltGuards)
    (hNoPacket : ¬ Nonempty (DescentPacket Terminal)) :
    ¬ ∃ packet : DescentPacket Terminal,
        ∃ proposal : Proposal,
          Nonempty (Authority pipeline guards packet proposal) := by
  rintro ⟨packet, _, _⟩
  exact hNoPacket ⟨packet⟩

/- No authority value exists when every terminal path is absent. -/
theorem authority_non_construction
    {Proposal Terminal Refusal : Type u}
    {pipeline : SealedPipeline Proposal Terminal Refusal}
    {guards : Terminal -> HaltGuards}
    {packet : DescentPacket Terminal}
    {proposal : Proposal}
    (hNoTerminalPath :
      ∀ terminal : Terminal, pipeline packet proposal ≠ Sum.inl terminal) :
    ¬ Nonempty (Authority pipeline guards packet proposal) := by
  rintro ⟨authority⟩
  exact hNoTerminalPath authority.terminal authority.terminalizerPath

/- Encode/decode canary: a refusal branch cannot be authority. -/
theorem refusal_non_creation
    {Proposal Terminal Refusal : Type u}
    {pipeline : SealedPipeline Proposal Terminal Refusal}
    {guards : Terminal -> HaltGuards}
    {packet : DescentPacket Terminal}
    {proposal : Proposal}
    (refusal : Refusal)
    (hRefusal : pipeline packet proposal = Sum.inr refusal) :
    ¬ Nonempty (Authority pipeline guards packet proposal) := by
  apply authority_non_construction
  intro terminal hTerminal
  have hAbsurd :
      (Sum.inr refusal : Sum Terminal Refusal) = Sum.inl terminal :=
    hRefusal.symm.trans hTerminal
  nomatch hAbsurd

/-
Bounded core: even a generated candidate with valid guards cannot be
identified with authority when its exact terminalizer path is absent.
-/
theorem authority_non_generation
    {Proposal Terminal Refusal : Type u}
    {pipeline : SealedPipeline Proposal Terminal Refusal}
    {guards : Terminal -> HaltGuards}
    {packet : DescentPacket Terminal}
    {proposal : Proposal}
    (candidate : GeneratedCandidate Terminal guards)
    (hNoPath : pipeline packet proposal ≠ Sum.inl candidate.terminal) :
    ¬ ∃ authority : Authority pipeline guards packet proposal,
        authority.terminal = candidate.terminal := by
  rintro ⟨authority, hTerminal⟩
  apply hNoPath
  exact authority.terminalizerPath.trans
    (congrArg
      (fun terminal : Terminal => (Sum.inl terminal : Sum Terminal Refusal))
      hTerminal)

/- Seven-guard negative canary, independent of terminalizer-path failure. -/
theorem failed_guard_non_creation
    {Proposal Terminal Refusal : Type u}
    {pipeline : SealedPipeline Proposal Terminal Refusal}
    {guards : Terminal -> HaltGuards}
    {packet : DescentPacket Terminal}
    {proposal : Proposal}
    (terminal : Terminal)
    (hFailed : ¬ IsAuth (guards terminal)) :
    ¬ ∃ authority : Authority pipeline guards packet proposal,
        authority.terminal = terminal := by
  rintro ⟨authority, hTerminal⟩
  apply hFailed
  exact hTerminal ▸ authority.isAuth

end GTFDA


import GtfdaAuthorityCore

/-!
Axiom audit for the FDA authority-core firewall.
-/

#check GTFDA.DescentPacket
#check GTFDA.DeclaredTraceProjection
#check GTFDA.HaltGuards
#check GTFDA.IsAuth
#check GTFDA.Authority
#check GTFDA.GeneratedCandidate

#print axioms GTFDA.uniform_non_creation
#print axioms GTFDA.authority_non_construction
#print axioms GTFDA.refusal_non_creation
#print axioms GTFDA.authority_non_generation
#print axioms GTFDA.failed_guard_non_creation

#check GTFDA.SuppliedAuthority
#print axioms GTFDA.missing_supplied_packet_non_creation


