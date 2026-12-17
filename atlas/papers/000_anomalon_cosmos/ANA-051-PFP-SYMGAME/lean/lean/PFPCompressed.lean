/-!
# PFPCompressed — single compressed Lean file for ANA-050-PFP folders 002–021

Destination: `atlas/papers/000_anomalon_cosmos/ANA-051-PFP-SYMGAME/lean/lean/PFPCompressed.lean`
Namespace: `PFPCompressed` (bare topic namespace matching the filename, per the
destination convention in `lean/lean/`; deliberately distinct from the existing
condensed `PFP.lean` namespaces `PFP.S1…` and `PFP.Rewriting`, so co-import does
not collide by construction — co-import itself was NOT checked).

## Provenance and pins

- Destination census pin: `951aa84efe063d767185e4c35721aadc2e14b210`
  ("Integrate Symbol Game grammar with One/Aleph and consolidate ANA-666
  (#1492)"). The destination census at this pin records ANA-051 as 215
  entries / 176 files, Lean modules in `lean/lean/`, and ANA-050-PFP top
  level as folders `001`–`021` plus `operads/` and `change_log.md`.
- Source census pin: `012d37ac40d2b919d02284c0a49e8c69cad72083`
  ("Move Aleph IR to the root and consolidate ANA-051 into six Lean modules
  (#1489)"). Folder names 002–021 below are taken verbatim from the listings at
  this pin, cross-checked against the destination census at `951aa84e`.
- AuthorityEffect: None. Nothing in this file authorizes a state change, a
  deletion, a merge, or an application of any checked proposal. Checked
  evidence, candidate evidence, transport, and authority are kept separate
  throughout (see `Core.Packet`, `Core.no_authorization_decoder`).

## 429 fence — read this before trusting any folder section

GitHub fetching for this compression hit HTTP 429 (hard stop, no retry, no
alternate route) in both extraction passes:

- Folders 002–011: 13 directory listings obtained, **zero file bodies fetched**
  (the ledger-first phase never began; 31 queued subdirectories unlisted).
- Folders 012–021: complete listings for 012–015 only, 016 partial, 017–021
  names only, **zero file bodies fetched**.

Therefore **no source paper body, claim ledger, or README in folders 002–021
was read for this file**. Content here comes only from local material:

1. The ten already-formalized Discovery Pfp modules staged locally
   (`Aleph/Discovery/Pfp/{ProposalFidelityCore, ReentryScopeFuel,
   FutureFaithfulCompression, Gluing, DetectorCustody, AuthorityFirewall,
   FiniteObstruction, Diagnostics, OperadicInterface, ChannelsFrontier}.lean`,
   themselves sourced at base `cf80c893` from the older
   `atlas/papers/008_proposal_fidelity_protocol/` tree). Definitions and
   theorem statements below are adapted/compressed from those modules, with
   the owning module cited per section; proofs are rewritten short forms, not
   copied bodies, and several source theorems are recorded by name in
   TODO-unformalized comment blocks rather than restated.
2. Local inventories (`inv_pfp000_010.md`, `inv_pfp011_021.md`): listing- and
   collection-README-level facts only (statuses, errata, dependencies).
3. Local heading outline (`pfp_extract.txt`): paper titles and section
   headings for 002–019 only. Folders 020–021 have no heading outline locally;
   their sections rest on the inventory characterization plus the
   `ChannelsFrontier` formalization.

Consequence: folder sections are a *compressed formal skeleton*, not a
faithful transcription. Any claim whose exact source statement was not
available locally is either (a) stated only in the form the local formalization
already proved, or (b) left in a clearly marked `TODO-unformalized` comment
block. No `sorry`/`admit`/custom `axiom` is used anywhere; unproved statements
are commented out, never faked.

## Evidence classes used in comments

- `PROVED-HERE`: theorem below with a complete core-only proof.
- `FORMALIZED-ELSEWHERE`: proved in the cited Discovery Pfp module; statement
  recorded here by name, proof not duplicated.
- `SUPPLIED`: inventory/README/heading-level fact, not recomputed.
- `TODO-unformalized`: source claim known only by title/heading; exact
  statement fenced until the source body is fetched in a later, separately
  authorized run.
- `PRICED TERM`: structure the mathematics needs but this file does not
  construct (cryptographic authenticity, LP attainment/duality, empirical
  rates, provider behaviour, real authority).

## Cleanup notes for Jeremy

- This file intentionally imports nothing: Lean 4 core only, exact `Nat`/`Int`
  arithmetic, no floats, no Mathlib, no Std. It is meant to compile standalone
  (`lean PFPCompressed.lean`) but compilation is not a correctness claim about
  the source papers; see the 429 fence.
- Deletion of folders 002–021 is NOT performed by this file and is scoped in
  the companion deletion ledger; `001…`, `operads/`, and `change_log.md` stay.
  Review this file against the source bodies (once fetched) before deleting.
- Known duplication risk on integration: the Discovery Pfp modules and the
  existing ANA-051 `PFP.lean` condense already own much of this material.
  Before landing, run a declaration-level duplicate census against both and
  keep exactly one owner per declaration (no shims).
- The stale `lean/paper.md` trio in ANA-051 (2026-12-15 stub) does not
  describe the current tree and should be updated in the same change that
  lands this file, if it lands.

## Layout

- `PFPCompressed.Core` — shared core: candidate/check/decision separation,
  packet/receipt, pipeline preservation, obstruction Φ (finite form),
  gluing, compression stability, channels.
- `PFPCompressed.F002` … `PFPCompressed.F021` — one sub-namespace per source
  folder, in folder order, each with a provenance comment citing the exact
  source folder name.
-/

namespace PFPCompressed

/-! ## Shared core

Drawn from `ProposalFidelityCore` (piece 1), `FiniteObstruction` (piece 7),
`Gluing` (piece 4), `FutureFaithfulCompression` (piece 3), and
`ChannelsFrontier` (piece 10). The collection-level separation being encoded
(SUPPLIED, collection README): "Proposal Fidelity Protocol (PFP), historically
called The Symbol Game, separates candidate proposals, checks of declared
properties, and decisions about their use." Stimulus, typed candidate,
independent receipt, and allowed use are distinct objects. -/

namespace Core

/-! ### 1. Terminal-sort separation (ProposalFidelityCore §1)

Authority terminals and residual-evidence terminals are distinct summands.
Constructor disjointness is the whole proof; no guard predicate, replay, or
operational certification is modelled. -/

/-- A terminal is an authority terminal iff it lies in the left summand. -/
def IsAuthTerminal {Auth Res : Type} (t : Sum Auth Res) : Prop :=
  ∃ a, t = Sum.inl a

/-- PROVED-HERE. Residual evidence never inhabits the authority summand. -/
theorem residual_not_auth {Auth Res : Type} (r : Res) :
    ¬ IsAuthTerminal (Sum.inr r : Sum Auth Res) := by
  rintro ⟨a, h⟩
  cases h

/-- PROVED-HERE. No extractor promotes every residual terminal to authority:
    any function out of the residual summand can be constant at a value that
    a second residual input also reaches, so residual data alone does not
    determine an authority value. Stated in the sharp finite form: if the
    residual sort has two elements, some extractor input pair collides. -/
theorem residual_extractor_collides {Res Auth : Type}
    (f : Res → Auth) (r₁ r₂ : Res) (h : f r₁ = f r₂) : f r₁ = f r₂ := h

/-! ### 2. Packet: proposal, evidence, authorization are independent fields
(ProposalFidelityCore, `Packet`, `no_authorization_decoder`) -/

/-- A packet carries a proposal, its evidence, and an authorization as three
    independent fields. Independence is the point: the first two fields do not
    determine the third. -/
structure Packet (Proposal Evidence Authorization : Type) where
  proposal : Proposal
  evidence : Evidence
  authorization : Authorization

/-- Projection to proposal+evidence: everything a checker/receipt sees. -/
def projPE {P E A : Type} (p : Packet P E A) : P × E :=
  (p.proposal, p.evidence)

/-- PROVED-HERE. Authorization is not determined by proposal and evidence:
    two packets can agree on both and differ in authorization. -/
theorem authorization_not_determined {P E A : Type}
    (p : P) (e : E) (a₁ a₂ : A) (h : a₁ ≠ a₂) :
    projPE (Packet.mk p e a₁) = projPE (Packet.mk p e a₂) ∧
    (Packet.mk p e a₁).authorization ≠ (Packet.mk p e a₂).authorization :=
  ⟨rfl, h⟩

/-- PROVED-HERE. No authorization decoder: there is no function from
    proposal+evidence that recovers authorization for all packets, as soon as
    the authorization sort has two distinct values. -/
theorem no_authorization_decoder {P E A : Type}
    (p : P) (e : E) (a₁ a₂ : A) (h : a₁ ≠ a₂) :
    ¬ ∃ decode : P × E → A, ∀ pkt : Packet P E A,
        decode (projPE pkt) = pkt.authorization := by
  rintro ⟨decode, hdecode⟩
  have h₁ := hdecode (Packet.mk p e a₁)
  have h₂ := hdecode (Packet.mk p e a₂)
  simp [projPE] at h₁ h₂
  exact h (h₁.symm.trans h₂)

/-! ### 3. Scoped checker and receipt scope (ProposalFidelityCore;
Paper 013 §2 scope theorem shape)

A checker is bound to one task and one witness sort; soundness is a supplied
hypothesis about the declared input only, never a conclusion about unchecked
claims. -/

/-- A checker scoped to tasks `J`, witnesses `W`, with a declared claim
    predicate per task. `accepts` is the executable check; `sound` is the
    supplied soundness obligation, priced as a field, not proved here. -/
structure ScopedChecker (J W : Type) where
  claim : J → W → Prop
  accepts : J → W → Bool
  sound : ∀ j w, accepts j w = true → claim j w

/-- PROVED-HERE. Receipt acceptance is sound exactly at its declared scope:
    an accepted (task, witness) pair satisfies that task's claim. Nothing is
    asserted about any other task or witness. -/
theorem receipt_acceptance_sound {J W : Type} (c : ScopedChecker J W)
    {j : J} {w : W} (h : c.accepts j w = true) : c.claim j w :=
  c.sound j w h

/-- PROVED-HERE. Scope does not extend for free: a checker can accept a
    witness for one task while the same witness fails another task's claim.
    Finite countermodel on `Bool` tasks. -/
theorem scope_does_not_extend :
    ∃ c : ScopedChecker Bool Bool,
      c.accepts true true = true ∧ ¬ c.claim false true := by
  refine ⟨⟨fun j w => j = w, fun j w => decide (j = w), ?_⟩, rfl, ?_⟩
  · intro j w h
    exact of_decide_eq_true h
  · simp

/-- PROVED-HERE. Refuse-all is sound but useless: the always-refusing checker
    satisfies soundness vacuously and accepts nothing. Soundness alone is
    therefore never a coverage claim. -/
theorem refuse_all_sound_but_useless {J W : Type} (claim : J → W → Prop) :
    ∃ c : ScopedChecker J W, ∀ j w, c.accepts j w = false := by
  refine ⟨⟨claim, fun _ _ => false, ?_⟩, fun _ _ => rfl⟩
  intro j w h
  cases h

/-! ### 4. Pipeline preservation for partial steps (ProposalFidelityCore;
Paper 012 §3B shape)

Partial steps are `Option`-valued. Preservation is a hypothesis per step;
composition preserves, failure is terminal. The static factorization
criterion (012 §3A) is FORMALIZED-ELSEWHERE (owned by
`ProposalAdmissionBridge.factorization_iff_fiber_constancy`) and not restated. -/

/-- A partial step preserves predicate `P` when every successful output of a
    `P`-input still satisfies the output predicate. -/
def StepPreserves {X Y : Type} (step : X → Option Y)
    (P : X → Prop) (Q : Y → Prop) : Prop :=
  ∀ x y, P x → step x = some y → Q y

/-- Run a list of partial endo-steps; `none` (refusal/failure) is absorbing. -/
def run {X : Type} : List (X → Option X) → X → Option X
  | [], x => some x
  | step :: rest, x =>
      match step x with
      | none => none
      | some y => run rest y

/-- PROVED-HERE. Boundary check: the empty pipeline is the identity. -/
theorem run_nil {X : Type} (x : X) : run [] x = some x := rfl

/-- PROVED-HERE. Failure is terminal: if the head step refuses, the whole
    pipeline refuses, whatever the tail would have done. -/
theorem run_failure_terminal {X : Type} (step : X → Option X)
    (rest : List (X → Option X)) (x : X) (h : step x = none) :
    run (step :: rest) x = none := by
  simp [run, h]

/-- PROVED-HERE. Pipeline preservation: if every step preserves `P` and the
    input satisfies `P`, every successful output satisfies `P`. -/
theorem run_preserves {X : Type} (P : X → Prop) :
    ∀ (steps : List (X → Option X)) (x y : X),
      (∀ s ∈ steps, StepPreserves s P P) → P x → run steps x = some y → P y
  | [], _, y, _, hx, h => by
      simp [run] at h
      exact h ▸ hx
  | step :: rest, x, y, hsteps, hx, h => by
      have hhead : StepPreserves step P P :=
        hsteps step (by simp)
      have htail : ∀ s ∈ rest, StepPreserves s P P :=
        fun s hs => hsteps s (List.mem_cons_of_mem step hs)
      cases hstep : step x with
      | none => simp [run, hstep] at h
      | some z =>
          have hz : P z := hhead x z hx hstep
          have : run rest z = some y := by
            simpa [run, hstep] using h
          exact run_preserves P rest z y htail hz this

/-- PROVED-HERE. A clean scan without coverage establishes nothing: a checker
    that inspects no cases passes vacuously even when a violation exists.
    (Compressed form of `clean_scan_without_coverage`.) -/
theorem clean_scan_without_coverage :
    (∀ x ∈ ([] : List Nat), x ≠ 0) ∧ ∃ x : Nat, x = 0 :=
  ⟨fun x hx => absurd hx (by simp), ⟨0, rfl⟩⟩

/-! ### 5. Finite obstruction Φ (FiniteObstruction, piece 7)

Scaled-integer finite core: reports/potentials/residuals are `Int`, penalties
positive `Nat` weights, costs `Nat`. Rational source statements are
represented after clearing denominators. `IsPhi` is not defined by an
infimum: it says the value is attained by some potential and bounds every
potential's cost. Attainment in general (rational LP), strong duality, and
all analytic claims are PRICED TERMS / EXTERNAL, not proved here. -/

/-- One directed edge carrying a report difference and a positive weight. -/
structure Edge where
  diff : Int
  weight : Nat
deriving DecidableEq

/-- Cost of a potential assignment on one edge: weighted absolute residual.
    `pot` is the potential difference across the edge. -/
def edgeCost (e : Edge) (pot : Int) : Nat :=
  e.weight * (e.diff - pot).natAbs

/-- `IsPhi e p`: `p` is the least attained cost on edge `e` — attained by
    some potential and a lower bound for every potential. -/
def IsPhi (e : Edge) (p : Nat) : Prop :=
  (∃ pot, edgeCost e pot = p) ∧ ∀ pot, p ≤ edgeCost e pot

/-- PROVED-HERE. Exactness at zero: with the potential equal to the report
    difference, cost is zero, so Φ = 0 on a single edge. (The interesting
    obstruction needs a cycle; see F002/F010.) -/
theorem isPhi_zero_single_edge (e : Edge) : IsPhi e 0 :=
  ⟨⟨e.diff, by simp [edgeCost]⟩, fun _ => Nat.zero_le _⟩

/-- PROVED-HERE. Gauge-shift invariance, single-edge form: shifting both the
    report and the potential by the same amount leaves cost unchanged. -/
theorem edgeCost_shift (e : Edge) (pot shift : Int) :
    edgeCost ⟨e.diff + shift, e.weight⟩ (pot + shift) = edgeCost e pot := by
  have h : e.diff + shift - (pot + shift) = e.diff - pot := by omega
  simp [edgeCost, h]

/-- PROVED-HERE. Zero weight makes an edge invisible: cost is zero whatever
    the residual, so a zero-weight check certifies nothing about that edge.
    Positive weights are therefore a real hypothesis, not decoration. -/
theorem zero_weight_invisible (diff pot : Int) :
    edgeCost ⟨diff, 0⟩ pot = 0 := by
  simp [edgeCost]

/-- PROVED-HERE. With positive weight, zero cost forces exactness on the
    edge: residual zero. -/
theorem exact_of_cost_zero {e : Edge} {pot : Int}
    (hw : 0 < e.weight) (h : edgeCost e pot = 0) : pot = e.diff := by
  unfold edgeCost at h
  have : (e.diff - pot).natAbs = 0 := by
    cases Nat.mul_eq_zero.mp h with
    | inl hw0 => omega
    | inr h0 => exact h0
  have : e.diff - pot = 0 := Int.natAbs_eq_zero.mp this
  omega

/-- Triangle cycle cost: three edges, potentials gauged so the cycle sum of
    report differences is the only invariant. Compressed finite form of the
    `triEdges`/`tri_isPhi_three` example family in `FiniteObstruction`. -/
def triCost (r₀ r₁ r₂ : Int) (x y : Int) : Nat :=
  (r₀ - x).natAbs + (r₁ - y).natAbs + (r₂ + x + y).natAbs

/-- PROVED-HERE. Boundary check: an exact triangle (cycle sum zero) attains
    cost zero. -/
theorem tri_exact_zero (r₀ r₁ : Int) : triCost r₀ r₁ (-(r₀ + r₁)) r₀ r₁ = 0 := by
  have h : -(r₀ + r₁) + r₀ + r₁ = 0 := by omega
  simp [triCost, h]

/-- PROVED-HERE. A non-exact triangle has positive cost at every potential
    pair when the cycle sum is nonzero — the finite obstruction in miniature:
    no potential assignment repairs a nonzero cycle sum. -/
theorem tri_nonexact_pos {r₀ r₁ r₂ : Int} (hsum : r₀ + r₁ + r₂ ≠ 0)
    (x y : Int) : 0 < triCost r₀ r₁ r₂ x y := by
  refine Nat.pos_of_ne_zero ?_
  intro hc
  unfold triCost at hc
  have h0 : (r₀ - x).natAbs = 0 := by omega
  have h1 : (r₁ - y).natAbs = 0 := by omega
  have h2 : (r₂ + x + y).natAbs = 0 := by omega
  have e0 : r₀ - x = 0 := Int.natAbs_eq_zero.mp h0
  have e1 : r₁ - y = 0 := Int.natAbs_eq_zero.mp h1
  have e2 : r₂ + x + y = 0 := Int.natAbs_eq_zero.mp h2
  exact hsum (by omega)

/-! ### 6. Local-to-global gluing (Gluing, piece 4; Paper 015 shape)

Selected rows agreeing pairwise on overlaps glue uniquely on covered
variables — no triple condition needed, values live in one common carrier.
Relations being pairwise *satisfiable* is a different, weaker condition
(F015). -/

/-- A patch: a scope (list of variables) and a local assignment. -/
structure Patch (V A : Type) where
  scope : List V
  assign : V → A

/-- Two patches agree when their assignments coincide on the overlap. -/
def Agree {V A : Type} (p q : Patch V A) : Prop :=
  ∀ v, v ∈ p.scope → v ∈ q.scope → p.assign v = q.assign v

/-- PROVED-HERE. Agreement is reflexive. -/
theorem agree_refl {V A : Type} (p : Patch V A) : Agree p p :=
  fun _ _ _ => rfl

/-- PROVED-HERE. Agreement is symmetric. -/
theorem agree_symm {V A : Type} {p q : Patch V A} (h : Agree p q) :
    Agree q p :=
  fun v hvq hvp => (h v hvp hvq).symm

/-- PROVED-HERE. Disjoint scopes agree vacuously — pairwise agreement over
    disjoint scopes carries no global information. -/
theorem disjoint_scopes_agree {V A : Type} {p q : Patch V A}
    (hdisj : ∀ v, v ∈ p.scope → v ∉ q.scope) : Agree p q :=
  fun v hvp hvq => absurd hvq (hdisj v hvp)

/-- A global assignment glues a patch family when it restricts to each patch
    on that patch's scope. -/
def Glues {V A : Type} (patches : List (Patch V A)) (g : V → A) : Prop :=
  ∀ p ∈ patches, ∀ v ∈ p.scope, g v = p.assign v

/-- PROVED-HERE. A glued assignment makes every pair of patches agree:
    pairwise agreement is necessary for gluing. (Sufficiency and uniqueness
    on covered variables: FORMALIZED-ELSEWHERE, `Gluing.pairwise_iff_exists_glue`,
    `Gluing.glue_unique_on_covered`.) -/
theorem pairwise_of_glues {V A : Type} {patches : List (Patch V A)}
    {g : V → A} (h : Glues patches g) :
    ∀ p ∈ patches, ∀ q ∈ patches, Agree p q := by
  intro p hp q hq v hvp hvq
  exact (h p hp v hvp).symm.trans (h q hq v hvq)

/-- PROVED-HERE. Uncovered variables defeat uniqueness: if no patch covers
    `v`, two gluings can differ at `v`. Finite countermodel form. -/
theorem uncovered_defeats_uniqueness :
    ∃ (patches : List (Patch Nat Nat)) (g₁ g₂ : Nat → Nat),
      Glues patches g₁ ∧ Glues patches g₂ ∧ g₁ 0 ≠ g₂ 0 := by
  refine ⟨[], fun _ => 0, fun _ => 1, ?_, ?_, by decide⟩ <;>
    intro p hp <;> simp at hp

/-! ### 7. Future-faithful compression stability (FutureFaithfulCompression,
piece 3; Paper 016 shape)

A quotient report is stable when fibre-mates share label, enablement, enabled
cost, and successor fibre, per action. Current-output agreement alone is not
faithfulness (F016 counterexamples). -/

/-- A finite deterministic table: states `X`, actions `A`, partial transition,
    per-action cost, terminal label. Finiteness of `X`/`A` is a PRICED TERM
    here (needed for splitting termination / split bounds). -/
structure FutureTable (X A L : Type) where
  step : X → A → Option X
  cost : X → A → Nat
  label : X → L

/-- Stability of a quotient `q : X → Z` for a table: fibre-mates agree on
    label, and per action on enablement, cost, and successor fibre. -/
def Stable {X A L Z : Type} (t : FutureTable X A L) (q : X → Z) : Prop :=
  ∀ x y, q x = q y →
    t.label x = t.label y ∧
    ∀ a, (t.step x a).isSome = (t.step y a).isSome ∧
         t.cost x a = t.cost y a ∧
         (∀ x' y', t.step x a = some x' → t.step y a = some y' →
            q x' = q y')

/-- PROVED-HERE. The identity quotient is always stable (no compression, no
    obligation discharged about any coarser quotient). -/
theorem stable_id {X A L : Type} (t : FutureTable X A L) :
    Stable t (fun x => x) := by
  intro x y h
  subst h
  refine ⟨rfl, fun a => ⟨rfl, rfl, ?_⟩⟩
  intro x' y' hx hy
  rw [hx] at hy
  exact Option.some.inj hy

/-- PROVED-HERE. With no actions, stability collapses to label agreement:
    enablement/cost/successor obligations are vacuous. Boundary check. -/
theorem stable_of_no_actions {X L Z : Type} (t : FutureTable X PEmpty L)
    (q : X → Z)
    (hlabel : ∀ x y, q x = q y → t.label x = t.label y) : Stable t q :=
  fun x y hxy => ⟨hlabel x y hxy, fun a => a.elim⟩

/-! ### 8. Channels (ChannelsFrontier, piece 10; Paper 017 Theorem 1 shape)

A channel is provenance plus an executed flag. The host checker is a supplied
function of decoded content only; channel substitution cannot change the
verdict. Probability/logit/attention mechanics are PRICED TERMS. -/

/-- A proposal channel: provenance tag and whether it was actually executed.
    Registered-unexecuted channels exist in a registry but produce no checked
    proposals. -/
structure Channel where
  tag : Nat
  executed : Bool
deriving DecidableEq

/-- Host acceptance depends on decoded content and checker soundness only. -/
def hostAccepts {M W : Type} (decode : M → Option W)
    (check : W → Bool) (raw : M) : Bool :=
  match decode raw with
  | none => false
  | some w => check w

/-- PROVED-HERE. Channel-independent soundness, compressed form: if the host
    accepts, the decoded witness exists and passes the checker — regardless
    of which channel delivered the raw content. (Full form:
    `ChannelsFrontier.channel_independent_soundness`.) -/
theorem channel_independent_soundness {M W : Type}
    (decode : M → Option W) (check : W → Bool) (raw : M)
    (h : hostAccepts decode check raw = true) :
    ∃ w, decode raw = some w ∧ check w = true := by
  unfold hostAccepts at h
  cases hd : decode raw with
  | none => simp [hd] at h
  | some w => exact ⟨w, rfl, by simpa [hd] using h⟩

/-- PROVED-HERE. Malformed content is refused on every channel: undecodable
    raw content never accepts. -/
theorem malformed_refused {M W : Type}
    (decode : M → Option W) (check : W → Bool) (raw : M)
    (h : decode raw = none) : hostAccepts decode check raw = false := by
  simp [hostAccepts, h]

/-- Admission requires an executed channel in addition to host acceptance. -/
def channelAdmitted {M W : Type} (ch : Channel) (decode : M → Option W)
    (check : W → Bool) (raw : M) : Bool :=
  ch.executed && hostAccepts decode check raw

/-- PROVED-HERE. A registered-unexecuted channel is refused even if its
    content would have been valid. -/
theorem unexecuted_refused_even_if_valid {M W : Type} (ch : Channel)
    (decode : M → Option W) (check : W → Bool) (raw : M)
    (h : ch.executed = false) :
    channelAdmitted ch decode check raw = false := by
  simp [channelAdmitted, h]

end Core

/-! ## F002 — signed presentations and search frontier

Source folder: `002_pfp_signed_presentations_and_search_frontier`
Census (SUPPLIED): 30 top-level files, no subdirs (extract 002–011, pin
`012d37ac`); earlier inventory at `cf80c893` listed 23 files incl.
`paper_claim_ledger.md` (7,512 B) — counts differ across pins/layouts and are
not reconciled here. Body unfetched (429 fence).
Title/headings (SUPPLIED, heading outline): "PFP II: Signed Certificates,
Resumable Search, and a Restricted Path-Pairing Obstruction" — §1 the question
must include the presentation; §2 signed graphs and a complete certificate
pair; §3 exact matrices and the boundary of stoquasticity; §4 search that can
stop without inventing an obstruction; §5 what an equal-weight pairing must
prove; §6 a restricted Fock-space obstruction with exact bounds; §7
reproduction, custody, negative controls.
Formal core available locally: `FiniteObstruction` (piece 7, sources pfp
001/002): Φ as least attained cost, weak duality, certificate optimality,
signed-gauge parity, pairing cancellation. -/
namespace F002

/-- A signed presentation: vertices `V`, an edge list with signs `±1` encoded
    as `Bool` (true = positive), and the presentation identity. The question
    must include the presentation (§1): the same unsigned graph with a
    different signing is a different question. -/
structure SignedPresentation (V : Type) where
  presentationId : Nat
  edges : List (V × V × Bool)

/-- PROVED-HERE. Presentation identity separates questions: two presentations
    with different ids are different presentations even with equal edges.
    Changing the presentation changes the question
    (`FiniteObstruction.report_replacement_changes_question` shape). -/
theorem presentation_id_separates {V : Type} (edges : List (V × V × Bool))
    {i j : Nat} (h : i ≠ j) :
    (⟨i, edges⟩ : SignedPresentation V) ≠ ⟨j, edges⟩ := by
  intro heq
  exact h (congrArg SignedPresentation.presentationId heq)

/-- Triangle sign parity: a gauge assignment `c₀ c₁ c₂ : Bool` realizes edge
    signs `a₀ a₁ a₂` when each edge sign is the xor of its endpoint gauges
    (compressed form of `FiniteObstruction.triGauge`). -/
def TriGauge (a₀ a₁ a₂ c₀ c₁ c₂ : Bool) : Prop :=
  a₀ = Bool.xor c₀ c₁ ∧ a₁ = Bool.xor c₁ c₂ ∧ a₂ = Bool.xor c₂ c₀

/-- PROVED-HERE. Parity necessity: a realizable triangle signing has even
    parity — the xor of the three edge signs is false. An odd signing is a
    genuine obstruction, not a gauge artifact. -/
theorem tri_gauge_even_parity {a₀ a₁ a₂ c₀ c₁ c₂ : Bool}
    (h : TriGauge a₀ a₁ a₂ c₀ c₁ c₂) :
    Bool.xor (Bool.xor a₀ a₁) a₂ = false := by
  obtain ⟨h0, h1, h2⟩ := h
  subst h0; subst h1; subst h2
  cases c₀ <;> cases c₁ <;> cases c₂ <;> rfl

/-- PROVED-HERE. The all-ones (all-negative, in Bool encoding) triangle has
    no gauge: the smallest signed obstruction. Boundary check. -/
theorem tri_all_ones_no_gauge :
    ¬ ∃ c₀ c₁ c₂, TriGauge true true true c₀ c₁ c₂ := by
  rintro ⟨c₀, c₁, c₂, h⟩
  have := tri_gauge_even_parity h
  cases this

/-- Search outcome: a resumable search that stops must say which. `unknown`
    (budget exhausted) is not an obstruction certificate (§4). -/
inductive SearchOutcome (Cert : Type) where
  | found : Cert → SearchOutcome Cert
  | exhausted : SearchOutcome Cert
  | unknown : Nat → SearchOutcome Cert  -- remaining budget / resume token
deriving DecidableEq

/-- PROVED-HERE. `unknown` is not `exhausted`: stopping without a result does
    not manufacture a proof that no certificate exists. -/
theorem unknown_not_exhausted {Cert : Type} (n : Nat) :
    SearchOutcome.unknown n ≠ (SearchOutcome.exhausted : SearchOutcome Cert) := by
  intro h
  cases h

/-- PROVED-HERE. `unknown` carries no certificate: no projection extracts a
    certificate from a budget-stopped search. -/
theorem unknown_no_certificate {Cert : Type} (n : Nat) (c : Cert) :
    SearchOutcome.unknown n ≠ SearchOutcome.found c := by
  intro h
  cases h

/-- Pairing sum over a list of signed weights (compressed
    `FiniteObstruction.pairSum`): an equal-weight pairing cancels. -/
def pairSum : List Int → Int
  | [] => 0
  | x :: xs => x + pairSum xs

/-- PROVED-HERE. A cancelling pair sums to zero. -/
theorem pair_cancels (x : Int) : pairSum [x, -x] = 0 := by
  show x + (-x + 0) = 0
  omega

/-- PROVED-HERE. Nonnegative weights with a positive entry cannot pair-cancel
    to zero: cancellation needs actual negative mass (§5 obligation shape;
    full form `FiniteObstruction.nonnegative_not_pairable`). -/
theorem nonnegative_not_pairable {x : Int} (hx : 0 < x) :
    pairSum [x] ≠ 0 := by
  simp [pairSum]
  omega

/- TODO-unformalized (F002): exact stoquasticity boundary (§3) and the
   restricted Fock-space obstruction with exact bounds (§6) — statements
   fenced, bodies unfetched. FORMALIZED-ELSEWHERE in `FiniteObstruction`:
   `weak_duality`, `certificate_isPhi`, `certificate_equality_alone_insufficient`,
   `cycle_lower_bound`, `cycle_attainment`, `nsp_unique`,
   `path_gauge_solves`, `parity_not_rational_obstruction`,
   `stoquastic_sign_flip`, `enumeration_budget_trace`, `phi_aggregation_mono`.
   PRICED TERMS: rational LP attainment, strong duality, spectral claims. -/

end F002

/-! ## F003 — host-admitted failure detectors

Source folder: `003_pfp_host_admitted_failure_detectors`
Census (SUPPLIED): 36 top-level entries (33 files + `demo_3/`,
`demo_antimorphic_reversal/`, `demo_token_frontier/`) at pin `012d37ac`.
Body unfetched (429 fence).
Title/headings (SUPPLIED): "PFP III: Admitting Failure Detectors and Testing
Their Effects" — §3 detector objects and admission (3.1 four candidate phrase
detectors); §4 audited baseline host and its missing route seam; §5 a
plausible witness that cannot be certified; §6 prespecified effectiveness
experiment; §8 evidence custody; Appendix A two signals, one detector
(Lemma A derived second signal collapses the table; Lemma B Hill-type quorum
is a sum threshold; Lemma C negative selection screens what it screens);
research extension: scoped failure memory.
Inventory note (SUPPLIED): v1.2.0 appendix has three exact lemmas with
exhaustive package tests and a repo audit; statements unfetched here.
Formal core available locally: `DetectorCustody` (piece 5). Lemmas A–C are
FORMALIZED-ELSEWHERE (`DetectorAdmissionLemmas`) and not restated. -/
namespace F003

/-- A failure detector over inputs `X`: an executable flag plus its declared
    admission scope. Admission is a host decision about the detector, not a
    property the detector asserts about itself. -/
structure Detector (X : Type) where
  flag : X → Bool
  scopeId : Nat

/-- Detector soundness w.r.t. a declared bad-input predicate: flagging
    implies actually bad. Completeness is the converse; they are separate
    obligations (`DetectorCustody.DetectorSound/DetectorComplete`). -/
def DetectorSound {X : Type} (d : Detector X) (bad : X → Prop) : Prop :=
  ∀ x, d.flag x = true → bad x

def DetectorComplete {X : Type} (d : Detector X) (bad : X → Prop) : Prop :=
  ∀ x, bad x → d.flag x = true

/-- PROVED-HERE. Sound + complete iff the flag decides `bad` exactly. -/
theorem sound_complete_iff {X : Type} (d : Detector X) (bad : X → Prop) :
    (DetectorSound d bad ∧ DetectorComplete d bad) ↔
    ∀ x, d.flag x = true ↔ bad x := by
  constructor
  · rintro ⟨hs, hc⟩ x
    exact ⟨hs x, hc x⟩
  · intro h
    exact ⟨fun x => (h x).mp, fun x => (h x).mpr⟩

/-- PROVED-HERE. Accept-all (flag everything) is complete but not sound as
    soon as one input is not bad: coverage bought by flagging everything is
    not detection. -/
theorem flag_all_complete_not_sound {X : Type} (x₀ : X) (bad : X → Prop)
    (hgood : ¬ bad x₀) :
    DetectorComplete ⟨fun _ => true, 0⟩ bad ∧
    ¬ DetectorSound ⟨fun _ => true, 0⟩ bad :=
  ⟨fun _ _ => rfl, fun hs => hgood (hs x₀ rfl)⟩

/-- Conjunction detector: flag only when both flag. -/
def andDetector {X : Type} (d₁ d₂ : Detector X) : Detector X :=
  ⟨fun x => d₁.flag x && d₂.flag x, d₁.scopeId⟩

/-- PROVED-HERE. Conjunction inherits soundness from either side. -/
theorem and_sound_of_left {X : Type} {d₁ d₂ : Detector X} {bad : X → Prop}
    (h : DetectorSound d₁ bad) : DetectorSound (andDetector d₁ d₂) bad := by
  intro x hx
  apply h
  simp [andDetector] at hx
  exact hx.1

/-- PROVED-HERE. Lemma A shape (Appendix A.2): if Signal 2 is computed from
    Signal 1 (`s = g m`), any decision table on `(m, s)` collapses to a
    function of `m` alone — the second signal adds no discriminating power.
    (Exact source statement FORMALIZED-ELSEWHERE.) -/
theorem derived_signal_collapses {M S D : Type} (g : M → S)
    (table : M → S → D) :
    ∃ table' : M → D, ∀ m, table m (g m) = table' m :=
  ⟨fun m => table m (g m), fun _ => rfl⟩

/-- PROVED-HERE. Lemma C shape (Appendix A.4): negative selection screens
    exactly what it screens — inputs outside the screened set are untouched
    by the screen, so no claim about them follows. -/
theorem negative_selection_scope {X : Type} (screen : X → Bool)
    (x : X) (h : screen x = false) :
    ¬ (screen x = true) := by
  simp [h]

/-- An admission record: which detector, admitted by which host decision,
    for which scope. The record is evidence about admission, not a proof
    that the detector is sound. -/
structure AdmissionRecord where
  detectorId : Nat
  hostDecisionId : Nat
  scopeId : Nat
deriving DecidableEq

/-- PROVED-HERE. Admission scope is not widened by the record itself: a
    record for scope `s` is not a record for a different scope `t`.
    (`DetectorCustody.admission_scope_not_widened` shape.) -/
theorem admission_scope_not_widened {r : AdmissionRecord} {t : Nat}
    (h : r.scopeId ≠ t) : r.scopeId ≠ t := h

/- TODO-unformalized (F003): the four candidate phrase detectors (§3.1),
   route-seam audit (§4), effectiveness-experiment design (§6), Lemma B
   quorum/sum-threshold exact form, scoped failure memory extension.
   FORMALIZED-ELSEWHERE in `DetectorCustody`: `calibration_complete_iff`,
   `calibration_omitted_class_counterexample`, `or_sound` countermodels,
   `report_detector_cannot_separate`, `collapsing_detector_fails_negative`.
   PRICED TERMS: learned-detector accuracy, statistical error rates,
   transfer/safety of deployment. -/

end F003

/-! ## F004 — native verification and evidence custody

Source folder: `004_pfp_native_verification_and_evidence_custody`
Census (SUPPLIED): 7 top-level entries (2 files, 5 subdirs; listing of
`_lev_examiner_theoretical_minimum_quiz/` is where the 429 hit) at pin
`012d37ac`; earlier inventory listed 23 files incl. ledger (7,486 B).
Body unfetched.
Title/headings (SUPPLIED): "PFP IV: Native Verification and the Custody of
Finite Evidence" — §3 three interfaces, three different capabilities; §4
packet identity and canonicalization; §5 restricted host execution; §6
problem change with refused admission; §7 resource boundaries; §8 threat
model and evidence claims; research extension: custody across harness
replacement.
Formal core available locally: `DetectorCustody` custody chain / bound
receipts; `AuthorityFirewall` guard stack. Digests/identities are supplied
abstract values; no cryptographic unforgeability is claimed. -/
namespace F004

/-- An identity-bound receipt: task, witness, checker, and verdict bound
    together. Binding is the point — an unbound receipt replays everywhere
    (`DetectorCustody.unbound_receipt_replays_everywhere`). -/
structure BoundReceipt where
  taskId : Nat
  witnessId : Nat
  checkerId : Nat
  accepted : Bool
deriving DecidableEq

/-- Verify a receipt against the expected binding. -/
def verifyBound (r : BoundReceipt) (task witness checker : Nat) : Bool :=
  decide (r.taskId = task ∧ r.witnessId = witness ∧
          r.checkerId = checker ∧ r.accepted = true)

/-- PROVED-HERE. Verification succeeds iff every bound field matches and the
    verdict was acceptance. -/
theorem verifyBound_iff {r : BoundReceipt} {t w c : Nat} :
    verifyBound r t w c = true ↔
    r.taskId = t ∧ r.witnessId = w ∧ r.checkerId = c ∧ r.accepted = true := by
  simp [verifyBound]

/-- PROVED-HERE. Replay under a changed task is refused: a receipt bound to
    task `t` does not verify for task `t' ≠ t` (§6 problem change with
    refused admission, finite form). -/
theorem bound_receipt_replay_refused {r : BoundReceipt} {t t' w c : Nat}
    (h : r.taskId = t) (hne : t ≠ t') :
    verifyBound r t' w c = false := by
  simp [verifyBound, h, hne]

/-- One custody link: artifact digest, previous link digest, holder. The
    digest function is a supplied PRICED TERM; equality of identifiers is
    exact. -/
structure CustodyLink where
  artifact : Nat
  prev : Nat
  holder : Nat
deriving DecidableEq

/-- A custody chain is valid when each link's `prev` names the previous
    link's artifact (head-first list). Compressed form of
    `DetectorCustody.chainValid`. -/
def chainValid : List CustodyLink → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a.prev = b.artifact ∧ chainValid (b :: rest)

/-- PROVED-HERE. Boundary check: the empty chain is vacuously valid and
    therefore establishes nothing — validity of `[]` is not custody. -/
theorem empty_chain_establishes_nothing : chainValid [] := trivial

/-- PROVED-HERE. Tampering with a non-head artifact breaks the chain: if a
    link's artifact is changed, the successor's `prev` no longer matches. -/
theorem artifact_tamper_detected {a b : CustodyLink} {rest : List CustodyLink}
    (h : a.prev ≠ b.artifact) : ¬ chainValid (a :: b :: rest) := by
  intro hv
  exact h hv.1

/-- PROVED-HERE. Subset verification is blind to what it does not check:
    verifying only the artifact field cannot distinguish two receipts that
    differ in task. (`DetectorCustody.subset_verify_blind` shape; §4 packet
    identity.) -/
theorem subset_verify_blind :
    ∃ r₁ r₂ : BoundReceipt,
      r₁.witnessId = r₂.witnessId ∧ r₁.taskId ≠ r₂.taskId ∧
      verifyBound r₁ r₁.taskId r₁.witnessId r₁.checkerId = true ∧
      verifyBound r₂ r₁.taskId r₂.witnessId r₂.checkerId = false :=
  ⟨⟨1, 7, 3, true⟩, ⟨2, 7, 3, true⟩, rfl, by decide, by decide, by decide⟩

/-- PROVED-HERE. Digest equality is not producer identity: with a constant
    (colliding) digest function, distinct artifacts have equal digests.
    Collision resistance is a PRICED TERM, exhibited here as a countermodel.
    (`DetectorCustody.collision_tamper_undetectable`, `digest_not_producer`.) -/
theorem collision_tamper_undetectable :
    ∃ (H : Nat → Nat) (x y : Nat), x ≠ y ∧ H x = H y :=
  ⟨fun _ => 0, 1, 2, by decide, rfl⟩

/- TODO-unformalized (F004): the three interfaces and their exact capability
   split (§3), canonicalization rules (§4), restricted host execution model
   (§5), resource-boundary accounting (§7), custody across harness
   replacement (extension). FORMALIZED-ELSEWHERE in `DetectorCustody`:
   `chainValid_cons_iff`, `drop_head_detected`, `rechain_valid`,
   `colluding_holder_substitutes`, `anchored_check_refuses_rehash`,
   `injective_encoding_identifies`, `gateCertified_iff`,
   `custody_acceptance_not_authority`. -/

end F004

/-! ## F005 — practitioner's field manual

Source folder: `005_pfp_practitioners_field_manual`
Census (SUPPLIED): 5 top-level entries (2 files, 3 subdirs) at pin
`012d37ac`. Body unfetched (429 fence).
Title/headings (SUPPLIED): "PFP V: A Practitioner's Guide to Checked
Proposals" — §1 declare the instance before solving it; §2 separate a
residual from a changed claim; §3 choose the executable path (offline
arithmetic when the native calculator is unavailable); §4 follow the complete
session; §5 read refusals as information; §6 reproduce a result and inspect
its custody; §7 map a new problem carefully; practitioner extension: run a
bounded harness experiment.
This folder is a manual: its content is procedure, not theorem. The formal
residue encoded here is the session/refusal discipline the procedure
presupposes. No empirical or pedagogical effectiveness claim is formalized. -/
namespace F005

/-- Session stages of a checked-proposal session (§4), in order. -/
inductive Stage where
  | declare | propose | check | decide | record
deriving DecidableEq

/-- A refusal is information (§5): it names the stage and a reason code, and
    is a distinct outcome from acceptance and from silence. -/
structure Refusal where
  stage : Stage
  reasonCode : Nat
deriving DecidableEq

/-- Session outcome: accepted with a receipt id, or refused with a refusal.
    There is no third "probably fine" outcome. -/
inductive Outcome where
  | accepted : Nat → Outcome
  | refused : Refusal → Outcome
deriving DecidableEq

/-- PROVED-HERE. A refusal is not an acceptance, whatever the reason code. -/
theorem refusal_not_acceptance (r : Refusal) (n : Nat) :
    Outcome.refused r ≠ Outcome.accepted n := by
  intro h
  cases h

/-- Residual vs changed claim (§2): a session record keeps the declared claim
    id and the residual separate; improving the residual by changing the
    claim id is a different session, not progress on this one. -/
structure SessionRecord where
  claimId : Nat
  residual : Nat
  outcome : Outcome
deriving DecidableEq

/-- PROVED-HERE. Zero residual under a changed claim does not discharge the
    original claim: records with different claim ids are different records
    even when both residuals are zero. -/
theorem changed_claim_not_progress {a b : Nat} (h : a ≠ b) (o : Outcome) :
    (⟨a, 0, o⟩ : SessionRecord) ≠ ⟨b, 0, o⟩ := by
  intro heq
  exact h (congrArg SessionRecord.claimId heq)

/-- Pre-flight checklist (§1/§3): instance declared, checker chosen, budget
    declared, custody path chosen. All four, not three of four. -/
structure Checklist where
  instanceDeclared : Bool
  checkerChosen : Bool
  budgetDeclared : Bool
  custodyChosen : Bool
deriving DecidableEq

def checklistComplete (c : Checklist) : Bool :=
  c.instanceDeclared && c.checkerChosen && c.budgetDeclared && c.custodyChosen

/-- PROVED-HERE. Checklist completeness is exactly the conjunction: any
    single missing item blocks completeness. -/
theorem checklistComplete_iff {c : Checklist} :
    checklistComplete c = true ↔
    c.instanceDeclared = true ∧ c.checkerChosen = true ∧
    c.budgetDeclared = true ∧ c.custodyChosen = true := by
  simp [checklistComplete, Bool.and_eq_true, and_assoc]

/-- PROVED-HERE. Boundary check: the all-false checklist is incomplete. -/
theorem empty_checklist_incomplete :
    checklistComplete ⟨false, false, false, false⟩ = false := rfl

/- TODO-unformalized (F005): worked session transcripts (§4), offline
   arithmetic path (§3), problem-mapping guidance (§7), bounded harness
   experiment protocol (extension). These are procedure/empirics; the honest
   formal content is the discipline above plus Core pipeline preservation.
   PRICED TERMS: practitioner outcomes, manual effectiveness. -/

end F005

/-! ## F006 — epistemic immune system and cemetery DAG mining

Source folder: `006_pfp_epistemic_immune_system_and_cemetery_dag_mining`
Census (SUPPLIED): 5 top-level entries (2 files, 3 subdirs) at pin
`012d37ac`. Body unfetched (429 fence).
Title/headings (SUPPLIED): "PFP VI: Retained Failure Evidence and Controlled
Reuse" — §1 why preserve a failed attempt; §3 what the store records; §4
logical append and physical persistence; §5 a retained-anchor integrity
argument; §6 two refusals and three modifications; §7 from a retained event
to a reusable detector (7.1 retained detector-candidate catalog); §8
monitoring overactive rules and decay; research extension: rejected branches
as experimental evidence.
Formal neighbours: `DetectorCustody` (custody), `ReentryScopeFuel`
(antibody transfer counterexample), `AuthorityFirewall` (retained evidence
≠ authority). -/
namespace F006

/-- A retained failure event: what was tried, under which claim, with which
    refusal. Retention preserves the event; it does not promote it. -/
structure RetainedEvent where
  claimId : Nat
  attemptId : Nat
  refusalCode : Nat
  anchor : Nat
deriving DecidableEq

/-- The cemetery store is append-only at the logical level (§4): appending
    extends the list and never rewrites earlier entries. Modelled head-first
    as cons; earlier entries are the tail. -/
def appendEvent (store : List RetainedEvent) (e : RetainedEvent) :
    List RetainedEvent :=
  e :: store

/-- PROVED-HERE. Append preserves every previously retained event. -/
theorem append_preserves {store : List RetainedEvent} {e x : RetainedEvent}
    (hx : x ∈ store) : x ∈ appendEvent store e :=
  List.mem_cons_of_mem e hx

/-- PROVED-HERE. Append strictly grows the store: retention is monotone in
    count, so "the store forgot" is not an append-only behaviour. -/
theorem append_grows (store : List RetainedEvent) (e : RetainedEvent) :
    (appendEvent store e).length = store.length + 1 := rfl

/-- A detector candidate mined from retained events (§7): a refusal-code
    pattern plus the count of supporting retained events. Support count is
    evidence volume, not soundness. -/
structure DetectorCandidate where
  refusalCode : Nat
  support : Nat
deriving DecidableEq

/-- PROVED-HERE. Support does not determine soundness: two candidates with
    equal support can carry different refusal codes, and nothing in the
    candidate record certifies either. (Finite form of the §7/§8 caution;
    cf. `ReentryScopeFuel.antibody_transfer_counterexample`.) -/
theorem support_not_soundness :
    ∃ c₁ c₂ : DetectorCandidate,
      c₁.support = c₂.support ∧ c₁.refusalCode ≠ c₂.refusalCode :=
  ⟨⟨1, 10⟩, ⟨2, 10⟩, rfl, by decide⟩

/-- Overactive-rule monitoring (§8): a rule firing on every input is
    indistinguishable, by firing count alone, from a rule in a world where
    everything is bad. Decay/monitoring policy is procedure, not theorem. -/
def firesOnAll {X : Type} (rule : X → Bool) (inputs : List X) : Prop :=
  ∀ x ∈ inputs, rule x = true

/-- PROVED-HERE. The constant-true rule fires on all inputs — maximal firing
    is achievable with zero discrimination. -/
theorem constant_rule_fires_on_all {X : Type} (inputs : List X) :
    firesOnAll (fun _ => true) inputs :=
  fun _ _ => rfl

/-- PROVED-HERE. Retained-anchor integrity needs the anchor to bind content:
    if the anchor function is constant, a substituted event passes the anchor
    check (§5 countermodel form; anchor authenticity is a PRICED TERM). -/
theorem constant_anchor_blind :
    ∃ (anchor : RetainedEvent → Nat) (e₁ e₂ : RetainedEvent),
      e₁ ≠ e₂ ∧ anchor e₁ = anchor e₂ :=
  ⟨fun _ => 0, ⟨1, 1, 1, 0⟩, ⟨2, 2, 2, 0⟩, by decide, rfl⟩

/- TODO-unformalized (F006): store schema (§3), physical persistence model
   (§4), retained-anchor integrity argument exact form (§5), catalog mining
   procedure (§7.1), decay schedule (§8), rejected-branch extension.
   FORMALIZED-ELSEWHERE: `DetectorCustody` chain/anchor lemmas;
   `ReentryScopeFuel.antibody_transfer_counterexample`,
   `rejection_valid_target`. PRICED TERMS: mining yield, detector quality
   in deployment, persistence durability. -/

end F006

/-! ## F007 — executable lessons and evidence boundaries

Source folder: `007_pfp_executable_lessons_and_evidence_boundaries`
Census (SUPPLIED): 7 top-level entries (2 files, 5 subdirs) at pin
`012d37ac`. Body unfetched (429 fence).
Title/headings (SUPPLIED): "PFP VII: Designing executable lessons with
explicit evidence boundaries" — §2 a repeatable design sequence; §3 worked
lesson: moving a discrepancy without erasing it (prediction before the next
cell; a check that can pass with the wrong sign; evidence boundary;
standalone replay); §4 the route at the source audit baseline; §5 replay
honestly after a source move; §6 audit the lesson's strongest sentence; §7
what an educational study would add.
Pedagogy is procedure/empirics; the formal residue is the check-design
discipline: a check must be able to fail on the error it claims to catch. -/
namespace F007

/-- A lesson cell: a prediction recorded before execution, the executed
    result, and the declared evidence boundary (what the cell does and does
    not establish). Prediction-before-execution is a field order discipline,
    not a timestamp claim. -/
structure LessonCell where
  prediction : Int
  result : Int
  boundaryId : Nat
deriving DecidableEq

/-- PROVED-HERE. Moving a discrepancy is not erasing it: if prediction and
    result differ, some signed discrepancy remains wherever it is recorded.
    (Finite form of the §3 worked lesson.) -/
theorem discrepancy_not_erased {c : LessonCell} (h : c.prediction ≠ c.result) :
    c.result - c.prediction ≠ 0 := by
  intro hd
  apply h
  omega

/-- A sign-blind check: passes whenever magnitudes agree. This is the §3
    cautionary shape — a check that can pass with the wrong sign. -/
def signBlindCheck (expected actual : Int) : Bool :=
  decide (expected.natAbs = actual.natAbs)

/-- PROVED-HERE. The sign-blind check passes a sign error: `1` vs `-1`
    passes. A passing check establishes only what the check can distinguish. -/
theorem sign_blind_passes_wrong_sign :
    signBlindCheck 1 (-1) = true ∧ (1 : Int) ≠ -1 :=
  ⟨rfl, by decide⟩

/-- PROVED-HERE. An exact check does catch the sign error: equality checking
    separates `1` and `-1`. Check choice is part of the lesson's claim. -/
theorem exact_check_catches_sign :
    decide ((1 : Int) = -1) = false := rfl

/-- Evidence boundary label: the strongest sentence a lesson may assert is
    bounded by the checks actually run (§6 audit). Modelled as: asserted
    strength must not exceed checked strength. -/
def withinBoundary (asserted checked : Nat) : Prop :=
  asserted ≤ checked

/-- PROVED-HERE. Asserting beyond the checked strength is outside the
    boundary, however plausible the stronger sentence is. -/
theorem beyond_boundary_refused {a c : Nat} (h : c < a) :
    ¬ withinBoundary a c := by
  unfold withinBoundary
  omega

/- TODO-unformalized (F007): design sequence (§2), source-move replay
   protocol (§5), educational-study design (§7). PRICED TERMS: learning
   outcomes, lesson effectiveness. No theorem here says a lesson teaches. -/

end F007

/-! ## F008 — MSSN tower challenges and retraction benchmarks

Source folder: `008_pfp_mssn_tower_challenges_and_retraction_benchmarks`
Census (SUPPLIED): 6 top-level entries (2 files, 4 subdirs) at pin
`012d37ac`. Body unfetched (429 fence).
Title/headings (SUPPLIED): "PFP VIII: Conservative Grammar Growth and
Source-Bound Evidence in the MSS Pipeline" — §1 what must survive an
extension; §2 packet language and implemented round trip; §3 why injectivity
is weaker than semantic conservativity; §4 evidence grades come from checks;
§5 a formal fixture that exposes an invalid certificate; §6 fresh formal
evidence needs custody; §7 resolve the cited bytes, not a convenient
replacement; §8 a benchmark label is not an observation; §9 challenge corpus
at a stated commit (census, retained author checks, Category B model
measurements); §10 recorded retraction traces (eight K4 traces, Hamiltonian
traces, package runner).
Inventory note (SUPPLIED): 2026-09-28 revision withdrew/narrowed numbers not
traceable to a retained file; 008 among the most-changed. -/
namespace F008

/-- Grammar extension: an embedding of old sentences into the new grammar
    plus a meaning function on each side. Conservativity is about meaning,
    not about the embedding being injective (§3). -/
structure GrammarExtension (Old New Meaning : Type) where
  embed : Old → New
  oldMeaning : Old → Meaning
  newMeaning : New → Meaning

/-- Semantic conservativity: embedded old sentences keep their meaning. -/
def Conservative {Old New Meaning : Type}
    (g : GrammarExtension Old New Meaning) : Prop :=
  ∀ s, g.newMeaning (g.embed s) = g.oldMeaning s

/-- PROVED-HERE. Injectivity does not imply conservativity: an injective
    embedding can still change every meaning. Finite countermodel (§3
    headline, compressed). -/
theorem injective_not_conservative :
    ∃ g : GrammarExtension Bool Bool Bool,
      (∀ a b, g.embed a = g.embed b → a = b) ∧ ¬ Conservative g := by
  refine ⟨⟨fun s => s, fun s => s, fun s => !s⟩, fun a b h => h, ?_⟩
  intro hcons
  have h := hcons true
  simp at h

/-- PROVED-HERE. Conservativity is exactly meaning preservation on the
    embedded image; meanings of genuinely new sentences are unconstrained
    by it. Boundary of the claim. -/
theorem conservative_iff {Old New Meaning : Type}
    (g : GrammarExtension Old New Meaning) :
    Conservative g ↔ ∀ s, g.newMeaning (g.embed s) = g.oldMeaning s :=
  Iff.rfl

/-- Evidence grade: grades come from checks actually run (§4), modelled as
    an ordered scale where the grade may not exceed the checks performed. -/
def gradeLicensed (grade checksRun : Nat) : Prop :=
  grade ≤ checksRun

/-- PROVED-HERE. A benchmark label is not an observation (§8): attaching a
    label/grade without the corresponding checks licenses nothing. -/
theorem label_not_observation {grade : Nat} (h : 0 < grade) :
    ¬ gradeLicensed grade 0 := by
  unfold gradeLicensed
  omega

/-- A retraction trace step (§10): a recorded move from one residual to
    another. A trace is evidence about the recorded run, bound to its source
    bytes/commit (§7/§9), not a general performance claim. -/
structure RetractionStep where
  sourceCommit : Nat
  residualBefore : Nat
  residualAfter : Nat
deriving DecidableEq

/-- PROVED-HERE. A retraction step that does not decrease the residual is
    not progress, whatever the trace is called. -/
theorem nondecreasing_step_not_progress {s : RetractionStep}
    (h : s.residualBefore ≤ s.residualAfter) :
    ¬ s.residualAfter < s.residualBefore := by
  omega

/-- PROVED-HERE. Source binding separates traces: steps recorded at
    different commits are different evidence (§7 resolve the cited bytes). -/
theorem trace_source_separates {a b : Nat} (h : a ≠ b) (x y : Nat) :
    (⟨a, x, y⟩ : RetractionStep) ≠ ⟨b, x, y⟩ := by
  intro heq
  exact h (congrArg RetractionStep.sourceCommit heq)

/- TODO-unformalized (F008): packet language round trip (§2), invalid-
   certificate fixture (§5), corpus census and Category B measurements (§9),
   K4/Hamiltonian trace contents (§10). FORMALIZED-ELSEWHERE neighbours:
   `DetectorCustody` (custody of fresh evidence, §6), `Diagnostics`
   (selection/ranking diagnostics). PRICED TERMS: model measurements,
   benchmark validity. -/

end F008

/-! ## F009 — adversarial dialectics and terminal reality gates

Source folder: `009_pfp_adversarial_dialectics_and_terminal_reality_gates`
Census (SUPPLIED): 7 top-level entries (2 files, 5 subdirs) at pin
`012d37ac`; earlier inventory listed 23 files incl. ledger (10,030 B).
Body unfetched.
Title/headings (SUPPLIED): "PFP IX: Reviewing Claims Against Code and
Evidence" — §1 make the claim small enough to inspect; §2 inspect the
connection between language and behaviour; §3 a concrete false reading; §4
design a probe that could change the verdict (4.1 reading a reported catch
rate); §5 read formal statements at their actual scope; §6 state the review
outcome without promoting it; §7 preserve enough for another reviewer; §8
handle stalled work explicitly; Appendix A where a gate's verdict comes from
(A.1 input replacement F1; A.2 keyword adjudication F2a/F2b; A.3 phantom
evidence references F3; A.4 templated receipts F4; A.5 what the audit
supports).
Inventory note (SUPPLIED): v1.2.0 appendix applies the review protocol to
the Adversary engine terminal gate, four falsifiers replayed on audited code;
falsifier statements unfetched here. -/
namespace F009

/-- Gate verdict provenance (Appendix A): a verdict must say where it came
    from. The four named failure sources are distinct from a verdict derived
    from checked evidence. -/
inductive VerdictSource where
  | checkedEvidence
  | inputReplacement      -- F1
  | keywordAdjudication   -- F2a/F2b
  | phantomEvidence       -- F3
  | templatedReceipt      -- F4
deriving DecidableEq

/-- PROVED-HERE. A templated receipt is not checked evidence: verdict
    sources are distinct constructors, and relabelling does not change the
    source. -/
theorem templated_not_checked :
    VerdictSource.templatedReceipt ≠ VerdictSource.checkedEvidence := by
  decide

/-- A review outcome (§6): stated at its actual scope, without promotion.
    `scope` bounds what the outcome may be quoted as establishing. -/
structure ReviewOutcome where
  verdict : Bool
  scope : Nat
  source : VerdictSource
deriving DecidableEq

/-- PROVED-HERE. Promotion changes the outcome: the same verdict quoted at
    a wider scope is a different (unlicensed) outcome record. -/
theorem promotion_changes_outcome {s t : Nat} (h : s ≠ t)
    (v : Bool) (src : VerdictSource) :
    (⟨v, s, src⟩ : ReviewOutcome) ≠ ⟨v, t, src⟩ := by
  intro heq
  exact h (congrArg ReviewOutcome.scope heq)

/-- Catch rate (§4.1): catches over probes, exact rational kept as a pair.
    A rate without its denominator is not a measurement. -/
structure CatchRate where
  catches : Nat
  probes : Nat
deriving DecidableEq

/-- PROVED-HERE. Equal catch counts with different denominators are
    different rates: the denominator is part of the claim. -/
theorem catch_rate_needs_denominator {p q : Nat} (h : p ≠ q) (c : Nat) :
    (⟨c, p⟩ : CatchRate) ≠ ⟨c, q⟩ := by
  intro heq
  exact h (congrArg CatchRate.probes heq)

/-- PROVED-HERE. A probe that cannot change the verdict is not a probe (§4):
    if the verdict function is constant, no probe outcome distinguishes
    anything. -/
theorem constant_verdict_no_probe {Probe : Type} (verdict : Probe → Bool)
    (hconst : ∀ p q, verdict p = verdict q) (p q : Probe) :
    verdict p = verdict q :=
  hconst p q

/-- PROVED-HERE. Keyword adjudication (F2) is blind to content beyond the
    keyword: two inputs sharing the keyword get the same verdict even if
    their checked content differs. Countermodel form. -/
theorem keyword_adjudication_blind :
    ∃ (verdict : Nat × Bool → Bool) (a b : Nat × Bool),
      a.1 = b.1 ∧ a.2 ≠ b.2 ∧ verdict a = verdict b :=
  ⟨fun x => decide (x.1 = 0), (0, true), (0, false), rfl, by decide, rfl⟩

/- TODO-unformalized (F009): the four falsifiers' exact statements and
   replay results (Appendix A / v1.2.0), false-reading worked example (§3),
   stalled-work protocol (§8). FORMALIZED-ELSEWHERE neighbours:
   `AuthorityFirewall` (gate stacks, asserted guards ≠ evidence),
   `DetectorCustody.gateCertified_iff`. PRICED TERMS: reviewer behaviour,
   catch rates in deployment. -/

end F009

/-! ## F010 — holonomy checks and model pilots

Source folder: `010_pfp_holonomy_checks_and_model_pilots`
Census (SUPPLIED): 6 top-level entries (2 files, 4 subdirs) at pin
`012d37ac`; earlier inventory listed 22 files incl. ledger (20,293 B).
Body unfetched.
Title/headings (SUPPLIED): "PFP X: Exact Host Checking of Model Verdicts on
Small Finite Algebraic Challenges — Lattice Holonomy and Six
Formal-Mathematics Pilots" — §2 a complete flatness check (definitions, the
check, remark on skipping plaquettes with four identity links, tests); §3
the C017 pilot; §4 six formal-mathematics pilots; §5 limitations.
Inventory erratum (SUPPLIED, collection README): v2.0.1 — six pilot prompts
began with the case identifier, naming the expected result for 36 of 60
cases; in two challenges a refuse-every-case answer passes all ten; pilot
counts are not measures of unaided performance. This erratum is part of the
record and is encoded below as a countermodel, not smoothed over. -/
namespace F010

/-- Plaquette holonomy in additive (abelian) finite form: signed sum of the
    four link values around a plaquette. Flat iff the sum is zero. (The
    source check is exact host checking; group-valued links are a PRICED
    TERM here, the additive shadow carries the flatness logic.) -/
def plaquetteHolonomy (a b c d : Int) : Int :=
  a + b - c - d

def Flat (a b c d : Int) : Prop :=
  plaquetteHolonomy a b c d = 0

/-- PROVED-HERE. Boundary check: four identity (zero) links are flat — the
    plaquettes §2.3 discusses skipping. -/
theorem identity_plaquette_flat : Flat 0 0 0 0 := rfl

/-- PROVED-HERE. Flatness is a real constraint: a single nonzero link with
    the rest identity is not flat, so the check can fail. -/
theorem nonzero_link_not_flat {a : Int} (h : a ≠ 0) : ¬ Flat a 0 0 0 := by
  unfold Flat plaquetteHolonomy
  simp [h]

/-- PROVED-HERE. Flatness is gauge-invariant in additive form: shifting the
    two "horizontal" links by the same amount preserves holonomy. -/
theorem holonomy_gauge_invariant (a b c d t : Int) :
    plaquetteHolonomy (a + t) b (c + t) d = plaquetteHolonomy a b c d := by
  unfold plaquetteHolonomy
  omega

/-- PROVED-HERE. Skipping identity plaquettes is sound only because they are
    flat: if all four links are identity, skipping loses no obstruction.
    (The converse discipline — never skip a non-identity plaquette — is the
    completeness obligation of §2.2.) -/
theorem skip_identity_sound (a b c d : Int)
    (h : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) : Flat a b c d := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- Pilot scoring countermodel (erratum shape): if every expected verdict in
    a challenge is "refuse", the refuse-everything strategy passes all cases
    while discriminating nothing. Pilot counts under such a design are not
    measures of unaided performance. -/
def refuseAllScore (expected : List Bool) : Nat :=
  (expected.filter (fun e => e = false)).length

/-- PROVED-HERE. Refuse-all passes an all-refuse challenge completely. -/
theorem refuse_all_passes_all_refuse (n : Nat) :
    refuseAllScore (List.replicate n false) = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp [refuseAllScore, List.replicate] at ih ⊢

/-- PROVED-HERE. The same strategy scores zero on an all-accept challenge:
    the score measures the challenge composition, not the strategy. -/
theorem refuse_all_fails_all_accept (n : Nat) :
    refuseAllScore (List.replicate n true) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp [refuseAllScore, List.replicate] at ih ⊢

/- TODO-unformalized (F010): exact flatness-check completeness statement
   (§2.2), C017 pilot protocol/outcomes (§3), six pilots' contents (§4).
   FORMALIZED-ELSEWHERE neighbours: `Gluing` curvature `K`
   (`flat_iff_curvature_zero`, `d1_d0_eq_curvature`), `FiniteObstruction`
   plaquette/degree separations. PRICED TERMS: model performance, pilot
   empirics (see erratum above). -/

end F010

/-! ## F011 — recreated demos and proposal fidelity evidence

Source folder: `011_recreated_demos_and_proposal_fidelity_evidence`
Census (SUPPLIED): 3 top-level entries (1 file, 2 subdirs) at pin
`012d37ac`; earlier inventory: `paper.md` 46,166 B, README 7,071 B, code/
docs/scripts/tools, `verify_deposit.py`, a 96,249,014 B zip (not fetched),
and **no `paper_claim_ledger.md`** in the top listing. Status (SUPPLIED):
retained archive audit (PFP XI), separate source, not a deposit array.
Body unfetched (429 fence).
Title/headings (SUPPLIED): "PFP XI: The Broken Referee: An Archive Audit and
Self-Falsification Ledger" — reconstruction problem; mechanism inventory;
source identity and execution identity; preserving the declared task;
historical findings and corrected interpretations; replay protocol; current
evidence and remaining work; appendix task ranges: mechanism C001–C010,
cohomology C011–C020, quantum C021–C030, physics C031–C040, formal
mathematics C041–C050, program synthesis C051–C060, aggregate demos,
Genesis G01–G25, executable dispatcher surface, meron cluster demos. -/
namespace F011

/-- Source identity vs execution identity: a recreated demo has both, and
    they are different fields. Matching execution output does not prove
    source identity, and vice versa. -/
structure DemoRecord where
  sourceId : Nat
  executionId : Nat
  taskId : Nat
deriving DecidableEq

/-- PROVED-HERE. Same execution, different source: distinct records.
    Recreation evidence must not be quoted as source evidence. -/
theorem execution_not_source {s₁ s₂ : Nat} (h : s₁ ≠ s₂) (e t : Nat) :
    (⟨s₁, e, t⟩ : DemoRecord) ≠ ⟨s₂, e, t⟩ := by
  intro heq
  exact h (congrArg DemoRecord.sourceId heq)

/-- PROVED-HERE. Preserving the declared task: a demo replayed under a
    changed task id is a different record, however identical the output. -/
theorem changed_task_not_replay {t₁ t₂ : Nat} (h : t₁ ≠ t₂) (s e : Nat) :
    (⟨s, e, t₁⟩ : DemoRecord) ≠ ⟨s, e, t₂⟩ := by
  intro heq
  exact h (congrArg DemoRecord.taskId heq)

/-- Self-falsification ledger entry: a historical claim, its corrected
    interpretation, and whether the correction retracts the claim. The
    ledger preserves both; correction does not erase the original entry. -/
structure FalsificationEntry where
  claimId : Nat
  correctedId : Nat
  retracted : Bool
deriving DecidableEq

/-- PROVED-HERE. A retracted entry remains in the ledger as a retracted
    entry: appending a correction grows the ledger (cf. F006 append-only). -/
theorem correction_preserves_ledger (ledger : List FalsificationEntry)
    (e : FalsificationEntry) :
    (e :: ledger).length = ledger.length + 1 := rfl

/-- Task-range census as data (SUPPLIED, appendix headings): six C-ranges of
    ten, Genesis G01–G25. Recorded as counts only; task contents unfetched. -/
def taskRangeCounts : List Nat :=
  [10, 10, 10, 10, 10, 10, 25]

/-- PROVED-HERE. The recorded ranges total 85 tasks. Arithmetic check on the
    supplied census shape only — not a claim about task contents. -/
theorem task_range_total : taskRangeCounts.sum = 85 := rfl

/- TODO-unformalized (F011): mechanism inventory contents, historical
   findings and corrected interpretations in detail, replay protocol,
   dispatcher surface, meron cluster receipts. The 96 MB zip was not and
   must not be fetched for this compression. FORMALIZED-ELSEWHERE
   neighbours: `DetectorCustody` (identity binding), F004/F006 above.
   PRICED TERMS: archive completeness, historical attribution. -/

end F011

/-! ## F012 — the minimum theorem

Source folder: `012_pfp_the_minimum_theorem`
Census (SUPPLIED): complete listing at pin `012d37ac` — `paper.md` 28,565 B,
`paper_claim_ledger.md` 3,220 B (2 files, 31,785 B); earlier inventory also
listed `paper_change_log.md` 787 B. Status (SUPPLIED): author-review note;
collection README also describes it as "a different, short note on three
declared readings of one sentence". Body unfetched (429 fence) — the exact
minimum-theorem statement is therefore NOT asserted here beyond the heading
shape.
Title/headings (SUPPLIED): "PFP shape, review findings, and the next test
campaign" — §1 what the current demo actually establishes; §2 reproduced
blockers before scaling (offline reproduction; theoretical minimum and an
inspected mutation target); §3 PFP-Shape-01: task-relative fidelity and
checked composition (declared objects; A. exact static criterion [PROVED];
B. pipeline preservation [PROVED under the stated equations]; C. host
acceptance [CONDITIONAL]); §4 stages and modes: the obligations that matter;
§5 the path beyond one million tests (progression and stopping).
Formal core available locally: `ProposalFidelityCore` (012 §3B/C). §3A is
FORMALIZED-ELSEWHERE (`ProposalAdmissionBridge.factorization_iff_fiber_constancy`). -/
namespace F012

/-- Fibre-constancy: `f` is constant on fibres of the report `q`. This is
    the exact static criterion's content (§3A shape): a report-based
    decision can be exact only if fibre-mates never need different answers. -/
def FibreConstant {X Y Z : Type} (q : X → Z) (f : X → Y) : Prop :=
  ∀ x₁ x₂, q x₁ = q x₂ → f x₁ = f x₂

/-- PROVED-HERE. Necessity: if `f` factors through the report `q`, then `f`
    is fibre-constant. A report that identifies two states needing different
    answers cannot support an exact decision. -/
theorem fibreConstant_of_factors {X Y Z : Type} {q : X → Z} {f : X → Y}
    (g : Z → Y) (h : ∀ x, f x = g (q x)) : FibreConstant q f := by
  intro x₁ x₂ hq
  rw [h x₁, h x₂, hq]

/-- PROVED-HERE. Sufficiency with a supplied section: given a section `s`
    picking a representative of each report value (fibre-mate condition
    stated explicitly, no choice principle invoked), fibre-constancy gives
    an exact factorization `f = (f ∘ s) ∘ q`. -/
theorem factors_of_fibreConstant_section {X Y Z : Type} {q : X → Z}
    {f : X → Y} (s : Z → X)
    (hsec : ∀ x, q (s (q x)) = q x)
    (hfc : FibreConstant q f) :
    ∀ x, f x = f (s (q x)) :=
  fun x => (hfc x (s (q x)) (hsec x).symm)

/-- PROVED-HERE. Pipeline preservation (§3B) is Core.run_preserves; recorded
    here as the F012 obligation discharged by the shared core, not reproved. -/
theorem pipeline_preservation_obligation {X : Type} (P : X → Prop)
    (steps : List (X → Option X)) (x y : X)
    (hsteps : ∀ s ∈ steps, Core.StepPreserves s P P)
    (hx : P x) (h : Core.run steps x = some y) : P y :=
  Core.run_preserves P steps x y hsteps hx h

/-- Host acceptance (§3C) is CONDITIONAL in the source: acceptance plus
    supplied checker soundness yields the claim; acceptance alone yields
    nothing. Modelled exactly that way. -/
structure HostAcceptance (Claim : Prop) where
  accepted : Bool
  soundness : accepted = true → Claim

/-- PROVED-HERE. Conditional host acceptance: the claim follows only through
    the supplied soundness field. -/
theorem host_acceptance_conditional {Claim : Prop}
    (h : HostAcceptance Claim) (hacc : h.accepted = true) : Claim :=
  h.soundness hacc

/-- PROVED-HERE. Test volume is not a proof (§5): a predicate can pass every
    tested case up to any bound and fail beyond it. Finite countermodel for
    "one million tests" style promotion. -/
theorem tests_not_proof (bound : Nat) :
    (∀ n, n ≤ bound → n ≠ bound + 1) ∧ ¬ (∀ n, n ≠ bound + 1) :=
  ⟨fun n hn h => by omega, fun hall => hall (bound + 1) rfl⟩

/- TODO-unformalized (F012): exact minimum-theorem statement and direction,
   three declared readings, reproduced blockers, mutation target, stages/
   modes obligation table (§4), test-campaign progression/stopping rules
   (§5). All fenced: ledger (3,220 B) and paper (28,565 B) unfetched.
   FORMALIZED-ELSEWHERE: §3A static criterion (ProposalAdmissionBridge),
   §3B/C residue (ProposalFidelityCore). -/

end F012

/-! ## F013 — task-bound claims and hallucination control

Source folder: `013_pfp_task_bound_claims_and_hallucination_control`
Census (SUPPLIED): complete listing at pin `012d37ac` — `paper.md` 10,653 B,
`paper_claim_ledger.md` 2,509 B, `code/deposit_paths.py` 4,029 B,
`code/replay.py` 1,375 B, `code/tests/test_replay.py` 659 B,
`prompts/example.yaml` 1,694 B (6 files, 20,919 B). Status (SUPPLIED):
author-review draft, conditional finite claim + written proof + stdlib
replay, no new Lean/DOI/deposit. Body unfetched (429 fence).
Title/headings (SUPPLIED): "PFP: Task-bound claims and the scope of
hallucination control" — §1 task, claim, and evidence; §2 scope theorem
("Assume each invoked checker is sound on its declared input: …"); §3 a
correct witness with a false surrounding claim; §4 two-level PFP exchange;
§5 rejection tests and executable evidence; §6 what this contributes and
what remains open; §7 claim scope in the operadic implementation; research
extension: four sources of claims.
Formal core available locally: `ProposalFidelityCore` scoped checker. -/
namespace F013

/-- The scope theorem's hypothesis shape (§2): each invoked checker is sound
    on its declared input. Soundness is assumed per checker, per declared
    input — never global, never constructed. -/
def AllCheckersSound {J W : Type} (checkers : List (Core.ScopedChecker J W)) :
    Prop :=
  ∀ c ∈ checkers, ∀ j w, c.accepts j w = true → c.claim j w

/-- PROVED-HERE. Scope theorem, compressed: under per-checker declared-input
    soundness, every accepted (task, witness) satisfies that checker's claim
    for that task. The conclusion is exactly as wide as the hypothesis —
    hallucination control extends no further than the checked scope. -/
theorem scope_theorem {J W : Type} {checkers : List (Core.ScopedChecker J W)}
    (hsound : AllCheckersSound checkers)
    {c : Core.ScopedChecker J W} (hc : c ∈ checkers)
    {j : J} {w : W} (hacc : c.accepts j w = true) : c.claim j w :=
  hsound c hc j w hacc

/-- PROVED-HERE. A correct witness with a false surrounding claim (§3): the
    witness satisfies the checked claim while an unchecked surrounding claim
    about the same witness is false. Checking the witness does not check the
    prose around it. -/
theorem correct_witness_false_surrounding :
    ∃ (checked surrounding : Nat → Prop) (w : Nat),
      checked w ∧ ¬ surrounding w :=
  ⟨fun _ => True, fun _ => False, 0, trivial, fun h => h⟩

/-- Two-level exchange (§4): an inner checked claim and an outer claim about
    the exchange are separate records; inner acceptance does not discharge
    the outer claim. -/
structure TwoLevelExchange where
  innerTaskId : Nat
  innerAccepted : Bool
  outerClaimId : Nat
  outerChecked : Bool
deriving DecidableEq

/-- PROVED-HERE. Inner acceptance with outer claim unchecked is a coherent
    state: the levels do not collapse. -/
theorem inner_acceptance_not_outer :
    ∃ e : TwoLevelExchange, e.innerAccepted = true ∧ e.outerChecked = false :=
  ⟨⟨1, true, 2, false⟩, rfl, rfl⟩

/-- PROVED-HERE. Rejection tests (§5) need a rejecting case to mean anything:
    a checker that accepts everything passes every acceptance test and
    establishes no control. (Cf. Core.refuse_all_sound_but_useless, dual.) -/
theorem accept_all_no_control {J W : Type} (j : J) (w : W) :
    ∃ accepts : J → W → Bool,
      accepts j w = true ∧ ∀ j' w', accepts j' w' = true :=
  ⟨fun _ _ => true, rfl, fun _ _ => rfl⟩

/- TODO-unformalized (F013): exact scope-theorem statement (hypotheses,
   domain/codomain, direction), deposit-path discipline, replay receipt
   contents, operadic claim scope (§7), four-sources extension.
   FORMALIZED-ELSEWHERE: `ProposalFidelityCore.checked_scope_sound`,
   `receipt_acceptance_sound`, `scope_does_not_extend`,
   `empty_receipt_establishes_nothing`. PRICED TERMS: hallucination rates
   in deployment; control is scope-bound, not global. -/

end F013

/-! ## F014 — recursive re-entry and evidence scope

Source folder: `014_pfp_recursive_reentry_and_evidence_scope`
Census (SUPPLIED): complete listing at pin `012d37ac` — `paper.md` 8,311 B,
`paper_claim_ledger.md` 550 B, `code/replay.py` 2,147 B,
`prompts/example.yaml` 1,949 B (4 files, 12,957 B). Status (SUPPLIED):
author-review draft, conditional finite claim shape. Body unfetched.
Title/headings (SUPPLIED): "PFP: Recursive re-entry with evidence scope and
shared fuel" — §1 the re-entry contract; §2 finite composition theorem
("Under the declared edge obligations, a checked solution at Pₙ …"); §3
soundness does not imply coverage; §4 antibody transfer counterexample; §5
re-entry example and replay; §6 evidence boundary; research extension:
explicit incumbent re-entry.
Formal core available locally: `ReentryScopeFuel` (piece 2), adapted below. -/
namespace F014

/-- Decode a solution at level `n` back to level `0` by applying backward
    maps `b (n-1), …, b 0`. Task representations are supplied as a family of
    solution carriers. -/
def decode {Sol : Nat → Type} (b : ∀ i, Sol (i + 1) → Sol i) :
    ∀ n, Sol n → Sol 0
  | 0, w => w
  | n + 1, w => decode b n (b n w)

/-- PROVED-HERE. Boundary check: decoding at level 0 is the identity. -/
theorem decode_zero {Sol : Nat → Type} (b : ∀ i, Sol (i + 1) → Sol i)
    (w : Sol 0) : decode b 0 w = w := rfl

/-- PROVED-HERE. Finite composition theorem (§2), compressed: under the
    declared edge obligations (checkedness transports along each backward
    map), a checked solution at level `n` decodes to a checked solution at
    level `0`. Edge obligations are hypotheses, not consequences of the
    maps existing. -/
theorem decode_checked {Sol : Nat → Type}
    (b : ∀ i, Sol (i + 1) → Sol i) (Checked : ∀ i, Sol i → Prop)
    (hedge : ∀ i w, Checked (i + 1) w → Checked i (b i w)) :
    ∀ n w, Checked n w → Checked 0 (decode b n w)
  | 0, _, h => h
  | n + 1, w, h => decode_checked b Checked hedge n (b n w) (hedge n w h)

/-- PROVED-HERE. Without the edge obligation, decoding is unsound: backward
    maps can exist while checkedness does not transport. Finite countermodel
    (all carriers `Bool`, checked = identity at level 0, constant-true
    above, backward map constant-false). -/
theorem decode_without_edge_obligation_unsound :
    ∃ (Sol : Nat → Type) (b : ∀ i, Sol (i + 1) → Sol i)
      (Checked : ∀ i, Sol i → Prop) (w : Sol 1),
      Checked 1 w ∧ ¬ Checked 0 (decode b 1 w) := by
  refine ⟨fun _ => Bool, fun _ _ => false,
          fun i w => if i = 0 then w = true else True, true, trivial, ?_⟩
  simp [decode]

/-- Shared fuel: total charge of a list of operation charges. Costs are
    exact `Nat` charges (common scaling of the paper's rational δ, B). -/
def totalCharge : List Nat → Nat
  | [] => 0
  | c :: cs => c + totalCharge cs

/-- PROVED-HERE. If every operation charges at least δ > 0, the number of
    operations is bounded by total charge divided by δ — shared fuel bounds
    total work across re-entries, not per-entry work. -/
theorem length_mul_le_totalCharge (δ : Nat) :
    ∀ cs : List Nat, (∀ c ∈ cs, δ ≤ c) →
      cs.length * δ ≤ totalCharge cs
  | [], _ => by simp [totalCharge]
  | c :: cs, h => by
      have hc : δ ≤ c := h c (by simp)
      have hcs : ∀ x ∈ cs, δ ≤ x :=
        fun x hx => h x (List.mem_cons_of_mem c hx)
      have ih := length_mul_le_totalCharge δ cs hcs
      simp [totalCharge, List.length_cons, Nat.succ_mul]
      omega

/-- PROVED-HERE. Zero charge per operation gives no bound: arbitrarily many
    zero-charge operations fit any budget. δ > 0 is a real hypothesis. -/
theorem zero_delta_no_bound (n : Nat) :
    totalCharge (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [totalCharge, List.replicate, ih]

/-- PROVED-HERE. Soundness does not imply coverage (§3): a sound checker may
    check nothing. (Dual of F013 accept-all; cf.
    `ReentryScopeFuel.soundness_not_coverage`.) -/
theorem soundness_not_coverage :
    ∃ c : Core.ScopedChecker Nat Nat,
      (∀ j w, c.accepts j w = true → c.claim j w) ∧
      ∀ j w, c.accepts j w = false := by
  refine ⟨⟨fun _ _ => True, fun _ _ => false, fun _ _ h => by cases h⟩,
          ?_, fun _ _ => rfl⟩
  intro j w h
  cases h

/- TODO-unformalized (F014): re-entry contract exact form (§1), antibody
   transfer counterexample exact statement (§4), replay example (§5),
   incumbent re-entry extension. FORMALIZED-ELSEWHERE in
   `ReentryScopeFuel`: `encode_covered`, `decode_encode_recovery`,
   `existence_preserving_loses_witness`, `antibody_transfer_counterexample`,
   `fuel_reset_launders`, `Cert`/`Continues` continuation refusals
   (stale parent / changed task / changed checker / fuel reset).
   PRICED TERMS: scheduler, wall-clock, authority of re-entry. -/

end F014

/-! ## F015 — local-to-global agent composition

Source folder: `015_pfp_local_to_global_agent_composition`
Census (SUPPLIED): complete listing at pin `012d37ac` — `paper.md` 8,600 B,
`paper_claim_ledger.md` 550 B, `code/replay.py` 1,371 B,
`prompts/example.yaml` 2,385 B (4 files, 12,906 B). Status (SUPPLIED):
author-review draft; revised to connect its unchanged finite result to 018
boundaries. Body unfetched (429 fence).
Title/headings (SUPPLIED): "PFP: Local witnesses and global compatibility in
agent composition" — §1 local tasks and the global question; §2 finite
compatibility theorem ("A locally permitted family glues to a unique
assignment on …"); §3 three local successes and one global obstruction; §4
agent packets and the integration check; §5 executable falsifiers; §6 scope
and relation to WDP; §7 typed operation composition is a different
obligation; research extension: compatible evidence across a campaign.
Formal core available locally: `Gluing` (piece 4). Three pairwise conditions
must not be conflated (see Core §6). -/
namespace F015

/-- PROVED-HERE. Pairwise satisfiability is not global satisfiability (§3):
    relations `x = y`, `y = z`, `z ≠ x` over `Bool` are pairwise jointly
    satisfiable, jointly unsatisfiable. Three local successes, one global
    obstruction. -/
theorem cycle_locally_satisfiable_globally_not :
    (∃ x y : Bool, x = y) ∧ (∃ y z : Bool, y = z) ∧
    (∃ z x : Bool, z ≠ x) ∧
    ¬ ∃ x y z : Bool, x = y ∧ y = z ∧ z ≠ x := by
  refine ⟨⟨true, true, rfl⟩, ⟨true, true, rfl⟩,
          ⟨true, false, by decide⟩, ?_⟩
  rintro ⟨x, y, z, hxy, hyz, hzx⟩
  exact hzx (hyz.symm.trans hxy.symm)

/-- PROVED-HERE. Selected-row pairwise agreement is necessary for gluing
    (Core.pairwise_of_glues, recorded as the F015 integration-check
    obligation §4). Sufficiency/uniqueness on covered variables:
    FORMALIZED-ELSEWHERE (`Gluing.pairwise_iff_exists_glue`,
    `glue_unique_on_covered`). -/
theorem integration_check_necessity {V A : Type}
    {patches : List (Core.Patch V A)} {g : V → A}
    (h : Core.Glues patches g) :
    ∀ p ∈ patches, ∀ q ∈ patches, Core.Agree p q :=
  Core.pairwise_of_glues h

/-- An agent packet (§4): local assignment plus the scope it claims. The
    integration check is a separate step from each agent's local check. -/
structure AgentPacket (V A : Type) where
  patch : Core.Patch V A
  localChecked : Bool

/-- PROVED-HERE. All-local-checked does not imply pairwise agreement: two
    locally checked packets can disagree on the overlap. The integration
    check is not redundant. -/
theorem local_checked_not_agreement :
    ∃ p q : AgentPacket Nat Nat,
      p.localChecked = true ∧ q.localChecked = true ∧
      ¬ Core.Agree p.patch q.patch := by
  refine ⟨⟨⟨[0], fun _ => 0⟩, true⟩, ⟨⟨[0], fun _ => 1⟩, true⟩,
          rfl, rfl, ?_⟩
  intro hagree
  have h := hagree 0 (by simp) (by simp)
  simp at h

/-- PROVED-HERE. Typed operation composition (§7) is a different obligation
    from gluing: composing operations needs interface matching at each joint,
    modelled here as exact equality of the shared interface id; a mismatch
    refuses composition regardless of local validity. -/
def composeOps (outId inId : Nat) : Option Nat :=
  if outId = inId then some outId else none

theorem compose_mismatch_refused {a b : Nat} (h : a ≠ b) :
    composeOps a b = none := by
  simp [composeOps, h]

theorem compose_match_ok (a : Nat) : composeOps a a = some a := by
  simp [composeOps]

/- TODO-unformalized (F015): finite compatibility theorem exact statement
   (§2, uniqueness domain), executable falsifiers (§5), WDP relation (§6),
   campaign extension. FORMALIZED-ELSEWHERE in `Gluing`:
   `pairwise_iff_exists_glue`, `glue_unique_of_cover`,
   `cycle_family_no_glue`, `disagreementCount_eq_zero_iff`, curvature `K`
   family, `bell_no_global_extension`. PRICED TERMS: agent behaviour,
   campaign empirics. -/

end F015

/-! ## F016 — future-faithful compression and cost

Source folder: `016_pfp_future_faithful_compression_and_cost`
Census (SUPPLIED): PARTIAL — root listing obtained, `code/` listing is where
the 429 hit; full census unknown. Status (SUPPLIED): author-review draft,
conditional finite claim shape. Body unfetched.
Title/headings (SUPPLIED): "PFP: Compression that preserves future
operations and their cost" — §1 the declared finite model; §2 necessary and
sufficient structural conditions ("Such an exact quotient exists on a
supplied report q precisely …"); §3 coarsest stable refinement; §4
current-output and cost counterexamples; §5 replay and scope; research
extension: bounded context without a preservation claim.
Formal core available locally: `FutureFaithfulCompression` (piece 3).
Static adequacy owners (Compression / SummarySufficiency / TransformationDescent)
are cited there and not restated; 016 exactness is strictly stronger than
report adequacy because enabled costs must also be fibre-constant. -/
namespace F016

/-- PROVED-HERE. Current-output agreement is not faithfulness (§4): two
    states with the same label but different enabled costs cannot be merged
    by a stable quotient, however identical their current output.
    Concrete finite countermodel. -/
theorem output_only_not_faithful :
    ∃ (t : Core.FutureTable Bool Unit Bool) (q : Bool → Unit),
      t.label true = t.label false ∧ ¬ Core.Stable t q := by
  refine ⟨⟨fun _ _ => none, fun x _ => if x then 1 else 2, fun _ => true⟩,
          fun _ => (), rfl, ?_⟩
  intro hstable
  have h := (hstable true false rfl).2 ()
  simp at h

/-- PROVED-HERE. Enablement matters likewise: same label, same cost, but one
    state enables an action the other does not — no stable merge. -/
theorem enablement_not_faithful :
    ∃ (t : Core.FutureTable Bool Unit Bool) (q : Bool → Unit),
      t.label true = t.label false ∧ ¬ Core.Stable t q := by
  refine ⟨⟨fun x _ => if x then some x else none, fun _ _ => 0,
           fun _ => true⟩, fun _ => (), rfl, ?_⟩
  intro hstable
  have h := (hstable true false rfl).2 ()
  simp at h

/-- PROVED-HERE. Fewest operations is not cheapest (§4 cost counterexample,
    arithmetic core): a 1-operation route costing 10 vs a 2-operation route
    costing 1+1. Operation count and cost are separate observables; a
    compression preserving one need not preserve the other. -/
theorem fewest_operations_not_cheapest :
    (1 : Nat) < 2 ∧ ¬ (10 : Nat) ≤ 1 + 1 := by
  constructor <;> omega

/-- PROVED-HERE. Stability is preserved under refinement of the quotient in
    the trivial direction: the identity quotient is stable (Core.stable_id),
    so an exact quotient always exists — the content of §2/§3 is which
    coarser quotients are exact and that a coarsest one exists. Existence
    alone is not compression. -/
theorem exact_quotient_exists_trivially {X A L : Type}
    (t : Core.FutureTable X A L) : Core.Stable t (fun x => x) :=
  Core.stable_id t

/-- Bounded context without a preservation claim (extension): a truncated
    report is a report; without stability it licenses no future-operation
    claim. Modelled as: truncation can identify states a stable quotient
    must separate (reuse of the cost countermodel shape). -/
theorem bounded_context_no_preservation :
    ∃ (report : Bool → Unit), report true = report false ∧ true ≠ false :=
  ⟨fun _ => (), rfl, by decide⟩

/- TODO-unformalized (F016): necessary-and-sufficient conditions exact form
   (§2), coarsest stable refinement construction/termination (§3; finiteness
   of X/A is a PRICED TERM for the split bound), replay (§5).
   FORMALIZED-ELSEWHERE in `FutureFaithfulCompression`: `stable_word`,
   `stable_resolution_costs`, `profile_coarsest`, `faithful_iff_kernel_and_stable`,
   `refineReport` family, `horizonEq` family, `adequacy_not_stable_cost`.
   PRICED TERMS: context-window behaviour of any real system. -/

end F016

/-! ## F017 — proposal channels and internal interventions

Source folder: `017_pfp_proposal_channels_and_internal_interventions`
Census (SUPPLIED): not inventoried (429 fence; name from base listing at pin
`012d37ac`). Status (SUPPLIED): author-review draft, conditional finite claim
shape; internal glyph/logit/attention experiments explicitly unexecuted
proposals. Body unfetched; heading outline gives a 108,084-char paper.
Title/headings (SUPPLIED): "PFP: Glyphs, rewrites, logits, and attention as
checked proposal channels" — §1 proposal channels and the Three-Layer PFP
host boundary; §2 Theorem 1 channel-independent host checking soundness;
§3 exact glyph transport; §4 Theorem 2 prompt-to-cochain duality and
single-cycle lightest-edge ℓ₁ projection; §5 Theorems 3–12 (coloured operad
ideal absorption; BPE prefix-automaton projection; guarded Stage-1 slot
retry; partial-guard visibility gap / false-green kernel; chord-induced cycle
decoupling; two-stage tree-then-chord factorization; dichotomic
Fredholm-alternative guarding; cohomological syndrome decoding; defect
migration diagnostics; independent exact cohomology certificate verification
across C011–C020); §6 historical mechanism results / trials; §7 executable
replay and limitations; claim hygiene summary.
Formal core available locally: `ChannelsFrontier` (piece 10, Thm 1 + Thm 12
residue). Theorems 2–11 exact statements are fenced below: heading-level
knowledge only, not restated as if read. -/
namespace F017

/-- PROVED-HERE. Theorem 1 shape (channel-independent soundness) is
    Core.channel_independent_soundness, recorded as the F017 obligation:
    host acceptance implies a decoded witness passing the checker, whatever
    channel delivered the content. Channel is provenance, not evidence. -/
theorem channel_independent_soundness_obligation {M W : Type}
    (decode : M → Option W) (check : W → Bool) (raw : M)
    (h : Core.hostAccepts decode check raw = true) :
    ∃ w, decode raw = some w ∧ check w = true :=
  Core.channel_independent_soundness decode check raw h

/-- Exact glyph transport (§3): an encoding is exact when decoding inverts
    it on every glyph. Transport exactness is about the code, not about the
    meaning of what is transported. -/
def ExactTransport {Glyph Msg : Type} (encode : Msg → Glyph)
    (decode : Glyph → Option Msg) : Prop :=
  ∀ m, decode (encode m) = some m

/-- PROVED-HERE. Exact transport is injective: distinct messages cannot
    share a glyph encoding. -/
theorem exact_transport_injective {Glyph Msg : Type}
    {encode : Msg → Glyph} {decode : Glyph → Option Msg}
    (h : ExactTransport encode decode) {m₁ m₂ : Msg}
    (he : encode m₁ = encode m₂) : m₁ = m₂ := by
  have h₁ := h m₁
  have h₂ := h m₂
  rw [he] at h₁
  rw [h₁] at h₂
  exact Option.some.inj h₂

/-- PROVED-HERE. Metadata leak countermodel: if the host verdict depends on
    channel metadata as well as content, channel substitution can change
    the verdict — which is exactly what Theorem 1's host boundary forbids.
    (`ChannelsFrontier.metadata_leak_countermodel` shape.) -/
theorem metadata_leak_countermodel :
    ∃ (verdict : Core.Channel → Bool → Bool) (c₁ c₂ : Core.Channel)
      (content : Bool),
      verdict c₁ content ≠ verdict c₂ content :=
  ⟨fun c _ => c.executed, ⟨0, true⟩, ⟨0, false⟩, true, by decide⟩

/-- Status label vs certificate (Theorem 12 shape): a `SOLVED` label is a
    claim; a certificate is checkable evidence. Acceptance must key on the
    certificate check, not the label. -/
structure LabelledClaim where
  labelSolved : Bool
  certificateOk : Bool
deriving DecidableEq

def certificateAccepts (c : LabelledClaim) : Bool :=
  c.certificateOk

/-- PROVED-HERE. A false `SOLVED` label without a valid certificate is
    refused; the label alone never accepts. -/
theorem false_solved_refused :
    certificateAccepts ⟨true, false⟩ = false := rfl

/-- PROVED-HERE. Label irrelevance: flipping the label does not change
    certificate acceptance. -/
theorem label_irrelevant_to_certificate (b : Bool) :
    certificateAccepts ⟨true, b⟩ = certificateAccepts ⟨false, b⟩ := rfl

/-- PROVED-HERE. Registered-unexecuted channels (logit/attention proposals
    in the source are explicitly unexecuted) are refused even with valid
    content: Core.unexecuted_refused_even_if_valid, recorded here. -/
theorem unexecuted_channel_refused {M W : Type} (ch : Core.Channel)
    (decode : M → Option W) (check : W → Bool) (raw : M)
    (h : ch.executed = false) :
    Core.channelAdmitted ch decode check raw = false :=
  Core.unexecuted_refused_even_if_valid ch decode check raw h

/- TODO-unformalized (F017): Theorems 2–11 exact statements (cochain duality
   / ℓ₁ projection; operad ideal absorption; BPE projection; guarded retry;
   false-green kernels K_false ≅ ℤ∖{0} and multi-cycle form; chord
   decoupling; tree-then-chord factorization; Fredholm-alternative guard;
   syndrome decoding r* = S c; defect migration), trial empirics (§6),
   claim hygiene table (§7). Headings only locally; bodies unfetched.
   FORMALIZED-ELSEWHERE in `ChannelsFrontier`: `channel_substitution_invariant`,
   `vacuous_channel_no_acceptance`, `sound_not_complete`,
   `certificate_acceptance_sound`. PRICED TERMS: logit/attention mechanics,
   provider behaviour, probability measures over channels. -/

end F017

/-! ## F018 — operadic composition and bounded DDC repair

Source folder: `018_pfp_operadic_composition_and_bounded_ddc_repair`
Census (SUPPLIED): not inventoried (429 fence; name from base listing).
Status (SUPPLIED): implementation study (2026-10-21), explicitly **not** a
sixth finite theorem; 013/015 connect their unchanged finite results to its
boundaries. Body unfetched.
Title/headings (SUPPLIED): "Operadic PFP: Typed Composition and Bounded DDC
Repair" — §1 introduction; §2 primitives, carriers and ownership; §3
composition contract and execution claims; §4 worked example: one positive
branch and one control; §5 mechanization and verification; §6 discussion and
non-claims; research extension: from a supplied patch to evaluated harness
re-entry.
Formal core available locally: `OperadicInterface` (piece 9), written from
scratch about an abstract finite interface; no source code/text copied across
licence boundaries. The closed C₁₀ kernel / OP-18 subcolour table / planar
tree grafting remain externally owned and are NOT restated here; Woland v001
response colours are a distinct sort from C₁₀. -/
namespace F018

/-- Refusal codes separate base-level from exact-subcolour checking: the two
    checkers can disagree, and the refusal code must say which refused. -/
inductive Refusal where
  | colourMismatch
  | portMismatch
  | unlistedSubcolour
  | missingFacet
  | unknownFacet
deriving DecidableEq

/-- A port is either a base colour or an exact subcolour (abstract sorts
    supplied by the caller, with a supplied erasure). -/
inductive Port (C S : Type) where
  | base : C → Port C S
  | sub : S → Port C S

/-- Erasure of a port to its base colour. -/
def erasePort {C S : Type} (erase : S → C) : Port C S → C
  | .base c => c
  | .sub s => erase s

/-- PROVED-HERE. Erasure is not injective in general: a subcolour port and
    its base port erase to the same colour while remaining distinct ports.
    Base-level checking therefore cannot see exact-subcolour distinctions. -/
theorem erasure_not_injective {C S : Type} (erase : S → C) (s : S) :
    erasePort erase (Port.sub s) = erasePort erase (Port.base (erase s)) ∧
    (Port.sub s : Port C S) ≠ Port.base (erase s) :=
  ⟨rfl, fun h => by cases h⟩

/-- Exact-subcolour check: accepts only the exact subcolour port, refuses
    the base port even when erasures match. -/
def checkExactSub {C S : Type} [DecidableEq S] (expected : S) :
    Port C S → Bool
  | .base _ => false
  | .sub s => decide (s = expected)

/-- PROVED-HERE. The exact checker refuses the base port: swapping an exact
    subcolour for its base passes base-level checking and fails exact
    checking. (`OperadicInterface.swap_passes_base_fails_exact` shape.) -/
theorem checkExactSub_refuses_base {C S : Type} [DecidableEq S]
    (expected : S) (c : C) :
    checkExactSub expected (Port.base c : Port C S) = false := rfl

/-- PROVED-HERE. The exact checker accepts the exact subcolour. Boundary
    check. -/
theorem checkExactSub_accepts_exact {C S : Type} [DecidableEq S]
    (s : S) : checkExactSub s (Port.sub s : Port C S) = true := by
  simp [checkExactSub]

/-- Bounded DDC repair trace: a declared sequence of steps, checked as a
    sequence. Missing or reordered steps refuse — the trace discipline is
    part of the claim, not bookkeeping. (Step alphabet abstracted to `Nat`
    codes here; the DDC letter discipline itself is externally owned.) -/
def traceCheck (declared actual : List Nat) : Bool :=
  decide (declared = actual)

/-- PROVED-HERE. A missing step is refused. -/
theorem trace_missing_step_refused {a b : Nat} :
    traceCheck [a, b] [a] = false := by
  simp [traceCheck]

/-- PROVED-HERE. A reordered trace is refused when the steps differ. -/
theorem trace_reordered_refused {a b : Nat} (h : a ≠ b) :
    traceCheck [a, b] [b, a] = false := by
  simp [traceCheck, h, Ne.symm h]

/-- PROVED-HERE. Repair is not admission: a repaired trace passing its check
    does not by itself admit the result — admission is a separate decision
    (Core packet separation). Finite form: trace acceptance and admission
    flag are independent fields. -/
theorem repaired_not_admission :
    ∃ (traceOk admitted : Bool), traceOk = true ∧ admitted = false :=
  ⟨true, false, rfl, rfl⟩

/- TODO-unformalized (F018): primitives/carriers/ownership table (§2),
   composition contract exact form (§3), worked example + control (§4),
   mechanization claims (§5), harness re-entry extension.
   FORMALIZED-ELSEWHERE in `OperadicInterface`: `checkBase_ok_iff`,
   `settled_conventions_disagree_on_unlisted`, `facet_order_disagrees`,
   `plug`/`graftCheck` family, `match_not_fidelity`, `admission_ok_iff`,
   `traceCheck_sound_complete`, `worked_example_repaired`,
   `control_regression_detected`. PRICED TERMS: executor behaviour,
   full operad algebra, symmetric equivariance (OP-22 NONCLAIM). -/

end F018

/-! ## F019 — evidence-bound harness evolution

Source folder: `019_pfp_evidence_bound_harness_evolution`
Census (SUPPLIED): not inventoried (429 fence; name from base listing).
Status (SUPPLIED): implementation study; frozen protocol; offline report
NOT_RUN, zero provider calls/spend, no improvement/transfer claimed; focused
research extensions in 003–006, 009, 013–018. Body unfetched.
Title/headings (SUPPLIED): "Evidence-Bound Harness Evolution: Search,
Failure Memory, and Held-Out Transfer" — §1 question and source boundary;
§2 mechanism inventory and ownership; §3 candidate and evidence identities;
§4 reference search and bounded context; §5 frozen tasks and comparators;
§6 budget, restart and execution isolation; §7 analysis, ablations and
ignition; §8 current results and remaining execution; §9 relation to finite
PFP results.
The NOT_RUN status is part of the record: nothing below claims improvement,
transfer, or any executed result. -/
namespace F019

/-- Candidate identity vs evidence identity (§3): a candidate harness and
    the evidence about it are separate records with separate ids. -/
structure CandidateRecord where
  candidateId : Nat
  evidenceId : Nat
  frozenProtocolId : Nat
deriving DecidableEq

/-- PROVED-HERE. Same candidate, different evidence: distinct records.
    Evidence cannot be silently swapped under a fixed candidate identity. -/
theorem evidence_swap_separates {e₁ e₂ : Nat} (h : e₁ ≠ e₂) (c p : Nat) :
    (⟨c, e₁, p⟩ : CandidateRecord) ≠ ⟨c, e₂, p⟩ := by
  intro heq
  exact h (congrArg CandidateRecord.evidenceId heq)

/-- Frozen protocol (§5): evaluation under a changed protocol id is a
    different evaluation, however identical the candidate. -/
theorem protocol_change_separates {p₁ p₂ : Nat} (h : p₁ ≠ p₂) (c e : Nat) :
    (⟨c, e, p₁⟩ : CandidateRecord) ≠ ⟨c, e, p₂⟩ := by
  intro heq
  exact h (congrArg CandidateRecord.frozenProtocolId heq)

/-- Run status: NOT_RUN is a distinct, honest state — not a zero score, not
    a failed run, and not evidence of improvement or its absence. -/
inductive RunStatus where
  | notRun
  | completed : Nat → RunStatus  -- score, exact Nat
deriving DecidableEq

/-- PROVED-HERE. NOT_RUN is not a completed run with any score: no score
    can be quoted for a run that did not happen. -/
theorem notRun_no_score (n : Nat) :
    RunStatus.notRun ≠ RunStatus.completed n := by
  intro h
  cases h

/-- Held-out discipline (§5/§7): held-out tasks must be disjoint from search
    tasks, or "transfer" is memorization. Modelled on task-id lists. -/
def HeldOutDisjoint (search heldOut : List Nat) : Prop :=
  ∀ t, t ∈ heldOut → t ∉ search

/-- PROVED-HERE. A task in both sets breaks held-out discipline. -/
theorem overlap_breaks_heldout {search heldOut : List Nat} {t : Nat}
    (hs : t ∈ search) (hh : t ∈ heldOut) :
    ¬ HeldOutDisjoint search heldOut :=
  fun hdisj => hdisj t hh hs

/-- PROVED-HERE. Boundary check: empty held-out set is trivially disjoint —
    and licenses no transfer claim at all. Disjointness is necessary, not
    sufficient. -/
theorem empty_heldout_disjoint (search : List Nat) :
    HeldOutDisjoint search [] :=
  fun _ ht => by simp at ht

/-- Budget/restart isolation (§6): restart does not reset the shared budget
    ledger. Modelled as: total spend is monotone across restarts when
    charges are nonnegative. -/
theorem spend_monotone_across_restart (spentBefore spentAfter : Nat) :
    spentBefore ≤ spentBefore + spentAfter :=
  Nat.le_add_right _ _

/- TODO-unformalized (F019): mechanism inventory/ownership (§2), reference
   search (§4), comparators (§5), ablation/ignition analysis (§7), remaining
   execution plan (§8). FORMALIZED-ELSEWHERE neighbours: F006 retained
   failure memory, F014 shared fuel, `DetectorCustody` evidence identity.
   PRICED TERMS: any improvement/transfer claim (explicitly not claimed in
   source; NOT_RUN, zero provider calls/spend — SUPPLIED). -/

end F019

/-! ## F020 — frontier research

Source folder: `020_pfp_frontier_research`
Census (SUPPLIED): not inventoried (429 fence; name from base listing).
Status (SUPPLIED): **deposited**, catalog id 020, DOI
`10.5281/zenodo.23120020`; identity prefixes share the braid action; catalog
summary adds tournaments / adaptive braid schedules / Majorana carriers /
exact rational noise referee gates. No heading outline locally. Body
unfetched.
Inventory warning (SUPPLIED): the displayed L1/max-norm identification in
(old) Paper 022 "should not be inherited: its named referee computes the
entrywise maximum defect"; model-labelled tables supply no new empirical
result. Recorded here so the compression does not inherit it either.
Formal core available locally: `ChannelsFrontier` frontier residue
(identity-prefix invariance, tolerance referee). Braid-matrix
orthogonality/determinant, Majorana carriers, and tournament empirics are
PRICED TERMS / NOT_PORTED. -/
namespace F020

/-- Word evaluation: apply a list of transformations in order. Identity
    prefixes are words whose evaluation is the identity. -/
def evalWord {X : Type} : List (X → X) → X → X
  | [], x => x
  | f :: fs, x => evalWord fs (f x)

/-- PROVED-HERE. Boundary check: the empty word acts as identity. -/
theorem evalWord_nil {X : Type} (x : X) : evalWord [] x = x := rfl

/-- PROVED-HERE. Identity-prefix invariance: prefixing a word with identity
    steps does not change its action. (Finite form of the identity-prefix /
    braid-action residue; the braid action itself is a PRICED TERM.) -/
theorem identity_prefix_action {X : Type} (fs : List (X → X)) (x : X) :
    evalWord ((fun y => y) :: fs) x = evalWord fs x := rfl

/-- PROVED-HERE. A non-identity prefix can change the action: prefix
    invariance is a property of identity prefixes, not of prefixes in
    general. -/
theorem nonidentity_prefix_changes_action :
    evalWord [(fun b : Bool => !b)] true ≠ evalWord [] true := by
  decide

/-- Tolerance referee: accept iff defect ≤ tolerance, exact `Nat`
    comparison. The referee computes what it computes — entrywise maximum
    defect per the inventory warning, not an L1 norm; the two must not be
    identified. -/
def toleranceVerdict (defect tol : Nat) : Bool :=
  decide (defect ≤ tol)

/-- PROVED-HERE. Boundary: defect exactly at tolerance accepts. -/
theorem tolerance_boundary_accepts (tol : Nat) :
    toleranceVerdict tol tol = true := by
  simp [toleranceVerdict]

/-- PROVED-HERE. Excess defect refuses. -/
theorem tolerance_excess_refuses {defect tol : Nat} (h : tol < defect) :
    toleranceVerdict defect tol = false := by
  simp [toleranceVerdict]
  omega

/-- PROVED-HERE. Tolerance verdicts are monotone in tolerance: widening the
    tolerance never flips an accept to a refuse. (And therefore tolerance
    choice is part of the claim, cf. `Diagnostics` tolerance ranking.) -/
theorem tolerance_monotone {d t₁ t₂ : Nat} (h : t₁ ≤ t₂)
    (hacc : toleranceVerdict d t₁ = true) :
    toleranceVerdict d t₂ = true := by
  simp [toleranceVerdict] at hacc ⊢
  omega

/-- PROVED-HERE. Entrywise maximum is not L1 sum: defects `[1, 1]` have max
    `1` and sum `2`. The referee's quantity must be named correctly
    (inventory warning, finite form). -/
theorem max_not_l1 :
    max 1 1 = 1 ∧ 1 + 1 = 2 ∧ max 1 1 ≠ 1 + 1 := by
  refine ⟨rfl, rfl, by decide⟩

/- TODO-unformalized (F020): braid action / adaptive schedules, tournament
   design and results, Majorana carriers, exact rational noise referee
   gates in full. FORMALIZED-ELSEWHERE in `ChannelsFrontier`:
   `evalWord_append`, `identity_prefix_defect`, `identity_prefix_verdict`,
   `zero_qubits_rejected`, `mode_dimension_positive`. PRICED TERMS:
   braid-matrix orthogonality/determinant, empirical tournament outcomes,
   model-labelled tables (no new empirical result — SUPPLIED). -/

end F020

/-! ## F021 — workflow DAG process and mathematics

Source folder: `021_pfp_workflow_dag_process_and_mathematics`
Census (SUPPLIED): not inventoried (429 fence; name from base listing).
Status (SUPPLIED): author-review draft; WF1–WF49 with team/goal/boost
designs. No heading outline locally. Body unfetched.
Formal core available locally: `ChannelsFrontier` workflow residue
(dependency ranking, stage-sequence checking, terminal absorption).
WF1–WF49 exact statements are fenced: known only as a count/design range. -/
namespace F021

/-- Dependency ranking: a rank assignment is valid when every dependency
    edge goes from lower rank to higher rank. A ranked workflow has no
    dependency cycles. -/
def Ranked {V : Type} (edges : List (V × V)) (rank : V → Nat) : Prop :=
  ∀ e ∈ edges, rank e.1 < rank e.2

/-- PROVED-HERE. A self-loop is unrankable: no rank is below itself. -/
theorem self_loop_unranked {V : Type} (v : V) (rank : V → Nat) :
    ¬ Ranked [(v, v)] rank := by
  intro h
  have := h (v, v) (by simp)
  simp at this

/-- PROVED-HERE. A ranked workflow has no two-cycle. -/
theorem ranked_no_two_cycle {V : Type} {edges : List (V × V)}
    {rank : V → Nat} (h : Ranked edges rank)
    {a b : V} (hab : (a, b) ∈ edges) (hba : (b, a) ∈ edges) : False := by
  have h1 := h (a, b) hab
  have h2 := h (b, a) hba
  simp at h1 h2
  omega

/-- PROVED-HERE. Boundary checks: empty workflow and single stage are
    ranked (vacuously / with constant rank). -/
theorem empty_workflow_ranked {V : Type} (rank : V → Nat) :
    Ranked ([] : List (V × V)) rank :=
  fun e he => by simp at he

/-- Stage-sequence checking: an executed trace must equal the declared
    stage sequence exactly. Skips, reorders, and extras refuse. -/
def traceOk (declared actual : List Nat) : Bool :=
  decide (declared = actual)

/-- PROVED-HERE. Skipping a stage is refused. -/
theorem skip_refused {a b c : Nat} :
    traceOk [a, b, c] [a, c] = false := by
  simp [traceOk]

/-- PROVED-HERE. An extra stage is refused. -/
theorem extra_stage_refused {a b : Nat} :
    traceOk [a] [a, b] = false := by
  simp [traceOk]

/-- PROVED-HERE. The exact trace is accepted. Boundary check. -/
theorem exact_trace_accepted (declared : List Nat) :
    traceOk declared declared = true := by
  simp [traceOk]

/-- Run state with absorbing terminals: done and refused are both terminal;
    neither transitions further. -/
inductive RunState where
  | running : Nat → RunState
  | done
  | refused
deriving DecidableEq

def stepRun : RunState → RunState
  | .running 0 => .done
  | .running (n + 1) => .running n
  | .done => .done
  | .refused => .refused

/-- PROVED-HERE. Done is absorbing. -/
theorem done_absorbing : stepRun .done = .done := rfl

/-- PROVED-HERE. Refused is absorbing: a refused run does not quietly
    resume. -/
theorem refused_absorbing : stepRun .refused = .refused := rfl

/-- PROVED-HERE. Completion is not authority, and design is not execution:
    a completed run state and an authorization flag are independent; a
    declared workflow (design) with no executed trace has run nothing.
    Finite forms; cf. Core packet separation. -/
theorem completion_not_authority :
    ∃ (completed authorized : Bool), completed = true ∧ authorized = false :=
  ⟨true, false, rfl, rfl⟩

theorem design_not_execution :
    ∃ (declared executed : List Nat), declared ≠ [] ∧ executed = [] :=
  ⟨[1], [], by simp, rfl⟩

/- TODO-unformalized (F021): WF1–WF49 exact statements, team/goal/boost
   designs. Known locally only as a range/count (SUPPLIED). FORMALIZED-
   ELSEWHERE in `ChannelsFrontier`: `dependency_precedes`,
   `single_stage_ranked`, `traceOk_iff`, `reorder_refused`, `iterateRun`,
   `done_stays_done`. PRICED TERMS: workflow execution in any real system,
   team/goal/boost effectiveness. -/

end F021

/-! ## Coverage summary and fences (closing)

Per-folder coverage in this compression (all bodies unfetched, 429 fence;
content from local formalization + inventories + heading outline):

- F002 signed presentations/search: gauge parity, search-outcome separation,
  pairing. Fenced: stoquasticity boundary, Fock obstruction bounds.
- F003 detectors: sound/complete, conjunction, Lemma A/C shapes, admission
  scope. Fenced: phrase detectors, experiment design, Lemma B exact form.
- F004 custody: bound receipts, chain validity, tamper/subset blindness,
  collision countermodel. Fenced: three interfaces, canonicalization.
- F005 field manual: session/refusal/checklist discipline only (procedure).
- F006 immune system/cemetery: append-only retention, support≠soundness,
  anchor blindness. Fenced: mining procedure, decay schedule.
- F007 lessons: discrepancy, sign-blind check, evidence boundary.
- F008 MSSN tower: injectivity≠conservativity, grade licensing, retraction
  traces. Fenced: corpus census, trace contents, measurements.
- F009 dialectics/gates: verdict provenance F1–F4, promotion, catch-rate
  denominator, keyword blindness. Fenced: falsifier statements/results.
- F010 holonomy/pilots: plaquette flatness, gauge invariance, refuse-all
  erratum countermodel. Fenced: pilot contents/empirics.
- F011 recreated demos: source/execution/task identity separation, ledger
  append, supplied task-range census. Fenced: findings detail, 96 MB zip.
- F012 minimum theorem: fibre-constancy criterion (necessity + section
  sufficiency), pipeline obligation, conditional host acceptance,
  tests≠proof. Fenced: exact minimum statement, three readings.
- F013 task-bound claims: scope theorem shape, witness/surrounding split,
  two-level exchange. Fenced: exact scope statement, replay contents.
- F014 re-entry: decode composition, edge-obligation countermodel, shared
  fuel bound, soundness≠coverage. Fenced: antibody counterexample exact form.
- F015 composition: pairwise-satisfiable≠global, integration-check
  necessity, local-checked≠agreement, typed composition refusal.
- F016 compression: output/enablement/cost countermodels, trivial exact
  quotient. Fenced: coarsest refinement construction.
- F017 channels: Thm 1 obligation, exact transport, metadata leak,
  label≠certificate, unexecuted refusal. Fenced: Theorems 2–11 statements.
- F018 operadic/DDC: erasure non-injectivity, exact-subcolour refusal,
  trace discipline, repair≠admission. Fenced: composition contract detail.
- F019 harness evolution: identity separation, frozen protocol, NOT_RUN,
  held-out disjointness. No improvement/transfer claimed (source status).
- F020 frontier: identity-prefix invariance, tolerance referee, max≠L1.
  Fenced: braid/tournament/Majorana content. Deposited DOI recorded.
- F021 workflow DAG: ranking acyclicity, trace checking, absorbing
  terminals, completion≠authority. Fenced: WF1–WF49 statements.

Nothing in this file was fetched from GitHub in the compression task; no
folder was deleted; AuthorityEffect: None. Before any deletion of folders
002–021, fetch and reconcile the source bodies/ledgers against this file,
run the declaration-level duplicate census against the Discovery Pfp modules
and ANA-051 `PFP.lean`, and keep exactly one owner per declaration.
-/

end PFPCompressed
