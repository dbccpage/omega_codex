import Aleph.«0.0.2.1.1.ZeroEquivalence»

/-!
# Authorization boundary: report factorization, terminal verdicts, finite extensions

Core-only Lean 4.33 reconstruction of TFQM revision
`fdf9bbd6e793378f2fb11b0fc715c0a7fa3e1b4d`, files
`lean4/AuthIncompleteness/Core.lean`, `lean4/AuthIncompleteness/Terminal.lean`,
`lean4/AuthIncompleteness/Externality.lean`, `lean4/AuthIncompleteness/PDModels.lean`,
`lean4/AuthIncompleteness/PDBridge.lean` (legacy: Lean 4.35 with Mathlib, although these
five files use no Mathlib lemma), and of `atlas/090_computation_complexity_pvnp/computation_proofs.md`
sections 3.0, 3.2, 3.3 items 1 and 2, and 3.4 item 2.

Layer: structural obstruction (report factorization barrier, terminal consequence of a
supplied no-decider premise) with finite fixtures; no operational specification and no
performed witnessing. No physical, organizational, cryptographic or LLM reading.

What the module states.
* Factorization barrier (`total_authorization_requires_adequacy`,
  `split_fiber_blocks_total_authorization`): a decision reading only a report is totally
  correct only if validity is constant on report fibers; one split fiber blocks every such
  decision. The identity report always decides (`identity_report_decides`, new; holds by
  definition, closed by `rfl`).
* Self receipt (`self_receipt_splits_validity`, `self_receipt_blocks_authorization`;
  `complete_receipt_decides_toy_contract` holds by definition, since `completeReceipt` is
  `toyValid`).
* Terminal verdicts (namespace `Terminal`): the acceptance bit decides validity iff the
  terminalizer is acceptance-sound and acceptance-complete (both directions; the converse
  `sound_complete_of_acceptance_bit_decides` is new); a rejection-sound closed terminalizer is
  acceptance-complete; under a supplied class-relative no-decider premise no allowed
  terminalizer is sound and complete, nor acceptance-sound, rejection-sound and closed; the
  Bool fixture has all four properties. Each of the five hypotheses of
  `no_total_decider_blocks_closed_two_sided_terminalization` is shown needed by a
  countermodel (`closed_two_sided_needs_*`, new), and likewise each of the four hypotheses
  of `no_total_decider_blocks_sound_complete_authorization` (`sound_complete_needs_*`, new)
  and each of the two of `closed_two_sided_terminalization_is_acceptance_complete`
  (`acceptance_complete_needs_*`, new).
* Logical externality (namespace `Externality`): by definition, report-only authorization of
  a presentation does not depend on its site labels, because `CanAuthorize` does not read
  the site fields (`can_authorize_site_independent`, new, closed by `Iff.rfl`). The two
  legacy fixtures and the two missing corners (`separatedComplete`, `coLocatedCollapsed`,
  new) therefore also hold by definition as far as the sites are concerned; only the
  report fiber split of the collapsed report has content.
* Primitive Difference extensions (namespace `PDModels`): two authorization extensions over
  the same Bool primitive disagree on validity and terminal value (fixture evaluation; the
  extensions read only the carrier type of the primitive, not `mark` or `zero`, so this is
  not a fact about difference structure).
* Primitive Difference quotient bridge (namespace `PDBridge`): over the zero-equivalence
  kernel `OmegaCodex.ZeroEquivalence.Kernel` (DER-05) a quotient-only decision exists iff
  validity is constant on ZeroRel classes; the collapse kernel on Bool blocks it.

Admissions, by name: Lean core host; `Bool` as the verdict carrier; the decision class
`allowed` and the premise `NoTotalDecider allowed valid` are supplied inputs (no Rice or
halting theorem is stated here; the transport theorems of the legacy `GlobalLift.lean` belong
to slice C06 and are not carried); the validity predicates, reports, site labels, policies
and extensions of the fixtures are declared model inputs; `ZeroEquivalence.Kernel` as the
imported carrier of the primitive difference quotient. No minimum or lower bound is claimed.

Differences from the legacy statements.
* `Decides` and `NoTotalDecider` are restated here (same definitions as legacy
  `GlobalLift.lean`) so that the terminal part does not import C06.
* The legacy `PDBridge.lean` imports the TFQM module `Core` (`lean4/Core.lean`, present at
  revision fdf9bbd6, core Lean only; it is deleted only in the local working tree). That
  module supplies `ProjectionFiber.Core.PrimitiveDifference` with five fields (`δ`, `Zero`,
  reflexivity, symmetry, transitivity), `ResidualQuotient`, `classOf` and `classOf_eq_iff`;
  the namespace `ProjectionFiber.J011` (`pdSetoid`, `pdProj`, `collapsePD`) is defined in
  `PDBridge.lean` itself. The bridge is carried over Omega's `ZeroEquivalence.Kernel`, which
  has the same five fields; copying the fields gives a map to and from the legacy structure
  under which `ZeroRel` agrees by `Iff.rfl`, the residual quotients agree by `rfl`, and the
  carried statements and the legacy ones are definitionally interchangeable (checked against
  the legacy files compiled under Lean 4.33). `pdProj` is `classOf`; the legacy duplicate
  `FactorsThrough` is replaced by the one above.
* New statements (listed above) make the atlas claims "iff", "the identity report always
  does" and "whether or not the sites coincide" into theorems; the legacy files only had
  one direction or one fixture per corner.
* Several legacy theorems are evaluations of fixtures; they are kept and marked
  "fixture evaluation" in their docstrings.
-/
set_option autoImplicit false

namespace OmegaCodex.Computation.AuthorizationBoundary

/-! ## Factorization barrier (legacy `Core.lean`) -/

/-- A report-only authorizer decides validity exactly when validity factors through the
    report. -/
def FactorsThrough {Proposal Report : Type} (report : Proposal → Report)
    (valid : Proposal → Bool) (authorize : Report → Bool) : Prop :=
  ∀ proposal, authorize (report proposal) = valid proposal

/-- A report is adequate for a validity predicate exactly when the predicate is constant on
    every report fiber. -/
def Adequate {Proposal Report : Type} (report : Proposal → Report)
    (valid : Proposal → Bool) : Prop :=
  ∀ left right, report left = report right → valid left = valid right

/-- Any totally correct report-only authorizer requires report adequacy. -/
theorem total_authorization_requires_adequacy {Proposal Report : Type}
    (report : Proposal → Report) (valid : Proposal → Bool)
    (authorize : Report → Bool)
    (h : FactorsThrough report valid authorize) :
    Adequate report valid := by
  intro left right sameReport
  calc
    valid left = authorize (report left) := (h left).symm
    _ = authorize (report right) := congrArg authorize sameReport
    _ = valid right := h right

/-- A single validity-splitting report fiber blocks every report-only total authorizer. -/
theorem split_fiber_blocks_total_authorization {Proposal Report : Type}
    (report : Proposal → Report) (valid : Proposal → Bool)
    (split : ∃ left right,
      report left = report right ∧ valid left ≠ valid right) :
    ¬ (∃ authorize : Report → Bool,
      FactorsThrough report valid authorize) := by
  intro ⟨authorize, hAuthorizes⟩
  obtain ⟨left, right, sameReport, differentValidity⟩ := split
  exact differentValidity
    (total_authorization_requires_adequacy report valid authorize
      hAuthorizes left right sameReport)

/-- New: the identity report decides every validity predicate (the positive side of the
    barrier in atlas 3.3). Holds by definition (`rfl`). -/
theorem identity_report_decides {Proposal : Type} (valid : Proposal → Bool) :
    FactorsThrough (fun proposal : Proposal => proposal) valid valid := by
  intro proposal
  rfl

/-- A tiny submitted packet. `semanticBit` stands for a fact the contract cares about. -/
structure Packet where
  semanticBit : Bool

/-- A receipt that carries no information about the contract-relevant bit. -/
def selfReceipt (_packet : Packet) : Unit := ()

/-- The declared validity predicate for the toy contract. -/
def toyValid (packet : Packet) : Bool := packet.semanticBit

/-- The constant receipt identifies a valid and an invalid packet (fixture evaluation). -/
theorem self_receipt_splits_validity :
    ∃ left right : Packet,
      selfReceipt left = selfReceipt right ∧ toyValid left ≠ toyValid right := by
  refine ⟨{ semanticBit := false }, { semanticBit := true }, rfl, ?_⟩
  decide

/-- Hence no function of this self-receipt supplies total authorization for the toy
    contract. -/
theorem self_receipt_blocks_authorization :
    ¬ (∃ authorize : Unit → Bool,
      FactorsThrough selfReceipt toyValid authorize) :=
  split_fiber_blocks_total_authorization selfReceipt toyValid
    self_receipt_splits_validity

/-- A complete receipt retains the contract bit. -/
def completeReceipt (packet : Packet) : Bool := toyValid packet

/-- The complete receipt decides the toy contract (fixture evaluation; holds by definition,
    since `completeReceipt` is `toyValid`). -/
theorem complete_receipt_decides_toy_contract :
    FactorsThrough completeReceipt toyValid (fun bit => bit) := by
  intro packet
  rfl

/-! ## Terminal verdicts (legacy `Terminal.lean`) -/

namespace Terminal

/-- A Boolean procedure decides a predicate exactly when it is sound and complete for that
    predicate on every input (restated from legacy `GlobalLift.lean`). -/
def Decides {Input : Type} (predicate : Input → Prop)
    (decider : Input → Bool) : Prop :=
  ∀ input, decider input = true ↔ predicate input

/-- No procedure in the declared decision class is a total decider for the predicate
    (restated from legacy `GlobalLift.lean`; class-relative). -/
def NoTotalDecider {Input : Type} (allowed : (Input → Bool) → Prop)
    (predicate : Input → Prop) : Prop :=
  ¬ ∃ decider, allowed decider ∧ Decides predicate decider

/-- The terminal vocabulary: positive authorization, rejection, unresolved. -/
inductive AuthorizationTerminal where
  | authorized
  | rejected
  | unresolved
  deriving DecidableEq, Repr

/-- The acceptance bit: true exactly at `authorized`. -/
def acceptanceBit {Proposal : Type}
    (terminalize : Proposal → AuthorizationTerminal) : Proposal → Bool :=
  fun proposal => terminalize proposal == .authorized

/-- No invalid proposal is authorized. -/
def AcceptanceSound {Proposal : Type} (valid : Proposal → Prop)
    (terminalize : Proposal → AuthorizationTerminal) : Prop :=
  ∀ proposal, terminalize proposal = .authorized → valid proposal

/-- Every valid proposal is authorized. -/
def AcceptanceComplete {Proposal : Type} (valid : Proposal → Prop)
    (terminalize : Proposal → AuthorizationTerminal) : Prop :=
  ∀ proposal, valid proposal → terminalize proposal = .authorized

/-- No valid proposal is rejected. -/
def RejectionSound {Proposal : Type} (valid : Proposal → Prop)
    (terminalize : Proposal → AuthorizationTerminal) : Prop :=
  ∀ proposal, terminalize proposal = .rejected → ¬ valid proposal

/-- A closed terminalizer never returns `unresolved`. -/
def TerminalClosed {Proposal : Type}
    (terminalize : Proposal → AuthorizationTerminal) : Prop :=
  ∀ proposal, terminalize proposal ≠ .unresolved

/-- The acceptance bit is true exactly at positive authorization. -/
theorem acceptance_bit_true_iff {Proposal : Type}
    (terminalize : Proposal → AuthorizationTerminal) (proposal : Proposal) :
    acceptanceBit terminalize proposal = true ↔
      terminalize proposal = .authorized := by
  unfold acceptanceBit
  cases terminalize proposal with
  | authorized => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | rejected => exact ⟨fun h => absurd h (by decide), fun h => AuthorizationTerminal.noConfusion h⟩
  | unresolved => exact ⟨fun h => absurd h (by decide), fun h => AuthorizationTerminal.noConfusion h⟩

/-- Acceptance soundness and completeness make the acceptance bit a total decider. -/
theorem acceptance_bit_decides_of_sound_complete {Proposal : Type}
    {valid : Proposal → Prop}
    (terminalize : Proposal → AuthorizationTerminal)
    (sound : AcceptanceSound valid terminalize)
    (complete : AcceptanceComplete valid terminalize) :
    Decides valid (acceptanceBit terminalize) := by
  intro proposal
  constructor
  · intro accepted
    exact sound proposal
      ((acceptance_bit_true_iff terminalize proposal).mp accepted)
  · intro validProposal
    exact (acceptance_bit_true_iff terminalize proposal).mpr
      (complete proposal validProposal)

/-- New: conversely, if the acceptance bit decides validity the terminalizer is
    acceptance-sound and acceptance-complete. -/
theorem sound_complete_of_acceptance_bit_decides {Proposal : Type}
    {valid : Proposal → Prop}
    (terminalize : Proposal → AuthorizationTerminal)
    (decides : Decides valid (acceptanceBit terminalize)) :
    AcceptanceSound valid terminalize ∧ AcceptanceComplete valid terminalize := by
  constructor
  · intro proposal authorized
    exact (decides proposal).mp
      ((acceptance_bit_true_iff terminalize proposal).mpr authorized)
  · intro proposal validProposal
    exact (acceptance_bit_true_iff terminalize proposal).mp
      ((decides proposal).mpr validProposal)

/-- The acceptance bit decides validity iff the terminalizer is acceptance-sound and
    acceptance-complete (atlas 3.2 item 1 with its converse). -/
theorem acceptance_bit_decides_iff {Proposal : Type}
    {valid : Proposal → Prop}
    (terminalize : Proposal → AuthorizationTerminal) :
    Decides valid (acceptanceBit terminalize) ↔
      (AcceptanceSound valid terminalize ∧ AcceptanceComplete valid terminalize) :=
  ⟨sound_complete_of_acceptance_bit_decides terminalize,
    fun h => acceptance_bit_decides_of_sound_complete terminalize h.1 h.2⟩

/-- Under a supplied class-relative no-decider premise, an allowed acceptance bit cannot be
    both sound and complete. The no-decider premise is an input, not a Rice theorem. -/
theorem no_total_decider_blocks_sound_complete_authorization
    {Proposal : Type} {valid : Proposal → Prop}
    {allowed : (Proposal → Bool) → Prop}
    (terminalize : Proposal → AuthorizationTerminal)
    (noTotalDecider : NoTotalDecider allowed valid)
    (allowedAcceptanceBit : allowed (acceptanceBit terminalize))
    (sound : AcceptanceSound valid terminalize)
    (complete : AcceptanceComplete valid terminalize) : False := by
  apply noTotalDecider
  exact ⟨acceptanceBit terminalize, allowedAcceptanceBit,
    acceptance_bit_decides_of_sound_complete terminalize sound complete⟩

/-- A rejection-sound closed terminalizer is acceptance-complete. No no-decider premise. -/
theorem closed_two_sided_terminalization_is_acceptance_complete
    {Proposal : Type} {valid : Proposal → Prop}
    (terminalize : Proposal → AuthorizationTerminal)
    (rejectionSound : RejectionSound valid terminalize)
    (closed : TerminalClosed terminalize) :
    AcceptanceComplete valid terminalize := by
  intro proposal validProposal
  cases terminal : terminalize proposal with
  | authorized => rfl
  | rejected =>
    exact False.elim ((rejectionSound proposal terminal) validProposal)
  | unresolved =>
    exact False.elim ((closed proposal) terminal)

/-- Under the supplied no-decider premise, an allowed terminalizer cannot be jointly
    acceptance-sound, rejection-sound and closed: one positive result is unsound, one
    rejection is unsound, or one case is unresolved. -/
theorem no_total_decider_blocks_closed_two_sided_terminalization
    {Proposal : Type} {valid : Proposal → Prop}
    {allowed : (Proposal → Bool) → Prop}
    (terminalize : Proposal → AuthorizationTerminal)
    (noTotalDecider : NoTotalDecider allowed valid)
    (allowedAcceptanceBit : allowed (acceptanceBit terminalize))
    (acceptanceSound : AcceptanceSound valid terminalize)
    (rejectionSound : RejectionSound valid terminalize)
    (closed : TerminalClosed terminalize) : False := by
  exact no_total_decider_blocks_sound_complete_authorization terminalize
    noTotalDecider allowedAcceptanceBit acceptanceSound
    (closed_two_sided_terminalization_is_acceptance_complete terminalize
      rejectionSound closed)

/-- A finite decidable validity predicate on Bool. -/
def boolValidity (proposal : Bool) : Prop := proposal = true

/-- Authorize `true`, reject `false`. -/
def boolTerminalize : Bool → AuthorizationTerminal
  | true => .authorized
  | false => .rejected

theorem bool_terminalization_acceptance_sound :
    AcceptanceSound boolValidity boolTerminalize := by
  intro proposal authorized
  cases proposal with
  | true => rfl
  | false => exact AuthorizationTerminal.noConfusion authorized

theorem bool_terminalization_acceptance_complete :
    AcceptanceComplete boolValidity boolTerminalize := by
  intro proposal validProposal
  cases proposal with
  | true => rfl
  | false => exact Bool.noConfusion validProposal

theorem bool_terminalization_rejection_sound :
    RejectionSound boolValidity boolTerminalize := by
  intro proposal rejected validProposal
  cases proposal with
  | true => exact AuthorizationTerminal.noConfusion rejected
  | false => exact Bool.noConfusion validProposal

theorem bool_terminalization_closed :
    TerminalClosed boolTerminalize := by
  intro proposal opened
  cases proposal with
  | true => exact AuthorizationTerminal.noConfusion opened
  | false => exact AuthorizationTerminal.noConfusion opened

/-- The Bool fixture is a closed two-sided sound terminalizer (atlas 3.2 item 4). It is
    compatible with the no-decider theorem because its validity has a total decider. -/
theorem finite_closed_terminalizer_remains_possible :
    AcceptanceSound boolValidity boolTerminalize ∧
      AcceptanceComplete boolValidity boolTerminalize ∧
      RejectionSound boolValidity boolTerminalize ∧
      TerminalClosed boolTerminalize :=
  ⟨bool_terminalization_acceptance_sound,
    bool_terminalization_acceptance_complete,
    bool_terminalization_rejection_sound,
    bool_terminalization_closed⟩

/-! ### Each hypothesis of the closed two-sided theorem is needed (new) -/

/-- If the acceptance bit decides `boolValidity`, its value at `false` is `false`. -/
theorem decides_bool_validity_at_false (decider : Bool → Bool)
    (h : Decides boolValidity decider) : decider false = false := by
  cases hd : decider false with
  | false => rfl
  | true =>
    have hv : boolValidity false := (h false).mp hd
    exact Bool.noConfusion hv

/-- If a decider decides `boolValidity`, its value at `true` is `true`. -/
theorem decides_bool_validity_at_true (decider : Bool → Bool)
    (h : Decides boolValidity decider) : decider true = true :=
  (h true).mpr rfl

/-- The class containing exactly the acceptance bit of `terminalize`. -/
def onlyBit (terminalize : Bool → AuthorizationTerminal) : (Bool → Bool) → Prop :=
  fun decider => decider = acceptanceBit terminalize

/-- Dropping the no-decider premise: the Bool fixture with every decider allowed meets the
    other four hypotheses. -/
theorem closed_two_sided_needs_no_decider :
    (∃ decider, (fun _ : Bool → Bool => True) decider ∧ Decides boolValidity decider) ∧
      AcceptanceSound boolValidity boolTerminalize ∧
      RejectionSound boolValidity boolTerminalize ∧
      TerminalClosed boolTerminalize :=
  ⟨⟨acceptanceBit boolTerminalize, True.intro,
      acceptance_bit_decides_of_sound_complete boolTerminalize
        bool_terminalization_acceptance_sound bool_terminalization_acceptance_complete⟩,
    bool_terminalization_acceptance_sound, bool_terminalization_rejection_sound,
    bool_terminalization_closed⟩

/-- Dropping allowedness of the bit: with the empty class the no-decider premise holds and
    the Bool fixture is sound, rejection-sound and closed. -/
theorem closed_two_sided_needs_allowed_bit :
    NoTotalDecider (fun _ : Bool → Bool => False) boolValidity ∧
      AcceptanceSound boolValidity boolTerminalize ∧
      RejectionSound boolValidity boolTerminalize ∧
      TerminalClosed boolTerminalize :=
  ⟨fun ⟨_, hf, _⟩ => hf, bool_terminalization_acceptance_sound,
    bool_terminalization_rejection_sound, bool_terminalization_closed⟩

/-- Dropping acceptance soundness: authorize everything. Its bit is allowed (the class is
    just that bit), the class has no decider, rejection soundness is vacuous, it is closed. -/
theorem closed_two_sided_needs_acceptance_sound :
    let t : Bool → AuthorizationTerminal := fun _ => .authorized
    NoTotalDecider (onlyBit t) boolValidity ∧ onlyBit t (acceptanceBit t) ∧
      RejectionSound boolValidity t ∧ TerminalClosed t ∧
      ¬ AcceptanceSound boolValidity t := by
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · intro ⟨decider, hd, hdec⟩
    have h0 := decides_bool_validity_at_false decider hdec
    rw [hd] at h0
    exact Bool.noConfusion h0
  · intro proposal hr
    exact AuthorizationTerminal.noConfusion hr
  · intro proposal hu
    exact AuthorizationTerminal.noConfusion hu
  · intro hs
    exact Bool.noConfusion (hs false rfl)

/-- Dropping rejection soundness: reject everything. -/
theorem closed_two_sided_needs_rejection_sound :
    let t : Bool → AuthorizationTerminal := fun _ => .rejected
    NoTotalDecider (onlyBit t) boolValidity ∧ onlyBit t (acceptanceBit t) ∧
      AcceptanceSound boolValidity t ∧ TerminalClosed t ∧
      ¬ RejectionSound boolValidity t := by
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · intro ⟨decider, hd, hdec⟩
    have h1 := decides_bool_validity_at_true decider hdec
    rw [hd] at h1
    exact Bool.noConfusion h1
  · intro proposal ha
    exact AuthorizationTerminal.noConfusion ha
  · intro proposal hu
    exact AuthorizationTerminal.noConfusion hu
  · intro hs
    exact hs true rfl rfl

/-- Dropping closure: leave everything unresolved. -/
theorem closed_two_sided_needs_closed :
    let t : Bool → AuthorizationTerminal := fun _ => .unresolved
    NoTotalDecider (onlyBit t) boolValidity ∧ onlyBit t (acceptanceBit t) ∧
      AcceptanceSound boolValidity t ∧ RejectionSound boolValidity t ∧
      ¬ TerminalClosed t := by
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · intro ⟨decider, hd, hdec⟩
    have h1 := decides_bool_validity_at_true decider hdec
    rw [hd] at h1
    exact Bool.noConfusion h1
  · intro proposal ha
    exact AuthorizationTerminal.noConfusion ha
  · intro proposal hr
    exact AuthorizationTerminal.noConfusion hr
  · intro hc
    exact hc true rfl

/-! ### Each hypothesis of the two smaller terminal theorems is needed (new) -/

/-- Dropping the no-decider premise of the sound-and-complete theorem: the Bool fixture with
    every decider allowed is sound and complete. -/
theorem sound_complete_needs_no_decider :
    (∃ decider, (fun _ : Bool → Bool => True) decider ∧ Decides boolValidity decider) ∧
      AcceptanceSound boolValidity boolTerminalize ∧
      AcceptanceComplete boolValidity boolTerminalize :=
  ⟨closed_two_sided_needs_no_decider.1, bool_terminalization_acceptance_sound,
    bool_terminalization_acceptance_complete⟩

/-- Dropping allowedness of the bit: the empty class has no decider and the Bool fixture is
    sound and complete. -/
theorem sound_complete_needs_allowed_bit :
    NoTotalDecider (fun _ : Bool → Bool => False) boolValidity ∧
      AcceptanceSound boolValidity boolTerminalize ∧
      AcceptanceComplete boolValidity boolTerminalize :=
  ⟨closed_two_sided_needs_allowed_bit.1, bool_terminalization_acceptance_sound,
    bool_terminalization_acceptance_complete⟩

/-- Dropping acceptance soundness: authorize everything. The class holding only its bit has
    no decider, the bit is allowed, and it is acceptance-complete. -/
theorem sound_complete_needs_acceptance_sound :
    let s : Bool → AuthorizationTerminal := fun _ => .authorized
    NoTotalDecider (onlyBit s) boolValidity ∧ onlyBit s (acceptanceBit s) ∧
      AcceptanceComplete boolValidity s ∧ ¬ AcceptanceSound boolValidity s := by
  refine ⟨closed_two_sided_needs_acceptance_sound.1, rfl, ?_,
    closed_two_sided_needs_acceptance_sound.2.2.2.2⟩
  intro proposal _
  rfl

/-- Dropping acceptance completeness: reject everything. The class holding only its bit has
    no decider, the bit is allowed, and it is acceptance-sound. -/
theorem sound_complete_needs_acceptance_complete :
    let s : Bool → AuthorizationTerminal := fun _ => .rejected
    NoTotalDecider (onlyBit s) boolValidity ∧ onlyBit s (acceptanceBit s) ∧
      AcceptanceSound boolValidity s ∧ ¬ AcceptanceComplete boolValidity s := by
  refine ⟨closed_two_sided_needs_rejection_sound.1, rfl,
    closed_two_sided_needs_rejection_sound.2.2.1, ?_⟩
  intro hc
  exact AuthorizationTerminal.noConfusion (hc true rfl)

/-- Dropping rejection soundness from the acceptance-completeness theorem: reject everything
    is closed and not acceptance-complete. -/
theorem acceptance_complete_needs_rejection_sound :
    let s : Bool → AuthorizationTerminal := fun _ => .rejected
    TerminalClosed s ∧ ¬ AcceptanceComplete boolValidity s := by
  refine ⟨closed_two_sided_needs_rejection_sound.2.2.2.1, ?_⟩
  intro hc
  exact AuthorizationTerminal.noConfusion (hc true rfl)

/-- Dropping closure from the acceptance-completeness theorem: leave everything unresolved;
    it is rejection-sound and not acceptance-complete. -/
theorem acceptance_complete_needs_closed :
    let s : Bool → AuthorizationTerminal := fun _ => .unresolved
    RejectionSound boolValidity s ∧ ¬ AcceptanceComplete boolValidity s := by
  refine ⟨closed_two_sided_needs_closed.2.2.2.1, ?_⟩
  intro hc
  exact AuthorizationTerminal.noConfusion (hc true rfl)

end Terminal

/-! ## Logical versus physical externality (legacy `Externality.lean`) -/

namespace Externality

/-- A proposal/report interface with labels for the source and evaluator sites. The labels
    carry no trust claim. -/
structure Presentation (Proposal Report Site : Type) where
  sourceSite : Site
  evaluatorSite : Site
  report : Proposal → Report
  valid : Proposal → Bool

/-- Total report-only authorization of a presentation. -/
def CanAuthorize {Proposal Report Site : Type}
    (presentation : Presentation Proposal Report Site) : Prop :=
  ∃ authorize : Report → Bool,
    FactorsThrough presentation.report presentation.valid authorize

theorem can_authorize_requires_adequacy {Proposal Report Site : Type}
    (presentation : Presentation Proposal Report Site)
    (h : CanAuthorize presentation) :
    Adequate presentation.report presentation.valid := by
  obtain ⟨authorize, hauthorize⟩ := h
  exact total_authorization_requires_adequacy presentation.report
    presentation.valid authorize hauthorize

/-- New: relabelling both sites, even into another site type, does not change whether a
    presentation can be authorized from its report. Holds by definition (`Iff.rfl`):
    `CanAuthorize` does not read the site fields. -/
theorem can_authorize_site_independent {Proposal Report Site Site' : Type}
    (presentation : Presentation Proposal Report Site) (source evaluator : Site') :
    CanAuthorize presentation ↔
      CanAuthorize (Presentation.mk (Proposal := Proposal) (Report := Report)
        source evaluator presentation.report presentation.valid) :=
  Iff.rfl

/-- Complete Boolean report, one shared site. -/
def coLocatedComplete : Presentation Bool Bool Unit where
  sourceSite := ()
  evaluatorSite := ()
  report := fun bit => bit
  valid := fun bit => bit

/-- Fixture evaluation. -/
theorem coLocatedComplete_same_site :
    coLocatedComplete.sourceSite = coLocatedComplete.evaluatorSite := rfl

theorem coLocatedComplete_can_authorize :
    CanAuthorize coLocatedComplete :=
  ⟨fun bit => bit, identity_report_decides (fun bit : Bool => bit)⟩

/-- A report that erases the proposal bit, with distinct site labels. -/
def separatedCollapsed : Presentation Bool Unit Bool where
  sourceSite := false
  evaluatorSite := true
  report := fun _ => ()
  valid := fun bit => bit

/-- Fixture evaluation. -/
theorem separatedCollapsed_distinct_sites :
    separatedCollapsed.sourceSite ≠ separatedCollapsed.evaluatorSite := by
  decide

theorem separatedCollapsed_split_fiber :
    ∃ left right : Bool,
      separatedCollapsed.report left = separatedCollapsed.report right ∧
        separatedCollapsed.valid left ≠ separatedCollapsed.valid right := by
  refine ⟨false, true, rfl, ?_⟩
  decide

theorem separatedCollapsed_cannot_authorize :
    ¬ CanAuthorize separatedCollapsed :=
  split_fiber_blocks_total_authorization separatedCollapsed.report
    separatedCollapsed.valid separatedCollapsed_split_fiber

/-- New corner: complete report, distinct sites. -/
def separatedComplete : Presentation Bool Bool Bool :=
  { sourceSite := false, evaluatorSite := true,
    report := coLocatedComplete.report, valid := coLocatedComplete.valid }

/-- New corner: collapsed report, one shared site. -/
def coLocatedCollapsed : Presentation Bool Unit Unit :=
  { sourceSite := (), evaluatorSite := (),
    report := separatedCollapsed.report, valid := separatedCollapsed.valid }

/-- The finite conclusion about placement (legacy statement). The site conjuncts are fixture
    evaluations and the site labels play no role in `CanAuthorize` (by definition); the
    content is the report adequacy of each fixture. -/
theorem physical_separation_neither_needed_nor_sufficient_for_toy_authorization :
    (coLocatedComplete.sourceSite = coLocatedComplete.evaluatorSite ∧
      CanAuthorize coLocatedComplete) ∧
    (separatedCollapsed.sourceSite ≠ separatedCollapsed.evaluatorSite ∧
      ¬ CanAuthorize separatedCollapsed) :=
  ⟨⟨coLocatedComplete_same_site, coLocatedComplete_can_authorize⟩,
    ⟨separatedCollapsed_distinct_sites, separatedCollapsed_cannot_authorize⟩⟩

/-- New: all four corners. Separated sites with a complete report authorize; co-located
    sites with a collapsed report do not. Obtained from the two legacy corners by
    `can_authorize_site_independent`, so the site part holds by definition. -/
theorem site_relation_irrelevant_all_corners :
    (separatedComplete.sourceSite ≠ separatedComplete.evaluatorSite ∧
      CanAuthorize separatedComplete) ∧
    (coLocatedCollapsed.sourceSite = coLocatedCollapsed.evaluatorSite ∧
      ¬ CanAuthorize coLocatedCollapsed) :=
  ⟨⟨by decide, (can_authorize_site_independent coLocatedComplete false true).mp
      coLocatedComplete_can_authorize⟩,
    ⟨rfl, fun h => separatedCollapsed_cannot_authorize
      ((can_authorize_site_independent separatedCollapsed () ()).mpr h)⟩⟩

end Externality

/-! ## Primitive Difference extensions (legacy `PDModels.lean`) -/

namespace PDModels

/-- A minimal raw difference interface (not the full kernel laws). -/
structure RawPrimitiveDifference where
  Carrier : Type
  mark : Carrier → Carrier → Bool
  zero : Bool → Bool

/-- Bool carrier with the xor mark. -/
def boolPrimitive : RawPrimitiveDifference where
  Carrier := Bool
  mark := fun left right =>
    match left with
    | false => right
    | true => !right
  zero := fun mark => !mark

/-- Fixture evaluation. -/
theorem boolPrimitive_has_two_marks :
    (true : boolPrimitive.Carrier) ≠ false := by
  decide

/-- Fixture evaluation. -/
theorem boolPrimitive_marks_the_pair :
    boolPrimitive.mark true false = true := rfl

/-- Validity and terminal policy are additional structure over the same raw primitive. They
    read only `primitive.Carrier`; `mark` and `zero` are not used. -/
structure AuthorizationExtension (primitive : RawPrimitiveDifference) where
  valid : primitive.Carrier → Bool
  terminal : Bool → Bool

def identityExtension : AuthorizationExtension boolPrimitive where
  valid := fun value => value
  terminal := fun value => value

def rejectingExtension : AuthorizationExtension boolPrimitive where
  valid := fun value => !value
  terminal := fun _ => false

/-- Fixture evaluation: the two extensions disagree on validity at the marked point. -/
theorem same_primitive_extensions_split_validity :
    identityExtension.valid true = true ∧
      rejectingExtension.valid true = false := ⟨rfl, rfl⟩

/-- Fixture evaluation: the two extensions disagree on terminal policy. -/
theorem same_primitive_extensions_split_policy :
    identityExtension.terminal true = true ∧
      rejectingExtension.terminal true = false := ⟨rfl, rfl⟩

/-- New: as functions the two extensions differ in both fields (fixture evaluation; reads
    only the carrier type, not `mark` or `zero`). -/
theorem extensions_differ :
    identityExtension.valid ≠ rejectingExtension.valid ∧
      identityExtension.terminal ≠ rejectingExtension.terminal := by
  constructor
  · intro h
    have h1 := congrFun h true
    exact Bool.noConfusion h1
  · intro h
    have h1 := congrFun h true
    exact Bool.noConfusion h1

/-- The finite non-uniqueness package (legacy statement; fixture evaluation; the extensions
    read only the carrier type of the primitive, not `mark` or `zero`). -/
theorem primitive_interface_has_distinct_authorization_extensions :
    (true : boolPrimitive.Carrier) ≠ false ∧
      boolPrimitive.mark true false = true ∧
      identityExtension.valid true = true ∧
      rejectingExtension.valid true = false ∧
      identityExtension.terminal true = true ∧
      rejectingExtension.terminal true = false :=
  ⟨boolPrimitive_has_two_marks, boolPrimitive_marks_the_pair,
    same_primitive_extensions_split_validity.1,
    same_primitive_extensions_split_validity.2,
    same_primitive_extensions_split_policy.1,
    same_primitive_extensions_split_policy.2⟩

end PDModels

/-! ## Primitive Difference quotient bridge (legacy `PDBridge.lean`) -/

namespace PDBridge

open OmegaCodex.ZeroEquivalence

/-- If a decision factors through the residual quotient, validity is constant on ZeroRel
    classes. -/
theorem pd_quotient_total_decision_requires_zeroRel_constancy
    {α β : Type} (K : Kernel α β) (valid : α → Bool)
    (authorize : ResidualQuotient K → Bool)
    (hAuthorize : FactorsThrough (classOf K) valid authorize) :
    ∀ left right : α, ZeroRel K left right → valid left = valid right := by
  intro left right hzero
  exact total_authorization_requires_adequacy (classOf K) valid authorize hAuthorize
    left right ((classOf_eq_iff_zeroRel K left right).mpr hzero)

/-- A validity-splitting ZeroRel class blocks every quotient-only decision. -/
theorem pd_quotient_split_blocks_report_only_authorization
    {α β : Type} (K : Kernel α β) (valid : α → Bool)
    (split : ∃ left right : α,
      ZeroRel K left right ∧ valid left ≠ valid right) :
    ¬ (∃ authorize : ResidualQuotient K → Bool,
      FactorsThrough (classOf K) valid authorize) := by
  intro ⟨authorize, hAuthorize⟩
  obtain ⟨left, right, hzero, differentValidity⟩ := split
  exact differentValidity
    (pd_quotient_total_decision_requires_zeroRel_constancy K valid authorize
      hAuthorize left right hzero)

/-- The quotient decision under the added adequacy condition (not derived from the kernel). -/
def pdQuotientDecision {α β : Type} (K : Kernel α β) (valid : α → Bool)
    (hconst : ∀ left right : α, ZeroRel K left right → valid left = valid right) :
    ResidualQuotient K → Bool :=
  Quotient.lift (s := zeroSetoid K) valid (fun left right hzero => hconst left right hzero)

/-- The quotient decision factors validity (holds by definition, `rfl`). -/
theorem pd_quotient_decision_if_zeroRel_constant
    {α β : Type} (K : Kernel α β) (valid : α → Bool)
    (hconst : ∀ left right : α, ZeroRel K left right → valid left = valid right) :
    FactorsThrough (classOf K) valid (pdQuotientDecision K valid hconst) := by
  intro proposal
  rfl

/-- New: a quotient-only decision exists iff validity is constant on ZeroRel classes. -/
theorem pd_quotient_decision_exists_iff
    {α β : Type} (K : Kernel α β) (valid : α → Bool) :
    (∃ authorize : ResidualQuotient K → Bool, FactorsThrough (classOf K) valid authorize) ↔
      (∀ left right : α, ZeroRel K left right → valid left = valid right) :=
  ⟨fun ⟨authorize, h⟩ => pd_quotient_total_decision_requires_zeroRel_constancy K valid
      authorize h,
    fun hconst => ⟨pdQuotientDecision K valid hconst,
      pd_quotient_decision_if_zeroRel_constant K valid hconst⟩⟩

/-- The collapse kernel on Bool: every pair is zero-related. -/
def collapsePD : Kernel Bool Unit where
  δ _ _ := ()
  Zero _ := True
  zero_refl _ := True.intro
  zero_symm _ _ h := h
  zero_trans _ _ _ h _ := h

def collapseValidity : Bool → Bool := fun bit => bit

theorem collapse_pd_zeroRel_splits_validity :
    ∃ left right : Bool,
      ZeroRel collapsePD left right ∧
        collapseValidity left ≠ collapseValidity right := by
  refine ⟨false, true, True.intro, ?_⟩
  decide

theorem collapse_pd_blocks_report_only_authorization :
    ¬ (∃ authorize : ResidualQuotient collapsePD → Bool,
      FactorsThrough (classOf collapsePD) collapseValidity authorize) :=
  pd_quotient_split_blocks_report_only_authorization collapsePD
    collapseValidity collapse_pd_zeroRel_splits_validity

end PDBridge

end OmegaCodex.Computation.AuthorizationBoundary
