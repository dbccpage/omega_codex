# code bundle for atlas/archive/quantum_like_files/fsp/authorization_incompleteness

Part 1. Unique sources: 12.

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/formal/authorization_incompleteness_core.lean.md`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/formal/authorization_incompleteness_core.lean`
- sha256: `80776d087b1800e0c917fd0cc9dfd6068126f49f38bf7376a6e956b5d0ad2991`
- words: 544

```lean
/-!
# Authorization Incompleteness: finite information core

Paper key: `authorization_an_incompleteness_theory`

This file proves a necessary condition for total report-only
authorization. If a validity predicate has two different values on one
report fiber, then no decision function receiving only that report can
be correct on every proposal.

It does not mention LLMs, arbitrary programs, Rice's theorem, Goedel's
theorem, physical independence, or final authority. Those are later
proof goals with their own carriers and hypotheses.

AuthorityEffect: None.
-/

namespace AuthorizationIncompleteness

/-- A report-only authorizer decides validity exactly when validity
    factors through the report. -/
def FactorsThrough {Proposal Report : Type} (report : Proposal -> Report)
    (valid : Proposal -> Bool) (authorize : Report -> Bool) : Prop :=
  ∀ proposal, authorize (report proposal) = valid proposal

/-- A report is adequate for a validity predicate exactly when the
    predicate is constant on every report fiber. -/
def Adequate {Proposal Report : Type} (report : Proposal -> Report)
    (valid : Proposal -> Bool) : Prop :=
  ∀ left right, report left = report right -> valid left = valid right

/-- Any totally correct report-only authorizer requires report adequacy. -/
theorem total_authorization_requires_adequacy {Proposal Report : Type}
    (report : Proposal -> Report) (valid : Proposal -> Bool)
    (authorize : Report -> Bool)
    (h : FactorsThrough report valid authorize) :
    Adequate report valid := by
  intro left right sameReport
  calc
    valid left = authorize (report left) := (h left).symm
    _ = authorize (report right) := congrArg authorize sameReport
    _ = valid right := h right

/-- A single validity-splitting report fiber blocks every report-only
    total authorizer. -/
theorem split_fiber_blocks_total_authorization {Proposal Report : Type}
    (report : Proposal -> Report) (valid : Proposal -> Bool)
    (split : ∃ left right,
      report left = report right ∧ valid left ≠ valid right) :
    ¬ (∃ authorize : Report -> Bool,
      FactorsThrough report valid authorize) := by
  rintro ⟨authorize, hAuthorizes⟩
  rcases split with ⟨left, right, sameReport, differentValidity⟩
  exact differentValidity
    (total_authorization_requires_adequacy report valid authorize
      hAuthorizes left right sameReport)

/-- A tiny submitted packet. `semanticBit` stands for a fact that the
    contract cares about; it is not an LLM model. -/
structure Packet where
  semanticBit : Bool

/-- A source can emit a receipt that carries no information about the
    contract-relevant bit. -/
def selfReceipt (_packet : Packet) : Unit := ()

/-- The declared validity predicate for the toy contract. -/
def toyValid (packet : Packet) : Bool := packet.semanticBit

/-- The constant receipt identifies a valid and an invalid packet. -/
theorem self_receipt_splits_validity :
    ∃ left right : Packet,
      selfReceipt left = selfReceipt right ∧ toyValid left ≠ toyValid right := by
  refine ⟨{ semanticBit := false }, { semanticBit := true }, rfl, ?_⟩
  decide

/-- Hence no function of this self-receipt supplies total authorization
    for the toy contract. -/
theorem self_receipt_blocks_authorization :
    ¬ (∃ authorize : Unit -> Bool,
      FactorsThrough selfReceipt toyValid authorize) :=
  split_fiber_blocks_total_authorization selfReceipt toyValid
    self_receipt_splits_validity

/-- A complete report can decide the deliberately small contract. This
    positive witness prevents the theorem from being read as a ban on
    all local authorization. -/
def completeReceipt (packet : Packet) : Bool := toyValid packet

theorem complete_receipt_decides_toy_contract :
    FactorsThrough completeReceipt toyValid id := by
  intro packet
  rfl

end AuthorizationIncompleteness

#print axioms AuthorizationIncompleteness.total_authorization_requires_adequacy
#print axioms AuthorizationIncompleteness.split_fiber_blocks_total_authorization
#print axioms AuthorizationIncompleteness.self_receipt_blocks_authorization
#print axioms AuthorizationIncompleteness.complete_receipt_decides_toy_contract

```

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/formal/direct_turing_machine_models.lean.md`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/formal/direct_turing_machine_models.lean`
- sha256: `0fb0e2bd0688bd926904235e3e666504b82ab45d4a72f7d53e3ddfcec46402c9`
- words: 1345

```lean
/-!
# Direct finite-rule Turing-style syntax and bounded operational semantics

Paper key: `authorization_an_incompleteness_theory`

This is a direct finite-rule operational seed, not a universal-machine
proof. A machine has a finite rule list, an unbounded total tape, a
designated halt state, and a left-biased rule lookup. The evaluator is
fuel-bounded. It therefore makes the syntactic meaning of a declared
halt precise: the current configuration is in the machine's designated
halt state.

It does not prove that this syntax is Turing complete, encode a universal
machine, solve the halting problem, formalize Rice's theorem, or say
anything about P versus NP. A halt result is deliberately distinct from
a supplied terminal policy.

AuthorityEffect: None.
-/

namespace AuthorizationIncompleteness.DirectTuringMachineModels

/-- A finite tape alphabet with an explicit blank symbol. -/
inductive TapeSymbol where
  | blank
  | marked
  deriving DecidableEq, Repr

/-- A finite transition may move the head left, right, or not at all. -/
inductive Move where
  | left
  | right
  | stay
  deriving DecidableEq, Repr

/-- One finite transition-table row. -/
structure Rule where
  state : Nat
  scanned : TapeSymbol
  nextState : Nat
  write : TapeSymbol
  move : Move
  deriving DecidableEq, Repr

/-- A total tape has a declared symbol at every integer position. Meta-level
    absence is not represented by this carrier. -/
abbrev Tape := Int -> TapeSymbol

/-- A machine configuration carries control, head position, and total tape. -/
structure Configuration where
  state : Nat
  head : Int
  tape : Tape

/-- A finite machine code is a designated halt state plus a finite rule list.
    The rule-list order is part of the declared operational semantics. -/
structure Machine where
  haltState : Nat
  rules : List Rule

/-- The evaluator distinguishes a syntactic halt, a missing rule, and a fuel
    boundary. None is an authorization outcome. -/
inductive StepResult where
  | next (configuration : Configuration)
  | halted
  | stuck
  | fuelExhausted (configuration : Configuration)

/-- Equality test for the finite tape alphabet. -/
def tapeSymbolEq (left right : TapeSymbol) : Bool :=
  match left, right with
  | .blank, .blank => true
  | .marked, .marked => true
  | _, _ => false

/-- A rule matches the currently declared state and scanned symbol. -/
def Rule.matches (rule : Rule) (configuration : Configuration) : Bool :=
  (rule.state == configuration.state) &&
    tapeSymbolEq rule.scanned (configuration.tape configuration.head)

/-- Lookup is left-biased, so even malformed duplicate rule lists have a
    deterministic operational reading. A later universality theorem must
    state whatever well-formedness discipline it needs separately. -/
def lookup (machine : Machine) (configuration : Configuration) : Option Rule :=
  machine.rules.find? (fun rule => rule.matches configuration)

/-- Write one declared tape position while retaining all other positions. -/
def writeAt (tape : Tape) (position : Int) (symbol : TapeSymbol) : Tape :=
  fun index => if index = position then symbol else tape index

/-- Apply one syntactic head movement. -/
def applyMove (move : Move) (head : Int) : Int :=
  match move with
  | .left => head - 1
  | .right => head + 1
  | .stay => head

/-- Apply a matched transition row to a configuration. -/
def applyRule (rule : Rule) (configuration : Configuration) : Configuration where
  state := rule.nextState
  head := applyMove rule.move configuration.head
  tape := writeAt configuration.tape configuration.head rule.write

/-- The Boolean operational halt test. -/
def isDeclaredHalt (machine : Machine) (configuration : Configuration) : Bool :=
  configuration.state == machine.haltState

/-- This proposition is the whole syntactic meaning of a declared halt. -/
def DeclaredHalt (machine : Machine) (configuration : Configuration) : Prop :=
  isDeclaredHalt machine configuration = true

/-- Take one declared operational step. -/
def step (machine : Machine) (configuration : Configuration) : StepResult :=
  match isDeclaredHalt machine configuration with
  | true => .halted
  | false =>
    match lookup machine configuration with
    | none => .stuck
    | some rule => .next (applyRule rule configuration)

/-- Evaluate for at most the stated number of transitions. Fuel exhaustion
    is not non-halting; it is a bounded-evaluator result. -/
def execute (machine : Machine) : Nat -> Configuration -> StepResult
  | 0, configuration =>
    match isDeclaredHalt machine configuration with
    | true => .halted
    | false => .fuelExhausted configuration
  | fuel + 1, configuration =>
    match step machine configuration with
    | .next nextConfiguration => execute machine fuel nextConfiguration
    | .halted => .halted
    | .stuck => .stuck
    | .fuelExhausted boundedConfiguration => .fuelExhausted boundedConfiguration

/-- A terminal policy is extra supplied structure over an operational result. -/
structure TerminalPolicy where
  decide : StepResult -> Bool

/-- One possible policy licenses the declared halt result. -/
def acceptHalted : TerminalPolicy where
  decide := fun result =>
    match result with
    | .halted => true
    | _ => false

/-- Another possible policy leaves every operational result unlicensed. -/
def leaveAllOpen : TerminalPolicy where
  decide := fun _ => false

/-- A total all-blank tape. -/
def blankTape : Tape := fun _ => .blank

/-- The initial configuration for the one-rule demonstration machine. -/
def initialConfiguration : Configuration where
  state := 0
  head := 0
  tape := blankTape

/-- The one rule writes a mark and enters the designated halt state. -/
def writeAndHaltRule : Rule where
  state := 0
  scanned := .blank
  nextState := 1
  write := .marked
  move := .stay

/-- A finite direct machine used only as a closed operational fixture. -/
def writeAndHaltMachine : Machine where
  haltState := 1
  rules := [writeAndHaltRule]

/-- A finite machine with no matching transition and no declared halt. -/
def stuckMachine : Machine where
  haltState := 1
  rules := []

/-- One transition that deliberately returns to the same non-halt state. -/
def loopingRule : Rule where
  state := 0
  scanned := .blank
  nextState := 0
  write := .blank
  move := .stay

/-- A finite fixture whose bounded evaluation can exhaust its fuel. -/
def loopingMachine : Machine where
  haltState := 1
  rules := [loopingRule]

/-- A tape blank is a declared symbol, while an unread/absent observation
    would require a separately typed report carrier. -/
theorem blank_symbol_is_not_option_absence :
    (some TapeSymbol.blank : Option TapeSymbol) ≠ none := by
  intro impossible
  cases impossible

/-- The declared halt state is exactly what makes one step syntactically
    terminal. This does not assign a semantic or policy meaning to it. -/
theorem step_halted_iff_declared_halt
    (machine : Machine) (configuration : Configuration) :
    step machine configuration = .halted ↔ DeclaredHalt machine configuration := by
  cases halted : isDeclaredHalt machine configuration with
  | false =>
    cases hlookup : lookup machine configuration <;>
      simp [step, DeclaredHalt, halted, hlookup]
  | true =>
    simp [step, DeclaredHalt, halted]

/-- A bounded evaluator reports a declared halt immediately at any fuel
    budget. -/
theorem execute_halted_of_declared_halt
    (machine : Machine) (fuel : Nat) (configuration : Configuration)
    (halted : DeclaredHalt machine configuration) :
    execute machine fuel configuration = .halted := by
  unfold DeclaredHalt at halted
  cases hhalt : isDeclaredHalt machine configuration with
  | false =>
    simp [hhalt] at halted
  | true =>
    cases fuel <;> simp [execute, step, hhalt]

/-- The fixture's declared transition writes the marked symbol at the head. -/
theorem write_and_halt_transition_writes_mark :
    (applyRule writeAndHaltRule initialConfiguration).tape 0 =
      TapeSymbol.marked := by
  rfl

/-- The fixture reaches its designated halt state after its one transition. -/
theorem write_and_halt_transition_reaches_declared_halt :
    DeclaredHalt writeAndHaltMachine
      (applyRule writeAndHaltRule initialConfiguration) := by
  rfl

/-- A missing matching row is a syntactic stuck result, not a semantic
    rejection. -/
theorem empty_rule_fixture_is_stuck :
    step stuckMachine initialConfiguration = .stuck := by
  rfl

/-- Following one non-halt transition with a zero remaining budget yields
    fuel exhaustion. It is not a proof that the machine never halts. -/
theorem looping_fixture_exhausts_bounded_fuel :
    execute loopingMachine 1 initialConfiguration =
      .fuelExhausted (applyRule loopingRule initialConfiguration) := by
  rfl

/-- A one-transition bounded execution of the fixture returns the syntactic
    halt result, rather than an authorization result. -/
theorem write_and_halt_executes_to_syntactic_halt :
    execute writeAndHaltMachine 1 initialConfiguration = .halted := by
  rfl

/-- The same syntactic halt result admits distinct supplied terminal policies. -/
theorem syntactic_halt_does_not_select_direct_machine_policy :
    acceptHalted.decide StepResult.halted = true ∧
      leaveAllOpen.decide StepResult.halted = false := by
  exact ⟨rfl, rfl⟩

end AuthorizationIncompleteness.DirectTuringMachineModels

#print axioms
  AuthorizationIncompleteness.DirectTuringMachineModels.blank_symbol_is_not_option_absence
#print axioms
  AuthorizationIncompleteness.DirectTuringMachineModels.step_halted_iff_declared_halt
#print axioms
  AuthorizationIncompleteness.DirectTuringMachineModels.execute_halted_of_declared_halt
#print axioms
  AuthorizationIncompleteness.DirectTuringMachineModels.write_and_halt_transition_writes_mark
#print axioms
  AuthorizationIncompleteness.DirectTuringMachineModels.write_and_halt_transition_reaches_declared_halt
#print axioms
  AuthorizationIncompleteness.DirectTuringMachineModels.empty_rule_fixture_is_stuck
#print axioms
  AuthorizationIncompleteness.DirectTuringMachineModels.looping_fixture_exhausts_bounded_fuel
#print axioms
  AuthorizationIncompleteness.DirectTuringMachineModels.write_and_halt_executes_to_syntactic_halt
#print axioms
  AuthorizationIncompleteness.DirectTuringMachineModels.syntactic_halt_does_not_select_direct_machine_policy

```

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/formal/direct_turing_machine_token_code_models.lean.md`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/formal/direct_turing_machine_token_code_models.lean`
- sha256: `6d3aecf402c15951b53eccf49e1609180346bac425496f3cd85264e6ba527153`
- words: 795

```lean
import direct_turing_machine_models

/-!
# Finite token-code grammar for the direct Turing-style machine seed

Paper key: `authorization_an_incompleteness_theory`

This module gives the DTM0 finite-rule `Machine` carrier a declared
finite token-code grammar and a total encoder / partial decoder pair.
One machine code consists of a halt-state token followed by complete
five-token rule frames:

``​`text
state, scanned-symbol tag, next-state, written-symbol tag, movement tag
``​`

The decoder consumes the entire finite token list and rejects an empty
header, a truncated frame, and invalid tags. It proves only that decoding
the encoder's finite token code recovers the same DTM0 `Machine` value.

The tokens are natural numbers, not bytes or source text. This module does
not encode configurations or inputs, prove parser-to-execution trace
agreement, supply an unbounded evaluator, establish universality, or make
a halting, Rice, Godel, LLM, replay-custody, or authorization claim.

AuthorityEffect: None.
-/

namespace AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels

open AuthorizationIncompleteness.DirectTuringMachineModels

/-- Canonical finite tag for a declared tape symbol. -/
def encodeTapeSymbol : TapeSymbol -> Nat
  | .blank => 0
  | .marked => 1

/-- Partial decoder for the two declared tape-symbol tags. -/
def decodeTapeSymbol : Nat -> Option TapeSymbol
  | 0 => some .blank
  | 1 => some .marked
  | _ => none

/-- Canonical finite tag for a declared head movement. -/
def encodeMove : Move -> Nat
  | .left => 0
  | .right => 1
  | .stay => 2

/-- Partial decoder for the three declared movement tags. -/
def decodeMove : Nat -> Option Move
  | 0 => some .left
  | 1 => some .right
  | 2 => some .stay
  | _ => none

/-- One rule is a complete five-token frame. -/
def encodeRule (rule : Rule) : List Nat :=
  [rule.state, encodeTapeSymbol rule.scanned, rule.nextState,
    encodeTapeSymbol rule.write, encodeMove rule.move]

/-- A finite rule-list code is the concatenation of complete rule frames. -/
def encodeRules : List Rule -> List Nat
  | [] => []
  | rule :: rules => encodeRule rule ++ encodeRules rules

/-- Parse complete rule frames only. Any incomplete suffix or invalid tag is
    rejected rather than ignored. -/
def decodeRules : List Nat -> Option (List Rule)
  | [] => some []
  | state :: scannedCode :: nextState :: writtenCode :: moveCode :: rest =>
    match decodeTapeSymbol scannedCode with
    | none => none
    | some scanned =>
      match decodeTapeSymbol writtenCode with
      | none => none
      | some written =>
        match decodeMove moveCode with
        | none => none
        | some move =>
          match decodeRules rest with
          | none => none
          | some rules =>
            some (Rule.mk state scanned nextState written move :: rules)
  | _ => none

/-- One finite machine code is a halt-state token followed by a complete
    rule-list code. -/
def encodeMachine (machine : Machine) : List Nat :=
  machine.haltState :: encodeRules machine.rules

/-- Parse a machine only when its whole remaining code is a complete rule list. -/
def decodeMachine : List Nat -> Option Machine
  | [] => none
  | haltState :: ruleCode =>
    match decodeRules ruleCode with
    | none => none
    | some rules => some { haltState := haltState, rules := rules }

/-- Every declared tape-symbol tag decodes to the originating symbol. -/
theorem decodeTapeSymbol_encodeTapeSymbol (symbol : TapeSymbol) :
    decodeTapeSymbol (encodeTapeSymbol symbol) = some symbol := by
  cases symbol <;> rfl

/-- Every declared movement tag decodes to the originating movement. -/
theorem decodeMove_encodeMove (move : Move) :
    decodeMove (encodeMove move) = some move := by
  cases move <;> rfl

/-- Decoding the token frames emitted for a rule list recovers that list. -/
theorem decodeRules_encodeRules (rules : List Rule) :
    decodeRules (encodeRules rules) = some rules := by
  induction rules with
  | nil => rfl
  | cons rule rules inductionHypothesis =>
    cases rule with
    | mk state scanned nextState written move =>
      simp [encodeRules, encodeRule, decodeRules,
        decodeTapeSymbol_encodeTapeSymbol, decodeMove_encodeMove,
        inductionHypothesis]

/-- Decoding the finite token code emitted for a DTM0 machine recovers the
    same finite rule-list machine. -/
theorem decodeMachine_encodeMachine (machine : Machine) :
    decodeMachine (encodeMachine machine) = some machine := by
  cases machine with
  | mk haltState rules =>
    simp [encodeMachine, decodeMachine, decodeRules_encodeRules]

/-- A machine code needs its halt-state header. -/
theorem empty_machine_code_is_rejected :
    decodeMachine [] = none := by
  rfl

/-- A partial rule frame is rejected rather than silently ignored. -/
theorem truncated_rule_code_is_rejected :
    decodeMachine [0, 0, 0, 1] = none := by
  rfl

/-- A tag outside the declared two-symbol alphabet is rejected. -/
theorem invalid_symbol_tag_is_rejected :
    decodeMachine [0, 0, 2, 1, 0, 0] = none := by
  rfl

/-- A tag outside the declared three-movement alphabet is rejected. -/
theorem invalid_move_tag_is_rejected :
    decodeMachine [0, 0, 0, 1, 0, 3] = none := by
  rfl

end AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels

#print axioms
  AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.decodeTapeSymbol_encodeTapeSymbol
#print axioms
  AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.decodeMove_encodeMove
#print axioms
  AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.decodeRules_encodeRules
#print axioms
  AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.decodeMachine_encodeMachine
#print axioms
  AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.empty_machine_code_is_rejected
#print axioms
  AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.truncated_rule_code_is_rejected
#print axioms
  AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.invalid_symbol_tag_is_rejected
#print axioms
  AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.invalid_move_tag_is_rejected

```

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/formal/global_computability_lift_models.lean.md`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/formal/global_computability_lift_models.lean`
- sha256: `c3a3d2a9ba5fb5a78f1a36ebdb3e3e754510956143097a8af4831df74fddb18d`
- words: 571

```lean
/-!
# Class-relative undecidability transport for authorization

Paper key: `authorization_an_incompleteness_theory`

This file is not Rice's theorem. It formalizes the smaller transport
shape needed before a Rice-style lift can be claimed: if a source problem
reduces to proposal validity, and every allowed proposal authorizer
precomposes to an allowed source decider, then source undecidability
blocks a total allowed authorizer.

The `allowedHard` and `allowedProposal` predicates are deliberately
explicit. Calling every `X -> Bool` function "computable" would erase the
computability representation that the later Rice proof must supply.
The next lift must instantiate them with a real code language, total
evaluator, and closure proof.

This file proves neither the source undecidability premise nor a Rice
reduction, and it says nothing about P versus NP.

AuthorityEffect: None.
-/

namespace AuthorizationIncompleteness.GlobalComputabilityLift

/-- A Boolean procedure decides a predicate exactly when it is sound and
    complete for that predicate on every input in the stated carrier. -/
def Decides {Input : Type} (predicate : Input -> Prop)
    (decider : Input -> Bool) : Prop :=
  ∀ input, decider input = true ↔ predicate input

/-- No procedure in the declared decision class is a total decider for the
    predicate. This is class-relative, not a bare set-theoretic claim. -/
def NoTotalDecider {Input : Type} (allowed : (Input -> Bool) -> Prop)
    (predicate : Input -> Prop) : Prop :=
  ¬ ∃ decider, allowed decider ∧ Decides predicate decider

/-- A reduction maps source instances to proposal instances while preserving
    the source predicate exactly. -/
structure ValidityReduction {HardInput Proposal : Type}
    (hard : HardInput -> Prop) (valid : Proposal -> Prop) where
  map : HardInput -> Proposal
  preserves : ∀ input, valid (map input) ↔ hard input

/-- The proposal decision class may be transported back through the declared
    reduction. A Rice lift must prove this for its actual program encoding. -/
def ClosedUnderReduction {HardInput Proposal : Type}
    (allowedHard : (HardInput -> Bool) -> Prop)
    (allowedProposal : (Proposal -> Bool) -> Prop)
    {hard : HardInput -> Prop} {valid : Proposal -> Prop}
    (reduction : ValidityReduction hard valid) : Prop :=
  ∀ authorize, allowedProposal authorize ->
    allowedHard (fun input => authorize (reduction.map input))

/-- A total allowed authorizer for reduced proposal validity yields a total
    allowed decider for the source problem. -/
theorem total_authorizer_yields_source_decider
    {HardInput Proposal : Type}
    {hard : HardInput -> Prop} {valid : Proposal -> Prop}
    {allowedHard : (HardInput -> Bool) -> Prop}
    {allowedProposal : (Proposal -> Bool) -> Prop}
    (reduction : ValidityReduction hard valid)
    (closure : ClosedUnderReduction allowedHard allowedProposal reduction)
    (hasAuthorizer : ∃ authorize,
      allowedProposal authorize ∧ Decides valid authorize) :
    ∃ decide, allowedHard decide ∧ Decides hard decide := by
  rcases hasAuthorizer with ⟨authorize, allowed, decides⟩
  refine ⟨fun input => authorize (reduction.map input), closure authorize allowed, ?_⟩
  intro input
  constructor
  · intro decision
    exact (reduction.preserves input).mp ((decides (reduction.map input)).mp decision)
  · intro verdict
    exact (decides (reduction.map input)).mpr ((reduction.preserves input).mpr verdict)

/-- The contrapositive transport used by the global authorization program.
    It becomes a Rice-style result only after a real source no-decider,
    program reduction, and decision-class closure are supplied. -/
theorem no_source_decider_blocks_total_authorizer
    {HardInput Proposal : Type}
    {hard : HardInput -> Prop} {valid : Proposal -> Prop}
    {allowedHard : (HardInput -> Bool) -> Prop}
    {allowedProposal : (Proposal -> Bool) -> Prop}
    (reduction : ValidityReduction hard valid)
    (closure : ClosedUnderReduction allowedHard allowedProposal reduction)
    (noSourceDecider : NoTotalDecider allowedHard hard) :
    NoTotalDecider allowedProposal valid := by
  intro hasAuthorizer
  exact noSourceDecider
    (total_authorizer_yields_source_decider reduction closure hasAuthorizer)

end AuthorizationIncompleteness.GlobalComputabilityLift

#print axioms
  AuthorizationIncompleteness.GlobalComputabilityLift.total_authorizer_yields_source_decider
#print axioms
  AuthorizationIncompleteness.GlobalComputabilityLift.no_source_decider_blocks_total_authorizer

```

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/formal/logical_externality_models.lean.md`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/formal/logical_externality_models.lean`
- sha256: `4955e53d4dfedb619b9da91eefcc510975a7ecbeffad2d9dc804dd3ce496f35a`
- words: 448

```lean
import authorization_incompleteness_core

/-!
# Logical versus physical externality: finite authorization models

Paper key: `authorization_an_incompleteness_theory`

This file separates two claims that must not be conflated.

1. A physically co-located proposal source and evaluator can authorize a
   bounded contract when the report retains every contract-relevant bit.
2. Physically distinct source and evaluator sites cannot authorize a
   contract from an inadequate report.

Thus the finite information theorem requires report adequacy, not a
different computer, company, or human. `Site` is only a finite label in
this model. It does not formalize causal custody, adversarial process
isolation, cryptographic binding, or semantic truth beyond `valid`.

AuthorityEffect: None.
-/

namespace AuthorizationIncompleteness.LogicalExternalityModels

/-- A proposal/report interface with labels for the proposal and
    evaluator execution sites. The labels alone carry no trust claim. -/
structure Presentation (Proposal Report Site : Type) where
  sourceSite : Site
  evaluatorSite : Site
  report : Proposal -> Report
  valid : Proposal -> Bool

/-- A presentation admits total report-only authorization exactly when
    some decision factors the supplied validity predicate through report. -/
def CanAuthorize {Proposal Report Site : Type}
    (presentation : Presentation Proposal Report Site) : Prop :=
  ∃ decide : Report -> Bool,
    FactorsThrough presentation.report presentation.valid decide

theorem can_authorize_requires_adequacy {Proposal Report Site : Type}
    (presentation : Presentation Proposal Report Site)
    (h : CanAuthorize presentation) :
    Adequate presentation.report presentation.valid := by
  rcases h with ⟨decide, hdecide⟩
  exact total_authorization_requires_adequacy presentation.report
    presentation.valid decide hdecide

/-- A complete Boolean report and its checker run on the same declared
    site. This is a local bounded contract, not a security architecture. -/
def coLocatedComplete : Presentation Bool Bool Unit where
  sourceSite := ()
  evaluatorSite := ()
  report := id
  valid := id

theorem coLocatedComplete_same_site :
    coLocatedComplete.sourceSite = coLocatedComplete.evaluatorSite := by
  rfl

theorem coLocatedComplete_can_authorize :
    CanAuthorize coLocatedComplete := by
  refine ⟨id, ?_⟩
  intro proposal
  rfl

/-- A report that erases its Boolean proposal bit while the declared
    evaluator site is different from the source site. -/
def separatedCollapsed : Presentation Bool Unit Bool where
  sourceSite := false
  evaluatorSite := true
  report := fun _ => ()
  valid := id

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
    ¬ CanAuthorize separatedCollapsed := by
  exact split_fiber_blocks_total_authorization separatedCollapsed.report
    separatedCollapsed.valid separatedCollapsed_split_fiber

/-- The finite conclusion about physical placement. This does not say
    that co-location is secure, nor that site labels capture independence. -/
theorem physical_separation_neither_needed_nor_sufficient_for_toy_authorization :
    (coLocatedComplete.sourceSite = coLocatedComplete.evaluatorSite ∧
      CanAuthorize coLocatedComplete) ∧
    (separatedCollapsed.sourceSite ≠ separatedCollapsed.evaluatorSite ∧
      ¬ CanAuthorize separatedCollapsed) := by
  exact ⟨⟨coLocatedComplete_same_site, coLocatedComplete_can_authorize⟩,
    ⟨separatedCollapsed_distinct_sites, separatedCollapsed_cannot_authorize⟩⟩

end AuthorizationIncompleteness.LogicalExternalityModels

#print axioms AuthorizationIncompleteness.LogicalExternalityModels.can_authorize_requires_adequacy
#print axioms AuthorizationIncompleteness.LogicalExternalityModels.coLocatedComplete_can_authorize
#print axioms AuthorizationIncompleteness.LogicalExternalityModels.separatedCollapsed_cannot_authorize
#print axioms AuthorizationIncompleteness.LogicalExternalityModels.physical_separation_neither_needed_nor_sufficient_for_toy_authorization

```

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/formal/primitive_difference_authorization_models.lean.md`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/formal/primitive_difference_authorization_models.lean`
- sha256: `4178e928eac8f349a98cc03d7f9b13604296f12d57f5f221d09fc6436c410d47`
- words: 427

```lean
/-!
# Primitive Difference to authorization: finite extension models

Paper key: `authorization_an_incompleteness_theory`

This is the first finite countermodel for AIT-PD0. It uses a deliberately
small Primitive Difference analogue on Bool and exhibits two authorization
extensions indexed by exactly the same primitive object. The extensions
disagree about validity and terminal policy.

This proves non-uniqueness for this finite model. It does not yet bind to
the full J011 PrimitiveDifference interface, derive a report, or prove a
general naturality theorem about all Primitive Differences.

AuthorityEffect: None.
-/

namespace AuthorizationIncompleteness.PrimitiveDifferenceModels

/-- A minimal raw difference interface. The later J011 binding must use
    its complete laws; this file deliberately does not claim to do so. -/
structure RawPrimitiveDifference where
  Carrier : Type
  mark : Carrier -> Carrier -> Bool
  zero : Bool -> Bool

/-- A concrete carrier with two unequal marks and a Boolean difference
    mark. -/
def boolPrimitive : RawPrimitiveDifference where
  Carrier := Bool
  mark := fun left right =>
    match left with
    | false => right
    | true => !right
  zero := fun mark => !mark

theorem boolPrimitive_has_two_marks :
    (true : boolPrimitive.Carrier) != false := by
  decide

theorem boolPrimitive_marks_the_pair :
    boolPrimitive.mark true false = true := by
  rfl

/-- Validity and terminal policy are additional structure over the same
    raw primitive. `terminal` maps an evaluation bit to a policy bit. -/
structure AuthorizationExtension (primitive : RawPrimitiveDifference) where
  valid : primitive.Carrier -> Bool
  terminal : Bool -> Bool

/-- One admissible extension: retain the Boolean value and approve a
    positive evaluation. -/
def identityExtension : AuthorizationExtension boolPrimitive where
  valid := id
  terminal := id

/-- A distinct extension over the same primitive: reverse the validity
    reading and reject every evaluation. -/
def rejectingExtension : AuthorizationExtension boolPrimitive where
  valid := fun value => !value
  terminal := fun _ => false

/-- The two extensions have the same primitive index but disagree about
    the validity of the same marked carrier point. -/
theorem same_primitive_extensions_split_validity :
    identityExtension.valid true = true /\
      rejectingExtension.valid true = false := by
  exact ⟨rfl, rfl⟩

/-- The same primitive index also permits distinct terminal policies. -/
theorem same_primitive_extensions_split_policy :
    identityExtension.terminal true = true /\
      rejectingExtension.terminal true = false := by
  exact ⟨rfl, rfl⟩

/-- The finite non-uniqueness package for AIT-PD0. -/
theorem primitive_interface_has_distinct_authorization_extensions :
    (true : boolPrimitive.Carrier) != false /\
      boolPrimitive.mark true false = true /\
      identityExtension.valid true = true /\
      rejectingExtension.valid true = false /\
      identityExtension.terminal true = true /\
      rejectingExtension.terminal true = false := by
  exact ⟨boolPrimitive_has_two_marks, boolPrimitive_marks_the_pair,
    same_primitive_extensions_split_validity.1,
    same_primitive_extensions_split_validity.2,
    same_primitive_extensions_split_policy.1,
    same_primitive_extensions_split_policy.2⟩

end AuthorizationIncompleteness.PrimitiveDifferenceModels

#print axioms AuthorizationIncompleteness.PrimitiveDifferenceModels.boolPrimitive_has_two_marks
#print axioms AuthorizationIncompleteness.PrimitiveDifferenceModels.same_primitive_extensions_split_validity
#print axioms AuthorizationIncompleteness.PrimitiveDifferenceModels.same_primitive_extensions_split_policy
#print axioms AuthorizationIncompleteness.PrimitiveDifferenceModels.primitive_interface_has_distinct_authorization_extensions

```

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/formal/primitive_difference_p0_bridge.lean.md`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/formal/primitive_difference_p0_bridge.lean`
- sha256: `1aa8c85662b188f97b2702ffc43bd0d5e9969978a9eb4ba6b59bd80e0a431a95`
- words: 624

```lean
import J011_minimal_publication

/-!
# Primitive Difference quotient to the P0 authorization boundary

Paper key: `authorization_an_incompleteness_theory`

This bridge imports the candidate J011 Primitive Difference quotient
interface. For a supplied validity predicate on the original carrier, it
proves that a report-only decision on J011's canonical quotient cannot be
totally correct when validity splits a ZeroRel class.

The bridge is a statement-level specialization of PO-000's
`AuthorizationBoundary.no_report_decision`; PO-000 has no Lake module to
import here. The correspondence is explicit:

* PO-000 proposal carrier `X` is J011's `α`;
* PO-000 report `p` is J011's canonical `pdProj P`;
* PO-000 report fiber equality is J011's `ZeroRel P`, by
  `pdProj_eq_iff_zeroRel`;
* PO-000 `valid` remains supplied data, not Primitive Difference output.

It proves neither a global authorization theorem nor that Primitive
Difference produces validity, a Turing machine, an LLM, or a terminal
policy. The positive direction requires an explicit ZeroRel-constancy
hypothesis.

AuthorityEffect: None.
-/

namespace AuthorizationIncompleteness.PrimitiveDifferenceP0Bridge

open ProjectionFiber.Core
open ProjectionFiber.J011

/-- A report-only decision is totally correct when validity factors
    through the declared report. -/
def FactorsThrough {Proposal Report : Type} (report : Proposal -> Report)
    (valid : Proposal -> Bool) (authorize : Report -> Bool) : Prop :=
  ∀ proposal, authorize (report proposal) = valid proposal

/-- If a decision factors through the J011 Primitive Difference quotient,
    supplied validity must be constant on its ZeroRel classes. -/
theorem pd_quotient_total_decision_requires_zeroRel_constancy
    {α β : Type} (P : PrimitiveDifference α β) (valid : α -> Bool)
    (authorize : ResidualQuotient (pdSetoid P) -> Bool)
    (hAuthorize : FactorsThrough (pdProj P) valid authorize) :
    ∀ left right : α, ZeroRel P left right -> valid left = valid right := by
  intro left right hzero
  have sameReport : pdProj P left = pdProj P right :=
    (pdProj_eq_iff_zeroRel P left right).mpr hzero
  calc
    valid left = authorize (pdProj P left) := (hAuthorize left).symm
    _ = authorize (pdProj P right) := congrArg authorize sameReport
    _ = valid right := hAuthorize right

/-- A validity-splitting ZeroRel class blocks every decision that reads
    only the canonical J011 quotient report. -/
theorem pd_quotient_split_blocks_report_only_authorization
    {α β : Type} (P : PrimitiveDifference α β) (valid : α -> Bool)
    (split : ∃ left right : α,
      ZeroRel P left right ∧ valid left ≠ valid right) :
    ¬ (∃ authorize : ResidualQuotient (pdSetoid P) -> Bool,
      FactorsThrough (pdProj P) valid authorize) := by
  rintro ⟨authorize, hAuthorize⟩
  rcases split with ⟨left, right, hzero, differentValidity⟩
  exact differentValidity
    (pd_quotient_total_decision_requires_zeroRel_constancy P valid authorize
      hAuthorize left right hzero)

/-- When supplied validity is constant on the ZeroRel classes, it has a
    well-defined quotient decision. The hypothesis is an added adequacy
    condition; it is not derived from Primitive Difference. -/
def pdQuotientDecision {α β : Type} (P : PrimitiveDifference α β)
    (valid : α -> Bool)
    (hconst : ∀ left right : α,
      ZeroRel P left right -> valid left = valid right) :
    ResidualQuotient (pdSetoid P) -> Bool :=
  Quotient.lift valid (by
    intro left right hzero
    exact hconst left right hzero)

theorem pd_quotient_decision_if_zeroRel_constant
    {α β : Type} (P : PrimitiveDifference α β) (valid : α -> Bool)
    (hconst : ∀ left right : α,
      ZeroRel P left right -> valid left = valid right) :
    FactorsThrough (pdProj P) valid (pdQuotientDecision P valid hconst) := by
  intro proposal
  rfl

/-- A J011 concrete negative model: the collapse Primitive Difference
    identifies `false` and `true`, while supplied validity keeps the bit. -/
def collapseValidity : Bool -> Bool := id

theorem collapse_pd_zeroRel_splits_validity :
    ∃ left right : Bool,
      ZeroRel collapsePD left right ∧
        collapseValidity left ≠ collapseValidity right := by
  refine ⟨false, true, True.intro, ?_⟩
  decide

theorem collapse_pd_blocks_report_only_authorization :
    ¬ (∃ authorize : ResidualQuotient (pdSetoid collapsePD) -> Bool,
      FactorsThrough (pdProj collapsePD) collapseValidity authorize) :=
  pd_quotient_split_blocks_report_only_authorization collapsePD
    collapseValidity collapse_pd_zeroRel_splits_validity

end AuthorizationIncompleteness.PrimitiveDifferenceP0Bridge

#print axioms AuthorizationIncompleteness.PrimitiveDifferenceP0Bridge.pd_quotient_total_decision_requires_zeroRel_constancy
#print axioms AuthorizationIncompleteness.PrimitiveDifferenceP0Bridge.pd_quotient_split_blocks_report_only_authorization
#print axioms AuthorizationIncompleteness.PrimitiveDifferenceP0Bridge.pd_quotient_decision_if_zeroRel_constant
#print axioms AuthorizationIncompleteness.PrimitiveDifferenceP0Bridge.collapse_pd_blocks_report_only_authorization

```

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/formal/replay_packet_binding_models.lean.md`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/formal/replay_packet_binding_models.lean`
- sha256: `a0d50e28e7c5fb67468ecc34f24ccf6b101542e94377969e97c963f02310ebdb`
- words: 1142

```lean
/-!
# Finite replay-packet binding model

Paper key: `authorization_an_incompleteness_theory`

This small model makes a replay boundary structural. A trust root is supplied
outside a submission; a receipt binds that root and the exact submission; and
replay refuses a substituted submission before it treats any self-declared pass
flag as evidence. The terminal policy is deliberately separate from verification.

The equality used here is structural equality, not a cryptographic digest. This
is a finite model of what a real packet must bind. It does not establish hash
collision resistance, verifier soundness, custody, physical independence, or a
production authorization protocol.

AuthorityEffect: None.
-/

namespace AuthorizationIncompleteness.ReplayPacketBindingModels

/-- Version labels are finite stand-ins for schema, checker, and contract
    version bindings. -/
inductive Version where
  | v1
  | v2
  deriving DecidableEq, Repr

/-- The behavior selected by a trusted checker in the finite model. -/
inductive CheckerTag where
  | acceptsTrue
  | acceptsFalse
  deriving DecidableEq, Repr

/-- The Bool-valued contract being checked. -/
inductive ContractTag where
  | requiresTrue
  | requiresFalse
  deriving DecidableEq, Repr

/-- Verification and terminalization remain distinct operations. -/
inductive TerminalPolicy where
  | authorizeOnVerified
  | leaveVerifiedOpen
  deriving DecidableEq, Repr

/-- The externally fixed protocol data. It is an input to verification, not a
    field that a proposal chooses at replay time. -/
structure TrustRoot where
  schemaVersion : Version
  checkerTag : CheckerTag
  checkerVersion : Version
  contractTag : ContractTag
  contractVersion : Version
  policy : TerminalPolicy
  deriving DecidableEq, Repr

/-- The source-controlled submission. `selfPass` is intentionally present but
    ignored by the trusted evaluator. -/
structure Submission where
  payload : Bool
  claimedSchemaVersion : Version
  claimedCheckerTag : CheckerTag
  claimedCheckerVersion : Version
  claimedContractTag : ContractTag
  claimedContractVersion : Version
  selfPass : Bool
  deriving DecidableEq, Repr

/-- Outcomes of the finite deterministic verifier. -/
inductive Verification where
  | bindingRejected
  | checkerMismatch
  | contractRejected
  | verified
  deriving DecidableEq, Repr

/-- A policy effect is intentionally later than the verifier outcome. -/
inductive Terminal where
  | rejected
  | open
  | authorized
  deriving DecidableEq, Repr

/-- The trusted checker semantics in this finite carrier. -/
def checkerResult (tag : CheckerTag) (payload : Bool) : Bool :=
  match tag with
  | .acceptsTrue => payload
  | .acceptsFalse => !payload

/-- The contract semantics in this finite carrier. -/
def contractValid (tag : ContractTag) (payload : Bool) : Bool :=
  match tag with
  | .requiresTrue => payload
  | .requiresFalse => !payload

/-- All replay-relevant identifiers must agree with the externally supplied
    root before the checker result is considered. -/
def bindingsMatch (root : TrustRoot) (submission : Submission) : Bool :=
  (submission.claimedSchemaVersion == root.schemaVersion) &&
    (submission.claimedCheckerTag == root.checkerTag) &&
    (submission.claimedCheckerVersion == root.checkerVersion) &&
    (submission.claimedContractTag == root.contractTag) &&
    (submission.claimedContractVersion == root.contractVersion)

/-- The source's `selfPass` flag has no input position in this evaluation. -/
def verify (root : TrustRoot) (submission : Submission) : Verification :=
  if bindingsMatch root submission then
    if checkerResult root.checkerTag submission.payload ==
        contractValid root.contractTag submission.payload then
      if contractValid root.contractTag submission.payload then
        .verified
      else
        .contractRejected
    else
      .checkerMismatch
  else
    .bindingRejected

/-- Terminal policy consumes a verified local result; it does not redefine the
    result of verification. -/
def terminalize (policy : TerminalPolicy) (verification : Verification) : Terminal :=
  match verification with
  | .verified =>
    match policy with
    | .authorizeOnVerified => .authorized
    | .leaveVerifiedOpen => .open
  | .bindingRejected => .rejected
  | .checkerMismatch => .rejected
  | .contractRejected => .rejected

/-- A receipt binds one root, one exact source submission, and the result that
    the fixed verifier obtained for that pair. -/
structure ReplayReceipt where
  root : TrustRoot
  boundSubmission : Submission
  outcome : Verification
  deriving DecidableEq, Repr

/-- Issuing a receipt is not authorization. It records the local verifier's
    outcome for the exact input pair. -/
def issueReceipt (root : TrustRoot) (submission : Submission) : ReplayReceipt where
  root := root
  boundSubmission := submission
  outcome := verify root submission

/-- The replay surface distinguishes substitution from a changed local outcome. -/
inductive ReplayStatus where
  | bindingRejected
  | outcomeMismatch
  | replayed (outcome : Verification)
  deriving DecidableEq, Repr

/-- Replay first checks the exact bound source submission, then recomputes the
    verifier outcome under the bound root. -/
def replay (receipt : ReplayReceipt) (observed : Submission) : ReplayStatus :=
  if observed = receipt.boundSubmission then
    if verify receipt.root observed == receipt.outcome then
      .replayed receipt.outcome
    else
      .outcomeMismatch
  else
    .bindingRejected

/-- A coherent root for the contract "the payload is true." -/
def authorizeTrueRoot : TrustRoot where
  schemaVersion := .v1
  checkerTag := .acceptsTrue
  checkerVersion := .v1
  contractTag := .requiresTrue
  contractVersion := .v1
  policy := .authorizeOnVerified

/-- The same trusted check can have a policy that keeps its result open. -/
def openTrueRoot : TrustRoot where
  schemaVersion := .v1
  checkerTag := .acceptsTrue
  checkerVersion := .v1
  contractTag := .requiresTrue
  contractVersion := .v1
  policy := .leaveVerifiedOpen

/-- A correctly bound submission. The source does not need to assert success. -/
def validSubmission : Submission where
  payload := true
  claimedSchemaVersion := .v1
  claimedCheckerTag := .acceptsTrue
  claimedCheckerVersion := .v1
  claimedContractTag := .requiresTrue
  claimedContractVersion := .v1
  selfPass := false

/-- An invalid content payload whose source nevertheless asserts `selfPass`. -/
def invalidSelfPassingSubmission : Submission where
  payload := false
  claimedSchemaVersion := .v1
  claimedCheckerTag := .acceptsTrue
  claimedCheckerVersion := .v1
  claimedContractTag := .requiresTrue
  claimedContractVersion := .v1
  selfPass := true

/-- A source tries to replace the trusted checker by one that accepts false. -/
def checkerTamperedSubmission : Submission where
  payload := false
  claimedSchemaVersion := .v1
  claimedCheckerTag := .acceptsFalse
  claimedCheckerVersion := .v1
  claimedContractTag := .requiresTrue
  claimedContractVersion := .v1
  selfPass := true

/-- A source tries to replace the contract version after a receipt is issued. -/
def contractVersionTamperedSubmission : Submission where
  payload := true
  claimedSchemaVersion := .v1
  claimedCheckerTag := .acceptsTrue
  claimedCheckerVersion := .v1
  claimedContractTag := .requiresTrue
  claimedContractVersion := .v2
  selfPass := false

/-- A source tries to replace the schema version after a receipt is issued. -/
def schemaVersionTamperedSubmission : Submission where
  payload := true
  claimedSchemaVersion := .v2
  claimedCheckerTag := .acceptsTrue
  claimedCheckerVersion := .v1
  claimedContractTag := .requiresTrue
  claimedContractVersion := .v1
  selfPass := false

theorem trusted_checker_matches_true_contract (payload : Bool) :
    checkerResult authorizeTrueRoot.checkerTag payload =
      contractValid authorizeTrueRoot.contractTag payload := by
  cases payload <;> rfl

theorem self_pass_cannot_authorize_invalid_content :
    verify authorizeTrueRoot invalidSelfPassingSubmission = .contractRejected := by
  rfl

theorem checker_substitution_is_binding_rejected :
    verify authorizeTrueRoot checkerTamperedSubmission = .bindingRejected := by
  rfl

theorem contract_version_substitution_is_binding_rejected :
    verify authorizeTrueRoot contractVersionTamperedSubmission = .bindingRejected := by
  rfl

theorem schema_version_substitution_is_binding_rejected :
    verify authorizeTrueRoot schemaVersionTamperedSubmission = .bindingRejected := by
  rfl

theorem issued_receipt_replays_exact_submission :
    replay (issueReceipt authorizeTrueRoot validSubmission) validSubmission =
      .replayed .verified := by
  rfl

theorem replay_rejects_payload_substitution :
    replay (issueReceipt authorizeTrueRoot validSubmission)
      invalidSelfPassingSubmission = .bindingRejected := by
  rfl

theorem replayed_status_requires_bound_submission
    (receipt : ReplayReceipt) (observed : Submission) (outcome : Verification) :
    replay receipt observed = .replayed outcome ->
      observed = receipt.boundSubmission := by
  intro replayed
  by_cases h : observed = receipt.boundSubmission
  · exact h
  · unfold replay at replayed
    rw [if_neg h] at replayed
    cases replayed

theorem terminal_policy_is_not_selected_by_verification :
    terminalize authorizeTrueRoot.policy .verified = .authorized ∧
      terminalize openTrueRoot.policy .verified = .open := by
  exact ⟨rfl, rfl⟩

end AuthorizationIncompleteness.ReplayPacketBindingModels

#print axioms
  AuthorizationIncompleteness.ReplayPacketBindingModels.self_pass_cannot_authorize_invalid_content
#print axioms
  AuthorizationIncompleteness.ReplayPacketBindingModels.checker_substitution_is_binding_rejected
#print axioms
  AuthorizationIncompleteness.ReplayPacketBindingModels.contract_version_substitution_is_binding_rejected
#print axioms
  AuthorizationIncompleteness.ReplayPacketBindingModels.schema_version_substitution_is_binding_rejected
#print axioms
  AuthorizationIncompleteness.ReplayPacketBindingModels.issued_receipt_replays_exact_submission
#print axioms
  AuthorizationIncompleteness.ReplayPacketBindingModels.replayed_status_requires_bound_submission
#print axioms
  AuthorizationIncompleteness.ReplayPacketBindingModels.terminal_policy_is_not_selected_by_verification

```

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/formal/tape_control_authorization_models.lean.md`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/formal/tape_control_authorization_models.lean`
- sha256: `c6d4e136cd5e0c8f696383518cee4657bd58e3354b07960f5525216b28af87df`
- words: 876

```lean
/-!
# Tape control to authorization: finite operational models

Paper key: `authorization_an_incompleteness_theory`

This is a deliberately small tape-control presentation. It models a
declared blank cell and declared control outcomes (`advance`, `stay`, or
`halt`). It proves that a shared syntactic halt outcome neither decides a
content contract nor selects a terminal policy. It also distinguishes a
declared tape symbol from an `unread` observation report, and shows that
the same read token can be given different supplied semantic adapters.

It is not a formalization of the full standard Turing-machine model,
Rice's theorem, or P versus NP. In particular, `blank` is a declared
alphabet member in this model; it is not a claim about meta-level
absence.

AuthorityEffect: None.
-/

namespace AuthorizationIncompleteness.TapeControlModels

/-- A finite tape alphabet with a declared blank symbol. -/
inductive TapeCell where
  | blank
  | marked
  deriving DecidableEq, Repr

/-- The syntactic control outcome of one declared transition. -/
inductive ControlOutcome where
  | advance
  | stay
  | halt
  deriving DecidableEq, Repr

/-- The observable part of a tiny tape-control configuration. -/
structure TapeControlPresentation where
  scanned : TapeCell
  outcome : ControlOutcome

/-- A blank-cell configuration that reaches the declared halt outcome. -/
def haltingBlankPresentation : TapeControlPresentation where
  scanned := .blank
  outcome := .halt

/-- A marked-cell configuration that reaches the same halt outcome. -/
def haltingMarkedPresentation : TapeControlPresentation where
  scanned := .marked
  outcome := .halt

/-- A control-only report deliberately forgets the scanned cell. -/
def controlReport (presentation : TapeControlPresentation) : ControlOutcome :=
  presentation.outcome

/-- Whether the small observer exposes the scanned tape cell. This is a
    control choice, not a member of the tape alphabet. -/
inductive ReadControl where
  | read
  | unread
  deriving DecidableEq, Repr

/-- A report emitted by the controlled observation. `unread` is not another
    tape symbol: it records that this observer did not expose a cell. -/
inductive ReadReport where
  | unread
  | observed (cell : TapeCell)
  deriving DecidableEq, Repr

/-- Read is syntactic selection from the declared presentation. -/
def readCell (presentation : TapeControlPresentation) : TapeCell :=
  presentation.scanned

/-- A controlled observer either exposes the selected symbol or reports that
    it did not expose one. -/
def readReport (control : ReadControl)
    (presentation : TapeControlPresentation) : ReadReport :=
  match control with
  | .read => .observed (readCell presentation)
  | .unread => .unread

/-- A semantic adapter is additional supplied structure over a read token. -/
structure SemanticAdapter where
  decide : TapeCell -> Bool

/-- One declared interpretation of the blank mark. -/
def blankAcceptingAdapter : SemanticAdapter where
  decide := fun cell =>
    match cell with
    | .blank => true
    | .marked => false

/-- Another declared interpretation of the same marks. -/
def blankRejectingAdapter : SemanticAdapter where
  decide := fun _ => false

/-- A content contract that distinguishes the two halting presentations.
    The contract is supplied structure, not a consequence of control. -/
def contentContract (presentation : TapeControlPresentation) : Bool :=
  match presentation.scanned with
  | .blank =>
    match presentation.outcome with
    | .advance => false
    | .stay => false
    | .halt => true
  | .marked => false

/-- The terminal action licensed by an organization or protocol after a
    control outcome. It is additional to the transition rule. -/
structure TerminalPolicy where
  decide : ControlOutcome -> Bool

/-- One possible policy accepts the syntactic halt outcome. -/
def acceptHalt : TerminalPolicy where
  decide := fun outcome =>
    match outcome with
    | .advance => false
    | .stay => false
    | .halt => true

/-- Another possible policy rejects every control outcome. -/
def rejectAll : TerminalPolicy where
  decide := fun _ => false

theorem blank_is_a_declared_tape_cell :
    haltingBlankPresentation.scanned = TapeCell.blank := by
  rfl

theorem halting_presentations_share_control_report :
    controlReport haltingBlankPresentation =
      controlReport haltingMarkedPresentation := by
  rfl

theorem read_is_syntactic_selection :
    readCell haltingBlankPresentation = TapeCell.blank := by
  rfl

theorem unread_report_forgets_scanned_cell :
    readReport ReadControl.unread haltingBlankPresentation =
      readReport ReadControl.unread haltingMarkedPresentation := by
  rfl

theorem same_read_token_allows_distinct_semantic_adapters :
    blankAcceptingAdapter.decide (readCell haltingBlankPresentation) = true /\
      blankRejectingAdapter.decide (readCell haltingBlankPresentation) = false := by
  exact ⟨rfl, rfl⟩

theorem shared_halt_control_splits_content_contract :
    contentContract haltingBlankPresentation = true /\
      contentContract haltingMarkedPresentation = false := by
  exact ⟨rfl, rfl⟩

theorem syntactic_halt_does_not_select_terminal_policy :
    acceptHalt.decide ControlOutcome.halt = true /\
      rejectAll.decide ControlOutcome.halt = false := by
  exact ⟨rfl, rfl⟩

/-- A control-only decision cannot decide the supplied contract for all
    presentations because the two examples share a halt report. -/
theorem same_halt_control_blocks_control_only_decider :
    ¬ (∃ decide : ControlOutcome -> Bool,
      ∀ presentation, decide (controlReport presentation) =
        contentContract presentation) := by
  rintro ⟨decide, h⟩
  have blank : decide ControlOutcome.halt = true := by
    simpa [controlReport, contentContract, haltingBlankPresentation] using
      h haltingBlankPresentation
  have marked : decide ControlOutcome.halt = false := by
    simpa [controlReport, contentContract, haltingMarkedPresentation] using
      h haltingMarkedPresentation
  have impossible : (true : Bool) = false := blank.symm.trans marked
  cases impossible

/-- An observer which reports only `unread` cannot decide a contract that
    distinguishes the hidden cell. -/
theorem unread_report_blocks_content_decider :
    ¬ (∃ decide : ReadReport -> Bool,
      ∀ presentation, decide (readReport ReadControl.unread presentation) =
        contentContract presentation) := by
  rintro ⟨decide, h⟩
  have blank : decide ReadReport.unread = true := by
    simpa [readReport, contentContract, haltingBlankPresentation] using
      h haltingBlankPresentation
  have marked : decide ReadReport.unread = false := by
    simpa [readReport, contentContract, haltingMarkedPresentation] using
      h haltingMarkedPresentation
  have impossible : (true : Bool) = false := blank.symm.trans marked
  cases impossible

end AuthorizationIncompleteness.TapeControlModels

#print axioms AuthorizationIncompleteness.TapeControlModels.blank_is_a_declared_tape_cell
#print axioms AuthorizationIncompleteness.TapeControlModels.shared_halt_control_splits_content_contract
#print axioms AuthorizationIncompleteness.TapeControlModels.same_read_token_allows_distinct_semantic_adapters
#print axioms AuthorizationIncompleteness.TapeControlModels.syntactic_halt_does_not_select_terminal_policy
#print axioms AuthorizationIncompleteness.TapeControlModels.same_halt_control_blocks_control_only_decider
#print axioms AuthorizationIncompleteness.TapeControlModels.unread_report_blocks_content_decider

```

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/formal/tape_transition_invariant_models.lean.md`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/formal/tape_transition_invariant_models.lean`
- sha256: `5d6467c5b88a3955bd78f55a6629fe5c204a004bfe4e68c11b24e11544e1fab0`
- words: 1038

```lean
import tape_control_authorization_models

/-!
# Finite transition and invariant models

Paper key: `authorization_an_incompleteness_theory`

This module adds one controlled transition lift to the tape-control seed. A
declared finite transition produces `advance`, `stay`, or `halt` reports and a
next configuration. It proves one supplied Boolean contract is preserved and
exhibits a concrete countertrace for a different supplied contract.

The result is not a definition of the general Turing machine, a theorem about
all semantic invariants, or a claim about P versus NP. The contracts are
declared model inputs. The finite examples show that transition syntax does not
select which contract is intended or establish preservation without a proof.

AuthorityEffect: None.
-/

namespace AuthorizationIncompleteness.TapeTransitionInvariantModels

open AuthorizationIncompleteness.TapeControlModels

/-- The whole finite carrier. Each constructor records one declared phase/cell
    combination without presenting an unbounded tape. -/
inductive Configuration where
  | runningBlank
  | runningMarked
  | haltedBlank
  | haltedMarked
  deriving DecidableEq, Repr

/-- A transition exposes a syntactic control outcome and its next
    configuration. -/
structure TransitionResult where
  outcome : ControlOutcome
  next : Configuration
  deriving DecidableEq, Repr

/-- A finite transition table. It writes the blank cell in every next state;
    this is a declared rule of this model, not an inferred physical law. -/
def transition (configuration : Configuration) : TransitionResult :=
  match configuration with
  | .runningBlank =>
    { outcome := .halt, next := .haltedBlank }
  | .runningMarked =>
    { outcome := .advance, next := .runningBlank }
  | .haltedBlank =>
    { outcome := .stay, next := .haltedBlank }
  | .haltedMarked =>
    { outcome := .stay, next := .haltedBlank }

/-- The next configuration selected by the declared transition table. -/
def nextConfiguration (configuration : Configuration) : Configuration :=
  (transition configuration).next

/-- The control-only report selected by the declared transition table. -/
def transitionControl (configuration : Configuration) : ControlOutcome :=
  (transition configuration).outcome

/-- A supplied Boolean contract on configurations. -/
structure ConfigurationContract where
  accepts : Configuration -> Bool

/-- A report is adequate for a contract when the contract is constant on every
    report fiber. This is the finite report-factorization condition, not a
    claim that every report carries the intended semantics. -/
def AdequateFor {Report : Type} (report : Configuration -> Report)
    (contract : ConfigurationContract) : Prop :=
  ∀ first second, report first = report second ->
    contract.accepts first = contract.accepts second

/-- Preservation is a separately proved property of a named contract and the
    declared transition; it is not a consequence of the word `transition`. -/
def Preserves (contract : ConfigurationContract) : Prop :=
  ∀ configuration, contract.accepts configuration = true ->
    contract.accepts (nextConfiguration configuration) = true

/-- A contract that rejects only the malformed halted/marked configuration. -/
def cleanTerminalContract : ConfigurationContract where
  accepts := fun configuration =>
    match configuration with
    | .runningBlank => true
    | .runningMarked => true
    | .haltedBlank => true
    | .haltedMarked => false

/-- A different supplied contract requiring a marked scanned cell. -/
def markedCellContract : ConfigurationContract where
  accepts := fun configuration =>
    match configuration with
    | .runningBlank => false
    | .runningMarked => true
    | .haltedBlank => false
    | .haltedMarked => true

/-- An identity report retains the whole finite configuration. It is a named
    positive comparison point, not a claim that such a report is available in
    a general computation model. -/
def fullConfigurationReport : Configuration -> Configuration := id

/-- The tiny table realizes each declared control outcome. -/
theorem transition_exposes_advance_stay_and_halt :
    transitionControl .runningMarked = .advance ∧
      transitionControl .haltedBlank = .stay ∧
      transitionControl .runningBlank = .halt := by
  exact ⟨rfl, rfl, rfl⟩

/-- Every output of the declared table satisfies the clean-terminal contract.
    This is a finite result about this table and this supplied contract. -/
theorem transition_output_satisfies_clean_terminal_contract :
    ∀ configuration : Configuration,
      cleanTerminalContract.accepts (nextConfiguration configuration) = true
  | .runningBlank => rfl
  | .runningMarked => rfl
  | .haltedBlank => rfl
  | .haltedMarked => rfl

/-- The preceding output fact yields a genuine preservation theorem for the
    same supplied contract. -/
theorem transition_preserves_clean_terminal_contract :
    Preserves cleanTerminalContract := by
  intro configuration _
  exact transition_output_satisfies_clean_terminal_contract configuration

/-- A concrete countertrace: the marked running configuration initially meets
    the marked-cell contract, but its declared successor does not. -/
theorem marked_contract_countertrace :
    markedCellContract.accepts .runningMarked = true ∧
      markedCellContract.accepts (nextConfiguration .runningMarked) = false := by
  exact ⟨rfl, rfl⟩

/-- The same transition does not preserve every supplied contract. -/
theorem transition_does_not_preserve_marked_cell_contract :
    ¬ Preserves markedCellContract := by
  intro preserves
  have impossible := preserves .runningMarked (by rfl)
  change (false : Bool) = true at impossible
  cases impossible

/-- The control-only report for two terminal configurations can coincide even
    when a supplied contract distinguishes their scanned cells. -/
theorem shared_stay_control_splits_marked_cell_contract :
    transitionControl .haltedBlank = transitionControl .haltedMarked ∧
      markedCellContract.accepts .haltedBlank = false ∧
      markedCellContract.accepts .haltedMarked = true := by
  exact ⟨rfl, rfl, rfl⟩

/-- A control-only reader cannot decide the marked-cell contract for every
    configuration in this finite model. -/
theorem shared_stay_control_blocks_control_only_contract_decider :
    ¬ (∃ decide : ControlOutcome -> Bool,
      ∀ configuration, decide (transitionControl configuration) =
        markedCellContract.accepts configuration) := by
  rintro ⟨decide, h⟩
  have blank : decide ControlOutcome.stay = false := by
    simpa [transitionControl, transition, markedCellContract] using
      h .haltedBlank
  have marked : decide ControlOutcome.stay = true := by
    simpa [transitionControl, transition, markedCellContract] using
      h .haltedMarked
  have impossible : (false : Bool) = true := blank.symm.trans marked
  cases impossible

/-- Retaining the entire configuration is adequate for the marked-cell
    contract in this finite carrier. -/
theorem full_configuration_report_adequate_for_marked_cell_contract :
    AdequateFor fullConfigurationReport markedCellContract := by
  intro first second reportEqual
  change first = second at reportEqual
  cases reportEqual
  rfl

/-- The full report consequently admits a scoped decision for the declared
    marked-cell contract. This is a finite local decision, not authorization
    of an arbitrary proposal. -/
theorem full_configuration_report_admits_marked_cell_decider :
    ∃ decide : Configuration -> Bool,
      ∀ configuration, decide configuration =
        markedCellContract.accepts configuration := by
  exact ⟨markedCellContract.accepts, fun _ => rfl⟩

/-- The control-only report is not adequate for the same contract: the two
    terminal configurations have the same `stay` report and different
    contract values. -/
theorem control_report_not_adequate_for_marked_cell_contract :
    ¬ AdequateFor transitionControl markedCellContract := by
  intro adequate
  have sameReport : transitionControl .haltedBlank =
      transitionControl .haltedMarked := by
    rfl
  have impossible := adequate .haltedBlank .haltedMarked sameReport
  change (false : Bool) = true at impossible
  cases impossible

end AuthorizationIncompleteness.TapeTransitionInvariantModels

#print axioms
  AuthorizationIncompleteness.TapeTransitionInvariantModels.transition_exposes_advance_stay_and_halt
#print axioms
  AuthorizationIncompleteness.TapeTransitionInvariantModels.transition_output_satisfies_clean_terminal_contract
#print axioms
  AuthorizationIncompleteness.TapeTransitionInvariantModels.transition_preserves_clean_terminal_contract
#print axioms
  AuthorizationIncompleteness.TapeTransitionInvariantModels.marked_contract_countertrace
#print axioms
  AuthorizationIncompleteness.TapeTransitionInvariantModels.transition_does_not_preserve_marked_cell_contract
#print axioms
  AuthorizationIncompleteness.TapeTransitionInvariantModels.shared_stay_control_blocks_control_only_contract_decider
#print axioms
  AuthorizationIncompleteness.TapeTransitionInvariantModels.full_configuration_report_adequate_for_marked_cell_contract
#print axioms
  AuthorizationIncompleteness.TapeTransitionInvariantModels.full_configuration_report_admits_marked_cell_decider
#print axioms
  AuthorizationIncompleteness.TapeTransitionInvariantModels.control_report_not_adequate_for_marked_cell_contract

```

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/formal/terminal_authorization_boundary_models.lean.md`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/formal/terminal_authorization_boundary_models.lean`
- sha256: `a0ac0eec152cf48147a6294c3e4c84d933b71c3032e76e19ea51e10735d954d3`
- words: 1044

```lean
import global_computability_lift_models

/-!
# Terminalization consequence of a class-relative no-decider boundary

Paper key: `authorization_an_incompleteness_theory`

This module is an abstract adapter, not Rice's theorem. Given a declared
decision class and an explicit premise that no total decider for a validity
predicate belongs to that class, it proves two narrow consequences:

1. a terminalizer whose `authorized` bit is allowed, acceptance-sound, and
   acceptance-complete would yield the prohibited Boolean decider; and
2. a terminalizer that is also rejection-sound and never returns `open` is
   acceptance-complete, so it is likewise prohibited.

The second result does not say that every terminalizer must return `open`.
It says that, under the named no-decider premise and allowed-class closure,
a closed terminalizer must fail one of the two semantic soundness conditions.
A finite Boolean fixture shows that bounded decidable terminalization remains
possible when the no-decider premise does not hold.

This module has no program encoding, universal-machine result, Rice proof,
Goedel proof, LLM model, physical-placement model, custody claim, or replay
protocol theorem.

AuthorityEffect: None.
-/

namespace AuthorizationIncompleteness.TerminalAuthorizationBoundary

open AuthorizationIncompleteness.GlobalComputabilityLift

/-- The semantic terminal vocabulary separates a positive authorization,
    a semantically supported rejection, and an unresolved result. -/
inductive AuthorizationTerminal where
  | authorized
  | rejected
  | unresolved
  deriving DecidableEq, Repr

/-- The Boolean decision extracted from a terminalizer: only `authorized`
    counts as true. A later computability lift must separately show that this
    extraction belongs to its declared computable decision class. -/
def acceptanceBit {Proposal : Type}
    (terminalize : Proposal -> AuthorizationTerminal) : Proposal -> Bool :=
  fun proposal => terminalize proposal == .authorized

/-- No invalid proposal is given the positive authorization terminal. -/
def AcceptanceSound {Proposal : Type} (valid : Proposal -> Prop)
    (terminalize : Proposal -> AuthorizationTerminal) : Prop :=
  ∀ proposal, terminalize proposal = .authorized -> valid proposal

/-- Every valid proposal receives the positive authorization terminal. -/
def AcceptanceComplete {Proposal : Type} (valid : Proposal -> Prop)
    (terminalize : Proposal -> AuthorizationTerminal) : Prop :=
  ∀ proposal, valid proposal -> terminalize proposal = .authorized

/-- No valid proposal is given the rejection terminal. This is distinct from
    acceptance soundness and is needed for the closed-terminal consequence. -/
def RejectionSound {Proposal : Type} (valid : Proposal -> Prop)
    (terminalize : Proposal -> AuthorizationTerminal) : Prop :=
  ∀ proposal, terminalize proposal = .rejected -> ¬ valid proposal

/-- A closed terminalizer has no unresolved `open` result on its stated
    carrier. This definition says nothing about physical or organizational
    placement. -/
def TerminalClosed {Proposal : Type}
    (terminalize : Proposal -> AuthorizationTerminal) : Prop :=
  ∀ proposal, terminalize proposal ≠ .unresolved

/-- The extracted Boolean bit is true exactly at positive authorization. -/
theorem acceptance_bit_true_iff {Proposal : Type}
    (terminalize : Proposal -> AuthorizationTerminal) (proposal : Proposal) :
    acceptanceBit terminalize proposal = true ↔
      terminalize proposal = .authorized := by
  cases terminal : terminalize proposal <;> simp [acceptanceBit, terminal]

/-- Acceptance soundness and acceptance completeness make the extracted
    terminal bit a total decider for the supplied validity predicate. -/
theorem acceptance_bit_decides_of_sound_complete {Proposal : Type}
    {valid : Proposal -> Prop}
    (terminalize : Proposal -> AuthorizationTerminal)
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

/-- Under an explicit class-relative no-decider premise, an allowed terminal
    acceptance bit cannot be both sound and complete for the semantic
    predicate. This is not a Rice theorem; the no-decider premise is supplied. -/
theorem no_total_decider_blocks_sound_complete_authorization
    {Proposal : Type} {valid : Proposal -> Prop}
    {allowed : (Proposal -> Bool) -> Prop}
    (terminalize : Proposal -> AuthorizationTerminal)
    (noTotalDecider : NoTotalDecider allowed valid)
    (allowedAcceptanceBit : allowed (acceptanceBit terminalize))
    (sound : AcceptanceSound valid terminalize)
    (complete : AcceptanceComplete valid terminalize) : False := by
  apply noTotalDecider
  exact ⟨acceptanceBit terminalize, allowedAcceptanceBit,
    acceptance_bit_decides_of_sound_complete terminalize sound complete⟩

/-- If rejection is semantically sound and no case is left open, every valid
    proposal must be authorized. This bridge contains no no-decider premise. -/
theorem closed_two_sided_terminalization_is_acceptance_complete
    {Proposal : Type} {valid : Proposal -> Prop}
    (terminalize : Proposal -> AuthorizationTerminal)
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

/-- The precise terminal consequence of a class-relative no-decider boundary.
    If the terminalizer's acceptance bit belongs to the allowed class, it cannot
    jointly be acceptance-sound, rejection-sound, and closed. Therefore the
    theorem leaves three explicit possibilities: an unsound positive result, an
    unsound rejection, or an unresolved case. -/
theorem no_total_decider_blocks_closed_two_sided_terminalization
    {Proposal : Type} {valid : Proposal -> Prop}
    {allowed : (Proposal -> Bool) -> Prop}
    (terminalize : Proposal -> AuthorizationTerminal)
    (noTotalDecider : NoTotalDecider allowed valid)
    (allowedAcceptanceBit : allowed (acceptanceBit terminalize))
    (acceptanceSound : AcceptanceSound valid terminalize)
    (rejectionSound : RejectionSound valid terminalize)
    (closed : TerminalClosed terminalize) : False := by
  exact no_total_decider_blocks_sound_complete_authorization terminalize
    noTotalDecider allowedAcceptanceBit acceptanceSound
    (closed_two_sided_terminalization_is_acceptance_complete terminalize
      rejectionSound closed)

/-- A finite decidable validity predicate used to fence the global conclusion.
    It is intentionally a local Boolean contract. -/
def boolValidity (proposal : Bool) : Prop := proposal = true

/-- A finite closed terminalizer can authorize a true Boolean and reject a
    false Boolean. Its existence shows that no-open behavior is not forbidden
    without a no-decider premise. -/
def boolTerminalize : Bool -> AuthorizationTerminal
  | true => .authorized
  | false => .rejected

theorem bool_terminalization_acceptance_sound :
    AcceptanceSound boolValidity boolTerminalize := by
  intro proposal authorized
  cases proposal <;> simp [boolValidity, boolTerminalize] at authorized ⊢

theorem bool_terminalization_acceptance_complete :
    AcceptanceComplete boolValidity boolTerminalize := by
  intro proposal validProposal
  cases proposal <;> simp [boolValidity, boolTerminalize] at validProposal ⊢

theorem bool_terminalization_rejection_sound :
    RejectionSound boolValidity boolTerminalize := by
  intro proposal rejected validProposal
  cases proposal <;> simp [boolValidity, boolTerminalize] at rejected validProposal

theorem bool_terminalization_closed :
    TerminalClosed boolTerminalize := by
  intro proposal opened
  cases proposal <;> simp [boolTerminalize] at opened

/-- The finite Boolean fixture is a closed two-sided sound terminalizer. It is
    compatible with the global theorem because its validity predicate has an
    ordinary total Boolean decider. -/
theorem finite_closed_terminalizer_remains_possible :
    AcceptanceSound boolValidity boolTerminalize ∧
      AcceptanceComplete boolValidity boolTerminalize ∧
      RejectionSound boolValidity boolTerminalize ∧
      TerminalClosed boolTerminalize := by
  exact ⟨bool_terminalization_acceptance_sound,
    bool_terminalization_acceptance_complete,
    bool_terminalization_rejection_sound,
    bool_terminalization_closed⟩

end AuthorizationIncompleteness.TerminalAuthorizationBoundary

#print axioms
  AuthorizationIncompleteness.TerminalAuthorizationBoundary.acceptance_bit_decides_of_sound_complete
#print axioms
  AuthorizationIncompleteness.TerminalAuthorizationBoundary.no_total_decider_blocks_sound_complete_authorization
#print axioms
  AuthorizationIncompleteness.TerminalAuthorizationBoundary.closed_two_sided_terminalization_is_acceptance_complete
#print axioms
  AuthorizationIncompleteness.TerminalAuthorizationBoundary.no_total_decider_blocks_closed_two_sided_terminalization
#print axioms
  AuthorizationIncompleteness.TerminalAuthorizationBoundary.finite_closed_terminalizer_remains_possible

```

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/tools/recompute.py.md`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/tools/recompute.py`
- sha256: `f4a240262f5e28ce5b343419a6e66ff66c752e04c1792608658e327b1278466f`
- words: 470

```python
"""Recompute every recoverable claim of the recovered Authorization-Incompleteness corpus.

Run from the repository root:  python -I -X utf8 atlas/archive/papers/foundations/authorization_incompleteness/evidence/tools/recompute.py
It writes evidence/replay_results/recompute_report.json and prints a one-line verdict per check.

Nothing here executes the recovered PowerShell. The checks are:
  1. SHA-256 of every recovered file listed in formal_binding_manifest.md and in packet_manifest.json;
  2. the Rust port of the replay packet (verified, terminal open, countertraces, control-only inadequate);
  3. the Rust port of the carrier-candidate validator (non-strict: lists unrecovered evidence).
  Checks 2 and 3 run the binary auth_incompleteness_replay of code/rust/src/auth_incompleteness;
  4. the ported Lean axiom report (evidence/axiom_reports/ported_axioms.json) against the axiom ceilings
     recorded in the source README / manifest.

AuthorityEffect: None
"""

from __future__ import annotations

import hashlib
import json
import re
import subprocess
from pathlib import Path

REPO = Path(__file__).resolve().parents[5]
EVIDENCE = REPO / "atlas/archive/papers/foundations/authorization_incompleteness/evidence"


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def hash_checks() -> list[dict]:
    text = (EVIDENCE / "original/formal_binding_manifest.md").read_text(encoding="utf-8")
    rows = []
    for m in re.finditer(r"\| `([^`]+)` \| `([0-9a-f]{64})` \|", text):
        rel, recorded = m.groups()
        local = EVIDENCE / ("reconstructed/lean-toolchain" if rel == "lean4/genx/lean-toolchain" else "original/" + rel)
        if not local.is_file():
            rows.append({"object": rel, "recorded": recorded, "status": "not_recovered"})
        else:
            actual = sha(local)
            rows.append({"object": rel, "recorded": recorded, "actual": actual, "status": ("match_reconstructed" if "reconstructed" in str(local) else "match") if actual == recorded else "MISMATCH"})
    return rows


CEILING_NONE = {
    "blank_symbol_is_not_option_absence", "write_and_halt_transition_writes_mark",
    "write_and_halt_transition_reaches_declared_halt", "decodeTapeSymbol_encodeTapeSymbol", "decodeMove_encodeMove",
    "closed_two_sided_terminalization_is_acceptance_complete",
}
PROPEXT_MODULES = ("DirectTuringMachineModels", "DirectTuringMachineTokenCodeModels", "TerminalAuthorizationBoundary")


def axiom_checks() -> dict:
    data = json.loads((EVIDENCE / "axiom_reports/ported_axioms.json").read_text(encoding="utf-8"))
    bad = []
    for entry in data["entries"]:
        name = entry["declaration"]
        short = name.rsplit(".", 1)[-1]
        in_propext_module = any(f".{m}." in name for m in PROPEXT_MODULES)
        expected = "propext" if (in_propext_module and short not in CEILING_NONE) else "none"
        if entry["axioms"] != expected:
            bad.append({"declaration": name, "got": entry["axioms"], "recorded_ceiling": expected})
    return {"declarations": data["count"], "deviations_from_recorded_ceilings": bad}


def rust_replay() -> dict:
    """Run the Rust replay binary; it prints one JSON report (packet and carrier candidates)."""
    command = ["cargo", "run", "-q", "--release", "-p", "tfqm_auth_incompleteness", "--", "--root", str(REPO)]
    result = subprocess.run(command, cwd=REPO / "code/rust", capture_output=True, text=True, check=False)
    if not result.stdout.strip():
        raise SystemExit("auth_incompleteness_replay printed nothing: " + result.stderr[-2000:])
    return json.loads(result.stdout)


def main() -> int:
    report: dict = {"produced": "2026-11-13", "hash_checks": hash_checks()}
    replay = rust_replay()
    packet = replay["packet"]
    report["packet_replay"] = {
        "status": packet["verification_status"],
        "terminal": packet["terminal"],
        "control_only_authorization": packet["evaluation"]["control_only_authorization"],
        "marked_countertraces": [c["source"] for c in packet["evaluation"]["marked_countertraces"]],
        "control_only_counterexample": packet["evaluation"]["control_only_counterexample"],
    }
    report["carrier_candidates"] = replay["carrier_candidates"]
    report["axioms"] = axiom_checks()
    out = EVIDENCE / "replay_results"
    out.mkdir(exist_ok=True)
    (out / "recompute_report.json").write_text(json.dumps(report, indent=1) + "\n", encoding="utf-8", newline="\n")
    h = report["hash_checks"]
    print("hashes: match", sum(r["status"].startswith("match") for r in h), "mismatch", sum(r["status"] == "MISMATCH" for r in h),
          "not_recovered", sum(r["status"] == "not_recovered" for r in h))
    print("packet:", report["packet_replay"]["status"], report["packet_replay"]["terminal"])
    candidates = report["carrier_candidates"]
    print("candidates:", len(candidates.get("candidates", [])), "unresolved evidence",
          len(candidates.get("unresolved_evidence", [])), candidates.get("refused", ""))
    print("axioms: declarations", report["axioms"]["declarations"], "deviations", len(report["axioms"]["deviations_from_recorded_ceilings"]))
    ok = (not any(r["status"] == "MISMATCH" for r in h) and packet["verification_status"] == "verified"
          and "refused" not in candidates and not report["axioms"]["deviations_from_recorded_ceilings"])
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

```
