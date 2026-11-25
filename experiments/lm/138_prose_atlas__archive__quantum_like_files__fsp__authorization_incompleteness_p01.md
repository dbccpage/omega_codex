# prose bundle for atlas/archive/quantum_like_files/fsp/authorization_incompleteness

Part 1. Unique sources: 34.

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/authorization_incompleteness_dtm1_token_code_update_packet.md`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/authorization_incompleteness_dtm1_token_code_update_packet.md`
- sha256: `796b99650531f96d129b3db8a96e4984aabd03d9d9386e7ad5b86461d06ca7df`
- words: 627

```markdown
> **Recovered file.** Source: `C:\.ana\coda_university\coda_research\authorization_an_incompleteness_theory\_support\authorization_incompleteness_dtm1_token_code_update_packet.md` (external, read-only).
> Recovery date: 2026-10-21. Recovered verbatim; statuses below are the source's, not audited.
> Audit and comparison with this repository: [RECOVERY_NOTES.md](../RECOVERY_NOTES.md).

---

# Authorization Incompleteness: DTM1 token-code update packet

**Date:** 2026-08-20

**Paper target:** *Authorization as an Incompleteness Boundary*, v0.13

**Frozen paper hash:**
`e5433420a3689d06499c155225d903d32cd0e87d8bad1bcd30a949653dd4b800`

**Base revision:** `97e881fab940f9432f2677cb9b278f1b8e041828`

**Raw dialogue:**
`authorization_incompleteness_dtm1_token_code_red_team_dialogue_raw.md`

**Status:** producer-side implementation plan; not an independent review
or authority-bearing receipt.

**AuthorityEffect:** None.

## 1. Accepted corrections

1. Add `formal/direct_turing_machine_token_code_models.lean`, importing
   the existing DTM0 finite-rule machine source.
2. Define an explicit finite token grammar: one halt-state token followed
   by complete five-token frames for state, scanned symbol, next state,
   written symbol, and movement.
3. Define total encoders and partial decoders for symbols, movements,
   rules, and machines. The machine decoder must consume all tokens.
4. Prove the decoder-after-encoder round trip for every DTM0 `Machine`.
5. Include closed empty-header, truncated-frame, and invalid-tag rejection
   fixtures.
6. Add AIT-DTM1 as a narrow syntax predecessor in the proof graph, claim
   ledger, formal binding manifest, source inventory, and prospectus,
   while retaining every AIT-G5b field as open or partial.

## 2. Withdrawn or forbidden claims

- Do not call the finite token code a byte encoding, source-file parser,
  UTF-8 format, or deployed parser.
- Do not claim configuration/input encoding, parser-to-execution
  correspondence, exact trace agreement, or an unbounded evaluator.
- Do not claim universality, Turing completeness, a universal machine,
  a halting result, Rice's theorem, Godel's theorem, an LLM reduction, or
  anything about P versus NP.
- Do not treat deterministic parsing as replay custody, hash binding,
  semantic adequacy, authorization, or terminal-policy selection.
- Do not modify Paper 0.

## 3. Open obligations

1. Encode configurations and inputs through a separately declared grammar.
2. Prove exact bounded execution/trace agreement between parsed code and
   DTM0 operational semantics.
3. Bind an actual source-byte format, parser implementation, evaluator,
   toolchain, and replay command if a byte-level claim is wanted.
4. State and prove or audit a universality theorem for an admitted carrier.
5. Select a nontrivial extensional property, witnesses, decision class,
   and effective reduction for AIT-G5.
6. Model the LLM-only corollary only after the preceding computability
   carrier and reduction are established.

## 4. Lean targets

- `formal/direct_turing_machine_token_code_models.lean`
  - `decodeTapeSymbol_encodeTapeSymbol`
  - `decodeMove_encodeMove`
  - `decodeRules_encodeRules`
  - `decodeMachine_encodeMachine`
  - `empty_machine_code_is_rejected`
  - `truncated_rule_code_is_rejected`
  - `invalid_symbol_tag_is_rejected`
  - `invalid_move_tag_is_rejected`

The target must build through `AuthorizationIncompletenessTheory` and
record exact declaration-level axiom reports. Expected proof ceiling:
no `sorry` or `admit`, a finite token grammar only, and no claim that the
grammar already supplies a byte format or a universal-machine proof.

## 5. Nonclaims to preserve

- Turing's account of effective procedure is not refuted.
- P versus NP is not defined, attacked, or resolved.
- The existing finite DTM0 evaluator remains fuel-bounded.
- An LLM has not been formally reduced to an admitted program carrier.
- Evaluation and authorization need not be physically separate; DTM1 has
  no physical or custodial model at all.
- P0's report-fiber condition, bounded-packet replay assumptions, and
  terminal-policy separation remain independent obligations.

## 6. Implementation order

1. Add the Stage-0 packet and frozen-carrier dialogue.
2. Add the finite token-code Lean module and register it in the named
   Lake target.
3. Build the target, scan for `sorry`/`admit`, and inspect each named
   theorem's axiom report.
4. Add the DTM1 claim, proof-program node, machine-readable dependency,
   candidate-inventory ceiling, formal README, and binding-manifest entry.
5. Update the paper only with the exact finite grammar theorem and its
   unchanged global scope fence.
6. Recompute hashes, run target/replay/candidate tests, lint modified
   documents, and request independent review before any status promotion.

## 7. Findings not carried forward

The packet carries no claim that a finite token grammar is already a
universal or byte-level proposal carrier. It carries no claim about
semantic authorization, independent custody, physical separation, or
the LLM conclusion. Those surfaces remain separately open.

**AuthorityEffect:** None.

```

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/authorization_incompleteness_dtm2_input_execution_red_team_dialogue_raw.md`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/authorization_incompleteness_dtm2_input_execution_red_team_dialogue_raw.md`
- sha256: `da69034cb8815cbc03629a322755b1ff7f35825f586ff3fefedc663082db0236`
- words: 823

```markdown
> **Recovered file.** Source: `C:\.ana\coda_university\coda_research\authorization_an_incompleteness_theory\_support\authorization_incompleteness_dtm2_input_execution_red_team_dialogue_raw.md` (external, read-only).
> Recovery date: 2026-10-21. Recovered verbatim; statuses below are the source's, not audited.
> Audit and comparison with this repository: [RECOVERY_NOTES.md](../RECOVERY_NOTES.md).

---

# Authorization Incompleteness: DTM2 input-execution Stage-0 dialogue

**Date:** 2026-08-21

**Target:** *Authorization as an Incompleteness Boundary*, v0.14

**Target source hash:**
`f9c7d66b7ba173b0924df9b542fa44c1bc8997ae00fe55f2c00da4e659b01f19`

**Base revision:** `bcf932a5a1a636f687cbdd931c46d1084d5c61cb`

**Candidate surface:**
`formal/direct_turing_machine_input_execution_models.lean` (not yet
written)

**Imported seed hashes:**

- `formal/direct_turing_machine_models.lean`
  `0fb0e2bd0688bd926904235e3e666504b82ab45d4a72f7d53e3ddfcec46402c9`
- `formal/direct_turing_machine_token_code_models.lean`
  `6d3aecf402c15951b53eccf49e1609180346bac425496f3cd85264e6ba527153`

**AuthorityEffect:** None.

## Independence and carrier freeze

This is a producer-side Stage-0 scope dialogue, not an independent I3
review receipt. It freezes the v0.14 paper, DTM0, and DTM1 before a
new input-request module, Lake-root change, claim binding, or prose update
is made.

The frozen PO-000 source is not a target of this packet. Its recorded
SHA-256 is
`fb7d2436f1e5da5969c8c4d9b1a143b4a2a0ba8024748568733f4290414d701e`.

## Round 1: What does an input word encode?

**Red DTM2-R1.** DTM0 configurations contain a total tape over all
integers. A finite `List Nat` cannot encode every such tape. Calling a
finite input word a general configuration encoding would erase the
infinite-carrier boundary.

**Blue.** Conceded. DTM2 will encode only an initial finite input word.
Its declared materialization starts in state `0` with head position `0`
and a tape that is blank outside the word's nonnegative positions. It
does not encode arbitrary DTM0 configurations or arbitrary total tapes.

**Green.** Carry forward. Name the carrier *initial input request*, not
configuration code. Reserve arbitrary finite configuration snapshots for a
later lift with its own carrier and loss accounting.

## Round 2: Is the request grammar framed and all-consuming?

**Red DTM2-R2.** Concatenating a machine code and an input code without a
declared boundary creates ambiguous parsing. A decoder that ignores a
suffix could execute something other than the proposal presented.

**Blue.** Conceded. One request will contain a fuel token, a machine-code
length token, the complete DTM1 machine segment, and the whole input-word
suffix. The decoder will reject a missing header, a declared machine length
that overruns the payload, an invalid machine segment, and an invalid input
symbol. It will consume every token in an accepted request.

**Green.** Carry forward. The implementation must prove a decoder-after-
encoder theorem for every declared finite request and include closed
malformed-request fixtures.

## Round 3: What does execution agreement mean here?

**Red DTM2-R3.** If a request contains a machine and input word, then
DTM2 must already encode every DTM0 configuration and every execution
trace; otherwise no execution agreement is possible.

**Blue.** Rebutted. The proposed agreement is narrower: the code-level
evaluator first decodes one declared initial request, materializes its
initial configuration, and calls DTM0's existing fuel-bounded evaluator.
The theorem compares those two results for encoded requests. It neither
serializes intermediate configurations nor proves step-by-step trace
correspondence.

**Green.** Red's necessity claim is false. A result-level agreement for a
declared initial-request boundary is meaningful and can be mechanized
without claiming a general configuration or trace grammar. Carry the
narrow result; do not add a configuration-completeness obligation to this
packet.

## Round 4: Does a finite request make the carrier universal?

**Red DTM2-R4.** A finite machine/input/fuel request can be described as a
program runner. That may be used to imply a universal machine,
Turing-completeness, Rice's theorem, a halting decider, or progress on P
versus NP.

**Blue.** Conceded. DTM2 only parses declared finite requests and invokes
the existing fuel-bounded evaluator. It gives no universal simulation,
unbounded execution, extensional property, nontriviality witnesses, or
effective reduction.

**Green.** Carry forward. The carrier inventory must remain partial and
must not select DTM0/DTM2 as the global-computability carrier.

## Round 5: Does parsed execution authorize or replay a proposal?

**Red DTM2-R5.** A successful parse and a deterministic bounded result
could be called a replayed authorization, especially when the proposal
source supplies both request and evaluator code.

**Blue.** Conceded. The result is only `Option StepResult` under declared
Lean definitions. It has no source-byte format, hash binding, custody,
independent trust root, semantic contract, or terminal-policy selection.
PO-000, AIT-G3, AIT-G4, and AIT-G5c remain separate boundaries.

**Green.** Carry forward. No DTM2 prose may call the parser or evaluator
an authority, a replay receipt, or a terminalizer.

## Findings carried into the update packet

<!-- markdownlint-disable MD013 -->
| Finding | Required disposition |
| --- | --- |
| DTM2-R1 | Encode only finite initial input words; record the total-tape and arbitrary-configuration limits. |
| DTM2-R2 | Use an explicit length-delimited request grammar, all-consuming decoder, round trip, and malformed fixtures. |
| DTM2-R4 | Preserve the open universality, extensionality, nontriviality, and reduction fields. |
| DTM2-R5 | Preserve the P0, replay, custody, policy, and authorization nonclaims. |
<!-- markdownlint-enable MD013 -->

## Findings not carried forward

DTM2-R3's claim that no result-level execution agreement is possible
without a general configuration/trace grammar is not carried forward.
The rejected claim would impose a stronger carrier than the proposed
initial-request theorem needs. Its rejected status does not close the
separate later configuration-snapshot and trace-agreement obligations.

**Concession rate:** four carried Red findings out of five opened
findings (`0.8`); DTM2-R3 was rebutted and rejected by Green.

**AuthorityEffect:** None.

```

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/authorization_incompleteness_dtm2_input_execution_update_packet.md`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/authorization_incompleteness_dtm2_input_execution_update_packet.md`
- sha256: `4d392e64655a31fae0ff0602d9a7768b3ef21b02a869f12bd772f8cabd41c4cc`
- words: 683

```markdown
> **Recovered file.** Source: `C:\.ana\coda_university\coda_research\authorization_an_incompleteness_theory\_support\authorization_incompleteness_dtm2_input_execution_update_packet.md` (external, read-only).
> Recovery date: 2026-10-21. Recovered verbatim; statuses below are the source's, not audited.
> Audit and comparison with this repository: [RECOVERY_NOTES.md](../RECOVERY_NOTES.md).

---

# Authorization Incompleteness: DTM2 input-execution update packet

**Date:** 2026-08-21

**Paper target:** *Authorization as an Incompleteness Boundary*, v0.14

**Frozen paper hash:**
`f9c7d66b7ba173b0924df9b542fa44c1bc8997ae00fe55f2c00da4e659b01f19`

**Base revision:** `bcf932a5a1a636f687cbdd931c46d1084d5c61cb`

**Raw dialogue:**
`authorization_incompleteness_dtm2_input_execution_red_team_dialogue_raw.md`

**Status:** producer-side implementation plan; not an independent review
or authority-bearing receipt.

**AuthorityEffect:** None.

## 1. Accepted corrections

1. Add `formal/direct_turing_machine_input_execution_models.lean`,
   importing DTM0 and DTM1.
2. Define a finite initial-input word, its total-tape materialization, and
   an initial configuration fixed at state `0` and head position `0`.
3. Define one finite request grammar containing fuel, a declared DTM1
   machine-code length, one complete machine-code segment, and a complete
   input-word suffix.
4. Define a total encoder and partial all-consuming decoder for the
   request. Reject missing headers, length overruns, invalid machine
   segments, and invalid input-symbol tags.
5. Define a code-level bounded evaluator only by decoding a request and
   invoking DTM0's existing `execute` on its declared initial input.
6. Prove request decoder-after-encoder recovery and the named
   result-level invariant: encoded requests execute to the same
   `StepResult` as DTM0's declared fuel-bounded evaluator.
7. Add AIT-DTM2 as a narrow predecessor in the proof graph, claim ledger,
   carrier inventory, formal binding manifest, and prospectus. Keep
   AIT-G5b open and partial.

## 2. Withdrawn or forbidden claims

- Do not call an initial input word an encoding of every DTM0
  configuration or total tape.
- Do not claim intermediate configuration serialization, step-by-step
  trace agreement, source bytes, UTF-8, a deployed parser, or a runtime
  evaluator.
- Do not claim universality, Turing completeness, a universal machine,
  a halting result, Rice's theorem, Godel's theorem, an LLM reduction, or
  anything about P versus NP.
- Do not treat a successful parse or a returned `StepResult` as replay
  custody, hash binding, semantic adequacy, authorization, or terminal
  policy selection.
- Do not modify Paper 0.

## 3. Open obligations

1. Define a separately typed finite configuration-snapshot grammar.
2. Prove step-by-step bounded trace agreement after that grammar exists.
3. Bind actual source bytes, parser implementation, evaluator, toolchain,
   and replay command before asserting byte-level replay.
4. State and prove or audit a universality theorem for an admitted carrier.
5. Select a nontrivial extensional property, positive/negative witnesses,
   decision class, and effective reduction for AIT-G5.
6. Model the LLM-only corollary only after the preceding computability
   carrier and reduction are established.

## 4. Lean targets

- `formal/direct_turing_machine_input_execution_models.lean`
  - `decodeInputWord_encodeInputWord`
  - `decodeRunRequest_encodeRunRequest`
  - `executeRunRequestCode_encodeRunRequest`
  - `missing_request_header_is_rejected`
  - `machine_length_overrun_is_rejected`
  - `invalid_input_symbol_is_rejected`
  - `invalid_machine_segment_is_rejected`

The target must build through `AuthorizationIncompletenessTheory` and
record declaration-level axiom reports. Expected proof ceiling: no
`sorry` or `admit`, a finite initial-input request grammar only, and no
claim that it supplies a general configuration/trace or universal-machine
proof.

## 5. Nonclaims to preserve

- Turing's account of effective procedure is not refuted.
- P versus NP is not defined, attacked, or resolved.
- The existing DTM0 evaluator remains fuel-bounded.
- DTM2 has no general configuration or trace serialization theorem.
- An LLM has not been formally reduced to an admitted program carrier.
- Evaluation and authorization need not be physically separate; DTM2 has
  no physical or custodial model at all.
- P0's report-fiber condition, bounded-packet replay assumptions, and
  terminal-policy separation remain independent obligations.

## 6. Implementation order

1. Add this Stage-0 packet and frozen-carrier dialogue.
2. Add the DTM2 finite input-request Lean module and register it in the
   named Lake target.
3. Build the target, scan for `sorry`/`admit`, inspect every named
   theorem's axiom report, and kill each required fixture by mutation.
4. Add the DTM2 claim, proof-program node, machine-readable dependency,
   candidate-inventory ceiling, formal README, and binding-manifest entry.
5. Update the paper only with the exact finite request theorem and its
   unchanged global scope fence.
6. Recompute hashes, run target/replay/candidate tests, lint modified
   documents, and request independent review before status promotion.

## 7. Findings not carried forward

The packet does not require a general configuration grammar or
step-by-step trace agreement as a precondition for the DTM2 result-level
invariant. Those are later obligations, not completed work. It carries no
claim about semantic authorization, independent custody, physical
separation, or the LLM conclusion.

**AuthorityEffect:** None.

```

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/authorization_incompleteness_g5c_terminalization_update_packet.md`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/authorization_incompleteness_g5c_terminalization_update_packet.md`
- sha256: `9ae39a4781904d22596c7b649509fd34ac1ebee4709748180105049753445b2e`
- words: 580

```markdown
> **Recovered file.** Source: `C:\.ana\coda_university\coda_research\authorization_an_incompleteness_theory\_support\authorization_incompleteness_g5c_terminalization_update_packet.md` (external, read-only).
> Recovery date: 2026-10-21. Recovered verbatim; statuses below are the source's, not audited.
> Audit and comparison with this repository: [RECOVERY_NOTES.md](../RECOVERY_NOTES.md).

---

# Authorization Incompleteness: G5c terminalization update packet

**Date:** 2026-08-20

**Paper target:** *Authorization as an Incompleteness Boundary*, v0.12

**Frozen paper hash:**
`6bb59856f0eb105d735c3dae5ab852da47a82ee9df760b552874ecdb3565f242`

**Base revision:** `134b362c8d94e92a5f9b6f0eb0fe134462f89658`

**Raw dialogue:**
`authorization_incompleteness_g5c_terminalization_red_team_dialogue_raw.md`

**Status:** producer-side implementation plan; not an independent review
or authority-bearing receipt.

**AuthorityEffect:** None.

## 1. Accepted corrections

1. Add one abstract terminalization module that imports the existing
   class-relative no-decider interface.
2. Define an `authorized` Boolean extraction, acceptance soundness,
   acceptance completeness, rejection soundness, and terminal closure as
   separate predicates.
3. Prove that an allowed acceptance bit is a total decider when its
   terminalizer is sound and complete for acceptance.
4. Prove that a two-sided sound terminalizer with no `open` result
   yields the missing acceptance-completeness condition, and hence
   contradicts the declared no-decider premise.
5. Include a finite Boolean closed-terminal fixture, showing that the
   result does not forbid bounded decidable authorization.
6. Add AIT-G5c to the paper, standalone ledger, formal binding manifest,
   and proof graph without changing Paper 0 or promoting AIT-G5/G7.

## 2. Withdrawn or forbidden claims

- Do not claim that all terminalizers must return `open`.
- Do not claim physical, organizational, or custody externality from
  this abstract theorem.
- Do not call the module Rice's theorem, Goedel's theorem, or an LLM
  theorem.
- Do not treat `NoTotalDecider` as a proof about every Boolean function.
- Do not claim that a bounded decidable checker cannot authorize a
  declared finite contract.
- Do not change Paper 0.

## 3. Open obligations

1. Select and admit an actual universal program carrier (AIT-G5b).
2. Define a nontrivial extensional semantic property and source
   no-decider theorem for that carrier (AIT-G5).
3. Prove that a concrete terminalizer's acceptance bit belongs to the
   carrier's allowed computable class.
4. Model an LLM execution and its tool/evidence boundary (AIT-G7).
5. Establish independent custody, evaluator correspondence, and
   deployment protocol claims separately from this theorem.

## 4. Lean targets

- `formal/terminal_authorization_boundary_models.lean`
  - `acceptance_bit_decides_of_sound_complete`
  - `no_total_decider_blocks_sound_complete_authorization`
  - `closed_two_sided_terminalization_is_acceptance_complete`
  - `no_total_decider_blocks_closed_two_sided_terminalization`
  - `finite_closed_terminalizer_remains_possible`

The target must build through `AuthorizationIncompletenessTheory` and
record its exact theorem/axiom ceiling. The expected ceiling is no
`sorry` or `admit` marker. Its main result remains abstract and
conditional on an explicit `NoTotalDecider` premise and allowed-class
membership for the extracted Boolean bit.

## 5. Nonclaims to preserve

- Turing's account of effective procedure is not refuted.
- P versus NP is not defined, attacked, or resolved.
- An LLM has not been formally reduced to the selected carrier.
- Evaluation and authorization need not be physically separate; the
  question is whether the operative contract/evidence boundary is fixed
  outside proposal-controlled bytes.
- The bounded packet remains a local replay result under named
  assumptions, not a custody or semantic-authority proof.

## 6. Implementation order

1. Add the terminalization source and register it in the named target.
2. Build the target and inspect declaration-level axiom reports.
3. Add a claim-ledger row and proof-graph node with the exact conditional
   ceiling.
4. Update the prospectus and formal binding manifest with the finite
   counterexample and remaining global obligations.
5. Recompute hashes, run replay and candidate tests, scan for
   `sorry`/`admit`, and lint modified documents.
6. Request independent review before publication or status promotion.

## 7. Findings not carried forward

The packet carries no claim that physical externality is necessary. It
also carries no conclusion about universal programs, global semantic
authorization, LLMs, or self-soundness. Those require their own
admission and proof obligations.

**AuthorityEffect:** None.

```

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/authorization_incompleteness_theory.md`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/authorization_incompleteness_theory.md`
- sha256: `71cd507642cce8ef451189097acd333162642eeb85345ffa304bff305a620697`
- words: 5414

```markdown
> **Recovered file.** Source: `C:\.ana\coda_university\coda_research\authorization_an_incompleteness_theory\authorization_incompleteness_theory.md` (external, read-only).
> Recovery date: 2026-10-21. Recovered verbatim; statuses below are the source's, not audited.
> Audit and comparison with this repository: [RECOVERY_NOTES.md](RECOVERY_NOTES.md).

---

# Authorization as an Incompleteness Boundary

**Subtitle:** A Primitive Difference research prospectus for total
semantic finality.

**AuthorityEffect:** None.

## Paper metadata

| Field | Value |
| --- | --- |
| Author | Jeremy H. Carroll |
| Date | 2026-08-21 |
| Version | v0.14 working research paper |
| Status | Prospectus with finite rooted Lean results; global theorem open |
| Document class | Chapter / stem research paper |
| Authority effect | None |

## Omega Engine Primitives

<!-- markdownlint-disable MD013 -->
| Slot | Binding in this paper |
| --- | --- |
| Primitive Differences | J011 `PrimitiveDifference P`: declared `delta`, `Zero`, and zero laws. It does not produce a validity predicate. |
| Carriers / Structure | `P : PrimitiveDifference α β`; proposal carrier `α`; canonical quotient report `pdProj P`; supplied `valid : α -> Bool`. |
| Cochain complex | N/A at AIT-PD1. No `C0`, `C1`, `C2`, or cohomological differential is asserted. |
| Coboundary maps | N/A at AIT-PD1. |
| ZeroRel | `ZeroRel P x y := P.Zero (P.δ x y)`; the current J011 candidate proves it is the canonical quotient fiber relation. |
| Licensed repairs / operator family | Canonical quotient construction only. Semantic contract, evaluator, replay, and terminal policy remain added inputs or OPEN. |
| Quotient / Q1 | `ResidualQuotient (pdSetoid P)`, a setoid quotient. It is not a cohomological `Q1` claim. |
| Residuals | `Phi1` and `Gamma2`: N/A. The live residual is a split `ZeroRel` class for supplied validity. |
| Witnesses | `lake build AuthorizationIncompletenessTheory`; theorem-level `#print axioms`; bounded packet replay; unchanged PO-000 source comparison. |
| Observers / profiles | Declared report map `pdProj P`; no physical or cosmic observer is introduced. |
| Anomalons | N/A. |
| CompletionLaw | OPEN. AIT-G5 and AIT-G6 must state their own computability and metatheory hypotheses. |
| Terminal / route | `OpenObstruction` plus `LeanObligation` for the global and policy lifts. |
| AuthorityEffect | None. |
<!-- markdownlint-enable MD013 -->

## Draft status

This is not the final paper and does not claim that the global LLM
conclusion has been derived from Primitive Difference. It is a research
prospectus with finite rooted Lean results. Its job is to name the exact
series of derivations needed to turn the desired conclusion into a
connected proof rather than a slogan.

The proposed series starts from the present Primitive Difference trunk:
two unequal marks, a derived quotient map, and the fact that looks,
reports, sections, dynamics, and host structures are additions. It then
introduces proposal, evidence, replay, authorization, computability, and
self-soundness one at a time. See `seal_derivation_series.md`.

## Abstract

An LLM can generate a proposal, explain it, simulate a check, and
emit a confident verdict. None of those acts by themselves make the
verdict globally final. This paper isolates the exact reason.

Let a proposal have a semantic validity predicate, let a report be the
information shown to an authorizer, and let the authorizer decide only
from that report. If two proposals have the same report but different
validity, no such authorizer can be both sound and complete. The result
is a small factorization theorem, formalized in Lean here. It applies to
an LLM's self-report, a test log, a hash-only receipt, or any other
compressed evidence interface.

The prospectus then couples the finite theorem to two standard global
limits. Rice's theorem blocks a total computable sound-and-complete
decider for a nontrivial semantic property of arbitrary Turing-complete
programs. Goedel-style second-incompleteness limits block a sufficiently
strong, consistent formal theory from closing even its own consistency
question from inside the same theory. Once their model bindings are
formalized, they yield a precise conclusion: an LLM, considered only as
a computable proposal source, cannot provide total semantic
authorization for arbitrary proposals. It may participate in bounded
authorization, but the resulting assurance is conditional on an
independently fixed specification, checker, replay environment, and
trust base.

This is not an argument against proof-carrying code, formal proof
checking, or automation. Those are the constructive local case. The
boundary is between a check under a declared contract and an assertion
that the same proposal source has supplied global certainty of that
contract, checker, and semantic interpretation.

## Why this matters

The distinction is operational. A team can put a generator, proof
checker, and policy engine on the same machine and still have a genuine
local boundary if the proposal cannot rewrite the contract, parser,
checker, evidence binding, or policy after the fact. Conversely, moving
an unchecked generator to a different server does not create a boundary.

This gives the LLM business a usable design rule rather than an
anti-automation slogan: automate proposal and bounded checking freely,
but name the contract, report adequacy, replay root, and terminal scope.
Outside that named boundary, return `open` instead of upgrading a fluent
or halted output to total semantic certainty.

## 1. Primitive Difference is the starting interface

The proposed route does not begin by declaring an LLM, a Turing machine,
or a verification protocol. It begins with the smallest live trunk that
has already been made explicit: a carrier with two unequal marks and a
Primitive Difference whose zero relation yields a quotient map.

The J011 support spine is important precisely for what it does not add.
It derives a quotient once the stated relation laws are available, but
does not derive an arbitrary look, a report, a section, a dynamic, a
graph, a norm, a Hilbert host, or an authorization predicate. These are
later imports. The proposed first new derivation must make the same
discipline apply to a proposal contract:

``​`text
primitive difference
  -> presentation / quotient
  -> declared report
  -> independently interpreted validity predicate
  -> evaluation and replay
  -> terminal authorization
``​`

The critical point is not that raw marks contain authorization. They do
not. The point is that every lift which purports to add a validity test,
report, or terminal act must state its carrier, new structure, and
invariant. This prevents a semantic predicate from entering as an
unpriced conclusion.

### 1.1 The P0 descent discipline

PO-000 is the fixed formal anchor for the next lift. Let `p : X -> M`
be a declared report or projection. For each later operation, ask a
separate descent question:

``​`text
evaluation E descends through p
  exactly when p(x) = p(y) implies E(x) = E(y).

authorization A descends through p
  exactly when p(x) = p(y) implies A(x) = A(y).
``​`

If the authorization predicate splits a `p`-fiber, P0's factorization
obstruction says that no function of `p(x)` alone can recover it. A
proposal may still be generated on `X`; it does not become a
report-level authorized result until its required predicate descends.

This makes the intended route concrete. The series must not push
proposal, evaluation, or authorization through a projection merely by
renaming them. At each stage it must either prove descent, declare an
enriched report, attach extra evidence, or retain an open residual.
P0 itself stays unchanged.

The first connected formal bridge now instantiates this question on the
current J011 candidate quotient. For `P : PrimitiveDifference α β`, J011
supplies `pdProj P : α -> ResidualQuotient (pdSetoid P)` and proves
that its fibers are exactly `ZeroRel P`. The new theorem
`pd_quotient_split_blocks_report_only_authorization` says: if a supplied
`valid : α -> Bool` splits one such `ZeroRel` class, no decision on
`pdProj P` alone is totally correct. This is a statement-level
specialization of P0, not an import or alteration of the P0 source.

## 2. The question and the answer

The question is:

> Is evaluation and authorization always required to be external to a
> proposal source if replayability and local and global certainty are
> wanted?

The prospective theorem answers yes, if “external” means external to the
information and trust that the proposal source controls. It answers no,
if it merely means a physically separate machine, model, company, or
human.

A proof checker can run in the same process as a proposal generator. A
certificate can be checked on the same computer that produced it. That
does not make the result self-authorizing, because the accepted syntax,
the checker, its semantics, and the replay root are additional fixed
objects. They form a logical boundary outside the submitted proposal.

Conversely, moving the same unchecked code to another server does not
create externality. It is still source-controlled if the proposal can
choose its checker, its schema, its evidence interpretation, or the
meaning of “pass.” The required boundary is therefore logical and
causal, not merely organizational.

There is now a finite Lean countermodel to both physical-placement
mistakes. `coLocatedComplete` puts proposal source and evaluator at the
same `Unit` site and authorizes a complete Boolean report. Conversely,
`separatedCollapsed` places them at different Boolean site labels yet
cannot authorize because its report erases the validity bit. The theorem
`physical_separation_neither_needed_nor_sufficient_for_toy_authorization`
does not certify any real deployment's security; it establishes exactly
that site distinction alone is neither the necessary nor sufficient
condition in this model.

The answer separates three levels.

<!-- markdownlint-disable MD013 -->
| Level | What can be certain | Necessary boundary |
| --- | --- | --- |
| Local replay | A named artifact reproduces a named finite check under a fixed environment | Frozen input, parser/schema, checker, and replay command |
| Contract authorization | A proposal satisfies a declared decidable contract | A trusted checker and a policy that says what the check licenses |
| Global semantic authorization | An arbitrary proposal is correct in every intended semantic sense | Impossible for a total computable decider over a Turing-complete proposal class; any real system must narrow the class, return unknown, or import an oracle/trust base |
<!-- markdownlint-enable MD013 -->

“Total certainty” means both soundness and completeness over the stated
domain. It does not mean a high confidence score, a test pass, a model
agreement rate, or an authenticated log.

## 3. The Authorization Incompleteness Theorem

The theorem has a finite core and two global lifts.

### 3.1 Finite information form

Let `X` be proposals, `R` reports, `rho : X -> R` a report function,
and `V : X -> Bool` the validity predicate relevant to a stated
contract. A report-only authorizer is a function `A : R -> Bool`.

It is totally correct when

``​`text
for every x in X, A(rho(x)) = V(x).
``​`

**Theorem AIT-1 (report-factorization impossibility).** If there are
`x` and `y` such that `rho(x) = rho(y)` while `V(x) != V(y)`, then no
report-only authorizer is totally correct.

The proof is one equality chain. If `A(rho(x)) = V(x)` and
`A(rho(y)) = V(y)`, equal reports force equal decisions and hence equal
validities, contradicting the split fiber. The Lean theorem is
`split_fiber_blocks_total_authorization` in
`formal/authorization_incompleteness_core.lean`.

The theorem does not assume an LLM, deceit, bad faith, or limited
computation. It is an information boundary. A proposal can be
mathematically correct and still not be certifiable from a report that
forgets a fact on which the contract depends.

### 3.1.1 Primitive Difference quotient specialization

The generic theorem is now connected to the current J011 candidate
Primitive Difference trunk rather than only to a Boolean analogue. Given
the J011 quotient report `pdProj P`, the bridge proves both directions at
the appropriate ceiling:

``​`text
valid splits a ZeroRel P class
  -> no total decision factors through pdProj P.

valid is constant on every ZeroRel P class
  -> a well-defined quotient decision exists.
``​`

The second line has the constancy condition as an explicit hypothesis.
Primitive Difference does not manufacture it. The quotient theorem uses
the J011 setoid quotient and therefore its negative direction depends on
Lean's `propext` and `Quot.sound`; the positive quotient-lift theorem is
axiom-free. The exact source is
`formal/primitive_difference_p0_bridge.lean`, rooted by
`AuthorizationIncompletenessTheory`.

### 3.2 Self-attestation as a special case

The formal file instantiates AIT-1 with a packet whose semantic bit is
validity and whose self-receipt is the unique `Unit` value. The receipt
has the same value for a valid and an invalid packet, so no function of
that receipt decides validity. It also supplies a positive witness: a
report that retains the semantic bit can decide this deliberately tiny
contract.

This positive witness matters. The theorem is not “nothing can be
authorized.” It is “an authorizer needs evidence adequate to the claim.”
The adequacy condition is exactly that validity be constant on report
fibers.

### 3.3 Global semantic form

For a Turing-complete proposal language, let `V` be a nontrivial
extensional semantic property of the program denoted by a proposal.
For example, `V` might mean that the program never reaches a forbidden
state, terminates on every input, or implements a supplied mathematical
specification.

The word “arbitrary” cannot be supplied by rhetoric. Before this paper
uses the global theorem as an in-tree result, AIT-G5b requires a frozen
carrier record: program and input encodings, execution semantics,
universality, observational equivalence, nontrivial witnesses, a
reduction plan, the report/policy split, and replay closure. The finite
tape models, PO-022, PO-023, and an isolated no-literature derivation
run are candidate sources for such a record; none is already a
Turing-complete proposal class. The live requirements are in
[computability_lift_admission.md](computability_lift_admission.md).

**Theorem AIT-5 (global authorization incompleteness, target).** No
total computable procedure `A` is both sound and complete for `V` over
all proposals in that language.

This is a direct application of Rice's theorem once the proposal
language, extensional semantics, and nontriviality witnesses are fixed.
The paper treats the statement as a standard external theorem until the
planned in-tree reduction has been formalized. Its precise scope is
important: it concerns arbitrary programs and nontrivial semantic
properties. It does not prohibit a proof checker from deciding whether
a finite proof object satisfies a fixed proof calculus.

The current Lean target now proves the neutral transport step that a
Rice-style argument needs. Given a source predicate with no total decider
in a declared decision class, a validity-preserving reduction into
proposals, and closure of the proposal decision class under
precomposition with that reduction,
`no_source_decider_blocks_total_authorizer` transfers the no-decider
boundary to proposal validity. Its `allowedHard` and `allowedProposal`
parameters are intentional: the theorem does not call arbitrary Boolean
functions “computable.” A future Rice lift must instantiate them with a
real program representation, a total-computability class, a source
undecidability theorem, and an actual reduction.

### 3.3.1 Terminalization consequence (AIT-G5c)

The next abstract bridge states what a declared class-relative
no-decider boundary means for a terminal policy. If an allowed
`authorized` bit is acceptance-sound and acceptance-complete for the
validity predicate, that bit itself is a total Boolean decider. Thus it
contradicts a supplied `NoTotalDecider` premise for the declared decision
class. If a terminalizer is additionally rejection-sound and never
returns `unresolved`, it is acceptance-complete and reaches the same
contradiction.

This is conditional, not a universal mandate to leave every result open.
`formal/terminal_authorization_boundary_models.lean` also gives a finite
Boolean contract with a closed, two-sided sound terminalizer. Under the
named no-decider and allowed-membership premises, the remaining sound
routes are an unresolved case or the abandonment of at least one of the
two semantic soundness conditions. The module does not prove Rice's
theorem, model an LLM, establish physical separation or custody, or
identify an actual program class; AIT-G5b, AIT-G5, and AIT-G7 remain open.

### 3.4 Internal closure form

Suppose a formal system `T` is recursively axiomatized, consistent,
sufficiently expressive for arithmetic, and its internal provability
predicate satisfies the required derivability conditions.

**Theorem AIT-6 (self-soundness boundary, target).** `T` cannot establish
its own consistency from within `T` under the preceding hypotheses.

This is the second-incompleteness lift. It is weaker than global semantic
soundness, so it cannot by itself prove every claim sometimes made about
AI systems. Its role is narrower and stronger: even a formal system that
checks many individual proofs does not close the metatheoretic question
of whether its own global proof discipline is sound. A meta-theory can
establish a relative result, but it becomes the next trust boundary.

### 3.5 Turing is not wrong: computation is not authorization

The program does not seek a computation that exceeds Turing computation.
The criticism is directed instead at an interpretation that silently
treats an operational computation trace as a completed authorization.
Turing-machine formalisms give a standard account of effective
algorithmic procedure. What that form does not by itself describe is the
full authorization relation:

``​`text
proposal bytes + parser + intended semantics + contract
  + checker + replay environment + terminal policy.
``​`

A Turing machine can calculate any of these components once they are
given as inputs. It does not select the intended semantics, establish
that a report preserved every contract-relevant distinction, or confer a
policy effect merely by halting. Those are not failures of the model of
computation; they are additional structures and trust relations that a
model of computation presupposes when it is used as an authorizer.

The controlled derivation branch makes this visible without attacking
the computation model. Its vocabulary is deliberately narrow:

<!-- markdownlint-disable MD013 -->
| Turing-style operational item | Role in this paper | Further structure still required |
| --- | --- | --- |
| Tape/configuration | A presentation or proposal state | Intended semantic interpretation |
| Declared blank/marked cell | A syntactic distinction | A claim about meta-level absence |
| Head/read rule | A syntactic selection | Evaluation of what the symbol means |
| Transition and advance/stay outcome | A declared state update | Proof that a supplied contract is preserved |
| Halt condition | Declared execution terminality | Authorization or policy effect |
| Output decoder | Semantic adapter | A proof that the adapter is adequate |
| Terminal policy | Licensing rule | A named owner, scope, and trust base |
<!-- markdownlint-enable MD013 -->

### 3.5.1 A tape boundary has more than one typed role

The phrase “the reader evaluates the tape” hides several distinct maps.
The current finite control model makes them explicit:

``​`text
TapeCell        = blank | marked
ReadControl     = read | unread
ReadReport      = unread | observed TapeCell
SemanticAdapter = TapeCell -> Bool
TerminalPolicy  = ControlOutcome -> Bool
``​`

`blank` and `marked` are declared alphabet members in this model.
`unread` is instead a control/report constructor: it says that the
observer did not expose a cell. A genuine meta-level absence needs a
separate encoding such as `Option TapeCell`; it must not be silently
identified with the declared blank symbol. Once either distinction is
encoded it is, of course, part of the formal presentation, but the two
types play different roles.

A read rule selects a declared mark. It becomes an evaluator only after
a semantic adapter, a contract predicate, and an evidence procedure are
specified. It becomes an authorizer only after a terminal policy binds a
successful check to a scope. The axiom-free finite theorems
`same_read_token_allows_distinct_semantic_adapters` and
`unread_report_blocks_content_decider` exhibit those two boundaries:
the same blank token admits distinct supplied interpretations, and an
`unread` report cannot decide a contract that distinguishes the hidden
cell. They are countermodels about this tiny carrier, not a theorem that
standard Turing machines lack semantics.

The word `stay` in the controlled branch is an explicitly declared
transition variant, not a claim about which instruction set is primitive
in every historical Turing-machine formalism. Equally, `blank` is a
declared tape symbol; a meta-level absent value must be modeled
explicitly rather than smuggled into the tape alphabet.

The finite model in
`formal/tape_control_authorization_models.lean` already gives the small
negative control: two presentations share the same `halt` report while a
supplied content contract distinguishes them, and two terminal policies
give that same report opposite effects. The next experiments are listed
in `controlled_turing_derivation_series.md`. They must prove their
invariants and countermodels; a narrative that a tape "understands" a
symbol is not evidence.

The next finite lift now does exactly that for one declared transition
table. `formal/tape_transition_invariant_models.lean` enumerates four
configurations, realizes `advance`, `stay`, and `halt`, and proves that
its `cleanTerminalContract` is preserved. The same table has the named
`runningMarked` countertrace for its separately supplied
`markedCellContract`; moreover, two configurations with the same `stay`
report still split that contract. Thus a transition can preserve one
specified invariant and violate another. The table does not choose the
semantic contract, and its finite proof is not a claim about arbitrary
Turing machines.

AIT-DTM0 is the next, still bounded, operational refinement. Its direct
finite-rule model has a total mathematical tape, left-biased rule lookup,
a fuel-bounded evaluator, and distinct halted, stuck, and
fuel-exhausted results. It proves that a declared halt is exactly the
designated control state, while the same halt result can receive
different supplied terminal policies. The generic terminal statements
and closed stuck/fuel fixtures depend on propext; blank/absence and
closed write/reaches-halt fixtures have no axiom dependencies. This is a
direct syntax-and-execution seed, not a byte encoding, universal-machine
theorem, Rice reduction, or a claim about P versus NP.

AIT-DTM1 adds one narrow syntax lift to that direct seed. A finite machine
is represented by one halt-state token followed by complete five-token rule
frames. The parser consumes the entire `List Nat` code, rejects an empty
header, a truncated frame, an invalid symbol tag, and an invalid movement
tag, and satisfies
`decodeMachine (encodeMachine machine) = some machine`. The two tag
round-trip theorems print no axioms; the rule-list and machine round trips
plus the malformed-code fixtures print `propext`. This is neither source
bytes nor an input/configuration encoding, parser-to-execution agreement,
universal-machine theorem, Rice reduction, or authorization result.

P versus NP is a separate resource-bounded question. A fixed
polynomial-time verifier can authorize the verifier's stated relation
for a supplied finite witness; it does not thereby find a witness, decide
the intended natural-language specification, or establish that every
NP relation has a polynomial-time decision procedure. SEAL-TC-05 is
therefore a controlled certificate-verification lift with a P0 adequacy
audit, not a P versus NP attack. Any later complexity result would need
a fixed uniform encoding, machine/cost model, reduction, and exact
quantifier scope before it receives an AIT claim ID.

The Rice lift sharpens this distinction. It says that even after those
relations are represented as program semantics, there is no total
computable sound-and-complete authorizer for arbitrary programs and a
nontrivial extensional property. The desired theorem is therefore an
incompleteness theory of authorization around computation, not a claim
that Turing machines compute incorrectly.

### 3.5.2 A bounded executable adequacy packet

The next finite packet makes the P0 condition executable without
pretending it solves the global question. Its proposal is the exact
four-configuration transition table. Its contract separately names the
clean-terminal and marked-cell predicates. Its evaluator recomputes the
transition facts rather than reading the proposal's own pass Boolean.
The manifest binds the proposal, contract, terminal policy, evaluator,
entrypoint, Lean model, its direct formal dependency, and Lean toolchain
with SHA-256 digests.

The bounded result has both a positive and a negative side. The Lean
theorem full_configuration_report_adequate_for_marked_cell_contract
establishes adequacy for the full configuration report. The theorem
control_report_not_adequate_for_marked_cell_contract exhibits a
same-stay report fiber on which the marked-cell contract differs. The
PowerShell evaluator returns open_due_to_inadequate_report for that
control-only route. Its terminal policy remains open even after a
successful local replay.

This is a concrete answer to a narrower engineering question: how can a
system avoid upgrading an inadequate report into a final decision? It
does not make SHA-256 collision resistance, evaluator-to-Lean
correspondence, runtime integrity, or custody true by declaration. The
manifest itself must be fixed outside proposal-controlled bytes; a
co-located working tree does not establish independent custody.

## 4. Consequence for LLM systems

An ordinary deployed LLM inference run is a computable proposal source:
given model weights, an input, a sampler seed or distribution, tool
responses, and a finite execution budget, it emits finite text or a
finite tool trace. If the system itself produces the final decision
without an independently fixed semantic checker, it falls under one of
two cases.

1. Its decision reads only a source-controlled report. AIT-1 applies
   whenever the report omits a contract-relevant distinction.
2. It claims to settle arbitrary executable proposals. AIT-5 applies
   once the proposal class is Turing complete and the claim is a
   nontrivial semantic property.

Randomness does not create an exception to a certainty claim. If
certainty means correctness on every permitted run, fix a random seed
and the alleged guarantee becomes a deterministic one. If a probability
qualification remains, the claim is no longer total certainty.

External tools also do not evade the theorem. They can make a system
more capable and can support a real bounded authorization. But a tool
whose answer is required for the decision belongs to the authorization
boundary; the LLM is no longer the sole source of assurance.

The resulting business conclusion is the target conclusion:

> No LLM alone can supply globally total semantic authorization for an
> arbitrary proposal class. A system may issue a bounded authorization
> only relative to an externally fixed contract and trusted replay
> boundary, or it must emit `unknown` / `open` outside that boundary.

This is stronger than “LLMs sometimes hallucinate” and narrower than
“LLMs can never establish anything.” It applies equally to a human,
compiler, theorem prover, or workflow engine asked to serve as a total
semantic authorizer of arbitrary programs.

### 4.1 The Chinese Room as a bounded illustration

Searle's Chinese Room is useful here as an illustration of a different
question, not as a premise about consciousness. A system can return
symbols that are acceptable to an external reader without its output
alone demonstrating which semantic interpretation, evaluation path, or
authorization rule made the answer reliable. That is structurally close
to the present concern: surface linguistic fit does not bind a claim to
an adequate semantic contract.

The analogy must stop there. The Chinese Room argument concerns
intentionality; this paper concerns sound-and-complete authorization.
It does not infer that LLM output is random, that a linguistic system
lacks understanding, or that a symbol-matching system cannot pass a
real external check. It only says that an output string, considered by
itself, underdetermines the route from proposal to licensed conclusion.

For an LLM, the “monkeys happened to type Shakespeare” intuition is a
useful negative control: an externally recognizable output can exist
without the output itself carrying a proof of its production history or
semantic adequacy. A replayable authorization must bind that history and
adequacy through a declared checker; otherwise several incompatible
histories remain consistent with the same string.

## 5. A constructive architecture

The theorem tells us what an honest authorization path must expose.

``​`text
proposal source
    -> immutable proposal bytes
    -> independent parser and contract selector
    -> replay checker / proof kernel
    -> evidence receipt bound to inputs and toolchain
    -> terminal policy owner
    -> scoped authorization or open result
``​`

“Independent” here has concrete tests.

- The proposal cannot select a parser that changes the meaning of its
  own bytes.
- The proposal cannot substitute the checker or schema after the policy
  has bound it.
- A replay receipt binds artifact bytes, checker version, command,
  declared assumptions, and outcome.
- The terminal policy states whether a passing local check licenses a
  deployment, publication, payment, or merely a narrower next step.
- The trust base is named rather than silently absorbed into a model
  confidence score.

The present finite rooted model makes a small structural instance of
this boundary executable. It supplies a `TrustRoot` separately from a
`Submission`, issues a receipt only from the rooted verification result,
and replays only when the observed submission matches the receipt's
bound submission. In that model, a source-supplied `selfPass` field, a
checker substitution, a schema or contract-version substitution, and a
post-receipt payload substitution are rejected. It also proves that a
terminal policy is not selected by verification. The equality is
structural equality, not a cryptographic digest; this is deliberately
not a claim about collision resistance, verifier soundness, custody, or
deployment security.

The adjacent bounded packet is a separate, stronger engineering
exemplar. It uses actual bytes and SHA-256 digests rather than the
structural equality of the Lean model, runs its evaluator, and replays a
target-local two-source Lean closure. It rejects twenty-one tested
substitutions and keeps the terminal open. It is still not a custody
proof, a collision proof, a general protocol, or evidence that the
evaluator and Lean model have identical semantics. Those are named
assumptions or later proof obligations, not effects of the packet's own
success.

This architecture does not make the trust base infallible. It makes the
base inspectable, shrinkable, replayable, and replaceable. Global
semantic certainty remains unavailable without assumptions; local
certainty is conditional on a stated boundary.

## 6. Existing CODA evidence and the new contribution

The source map in `evidence/source_map.md` separates four things that
must not be conflated.

1. PO-000 already proves a report/fiber factorization obstruction. AIT
   repeats no paper claim and does not modify PO-000.
2. NSA-000 proves a symmetry-based unforced-selection result but keeps
   a general evaluation-and-authorization impossibility theorem open.
3. The authority-firewall work mechanically separates two terminal
   types, while retaining verifier soundness as an external trust-root
   problem.
4. `19L57G1@sealed-derivation-v1` records a rigorous mechanical replay
   and explicitly says that its gates do not establish semantic
   correspondence or the strongest defensible mathematical conclusion.
5. PO-022 and PO-023 already formulate the finite-presentation and
   stop-bit projection questions. Their current Lean companions are
   explicitly `True` scaffolds, so they are inherited as research
   designs and scope fences, not as mechanized support for this paper.
6. The rooted structural replay model is now accompanied by a bounded
   byte-bound packet. The latter rejects source-controlled pass fields
   and named substitutions for its finite carrier, but it leaves custody,
   hash collision resistance, evaluator correspondence, and deployment
   security open.

The new contribution is a single theorem program joining these ideas
without pretending they are already one theorem: a finite information
theorem, finite replay-packet binding model, a class-relative reduction
transport, a computability lift, a metatheoretic closure limit, and a
future attacked authorization protocol.

## Falsifiability and proof program

The proof program is intentionally sequential. Every later claim has a
named earlier carrier, theorem, and evidence obligation. See
`proof_program.md` and `goals.yaml`.

The central finite theorem is falsified by either of the following:

- a Lean counterexample to
  `split_fiber_blocks_total_authorization`; or
- a report-only decision function that is equal to a validity predicate
  on a split report fiber.

The global semantic theorem is falsified by a total computable sound and
complete decider for a nontrivial extensional property of arbitrary
programs. Such a construction would contradict Rice's theorem, so a
claimed counterexample must identify which Rice hypothesis fails.

The architecture claim is not falsified merely because a checker shares
a machine or an organization with a producer. It is falsified if a
proposal-controlled evidence interface is shown adequate for a
contract-relevant predicate despite a demonstrated split fiber.

## 8. Nonclaims

- This paper does not claim that local proofs, finite certificates, or
  restricted contracts cannot be authorized.
- It does not claim that a separate human is required for every local
  check. A trusted kernel can be automated.
- It does not claim that all external evaluators are independent, sound,
  or safe.
- It does not turn a replay receipt into semantic truth or public
  authority.
- It does not treat the finite replay model's structural equality as a
  cryptographic binding, a custody proof, verifier soundness, or
  deployment security.
- It does not treat the bounded SHA-256 packet as self-authentication,
  a collision-resistance proof, an independent-custody receipt, or a
  proof that the PowerShell evaluator and Lean model have identical
  semantics.
- It does not prove the Rice or Goedel lifts in local Lean yet. They are
  standard results cited with their exact hypotheses and are queued as
  successive formalization targets.
- It does not redefine, resolve, or claim evidence about P versus NP.
  Fixed-witness verification is treated only as a bounded contract case.
- It does not assert consciousness, intent, moral standing, or policy
  rights for LLMs.

## References

- Turing, A. M. (1936--37). *On computable numbers, with an application
  to the Entscheidungsproblem*. Proceedings of the London Mathematical
  Society, s2-42(1), 230-265.
  [DOI](https://doi.org/10.1112/plms/s2-42.1.230)
- Rice, H. G. (1953). *Classes of recursively enumerable sets and their
  decision problems*. Transactions of the American Mathematical Society,
  74, 358-366. [DOI](https://doi.org/10.1090/S0002-9947-1953-0053041-6)
- Goedel, K. (1931). *Ueber formal unentscheidbare Saetze der Principia
  Mathematica und verwandter Systeme I*. Monatshefte fuer Mathematik und
  Physik, 38, 173-198. [DOI](https://doi.org/10.1007/BF01700692)
- Loeb, M. H. (1955). *Solution of a problem of Leon Henkin*. Journal of
  Symbolic Logic, 20(2), 115-118. [DOI](https://doi.org/10.2307/2266895)
- Necula, G. C. (1997). *Proof-carrying code*. POPL '97, 106-119.
  [DOI](https://doi.org/10.1145/263699.263712)
- Searle, J. R. (1980). *Minds, brains, and programs*. Behavioral and
  Brain Sciences, 3(3), 417-457.
  [DOI](https://doi.org/10.1017/S0140525X00005756)
- Carroll, J. H. (2026). PO-000 authorization boundary source, local
  replay binding in `projection_obstruction/projection_obstruction_paper`.
- Carroll, J. H. (2026). `19L57G1@sealed-derivation-v1`
  (`3100c4ed5ce70d2b6cff6d2ccd3b0251cf918d0a`), cited as a sealed
  mechanical verification record only.

**AuthorityEffect:** None.

```

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/authorization_incompleteness_theory_claim_ledger.md`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/authorization_incompleteness_theory_claim_ledger.md`
- sha256: `28aa3a825d1b0296270b62f9a33a4a67b6c2a2d708028444a7f725ad46697feb`
- words: 2031

```markdown
> **Recovered file.** Source: `C:\.ana\coda_university\coda_research\authorization_an_incompleteness_theory\authorization_incompleteness_theory_claim_ledger.md` (external, read-only).
> Recovery date: 2026-10-21. Recovered verbatim; statuses below are the source's, not audited.
> Audit and comparison with this repository: [RECOVERY_NOTES.md](RECOVERY_NOTES.md).

---

# Claim ledger: Authorization as an Incompleteness Boundary

**Paper key:** `authorization_an_incompleteness_theory`

**Version:** v0.14

**Date:** 2026-08-21

**AuthorityEffect:** None.

The ledger separates a finite Lean theorem from standard external
results, architectural definitions, and planned formalizations. A green
Lean command for AIT-1 or AIT-2 does not discharge any later row.

<!-- markdownlint-disable MD013 -->
| ID | Statement | Class | Status | Evidence / boundary |
| --- | --- | --- | --- | --- |
| AIT-0 | `total certainty` means soundness and completeness for an explicitly named domain and predicate. | Definition | defined | Paper §2, immediately after the three-level table; no semantic result follows from the definition. |
| AIT-PD0 | A minimal Bool Primitive Difference analogue has two extensions with the same primitive index but different validity and terminal-policy values. | Lean finite model | proved | `primitive_interface_has_distinct_authorization_extensions`; this is finite non-uniqueness, not the full J011 general theorem. |
| AIT-PD1 | For J011's actual `PrimitiveDifference P` quotient report `pdProj P`, a supplied validity predicate that splits a `ZeroRel P` class cannot factor through the quotient; a ZeroRel-constant validity predicate has a quotient decision. | Lean theorem | proved, rooted target | `primitive_difference_p0_bridge.lean`; `pd_quotient_split_blocks_report_only_authorization` and `pd_quotient_decision_if_zeroRel_constant`; built by `lake build AuthorizationIncompletenessTheory` on 2026-08-20. Negative statements depend on `propext` and `Quot.sound`; the positive lift has no axiom dependencies. This is statement-level P0 specialization, not a direct P0 import. |
| AIT-P0 | A validity predicate splitting a report fiber cannot be decided by a function of the report alone. | Lean theorem | established in PO-000 | `AuthorizationBoundary.no_report_decision` in PO-000. P0 is unchanged. |
| AIT-1 | If a validity predicate splits a report fiber, no function of the report is correct on every proposal. | Lean theorem | proved | `split_fiber_blocks_total_authorization` restates P0's finite theorem in this directory. It is corroborating evidence, not a replacement for P0. |
| AIT-2 | A constant self-receipt for a packet that can be valid or invalid cannot decide that packet validity; a report retaining the bit can decide this toy contract. | Lean theorem / finite model | proved | `self_receipt_blocks_authorization` and `complete_receipt_decides_toy_contract`. It is a toy, not a theorem about all receipts. |
| AIT-E0 | Physical separation is neither necessary nor sufficient for bounded authorization in the stated finite models: co-located complete reporting can authorize, while separate sites with a collapsed report cannot. | Lean finite model | proved, rooted target | `physical_separation_neither_needed_nor_sufficient_for_toy_authorization` in `logical_externality_models.lean`; axiom-free. `Site` is only a label and does not model custody, security, or semantic truth. |
| AIT-TC0 | A declared blank/marked tape-control model permits two halting presentations with the same control report but different supplied contract values; `unread` is distinct from an alphabet symbol and can hide a contract-relevant cell; a read token and a halt outcome each admit different supplied semantic adapters or terminal policies. | Lean finite model | proved | `same_read_token_allows_distinct_semantic_adapters`, `unread_report_blocks_content_decider`, `same_halt_control_blocks_control_only_decider`, and `syntactic_halt_does_not_select_terminal_policy`, all axiom-free. This is not a general Turing-machine theorem. |
| AIT-TC1 | A frozen single-prompt, no-literature derivation run is a provenance and countermodel-discovery experiment, not evidence of novelty, formal validity, or external authorization. | Research protocol | defined | `controlled_turing_derivation_series.md` specifies frozen provenance, post-seal literature audit, a positive witness, and a failed-descent control for each lift. |
| AIT-TC2 | One declared four-configuration transition table realizes advance, stay, and halt; it preserves one supplied Boolean contract, violates a different supplied Boolean contract on a named countertrace, and distinguishes full-report adequacy from inadequate control-only reporting. | Lean finite model | proved, rooted target | `tape_transition_invariant_models.lean`: `transition_preserves_clean_terminal_contract`, `marked_contract_countertrace`, `transition_does_not_preserve_marked_cell_contract`, `full_configuration_report_adequate_for_marked_cell_contract`, and `control_report_not_adequate_for_marked_cell_contract`, all axiom-free. This is a finite table/contract result, not a Turing-machine or semantic-invariant theorem. |
| AIT-DTM0 | A finite rule-list machine with a total mathematical tape and a fuel-bounded evaluator distinguishes declared halt, stuck, and fuel exhaustion; a declared halt is a designated control state and does not select a terminal policy. | Lean operational seed | proved; partial carrier only | direct_turing_machine_models.lean. Blank/absence and write/reaches-halt fixtures have no axioms; generic terminal/policy declarations and closed stuck/fuel fixtures depend on propext. No byte parser, universal machine, extensional property, reduction, halting-decider, or P versus NP claim follows. |
| AIT-DTM1 | The DTM0 finite rule-list machine has a declared natural-number token grammar: a halt-state token plus complete five-token rule frames. Its decoder rejects empty, truncated, invalid-symbol, and invalid-movement code and recovers every machine from its emitted token code. | Lean finite syntax lift | proved; partial carrier only | `direct_turing_machine_token_code_models.lean`. Symbol/movement tag round trips have no axioms; rule-list/machine parser round trips and malformed-code fixtures print `propext`. The result is not source bytes, input/configuration encoding, parser-to-execution agreement, universality, reduction, or an authorization theorem. |
| AIT-G3a | In a finite structural replay model, a supplied trust root and exact submission bind a receipt; source-controlled self-attestation, checker/schema/contract substitutions, and payload substitution are rejected, while terminal policy remains a separate input. | Lean finite model | proved, rooted target | `replay_packet_binding_models.lean`: `self_pass_cannot_authorize_invalid_content`, `checker_substitution_is_binding_rejected`, `replayed_status_requires_bound_submission`, and `terminal_policy_is_not_selected_by_verification`, all axiom-free. Structural equality is not cryptographic binding, verifier soundness, custody, or deployment security. |
| AIT-G3 | A concrete finite packet binds proposal, contract, policy, evaluator, entrypoint, Lean model, direct formal dependency, and toolchain with SHA-256; source pass fields and tested substitutions do not determine the result. | Executable bounded packet | replayed; bounded scope | `code/replay_packet/`; 23 unit cases, 21 rejected mutations, and one target-local Lean-closure integration replay. The manifest is a declared trust root, not self-authentication. Collision resistance, custody, runtime integrity, and evaluator soundness remain assumptions. |
| AIT-G4 | The full configuration report is adequate for the finite marked-cell contract, while the control-only report is not; the executable control-only route returns open_due_to_inadequate_report. | Lean finite theorem plus executable model | proved; bounded scope | `full_configuration_report_adequate_for_marked_cell_contract`, `control_report_not_adequate_for_marked_cell_contract`, and the AIT-G3 packet. The terminal policy stays open. This is not an authority result or a general semantic theorem. |
| AIT-G5a | A source no-decider boundary transfers to total proposal authorization when a validity-preserving reduction and decision-class closure are supplied. | Lean theorem | proved, rooted target | `GlobalComputabilityLift.no_source_decider_blocks_total_authorizer`, axiom-free. It does not instantiate a computable decision class, prove source undecidability, or prove Rice's theorem. |
| AIT-G5c | Given an explicit class-relative no-total-decider premise and allowed acceptance-bit membership, no terminalizer can be both acceptance-sound and acceptance-complete; if it is also rejection-sound and never unresolved, it would be acceptance-complete. A Boolean fixture remains a closed sound/complete local terminalizer. | Lean theorem / finite scope fence | proved, rooted target | `terminal_authorization_boundary_models.lean`: `acceptance_bit_decides_of_sound_complete`, `no_total_decider_blocks_sound_complete_authorization`, `closed_two_sided_terminalization_is_acceptance_complete`, `no_total_decider_blocks_closed_two_sided_terminalization`, and `finite_closed_terminalizer_remains_possible`. The first, second, fourth, and fifth print `propext`; the third prints no axioms. This is conditional on supplied `NoTotalDecider` plus allowed membership, not a Rice, LLM, or physical-externality theorem. |
| AIT-G5b | A global arbitrary-program claim is not admitted until its syntax, execution semantics, universality, extensionality, nontrivial witnesses, reduction plan, report/policy split, and replay boundary are frozen. | Research admission gate | defined; open | computability_lift_admission.md and computability_carrier_candidates.json. The validation test rejects premature candidate selection or admission. A finite trace, AIT-DTM0, PO-022, PO-023, or a blind derivation run may supply candidates, but none is thereby a Turing-complete carrier or a Rice proof. |
| AIT-3 | A logical authorization boundary is a fixed contract, checker, semantics, and replay root outside proposal-controlled content; it need not be a separate physical machine. | Definition / architecture requirement | defined | Paper §2 and §5. Requires an implementation-specific custody audit. |
| AIT-4 | A local proof checker can decide a fixed proof-object language relative to its trusted implementation and declared semantics. | Standard construction | cited | Necula 1997; this is the constructive local case, not a global semantic oracle. |
| AIT-5 | No total computable procedure is sound and complete for a nontrivial extensional semantic property of arbitrary programs in a Turing-complete language. | Standard external theorem | cited; local formalization open | Rice 1953. `AIT-G5a` formalizes only the class-relative reduction transport; the future Rice target must still define the language, computable decision class, semantic predicate, nontrivial witnesses, source theorem, and reduction. |
| AIT-6 | Under the standard hypotheses, a consistent recursively axiomatized theory cannot establish its own consistency internally. | Standard external theorem | cited; local formalization open | Goedel 1931 and Loeb 1955. This is a metatheoretic boundary, not a claim that no proposition can be proved. |
| AIT-7 | A computable LLM acting only as a proposal source cannot itself supply globally total semantic authorization for arbitrary proposals. | Derived conditional conclusion | pending AIT-5 model binding | Requires a precise LLM execution model, a proposal embedding, and the exact decision claim. |
| AIT-8 | A passing replay can license only the policy scope named by an independently fixed checker and trust boundary. | Architecture corollary | bounded packet replayed; deployment protocol open | AIT-G3 now supplies a bounded receipt manifest, explicit cryptographic/custody assumptions, and a replay/adversarial test packet. AIT-G8 still requires an independently controlled deployment protocol and review. |
| AIT-9 | The sealed `19L57G1@sealed-derivation-v1` record is evidence about eight mechanical gates, not a proof of semantic claim correspondence. | Source classification | established by source record | No sealed code or paper text is imported into this directory. |
<!-- markdownlint-enable MD013 -->

## Exact theorem statements presently formalized

``​`text
split_fiber_blocks_total_authorization
  If there exist x and y with report x = report y and valid x != valid y,
  then no authorize : Report -> Bool has
  authorize (report z) = valid z for every z.

self_receipt_blocks_authorization
  The constant Unit receipt of a packet with a Bool semantic field cannot
  decide the field on every packet.

unread_report_blocks_content_decider
  A report that always says `unread` cannot decide the supplied content
  contract for every tiny tape-control presentation.

replayed_status_requires_bound_submission
  In the finite structural model, a replayed status can succeed only for
  the exact submission bound into its receipt.

transition_preserves_clean_terminal_contract
  The named four-state transition table preserves its named
  clean-terminal Boolean contract.

transition_does_not_preserve_marked_cell_contract
  The same table fails to preserve the separately supplied marked-cell
  Boolean contract on its named running-marked countertrace.

full_configuration_report_adequate_for_marked_cell_contract
  The identity report on the finite configuration carrier is adequate
  for the supplied marked-cell Boolean contract.

control_report_not_adequate_for_marked_cell_contract
  The control report has a shared stay fiber that splits the supplied
  marked-cell Boolean contract.

no_source_decider_blocks_total_authorizer
  A class-relative source no-decider premise transfers through a supplied
  validity-preserving reduction and supplied decision-class closure.

decodeMachine_encodeMachine
  Decoding the declared finite token code emitted for a DTM0 finite
  rule-list machine recovers that same machine.
``​`

These theorem statements are finite and algebraic. None states that an LLM,
an evaluator, or a theorem prover cannot check a simple contract.

## Required proof status before a public “global” sentence

The following must be present before treating AIT-7 as more than a
conditional research conclusion.

1. The AIT-PD0 bridge from Primitive Difference to the proposal and
   validity-predicate interface.
2. A per-lift P0 descent audit for proposal, evaluation, replay, and
   authorization maps.
3. A formal proposal-language model and nontrivial semantic property.
4. A local mechanization or independently audited theorem reduction for
   AIT-5, with the exact Rice hypotheses visible.
5. A formal distinction between an LLM-only route and a route containing
   a trusted external oracle, proof kernel, or policy owner.
6. The bounded replay packet and mutation corpus now present in AIT-G3,
   followed by an independently controlled custody and environment
   protocol for any deployment claim.
7. A formal or carefully cited metatheoretic treatment of AIT-6 with
   the required consistency and representability hypotheses.

## Nonclaims

- No global safety, alignment, legal, or business-policy guarantee.
- No claim that an external evaluator is automatically trustworthy.
- No claim that Goedel's theorem alone proves the full LLM conclusion.
- No claim that a finite Lean theorem settles arbitrary program
  semantics.
- No use of a test pass, hash, or a model's confidence as authorization.
- No treatment of structural equality in the finite replay model as a
  deployed cryptographic or custody guarantee.
- No treatment of the bounded SHA-256 packet as a self-authenticating
  receipt, independent custody proof, evaluator-soundness theorem, or
  global semantic authorization.

**AuthorityEffect:** None.

```

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/authorization_incompleteness_theory_red_team_dialogue_raw.md`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/authorization_incompleteness_theory_red_team_dialogue_raw.md`
- sha256: `d82040ae365722831a28a1b09e8571c6bccdfc925edf8faeb7343d8a7fb3ae04`
- words: 649

```markdown
> **Recovered file.** Source: `C:\.ana\coda_university\coda_research\authorization_an_incompleteness_theory\_support\authorization_incompleteness_theory_red_team_dialogue_raw.md` (external, read-only).
> Recovery date: 2026-10-21. Recovered verbatim; statuses below are the source's, not audited.
> Audit and comparison with this repository: [RECOVERY_NOTES.md](../RECOVERY_NOTES.md).

---

# Authorization Incompleteness Theory: Stage-0 scope dialogue

**Date:** 2026-08-20

**Target:** Authorization as an Incompleteness Boundary, v0.8

**Target source hash:** 38aa2f8d243a63ff6cec1503a3d05a15b78f32f5ccd593eea30f246b9d8ea5fc

**Base revision:** 622dcdd00f59f60b64c7291546e65eeb744faa31

**Candidate source under review:** formal/direct_turing_machine_models.lean

**Candidate source hash:** 263cbd398de228fe2db00802a7e38d47db0999b81ce1842019d1e4c93cc621b8

**AuthorityEffect:** None.

## Independence and carrier freeze

This is a producer-side Stage-0 scope dialogue, not an independent I3
review receipt. It freezes the v0.8 paper and records the proposed
direct-machine addition before that addition is promoted into the paper,
claim ledger, Lake target, or publication surface.

The frozen Paper 0 source is not a target of this packet. Its current
SHA-256 is
fb7d2436f1e5da5969c8c4d9b1a143b4a2a0ba8024748568733f4290414d701e.

## Round 1: Turing scope

**Red R1.** Calling the direct candidate a Turing-machine theorem would
overclaim. It contains a finite rule list and a mathematical total tape,
but no byte encoding, parser, universal machine, or simulation theorem.

**Blue.** Conceded. The source is a direct finite-rule, Turing-style
operational seed only.

**Green.** Carry forward. The title, paper prose, and ledger must say
finite-rule syntax and fuel-bounded execution; no claim may call it
Turing complete.

## Round 2: Halting and terminality

**Red R2.** A designated state provides a syntactic terminal predicate,
not an answer to whether a computation is useful, true, authorized, or
globally final.

**Blue.** Conceded. The candidate defines DeclaredHalt solely by the
machine state and gives distinct supplied terminal policies the same
halt result.

**Green.** Carry forward. The implementation must state that fuel
exhaustion is not non-halting, and a halt is not authorization.

## Round 3: Lean correspondence

**Red R3.** A green Lean build alone is too weak. The candidate must be
rooted explicitly, its exact declarations must be cited, its axiom
report must be recorded, and its computation fixture must not be
inflated into a universal result.

**Blue.** Conceded. The current direct compile has no sorry/admit
marker, but several declarations report propext. That dependency must
be visible rather than described as axiom-free.

**Green.** Carry forward. The next implementation must record the
exact current hash, Lake build, source scan, and declaration-level
axiom ceilings.

## Round 4: Carrier admission

**Red R4.** A direct syntax module does not close the global
computability lift. The admission gate still lacks program and input
bytes, an extensional semantic property, nontrivial witnesses, a
universality theorem, and an effective reduction.

**Blue.** Conceded. The module closes only a small part of the syntax
and bounded-execution field for a candidate carrier.

**Green.** Carry forward. Create a machine-readable candidate record
that prohibits an admitted status while any required field remains
open or partial.

## Round 5: Existing research and provenance

**Red R5.** PO-022 and PO-023 cannot supply the missing result because
their Lean companions are explicitly True scaffolds. A no-literature
prompt run also cannot show absence of training influence, novelty, or
validity.

**Blue.** Conceded. They remain design and provenance sources only.

**Green.** Carry forward. The direct candidate record must cite their
current ceilings and must not import their Lean scaffolds as evidence.

## Findings carried into the update packet

<!-- markdownlint-disable MD013 -->
| Finding | Required disposition |
| --- | --- |
| R1 | Rename the direct work as a finite-rule operational seed and preserve the universality gap. |
| R2 | State syntactic halt, fuel exhaustion, semantic evaluation, and terminal policy as separate notions. |
| R3 | Bind exact Lean declarations and record propext rather than claiming axiom-free status. |
| R4 | Add a machine-readable candidate record with an anti-promotion check. |
| R5 | Preserve the PO-022/023 and blind-derivation ceilings. |
<!-- markdownlint-enable MD013 -->

## Findings not carried forward

No finding was rejected on mathematical grounds. This is expected for a
producer-side scope pass, so it is not an independent adversarial
acceptance. A later independent review must be free to reject any of
these proposed corrections.

**AuthorityEffect:** None.

```

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/computability_lift_admission.md`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/computability_lift_admission.md`
- sha256: `ca0576eab3751c4afcc3cb9ecf28d5010409cb014674317902a9b8cbb194b7fe`
- words: 863

```markdown
> **Recovered file.** Source: `C:\.ana\coda_university\coda_research\authorization_an_incompleteness_theory\computability_lift_admission.md` (external, read-only).
> Recovery date: 2026-10-21. Recovered verbatim; statuses below are the source's, not audited.
> Audit and comparison with this repository: [RECOVERY_NOTES.md](RECOVERY_NOTES.md).

---

# Computability-lift carrier admission

**Goal:** AIT-G5b.

**Status:** open admission gate.

**AuthorityEffect:** None.

## Purpose

Before invoking Rice's theorem, this program must freeze one actual
proposal language and its semantic interface. “Arbitrary program” is not
an input type. It is a claim about a named syntax, encoding, evaluator,
and extensional property.

This sheet is the admission gate between the finite transition/replay
models and the global computability lift. It prevents a future proof from
silently treating a research design, a finite trace language, or a
Boolean function space as though it were a Turing-complete proposal
class.

## Candidate sources and present ceilings

<!-- markdownlint-disable MD013 -->
| Candidate | Useful contribution | Present ceiling |
| --- | --- | --- |
| Direct finite-rule Turing-style seed (DTM0/DTM1) | Formal finite rule syntax, total tape, fuel-bounded evaluator, syntactic halt, and finite token-code parser round trip | No source-byte or input/configuration encoding, trace agreement, universal machine, extensional property, or reduction |
| PO-022 finite presentation calculus | Separates stage, receipt, terminal policy, and bounded Turing simulation | Research draft; its Lean file contains True scaffolds, not a bounded-adapter theorem |
| PO-023 stopping quotient | Identifies the loss from mapping richer dispositions to a stop bit | Research draft; its Lean file contains True scaffolds, not a halting or undecidability theorem |
| Current AIT transition packet | A replayable finite four-state checker with an adequacy boundary | Finite carrier only; it is not a universal machine or program encoding |
<!-- markdownlint-enable MD013 -->

PO-022 and PO-023 are not refused as research. They are retained as
design sources with their current proof ceilings. No result in them is
used as a premise of AIT-G5 until the listed admission requirements
close.

The machine-readable inventory is
computability_carrier_candidates.json. Its validation test rejects an
admitted or selected candidate while the inventory remains open. The
direct seed is partial on syntax, execution semantics, adequacy/policy
separation, and target-local Lean replay only. DTM1 closes a finite
rule-list token-code round trip, but source bytes, input/configuration
encoding, and trace agreement remain open; all global fields remain open.

## Required admission record

One candidate is admitted only with all of the following frozen in a
machine-readable record.

1. **Syntax and encoding.** A finite grammar, program encoding, input
   encoding, and equality relation on programs.
2. **Execution semantics.** A partial or step-indexed evaluator with
   explicit behavior on malformed programs, time/resource bounds, and
   terminal states.
3. **Universality witness.** A theorem or audited imported theorem that
   the carrier realizes a Turing-complete class. A finite collection of
   examples is not enough.
4. **Extensionality boundary.** A semantic property stated over program
   behavior, not merely program text. The exact observational
   equivalence must be named.
5. **Nontriviality witnesses.** One encoded program satisfying the
   property and one encoded program failing it.
6. **Effective reduction.** The map from the source undecidable problem
   into proposal programs, with its computability and preservation
   theorem stated.
7. **Adequacy and authorization split.** The proof must distinguish the
   semantic predicate, reports/checker outputs, and terminal policy.
   Passing a local checker is not the global property.
8. **Replay closure.** Program bytes, evaluator source, toolchain,
   command, and theorem binding are replayable under a named trust
   boundary.

## Admission tests

The gate fails if any of the following occurs.

- A claim about all Boolean-valued functions is substituted for a
  declared computable decision class.
- A finite-horizon simulation is treated as a universal simulation.
- A property of source syntax is substituted for an extensional
  semantic property.
- A halt bit or terminal policy is substituted for the semantic
  predicate.
- A green Lean declaration with statement True is cited as a theorem.
- The reduction depends on a parser, evaluator, or encoding not bound
  into the replay packet.

## Recommended sequence

The first implementation need not formalize Rice's theorem from scratch.
It should first complete a bounded adapter for the chosen carrier and
prove exact trace agreement. Only then should it price the additional
universal-simulation and self-encoding imports needed for the
undecidability transport.

The direct finite-rule route is the cleanest starting point for a global
theorem carrier. Its DTM1 token-code lift now supplies a declared finite
rule grammar and parser round trip. Its next work is a source-byte and
input/configuration encoding plus an exact trace-agreement theorem before
any universality claim. PO-022 can become an alternate carrier only after
its bounded adapter, universal-simulation conditions, and proof obligations
are separately discharged. PO-023 remains a useful P0-shaped terminal
compression countermodel; it is not a substitute for a Rice reduction.

AIT-G5c records the conditional terminal consequence once a real
class-relative no-decider premise has been supplied. It advances none of
the eight admission fields: it neither selects a carrier nor proves its
undecidability, universality, extensionality, or replay closure.

## Exit evidence

- a selected carrier record satisfying all eight admission fields;
- a validated computability_carrier_candidates.json record;
- source and target program fixtures;
- a bounded interpreter or imported evaluator with replay command;
- a theorem-level encoding and reduction plan; and
- an explicit statement of what remains unproved.

**AuthorityEffect:** None.

```

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/controlled_turing_derivation_series.md`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/controlled_turing_derivation_series.md`
- sha256: `2573123162731ea63495b0ece777ae4b9e704e27b976fbc031df51c6f81c6f7b`
- words: 2829

```markdown
> **Recovered file.** Source: `C:\.ana\coda_university\coda_research\authorization_an_incompleteness_theory\controlled_turing_derivation_series.md` (external, read-only).
> Recovery date: 2026-10-21. Recovered verbatim; statuses below are the source's, not audited.
> Audit and comparison with this repository: [RECOVERY_NOTES.md](RECOVERY_NOTES.md).

---

# Controlled Turing Derivation Series

**Status:** research design. No mathematical conclusion is sealed by
this document.

**AuthorityEffect:** None.

## Purpose

This is the controlled branch proposed for the question: what does a
tape, read, transition, movement, and halt actually establish before a
semantic contract and an authorization policy are introduced?

It does not say that Turing's account of effective procedure is wrong.
It says that a model of syntactic procedure does not, merely by being a
model of procedure, select the intended semantics of a proposal or the
policy effect of a terminal state. The series should make that difference
visible one lift at a time.

The working interpretation is deliberately split: a tape configuration
may serve as a proposal/presentation; a head, read rule, and transition
table may serve as a **syntactic** evaluator of the declared transition
rule; and advance, stay, or halt may serve as a control report. None is a
semantic evaluator or authorizer until a semantic contract and terminal
policy are separately supplied and bound.

The branch feeds `SEAL-AIT-06`; it does not replace the finite
report-factorization theorem or Paper 0. A halt is a terminal condition
of a declared transition system. It becomes an authorization only after
an explicit policy maps that condition, under an explicit contract, to a
licensed effect.

## Non-negotiable boundary

In a standard Turing-machine presentation, a blank is a declared tape
alphabet symbol. Meta-level absence is not automatically a tape symbol.
If an experiment needs an "absent" case, it must model that state
explicitly, for example with `Option Symbol` or a tagged alphabet. This
prevents the primitive distinction "present / absent" from entering the
formal object as an untyped metaphor.

Likewise, a standard machine transition can prescribe an updated state,
written symbol, and direction. It does not, by itself, prove that the
transition has the intended worldly, mathematical, or policy meaning.

## Controlled proposal-generation experiments

An isolated prompt can be useful for discovery, but it is not a derivation
and not evidence that a result is novel. Treat every generated artifact as a
proposal until it passes the same formal and replay checks as any other
proposal.

For each experiment, freeze the exact prompt, model and tool configuration,
initial repository revision, declared available context (including an explicit
"no external literature supplied" condition when applicable), output bytes,
and evaluation results. Change one experimental variable at a time. The
independent evaluators remain the parser, Lean checker, replay packet, and
human claim audit; the model's self-description is never its own
authorization.

The useful outcome is a controlled comparison of proposed structures or
invariants. A successful run does not establish priority, semantic truth,
independent custody, or a global authorization theorem.

## Controlled vocabulary

<!-- markdownlint-disable MD013 -->
| Operational object | Legitimate role in this branch | Not licensed by itself |
| --- | --- | --- |
| Tape/configuration | A finite presentation or proposal state | The semantic content of the state |
| Blank or marked cell | A declared syntactic distinction | Meta-level absence, unless modeled explicitly |
| Head/read rule | A syntactic selection of a declared cell | Evaluation of the cell's intended meaning |
| Transition table | A declared syntactic update rule | Correctness of the rule's external interpretation |
| Advance/stay | A declared control outcome | Evidence that a contract was met |
| Halt | A declared terminal control outcome | Authorization, acceptance, publication, or truth |
| Output decoder | A separately declared semantic adapter | A consequence of tape syntax alone |
| Terminal policy | A separately declared licensing rule | A consequence of halting alone |
<!-- markdownlint-enable MD013 -->

The finite Lean file
`formal/tape_control_authorization_models.lean` establishes the smallest
instance: two presentations can share the same `halt` report while a
supplied content contract distinguishes them, and two terminal policies
can map that same `halt` outcome differently. It now also distinguishes
`unread` from the declared tape alphabet and exhibits two supplied
semantic adapters that disagree on the same read token. These are finite
countermodels of unforced interpretation, not a formalization of the
full standard Turing-machine model.

## The derivation ladder

Each item is a separate proposed derivation or controlled experiment.
The word "derive" below means prove the stated invariant from the
frozen inputs; it does not mean an LLM has narrated a plausible route.

### SEAL-TC-00: Inscription and Primitive Difference

**Frozen input:** a finite alphabet with at least two declared marks,
one of which may be named `blank`.

**Lift:** form finite configurations containing a scanned cell and a
head location.

**Invariant:** a difference of cell inscriptions gives a syntactic
distinction only. It does not select a semantic predicate.

**Required negative control:** two semantic contracts over the same
configuration interface that disagree on one marked configuration.

**Typing fence:** `blank` is an alphabet member. “No symbol was
observed” is an observation outcome such as `ReadReport.unread`, while a
genuine absent cell must be a separately declared carrier extension.
Neither is silently identified with the other merely because each can
be encoded by a mark.

**Open import after the lift:** an observer/read operation.

### SEAL-TC-01: Read is syntactic selection

**Frozen input:** SEAL-TC-00 plus a declared head and read function.

**Lift:** expose the scanned cell as a report.

**Invariant:** a read returns a declared symbol from a declared
configuration. It does not authorize an interpretation of that symbol.

**Required negative control:** two semantic adapters that accept the
same read trace but assign different contract values to a configuration.

**Current finite seed:** `read_is_syntactic_selection` proves only that
the read map returns the scanned declared cell;
`same_read_token_allows_distinct_semantic_adapters` exhibits two supplied
interpretations of that same token; and
`unread_report_blocks_content_decider` gives the P0 split-fiber form when
the observation policy withholds the cell. None says that a standard
Turing head is incapable of participating in a semantic system.

**P0 question:** does the proposed contract descend through the read
report? If it does not, retain the missing configuration distinction or
return `open`.

### SEAL-TC-02: Transition and motion

**Frozen input:** SEAL-TC-01 plus a finite transition table.

**Lift:** compute a next configuration and explicitly distinguish
advance, stay, and terminal outcomes.

**Invariant:** the table defines a syntactic evolution relative to its
encoding. It does not establish that the evolution preserves an
independently stated semantic contract.

**Required positive witness:** a small invariant that does descend and
is preserved by the declared transition table.

**Required negative control:** a contract that is not preserved, with a
concrete countertrace.

**Current finite seed:**
`formal/tape_transition_invariant_models.lean` has an exhaustive
four-configuration carrier. Its declared table realizes `advance`,
`stay`, and `halt`; `transition_preserves_clean_terminal_contract`
proves preservation of one supplied Boolean contract; and
`marked_contract_countertrace` together with
`transition_does_not_preserve_marked_cell_contract` proves failure for a
different supplied Boolean contract. The theorem
`shared_stay_control_blocks_control_only_contract_decider` additionally
replays the P0 pattern: two configurations can share a `stay` report
while the contract distinguishes them.

This is a closed finite witness of the ladder's form, not a result about
all Turing-machine transition tables or the intended meaning of either
contract. A future sealed experiment must replace this carrier with its
own frozen interface, witnesses, countertrace, and source audit.

The same finite carrier now makes the positive adequacy condition
explicit. A report that retains the whole configuration is adequate for
the marked-cell contract; the transition-control report is not, because
the two terminal configurations share stay while the contract separates
them. This is the exact finite P0 question: retain the distinction or
route the report-only result to open.

### SEAL-TC-02b: Direct finite-rule operational semantics

**Frozen input:** a finite rule list, a designated halt state, a total
tape carrier, and a declared bounded evaluator.

**Lift:** execute a direct Turing-style rule table and distinguish a
declared halt, a missing rule, and fuel exhaustion.

**Invariant:** a declared halt is exactly membership in the designated
control state. Fuel exhaustion is a result of the bounded evaluator, not
a proof of non-halting. Neither result supplies an intended semantic
property or a terminal policy.

**Formal seed:** AIT-DTM0 in
formal/direct_turing_machine_models.lean. It has finite structured Lean
syntax, closed fixtures for halted/stuck/fuel-exhausted outcomes, and no
universal-machine or byte-parser theorem.

**Required negative control:** assign two supplied terminal policies to
the same halted result and show that their effects differ.

### SEAL-TC-02c: Finite token grammar and parser

**Frozen input:** SEAL-TC-02b's finite rule-list `Machine` carrier.

**Lift:** encode the declared halt state and each complete rule as a
finite natural-number token list, then parse the whole list back into the
same carrier.

**Invariant:** decoding the finite token code emitted for a DTM0 machine
recovers that machine. A parser is not permitted to ignore an empty
header, a truncated suffix, or an invalid alphabet/movement tag.

**Required positive witness:**
`decodeMachine_encodeMachine` in
`formal/direct_turing_machine_token_code_models.lean`.

**Required negative controls:** the empty code, a partial rule frame, an
invalid symbol tag, and an invalid movement tag are rejected by the declared
decoder.

**Current finite seed:** symbol/movement tag round trips print no axioms;
the rule-list/machine round trips and malformed-code fixtures print
`propext`. The code is `List Nat`, not bytes or source text.

**Open import after the lift:** a configuration/input grammar and a proof
that parsed source, execution, trace, and report agree. The token grammar
does not select a semantic contract, establish P0 descent, bind replay
custody, or give a universal-machine result.

### SEAL-TC-03: Halt is terminality, not authorization

**Frozen input:** SEAL-TC-02 plus a declared halting condition.

**Lift:** label terminal configurations.

**Invariant:** `halt` says that the declared transition relation has no
next step of the specified kind. It says neither that the output meets a
semantic specification nor what a recipient is licensed to do.

**Required negative controls:**

- identical terminal control reports with a content contract that
  differs on a forgotten tape distinction;
- accepting and rejecting policies over the same terminal report.

**Formal seed:** `AIT-TC0` and
`same_halt_control_blocks_control_only_decider`.

### SEAL-TC-04: Trace, receipt, and replay

**Frozen input:** SEAL-TC-03 plus a trace format, parser, checker,
environment record, and hash rules.

**Lift:** make the syntactic run replayable as an artifact.

**Invariant:** replay establishes only the result of the fixed
interpreter/checker on the frozen bytes in the declared environment.

**Required attacks:** substitute the transition table, parser, decoder,
checker, schema version, environment, and policy binding. The replay
must reject the substitution or state exactly what changed.

**Current bounded packet:** the AIT-G3 packet binds a finite transition
proposal, its separately supplied contract and terminal policy, the
PowerShell evaluator and entrypoint, the Lean model and its direct formal
dependency, and the Lean toolchain. Its mutation corpus rejects byte,
path, schema, parser-profile, command-profile, evaluator, and policy
substitutions. It recomputes the contract and returns an open route for
the inadequate control-only report.

This is only a finite replay packet. It does not provide a generic trace
decoder, independent environment custody, collision-resistance proof,
or a proof that the PowerShell evaluator has the same meaning as the
Lean model. Those remain explicit imports for a later sealed
experiment.

**Remaining import after the lift:** an independently controlled
semantic contract and a policy owner.

### SEAL-TC-05: Certificate verification and the P/NP boundary

**Frozen input:** a fixed encoding of instances, witnesses, and a
polynomial-time verifier for one named decision problem.

**Lift:** check a concrete witness under the declared verifier.

**Invariant:** a passing witness establishes the verifier's declared
relation for that fixed instance and encoding. It is a constructive,
bounded authorization route.

**Nonclaim:** this experiment does not decide P versus NP, prove that a
verifier's intended natural-language specification is complete, or make
the verifier self-authorizing. It tests exactly how much a fixed
certificate relation can license.

**Complexity fence:** the experiment concerns verification of a supplied
witness under one declared cost model. P versus NP additionally asks for
uniform polynomial-time decision or search across an encoded problem
family. No conclusion about that equality is licensed until the encoding,
machine model, reductions, and quantifiers are formalized separately.

**Required negative control:** retain a semantic property that the
certificate/report does not encode and show the P0 split-fiber residual.

### Admission gate before SEAL-TC-06

The arbitrary-program lift cannot begin from a suggestive tape trace,
finite transition table, or a function space that was never shown to be
computable. It first needs one frozen proposal carrier with named syntax,
input encoding, evaluator, observational equivalence, universality
witness, nontrivial property witnesses, reduction plan, and replay
boundary. The admission record is
[computability_lift_admission.md](computability_lift_admission.md).

A single-prompt, isolated, no-literature run is useful here as a
provenance and countermodel-discovery experiment. It may suggest a
candidate invariant or reveal an unpriced import. It does not establish
that the candidate is universal, novel, semantically adequate, or a
Rice-style reduction. Those claims require the frozen carrier record
and independently replayed proof evidence.

### SEAL-TC-06: Arbitrary-program semantic boundary

**Frozen input:** an admitted Turing-complete proposal language, its
extensional semantics, and explicit nontrivial positive and negative
witnesses.

**Lift:** attempt a total authorizer for that named semantic property.

**Invariant:** no total computable sound-and-complete decider exists for
the nontrivial extensional property over arbitrary proposals in the
chosen language, by a fully stated Rice reduction.

**Nonclaim:** the result does not rule out restricted languages,
bounded runs, proof checkers, semi-decision procedures, or `open`.

### SEAL-TC-07: Self-description and formal soundness

**Frozen input:** SEAL-TC-06 plus a recursively axiomatized formal
system representing the authorization procedure.

**Lift:** state the internal consistency/reflection claim precisely.

**Invariant:** the specified second-incompleteness hypotheses locate a
new metatheoretic trust boundary. They do not turn every local proof
check into an impossibility.

**Required evidence:** exact provability predicate, representability
conditions, theorem statement, and a named external meta-theory.

### SEAL-TC-08: LLM corollary

**Frozen input:** an LLM execution model with weights, prompt, sampling
state, tools, and finite output trace explicitly represented.

**Lift:** classify its final decision path.

**Invariant:** an LLM-only route is a computable proposal/decision path;
an independent checker, semantic oracle, or policy owner is a separate
authorization input. Neither fluent output nor a halt-like terminal
token erases that distinction.

**Required result:** a conditional reduction to SEAL-TC-06, plus a
separate constructive example of bounded external checking.

## Blind derivation protocol

The proposed isolated-repository experiments are useful if their goal is
provenance and countermodel discovery, not proof by isolation. Each run
must use a new repository and must never import the sealed derivation or
its files into CODA.

1. Freeze one task prompt, tool policy, model identity, deterministic
   settings when available, repository state, and command environment.
2. Give the run no literature, CODA source, or prior derivation text
   beyond the deliberately minimal formal interface for that experiment.
3. Require a claim ledger that labels every introduced notion as input,
   definition, proved theorem, example, or open assumption.
4. Require at least one positive witness and one countermodel or failed
   descent witness for every proposed lift.
5. Seal the bytes, commands, outputs, tests, and axiom report before any
   external literature comparison.
6. After sealing, perform source classification and compare the result
   with Turing, Rice, Goedel, and relevant literature. Record any
   rediscovery, hidden assumption, or mismatch without altering the
   sealed object.
7. In CODA, cite the sealed tag only for the replay receipt; do not use
   the blind run as proof of novelty, semantic correctness, or an
   impossibility theorem it did not formally establish.

Blindness can reveal which structure a generator introduces without a
given reference. It cannot establish that the result is original,
independent of all training influence, mathematically valid, or stronger
than the actual checked theorem. The post-seal audit is therefore part
of the method, not an optional afterthought.

The desired “single-prompt, no-literature” experiment is therefore a
provenance probe: it can reveal whether a proposed lift was smuggled in
by the prompt or appears as an unstated addition. It is never evidence
that the prompt has rediscovered a theorem, avoided all prior influence,
or supplied the external semantic authorization that the experiment is
meant to study.

## Controlled experiment matrix

<!-- markdownlint-disable MD013 -->
| Experiment | Hold fixed | Vary deliberately | Allowed conclusion |
| --- | --- | --- | --- |
| Inscription | Carrier and tape alphabet | Semantic contract | Syntax alone does not choose contract |
| Read | Configuration and read trace | Semantic adapter | Read output alone may be inadequate evidence |
| Motion | Transition encoding | Invariant/contract | A transition preserves only a proved invariant |
| Halt | Terminal state | Terminal policy | Halt alone is not authorization |
| Replay | Bytes and command | Parser/checker/environment binding | Byte binding is replayable; custody remains a declared import |
| Certificate | Instance and verifier | Witness and unencoded semantics | A verifier licenses only its declared relation |
| Global property | Proposal language | Semantic property | Rice boundary is about the named arbitrary-program class |
<!-- markdownlint-enable MD013 -->

## Exit condition for this branch

The branch is ready to support the main AIT paper only when each lift
has a frozen interface, explicit theorem statement, replay receipt,
positive witness, negative control, P0 descent audit, and nonclaim.
Until then, this is a disciplined research route, not a new theory of
computation and not a solution of P versus NP.

**AuthorityEffect:** None.

```

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/goals.yaml`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/goals.yaml`
- sha256: `152c4e028f62066572a61a1c2feca2468a0e8670388c426114f1d2d60917bf17`
- words: 1187

```yaml
# Recovered file. Source: C:\.ana\coda_university\coda_research\authorization_an_incompleteness_theory\goals.yaml (external, read-only).
# Recovery date: 2026-10-21. Recovered verbatim; statuses below are the source's, not audited.
# Audit and comparison with this repository: RECOVERY_NOTES.md

version: 1
title: Authorization Incompleteness proof graph
authority_effect: None
goals:
  - id: AIT-PD0
    title: Primitive Difference to proposal-interface bridge
    depends_on: []
    status: finite_model_closed_full_interface_open
    exit_evidence:
      - formal/primitive_difference_authorization_models.lean
      - primitive_interface_has_distinct_authorization_extensions
    required_proofs:
      - Primitive Difference does not select a validity predicate.
      - Primitive Difference does not select a terminal policy.
      - Two explicit extensions preserve the primitive interface and differ in validity or policy.
  - id: AIT-G0
    title: Freeze contract vocabulary
    depends_on:
      - AIT-P0
    status: draft
    exit_evidence:
      - authorization_incompleteness_theory.md
      - authorization_incompleteness_theory_claim_ledger.md
  - id: AIT-PD1
    title: J011 Primitive Difference quotient to P0 bridge
    depends_on:
      - AIT-PD0
    status: closed_rooted_candidate
    exit_evidence:
      - formal/primitive_difference_p0_bridge.lean
      - pd_quotient_split_blocks_report_only_authorization
      - pd_quotient_decision_if_zeroRel_constant
      - lake build AuthorizationIncompletenessTheory
    required_proofs:
      - J011 pdProj fibers are identified with ZeroRel P.
      - A supplied validity predicate splitting a ZeroRel class blocks quotient-only total authorization.
      - ZeroRel constancy is an explicit adequacy hypothesis for the positive quotient decision.
  - id: AIT-P0
    title: Projection Obstruction descent anchor
    depends_on:
      - AIT-PD1
    status: established_in_po000
    exit_evidence:
      - ../projection_obstruction/projection_obstruction_paper/lean4/po000_authorization_boundary.lean
      - AuthorizationBoundary.no_report_decision
    required_proofs:
      - Every successor lift proves descent or records a split fiber and its needed added input.
  - id: AIT-G1
    title: Finite report-factorization theorem
    depends_on:
      - AIT-G0
    status: closed_finite_seed
    exit_evidence:
      - formal/authorization_incompleteness_core.lean
      - split_fiber_blocks_total_authorization
  - id: AIT-G2
    title: Self-attestation finite instance
    depends_on:
      - AIT-G1
    status: closed_finite_seed
    exit_evidence:
      - self_receipt_blocks_authorization
      - complete_receipt_decides_toy_contract
  - id: AIT-E0
    title: Logical versus physical externality finite model
    depends_on:
      - AIT-G1
    status: closed_finite_model
    exit_evidence:
      - formal/logical_externality_models.lean
      - physical_separation_neither_needed_nor_sufficient_for_toy_authorization
      - lake build AuthorizationIncompletenessTheory
    required_proofs:
      - A same-site complete report admits a bounded total authorizer.
      - A different-site collapsed report admits no total report-only authorizer.
      - Site labels are not promoted to a custody or security theorem.
  - id: AIT-TC0
    title: Tape-control and terminal-policy separation
    depends_on:
      - AIT-PD0
    status: closed_finite_model
    exit_evidence:
      - formal/tape_control_authorization_models.lean
      - same_read_token_allows_distinct_semantic_adapters
      - unread_report_blocks_content_decider
      - same_halt_control_blocks_control_only_decider
    required_proofs:
      - A declared blank tape cell is not a semantic absence claim.
      - An unread observation report is distinct from a declared alphabet member.
      - A read token does not select a supplied semantic adapter.
      - A declared halt control outcome does not select a terminal policy.
      - A control-only report can split a declared content contract.
  - id: AIT-TC1
    title: Controlled Turing derivation protocol
    depends_on:
      - AIT-TC0
      - AIT-G2
    status: design
    exit_evidence:
      - controlled_turing_derivation_series.md
    required_proofs:
      - Frozen prompt and environment provenance for each blind run.
      - Post-seal source classification and external literature comparison.
      - Explicit distinction between syntactic terminality and authorization.
      - Isolation is recorded as a provenance condition, not as a novelty or validity proof.
  - id: AIT-TC2
    title: Controlled transition invariant and countertrace
    depends_on:
      - AIT-TC0
    status: closed_finite_model
    exit_evidence:
      - formal/tape_transition_invariant_models.lean
      - transition_preserves_clean_terminal_contract
      - marked_contract_countertrace
      - transition_does_not_preserve_marked_cell_contract
      - shared_stay_control_blocks_control_only_contract_decider
      - lake build AuthorizationIncompletenessTheory
    required_proofs:
      - One declared finite transition table realizes advance, stay, and halt outcomes.
      - A named clean-terminal contract is preserved by the table.
      - A different named marked-cell contract has a concrete countertrace.
      - A shared control report can still hide a contract-relevant configuration distinction.
  - id: AIT-G3a
    title: Finite replay-packet binding model
    depends_on:
      - AIT-G2
      - AIT-E0
    status: closed_finite_model
    exit_evidence:
      - formal/replay_packet_binding_models.lean
      - checker_substitution_is_binding_rejected
      - replayed_status_requires_bound_submission
      - terminal_policy_is_not_selected_by_verification
      - lake build AuthorizationIncompletenessTheory
    required_proofs:
      - A supplied trust root is structurally distinct from a source submission.
      - Checker, schema, contract-version, and payload substitutions are refused by the finite replay model.
      - A producer supplied pass field does not decide the checked contract.
      - Verification does not select the terminal policy.
  - id: AIT-G3
    title: Bound replay packet and tamper tests
    depends_on:
      - AIT-G3a
    status: closed_bounded_replay_packet
    exit_evidence:
      - code/replay_packet/packet_manifest.json
      - code/replay_packet/verify_transition_packet.ps1
      - code/tests/test_replay_packet.ps1
      - code/integration_tests/test_transition_packet_integration.ps1
    required_proofs:
      - A real receipt binds artifact bytes, parser, checker, schema version, contract version, toolchain, and command.
      - Cryptographic binding, verifier soundness, and custody assumptions are named and tested rather than modeled as structural equality.
      - Producer supplied pass fields do not decide the checked contract.
  - id: AIT-G4
    title: Executable report-adequacy theorem
    depends_on:
      - AIT-G3
    status: closed_finite_executable_adequacy
    exit_evidence:
      - formal/tape_transition_invariant_models.lean
      - full_configuration_report_adequate_for_marked_cell_contract
      - control_report_not_adequate_for_marked_cell_contract
      - code/replay_packet/packet_manifest.json
    required_proofs:
      - Split report fiber blocks total authorization.
      - Adequate report and trusted checker license a scoped local decision; terminal policy remains separate.
  - id: AIT-G5a
    title: Class-relative undecidability transport
    depends_on: []
    status: closed_abstract_transport
    exit_evidence:
      - formal/global_computability_lift_models.lean
      - no_source_decider_blocks_total_authorizer
      - lake build AuthorizationIncompletenessTheory
    required_proofs:
      - A source predicate and proposal-validity predicate are connected by an explicit reduction.
      - The reduction preserves the predicate exactly.
      - The declared proposal decision class is closed under reduction precomposition.
      - Source undecidability remains an explicit input rather than a hidden axiom or a claim about all functions.
  - id: AIT-G5c
    title: Terminalization consequence of the class-relative no-decider boundary
    depends_on:
      - AIT-G5a
    status: closed_abstract_terminalization_consequence
    exit_evidence:
      - formal/terminal_authorization_boundary_models.lean
      - acceptance_bit_decides_of_sound_complete
      - no_total_decider_blocks_closed_two_sided_terminalization
      - finite_closed_terminalizer_remains_possible
      - lake build AuthorizationIncompletenessTheory
    required_proofs:
      - An allowed authorized bit turns semantic acceptance soundness and completeness into a Boolean decider.
      - Two-sided semantic soundness and no unresolved result imply acceptance completeness.
      - A finite decidable fixture preserves closed local terminalization.
      - No Rice, LLM, physical-externality, or custody conclusion is promoted.
  - id: AIT-DTM0
    title: Direct finite-rule operational seed
    depends_on:
      - AIT-TC2
    status: closed_finite_rule_operational_seed
    exit_evidence:
      - formal/direct_turing_machine_models.lean
      - computability_carrier_candidates.json
      - code/tests/test_computability_carrier_candidates.ps1
      - lake build AuthorizationIncompletenessTheory
    required_proofs:
      - Finite rule syntax, total mathematical tape, and fuel-bounded evaluator.
      - Declared halt, stuck, and fuel-exhausted results remain distinct.
      - A syntactic halt does not select a supplied terminal policy.
      - No universality, parser, extensionality, or reduction claim is promoted.
  - id: AIT-DTM1
    title: Finite token-code grammar for the direct machine
    depends_on:
      - AIT-DTM0
    status: closed_finite_token_code_syntax_lift
    exit_evidence:
      - formal/direct_turing_machine_token_code_models.lean
      - lake build AuthorizationIncompletenessTheory
    required_proofs:
      - One halt-state token plus complete five-token rule frames define the finite grammar.
      - The decoder rejects empty, truncated, invalid-symbol, and invalid-movement code rather than ignoring a suffix.
      - Decoding encoded DTM0 machine code recovers the original finite rule-list machine.
      - Token-code syntax is not promoted to source bytes, input encoding, trace agreement, universality, or reduction.
  - id: AIT-G5b
    title: Freeze computability-lift carrier
    depends_on:
      - AIT-G4
      - AIT-TC1
      - AIT-TC2
      - AIT-DTM0
      - AIT-DTM1
    status: open_admission_gate
    exit_evidence:
      - computability_lift_admission.md
      - computability_carrier_candidates.json
      - code/tests/test_computability_carrier_candidates.ps1
      - selected machine-readable carrier record
      - explicit remaining-import statement
    required_proofs:
      - Named syntax, program/input encodings, and execution semantics.
      - Universality and extensionality boundaries for the selected carrier.
      - Positive and negative nontriviality witnesses and an effective reduction plan.
      - Report adequacy, terminal policy, and replay closure remain distinct from the semantic predicate.
  - id: AIT-G5
    title: Global computability lift
    depends_on:
      - AIT-G5a
      - AIT-G5b
      - AIT-G4
      - AIT-TC1
      - AIT-TC2
    status: open
    required_proofs:
      - Turing-complete proposal encoding.
      - Nontrivial extensional semantic property.
      - Rice theorem reduction for total sound and complete authorizers.
  - id: AIT-G6
    title: Self-soundness lift
    depends_on:
      - AIT-G5
    status: open
    required_proofs:
      - Formal theory T and internal consistency sentence.
      - Second-incompleteness theorem under named hypotheses.
  - id: AIT-G7
    title: LLM-only authorization corollary
    depends_on:
      - AIT-G3
      - AIT-G5
      - AIT-G5c
    status: open
    required_proofs:
      - Computable LLM execution model.
      - Separation of LLM-only and externally assisted routes.
  - id: AIT-G8
    title: Attacked authorization protocol
    depends_on:
      - AIT-G3
      - AIT-G7
    status: open
    required_proofs:
      - Replayable attack corpus.
      - Scoped terminal decision protocol.

```

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/proof_program.md`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/proof_program.md`
- sha256: `e624d01a2371d6d8856a17c535ad1916abd8b1353450755c7281fe22e87b720f`
- words: 3002

```markdown
> **Recovered file.** Source: `C:\.ana\coda_university\coda_research\authorization_an_incompleteness_theory\proof_program.md` (external, read-only).
> Recovery date: 2026-10-21. Recovered verbatim; statuses below are the source's, not audited.
> Audit and comparison with this repository: [RECOVERY_NOTES.md](RECOVERY_NOTES.md).

---

# Sequential proof program

**Status:** active research program.

**AuthorityEffect:** None.

The goals are deliberately linear. A later goal cannot be closed by a
plausible essay, a green unrelated build, or a copied result. It needs
the listed predecessor artifacts and its own replay evidence. The
proposed future sealed runs are detailed in `seal_derivation_series.md`.

## AIT-PD0: Bind the Primitive Difference starting interface

**Depends on:** none.

**Status:** finite non-uniqueness model closed; J011 quotient/P0 bridge
now closed; full semantic and replay interface open.

Start from the J011-style Primitive Difference trunk, not from an
already interpreted LLM or a Turing machine. Define the minimal input:
a carrier, two unequal marks, a zero relation, the derived quotient, and
the distinction between derived quotient data and supplied reports.

**Proof needed:** Construct two model extensions with the same
Primitive Difference interface but different validity predicates or
terminal policies. This will prove that neither a contract predicate nor
an authorization act is selected by raw difference alone.

**Current evidence:**

- `formal/primitive_difference_authorization_models.lean` supplies two
  same-primitive extensions with different validity and terminal-policy
  values;
- its exact ceiling is a minimal Bool analogue, not full J011.

**Remaining exit evidence:** extend the bridge beyond the quotient to
the replay and terminal-policy carriers, add explicit positive and
negative models, and name every introduced structure. The result must
not claim that a raw mark derives computation, authorization, or physics.

## AIT-PD1: Specialize P0 to the J011 quotient

**Depends on:** AIT-PD0.

**Status:** closed rooted candidate; `lake build
AuthorizationIncompletenessTheory` succeeded on 2026-08-20.

Import the current J011 candidate's `PrimitiveDifference P`, `pdSetoid P`, and
`pdProj P`. The bridge must keep the following separation explicit:

``​`text
J011 supplies P, ZeroRel P, and the quotient report pdProj P.
The authorization program supplies valid : α -> Bool.
``​`

**Proof closed:** the bridge proves that a supplied validity predicate
splitting a `ZeroRel P` class cannot factor through `pdProj P`; it also
constructs a quotient decision under an explicitly supplied ZeroRel
constancy hypothesis.

**Axiom ceiling:** the negative quotient theorem depends on `propext`
and `Quot.sound` through J011's quotient equality theorem. The positive
quotient-lift theorem prints no axioms.

**Remaining exit evidence:** direct P0 module binding or a stable common
interface, a replay-packet carrier, and a terminal-policy carrier. The
current result is a statement-level P0 specialization, not an edit to
or import of P0.

## AIT-P0: Fix the Projection Obstruction anchor

**Depends on:** AIT-PD1.

**Status:** established for the report/validity factorization theorem in
PO-000; successor bindings open.

Use the unchanged PO-000 factorization theorem as the gate for every
subsequent lift. Do not assume that a proposal, evaluation, replay
status, or authorization can inhabit the report carrier merely because
it is named there.

**Proof needed:** for each proposed map, prove fiber constancy or show a
split-fiber countermodel and record the added report/refinement needed.

**Exit evidence:** a per-lift descent ledger whose claim IDs point to P0
or an independently replayed successor theorem. No P0 edit is allowed.

## AIT-G0: Freeze the contract vocabulary

**Depends on:** AIT-P0.

**Status:** draft vocabulary complete; theorem binding open.

Define, without metaphors:

- proposal source;
- proposal bytes and semantic interpretation;
- source-controlled report;
- local validity predicate;
- replay checker and receipt;
- terminal policy;
- soundness, completeness, local certainty, and global semantic
  certainty.

**Exit evidence:** Paper §2 and §5 plus ledger AIT-0 / AIT-3 have no
undefined conversion from a test result to semantic truth.

## AIT-G1: Prove the finite report-factorization theorem

**Depends on:** AIT-G0.

**Status:** closed finite seed; direct Lean replay on 2026-08-20 printed
no axioms for the four declarations in the file.

Prove that a validity predicate that splits a report fiber cannot factor
through the report. The proof must be polymorphic in proposal and report
types and must not assume an LLM or finite enumeration.

**Exit evidence:**

- `formal/authorization_incompleteness_core.lean`;
- theorem `split_fiber_blocks_total_authorization`;
- direct Lean replay with axiom disclosure;
- a negative and a positive finite model.

## AIT-G2: Prove the self-attestation instance

**Depends on:** AIT-G1.

**Status:** closed finite seed; direct Lean replay on 2026-08-20 printed
no axioms for the four declarations in the file.

Instantiate the theorem with a receipt that discards the contract bit.
Also exhibit a complete report that retains it. This prevents the later
paper from confusing “self-generated” with “necessarily inadequate.”

**Exit evidence:**

- `self_receipt_blocks_authorization`;
- `complete_receipt_decides_toy_contract`;
- exact statement-to-prose check in the claim ledger.

## AIT-E0: Separate logical from physical externality

**Depends on:** AIT-G1.

**Status:** closed finite model; `lake build
AuthorizationIncompletenessTheory` succeeded on 2026-08-20.

The word "external" is split into two non-equivalent claims.

``​`text
physical externality: source and evaluator have distinct site labels;
logical externality: the report, contract, checker, and policy are not
silently selected by the submitted proposal.
``​`

**Proof closed:** a complete Boolean report can be decided at the same
finite site label; a collapsed Boolean report cannot be decided at a
different site label. Thus physical separation is neither necessary nor
sufficient in this toy model. Report adequacy is the necessary theorem
condition for a total report-only decision.

**Exit evidence:**

- `formal/logical_externality_models.lean`;
- `can_authorize_requires_adequacy`;
- `physical_separation_neither_needed_nor_sufficient_for_toy_authorization`;
- explicit nonclaim that `Site` proves security, custody, or semantic
  truth.

## AIT-TC0: Separate tape control from contract and terminal policy

**Depends on:** AIT-PD0.

**Status:** closed finite model; direct Lean replay on 2026-08-20 printed
no axioms for the six printed declarations in the file.

The tiny operational model has a declared blank cell, a marked cell, and
declared `advance`, `stay`, and `halt` control outcomes. It also gives
`unread` its own observation-report type rather than treating it as a
tape symbol. It proves four strictly finite facts: an `unread` report can
hide a contract-relevant cell, the same read token admits distinct
supplied semantic adapters, a control-only `halt` report can identify two
presentations for which a supplied content contract differs, and the same
syntactic halt can feed opposite terminal policies.

This is not a new definition of a general Turing machine and does not
settle any question about P versus NP. It is the first controlled
negative example for the interpretation "halt equals authorization."

**Exit evidence:**

- `formal/tape_control_authorization_models.lean`;
- `same_read_token_allows_distinct_semantic_adapters`;
- `unread_report_blocks_content_decider`;
- `same_halt_control_blocks_control_only_decider`;
- `syntactic_halt_does_not_select_terminal_policy`;
- `controlled_turing_derivation_series.md` for the next lifts.

## AIT-TC1: Freeze the controlled Turing derivation protocol

**Depends on:** AIT-TC0 and AIT-G2.

**Status:** design.

Before asking an agent to derive a broader computation theory, freeze a
single-prompt, literature-blind experiment in a new repository. The
sealed artifact must include the prompt, model/tool configuration,
minimal interface, command environment, claim ledger, positive witness,
negative control, tests, and axiom report. Only after sealing may an
external source audit compare it with known literature.

The blind run is evidence about provenance and unpriced imported
structure. It is not evidence of mathematical novelty, independence from
training, or correctness beyond its replayed theorem. The full protocol
is in `controlled_turing_derivation_series.md`.

## AIT-TC2: Prove one controlled transition invariant and countertrace

**Depends on:** AIT-TC0.

**Status:** closed finite model; direct Lean replay on 2026-08-20 printed
no axioms for its six listed declarations.

The finite carrier has four explicitly named configurations. Its declared
table realizes `advance`, `stay`, and `halt`, preserves the supplied
`cleanTerminalContract`, and violates the separately supplied
`markedCellContract` on the named `runningMarked` countertrace. Two
terminal configurations share a `stay` control report while the latter
contract distinguishes them.

This is the desired SEAL-TC-02 shape: transition preservation is a
theorem about a named table and named contract, while non-preservation
is a named countertrace. It is neither a universal theory of transition
systems nor a general Turing-machine result.

**Exit evidence:**

- `formal/tape_transition_invariant_models.lean`;
- `transition_exposes_advance_stay_and_halt`;
- `transition_preserves_clean_terminal_contract`;
- `marked_contract_countertrace`;
- `transition_does_not_preserve_marked_cell_contract`;
- `shared_stay_control_blocks_control_only_contract_decider`.

## AIT-G3a: Finite replay-packet binding model

**Depends on:** AIT-G2 and AIT-E0.

**Status:** closed finite model; it is not a production packet.

The rooted Lean model supplies a trust root outside the source submission,
structurally binds a receipt to the exact submission, recomputes the
verification outcome on replay, and keeps terminal policy separate from
verification. It demonstrates four attacks in its finite carrier:

- an invalid payload paired with a source-controlled `selfPass` flag is
  contract-rejected;
- checker, schema-version, and contract-version substitutions are
  binding-rejected; and
- a payload substituted after receipt issuance is binding-rejected.

Its equality check is structural equality, not a hash. It makes no claim
about collision resistance, verifier soundness, custody, physical
independence, or deployment security.

**Exit evidence:**

- `formal/replay_packet_binding_models.lean`;
- `self_pass_cannot_authorize_invalid_content`;
- `checker_substitution_is_binding_rejected`;
- `replayed_status_requires_bound_submission`;
- `terminal_policy_is_not_selected_by_verification`.

## AIT-G3: Bind a real replay packet

**Depends on:** AIT-G3a.

**Status:** closed bounded replay packet on 2026-08-20.

The concrete packet at
`code/replay_packet/packet_manifest.json` binds immutable
SHA-256 digests for proposal, contract, terminal policy, evaluator,
entrypoint, Lean model, its direct formal dependency, and Lean toolchain.
It names PowerShell JSON parsing, the Lean toolchain, the replay command,
and its trusted-computing-base assumptions. The evaluator ignores the
source-provided pass Boolean. Its twenty-one mutation cases reject altered
bytes, path escape, every bound artifact role, schema and parser
substitution, declared-outcome substitution, terminal-policy
substitution, and command substitution. The integration test compiles the
target-local two-source Lean closure after packet verification succeeds.

The result is bounded by its stated trust root. The manifest is an input
that must be fixed outside proposal-controlled bytes; it does not
authenticate itself. SHA-256 collision resistance, evaluator-to-Lean
correspondence, runtime integrity, and custody remain explicit
assumptions rather than consequences of a passing replay.

**Exit evidence:** `code/replay_packet/`; its unit and integration
tests; and the packet README. The bounded packet is not a production
security or independent-custody protocol.

## AIT-G4: Formalize report adequacy for an executable contract

**Depends on:** AIT-G3.

**Status:** closed finite executable adequacy model on 2026-08-20.

For the finite marked-cell contract,
`AdequateFor fullConfigurationReport markedCellContract` is
proved in Lean, while
`control_report_not_adequate_for_marked_cell_contract`
exhibits the shared stay-report fiber that splits the contract. The
same model supplies a scoped full-configuration decision and a named
countertrace. The byte-bound evaluator recomputes those facts and emits
`open_due_to_inadequate_report` for the control-only route.
Its terminal policy remains `open`; it does not convert a finite
local check into authority.

This closes one finite contract/report pair only. The contract semantics,
the PowerShell evaluator's correspondence to Lean, and every wider
semantic interpretation remain explicit inputs or open obligations.

**Exit evidence:** `formal/tape_transition_invariant_models.lean`,
the bounded packet, its positive replay, and its negative mutation
corpus.

## AIT-G5a: Transport a class-relative no-decider boundary

**Depends on:** no earlier AIT claim.

**Status:** closed abstract transport; it is not a Rice theorem.

The rooted Lean file defines a decision class explicitly rather than
using every Boolean-valued function as if it were computable. It proves:

``​`text
source no total allowed decider
  + validity-preserving reduction into proposals
  + closure of allowed proposal authorizers under reduction
  -> no total allowed proposal authorizer.
``​`

The theorem has no axiom dependencies, but its three nontrivial inputs
remain inputs. In particular, no source undecidability theorem, program
syntax, universal evaluator, or computable-function class has yet been
instantiated.

**Exit evidence:**

- `formal/global_computability_lift_models.lean`;
- `no_source_decider_blocks_total_authorizer`;
- explicit statement that the decision classes, reduction, and source
  no-decider premise remain to be realized by AIT-G5.

## AIT-G5c: Derive the terminalization consequence

**Depends on:** AIT-G5a.

**Status:** closed abstract terminalization consequence; it is not a
Rice theorem.

The rooted Lean file shows that an allowed `authorized` bit becomes a
Boolean decider when it is acceptance-sound and acceptance-complete. It
then combines that fact with the supplied class-relative no-decider
premise. Separately, rejection soundness plus the absence of an
`unresolved` result entails acceptance completeness. Therefore, under
the named no-decider and allowed-membership premises, a terminalizer
cannot jointly be acceptance-sound, rejection-sound, and closed.

The same module proves a finite Boolean fixture that is closed and
two-sided sound. This fences the result: an unresolved result is not
universally required; it is the remaining sound route only under an
actual no-decider boundary. Four listed bridge theorems print `propext`,
and the two-sided-closure theorem prints no axioms.

**Nonclaim:** this does not instantiate a program carrier, prove a
source undecidability theorem or Rice's theorem, model an LLM, or infer
a physical/custodial externality boundary.

**Exit evidence:**

- `formal/terminal_authorization_boundary_models.lean`;
- `acceptance_bit_decides_of_sound_complete`;
- `no_total_decider_blocks_closed_two_sided_terminalization`;
- `finite_closed_terminalizer_remains_possible`; and
- the named Lake build with its printed axiom report.

## AIT-DTM0: Direct finite-rule operational seed

**Depends on:** AIT-TC2.

**Status:** closed finite-rule operational seed on 2026-08-20.

The rooted Lean module defines a finite rule-list machine with an
unbounded total tape, left-biased lookup, a fuel-bounded evaluator, a
designated halt state, and distinct halted, stuck, and fuel-exhausted
results. It proves the exact syntactic terminal condition and a
one-transition write-and-halt fixture. It also proves that the halt
result does not choose a supplied terminal policy.

The source has no sorry or admit marker. Its blank/absence and
write/reaches-halt fixture declarations print no axioms; the generic
terminal and policy declarations plus the closed stuck/fuel fixtures
print propext. This is recorded rather than treated as an axiom-free or
universal result.

**Nonclaim:** the module has no byte parser, universal machine,
Turing-completeness theorem, extensional property, reduction, or
halting-problem result.

**Exit evidence:** formal/direct_turing_machine_models.lean,
computability_carrier_candidates.json, its mutation test, and the
named Lake build.

## AIT-DTM1: Finite token-code grammar for the direct machine

**Depends on:** AIT-DTM0.

**Status:** closed finite token-code syntax lift; `lake build
AuthorizationIncompletenessTheory` succeeded on 2026-08-21.

The finite DTM0 rule-list carrier now has a declared `List Nat` grammar:
one halt-state token followed by complete five-token rule frames for the
state, scanned symbol, next state, written symbol, and movement. The
decoder consumes the whole list and rejects an empty header, a truncated
frame, an invalid symbol tag, or an invalid movement tag.

**Proof closed:** `decodeMachine_encodeMachine` proves that decoding the
emitted finite token code recovers the same DTM0 `Machine`. The tag
round-trip theorems print no axioms; the rule-list/machine round trips and
the four malformed-code fixtures print `propext`.

**Nonclaim:** the code is a finite natural-number token grammar, not a
byte format, source-file parser, configuration/input encoding,
parser-to-execution agreement theorem, universal machine, or reduction.

**Next exit evidence:** a separately typed configuration/input grammar
and a bounded trace-agreement theorem. Those remain needed before the
syntax-and-encoding admission field can close.

## AIT-G5b: Admit a computability carrier

**Depends on:** AIT-G4, AIT-TC1, AIT-TC2, AIT-DTM0, and AIT-DTM1.

**Status:** open admission gate.

Before invoking Rice's theorem, freeze one actual proposal language and
semantic interface. An arbitrary-program claim needs named syntax and
encodings, execution semantics, a universality witness, an extensional
property, nontrivial witnesses, an effective reduction, the
report/authorization split, and replay closure. A finite transition
table, a research draft, or a blind derivation run is a candidate source
for this work; none is an arbitrary-program class merely by being
suggestive.

The required record is maintained in computability_lift_admission.md and
computability_carrier_candidates.json. It retains the direct finite-rule
seed and its finite token-code successor, PO-022, PO-023, and the present
finite packet with their distinct proof ceilings. The candidate test rejects
a selected or admitted record while any field remains open or partial. No
candidate has been selected or promoted by this goal.

**Exit evidence:** a selected, machine-readable carrier record with all
eight admission fields, an explicit statement of the remaining unproved
imports, and a replayable validation of that record.

## AIT-G5: Establish the global computability lift

**Depends on:** AIT-G5a, AIT-G5b, AIT-G4, AIT-TC1, and AIT-TC2.

**Status:** open.

Choose an explicit Turing-complete proposal language and a nontrivial
extensional property. Prove that a total sound-and-complete authorizer
for that property would decide the corresponding semantic property.
Discharge the contradiction by a formalized Rice theorem or a fully
audited reduction to a mechanized computability library.

**Proof needed:** all of the following are mandatory:

- computable proposal encoding;
- exact extensional semantic predicate;
- positive and negative witnesses for nontriviality;
- totality, soundness, and completeness definitions;
- reduction and theorem citation / formal binding.

**Exit evidence:** a theorem whose quantifiers are visible in Lean and
whose paper sentence says “arbitrary programs in this language,” not
“all conceivable claims.”

**Complexity fence:** this lift neither defines nor resolves P versus NP.
SEAL-TC-05 studies a fixed verifier and supplied witness; any complexity
claim would additionally require a uniform encoding, resource model,
and reduction at its own claim ID.

## AIT-G6: Establish the self-soundness lift

**Depends on:** AIT-G5.

**Status:** open.

Model a recursively axiomatized authorization theory `T`, define the
relevant consistency or reflection sentence, and prove the exact
second-incompleteness boundary under named derivability assumptions.

**Proof needed:** an explicit formal-system encoding or a verified
bridge to an established proof assistant library. Do not use “Goedel” as
a slogan for a statement not covered by its hypotheses.

**Exit evidence:** theorem, hypothesis audit, and an example that shows
why an external meta-theory moves rather than removes the trust boundary.

## AIT-G7: Bind the LLM corollary

**Depends on:** AIT-G3, AIT-G5, and AIT-G5c.

**Status:** open.

Define an LLM deployment as a computable or seed-indexed proposal
source with explicit tool boundaries. Prove the dichotomy:

``​`text
LLM-only total semantic authorization
  -> violates AIT-G5,
or
authorization consumes an independent oracle/checker/policy input
  -> the LLM is not the sole authorization source.
``​`

**Exit evidence:** model definition, reduction, and a corpus of
counterexamples showing that local proof checking remains allowed.

AIT-G6 is a separate metatheoretic reinforcement. It is required before
the paper claims the stronger self-soundness conclusion, but it is not a
hidden premise of the Rice-based global semantic boundary in this
section.

## AIT-G8: Build and attack an authorization protocol

**Depends on:** AIT-G3 and AIT-G7.

**Status:** open.

Implement a small proposal -> checker -> receipt -> terminal-policy
pipeline. Run producer-controlled parser, checker, schema, version, and
hash substitution attacks. Include the policy path for `authorized`,
`rejected`, and `open` outcomes.

**Exit evidence:** all attacks are replayed and rejected or routed to
`open`; an independent reviewer can reproduce the receipt from frozen
inputs; the claim ledger assigns every final decision a scope.

## Stopping condition

The paper may state the global LLM conclusion as a proved in-tree result
only after AIT-PD0, AIT-PD1, AIT-P0, AIT-E0, AIT-TC0, AIT-TC1, AIT-TC2,
AIT-DTM0, AIT-DTM1, and AIT-G0 through AIT-G5, including AIT-G3a, AIT-G5a,
AIT-G5b, and AIT-G5c, plus AIT-G7,
have all closed under their stated evidence. AIT-G6 must also close
before the paper claims its separate self-soundness conclusion; it is
not smuggled in as a premise of the Rice-based LLM result. AIT-G8 is the
additional deployment-protocol branch. Until the relevant goals close,
the finite theorems are proved, the global theorem is a standard cited
result with a planned local formalization, and the LLM corollary remains
conditional on its explicit model.

**AuthorityEffect:** None.

```

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/README.md`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/README.md`
- sha256: `91328fd3a5cb77eecc38bc666c6a912325e48d7e878cf391c628308fbc8be03a`
- words: 1204

```markdown
> **Recovered file.** Source: `C:\.ana\coda_university\coda_research\authorization_an_incompleteness_theory\README.md` (external, read-only).
> Recovery date: 2026-10-21. Recovered verbatim; statuses below are the source's, not audited.
> Audit and comparison with this repository: [RECOVERY_NOTES.md](RECOVERY_NOTES.md).

---

# Authorization as an Incompleteness Theory

**Status:** research prospectus, proof program, rooted finite Lean
results, bounded replay packet, and finite token-code syntax lift, v0.9

**AuthorityEffect:** None.

This directory develops a theorem program about the boundary between a
proposal source, an evaluator, a replay checker, and a final authorizer.
It starts at the Primitive Difference interface and builds toward a
future impossibility theorem through a series of separately sealed,
replayable derivations. It is not yet that final paper.

## Central result

The program targets the following two-layer result.

1. A report-only authorizer cannot be both sound and complete for a
   validity predicate that distinguishes two proposals with the same
   report. PO-000 is the fixed formal anchor; this directory carries a
   corroborating self-contained finite seed that replayed on 2026-08-20.
2. For arbitrary programs in a Turing-complete proposal language, no
   total computable authorizer can be both sound and complete for a
   nontrivial semantic property. This is the Rice-theorem lift and is
   an explicit next proof obligation, not yet a local Lean theorem.

The practical conclusion is deliberately precise: an LLM can propose,
can run bounded checks, and can participate in a replay. The target
theorem says that it cannot, by source-controlled output alone, provide
total semantic authorization of arbitrary proposals. A bounded
authorization may be real, but it is conditional on an independently
fixed contract, checker, and trust boundary.

## Contents

| File | Role |
| --- | --- |
| [authorization_incompleteness_theory.md](authorization_incompleteness_theory.md) | Research-paper draft and direct answer to the externality question |
| [authorization_incompleteness_theory_claim_ledger.md](authorization_incompleteness_theory_claim_ledger.md) | Claim status, evidence, and nonclaims |
| [authorization_incompleteness_theory_change_log.md](authorization_incompleteness_theory_change_log.md) | Version history and current formal-scope changes |
| [formal_binding_manifest.md](formal_binding_manifest.md) | Producer-side source/hash/declaration binding for finite Lean claims |
| [proof_program.md](proof_program.md) | Strictly ordered proof goals and closure criteria |
| [goals.yaml](goals.yaml) | Machine-readable dependency graph for the proof program |
| [computability_lift_admission.md](computability_lift_admission.md) | Gate that freezes a real program carrier before any Rice-style lift |
| [computability_carrier_candidates.json](computability_carrier_candidates.json) | Candidate inventory whose test forbids premature admission |
| [seal_derivation_series.md](seal_derivation_series.md) | Proposed Primitive Difference to authorization series |
| [controlled_turing_derivation_series.md](controlled_turing_derivation_series.md) | Tape/read/move/halt control experiments and their proof ceilings |
| [evidence/source_map.md](evidence/source_map.md) | What existing CODA and sealed-tag material supports, and what it does not |
| [formal/authorization_incompleteness_core.lean](formal/authorization_incompleteness_core.lean) | Small, axiom-free finite information core |
| [formal/direct_turing_machine_models.lean](formal/direct_turing_machine_models.lean) | Direct finite-rule syntax and fuel-bounded execution seed; not a universal machine |
| [formal/direct_turing_machine_token_code_models.lean](formal/direct_turing_machine_token_code_models.lean) | Finite token-code grammar and parser round trip for the DTM0 rule-list carrier; not bytes or an input encoding |
| [formal/global_computability_lift_models.lean](formal/global_computability_lift_models.lean) | Axiom-free class-relative transport from source undecidability to authorization impossibility |
| [formal/logical_externality_models.lean](formal/logical_externality_models.lean) | Finite model showing physical separation is neither necessary nor sufficient for a bounded authorization |
| [formal/primitive_difference_authorization_models.lean](formal/primitive_difference_authorization_models.lean) | Finite same-primitive / different-policy countermodel |
| [formal/primitive_difference_p0_bridge.lean](formal/primitive_difference_p0_bridge.lean) | J011 Primitive Difference quotient specialized to the P0 factorization boundary |
| [formal/replay_packet_binding_models.lean](formal/replay_packet_binding_models.lean) | Finite structural trust-root, receipt-binding, replay, and terminal-policy model; not cryptographic or custodial security |
| [formal/tape_control_authorization_models.lean](formal/tape_control_authorization_models.lean) | Finite read-control, halt-control, semantic-adapter, and content-contract countermodel |
| [formal/tape_transition_invariant_models.lean](formal/tape_transition_invariant_models.lean) | Finite transition table with one proved supplied-contract invariant, one named countertrace, and a control-report P0 boundary |
| [formal/terminal_authorization_boundary_models.lean](formal/terminal_authorization_boundary_models.lean) | Conditional no-decider terminalization consequence, fenced by a finite closed Boolean terminalizer |
| [formal/README.md](formal/README.md) | Lean replay command and evidence boundary |
| [code/replay_packet/README.md](code/replay_packet/README.md) | Bounded SHA-256 replay packet, evaluator, tamper corpus, and trust boundary |
| [code/tests/test_computability_carrier_candidates.ps1](code/tests/test_computability_carrier_candidates.ps1) | Validates candidate ceilings and rejects premature admission mutations |

## Projection Obstruction anchor

PO-000 is the constraint every later authorization lift must meet. For
each proposed map out of an underlying carrier `X` through a report
`p : X -> M`, ask whether it is constant on the fibers of `p`.

- A report-level evaluation must descend through `p`.
- A report-level authorization must descend through `p`.
- If either splits a fiber, it must retain the underlying distinction,
  refine the report, consume a separately declared input, or return
  `open`.

The new program does not push proposal, evaluation, or authorization
through the boundary by naming it so. It treats descent as a proof
obligation at every lift.

The global route has a separate carrier-admission gate. A finite tape
experiment can expose a missing distinction or prove a finite invariant,
but it cannot turn itself into an arbitrary-program theorem. The named
language, evaluator, semantic property, reduction, and replay boundary
must be frozen before the Rice lift begins.

The direct route now has a finite token grammar for its rule-list machine:
one halt-state token and complete five-token rule frames round trip through
the declared parser, while empty, truncated, invalid-symbol, and
invalid-movement code is rejected. It still has no source-byte format,
input/configuration encoding, parser-to-execution agreement, universality,
or reduction.

## Fast replay

From the repository root:

``​`powershell
Set-Location lean4\genx
lake build AuthorizationIncompletenessTheory
``​`

The named target built successfully on 2026-08-21 (40 jobs, including
the current J011 candidate quotient import closure). The three standalone
seed modules plus the logical-externality model and generic reduction
transport, structural replay-packet theorems, and finite transition-model
theorems print no axioms. The J011 quotient bridge's negative theorems
depend on `propext` and `Quot.sound`, exactly as the underlying quotient
equivalence does; its positive quotient-lift theorem prints no axioms.
The direct finite-rule Turing-style seed prints `propext` for its generic
halt equivalences and closed stuck/fuel fixtures, and no axioms for its
closed blank/write/reaches-halt fixtures; it is not a byte encoding,
universal-machine, or Rice-theorem result.
The DTM1 token-code tags round trip with no axiom dependencies; its
rule-list and machine parser round trips plus malformed-code fixtures print
`propext`. They are a finite `List Nat` grammar, not a byte parser, input
encoding, trace-agreement theorem, or universality result.
The conditional terminalization bridge prints `propext` for its
acceptance-bit/no-decider consequences and finite Boolean fixture, while
its closed-two-sided-to-acceptance-complete bridge has no axioms. It
requires a supplied no-decider premise and allowed-class membership; the
Boolean fixture confirms that a closed local terminalizer remains
possible for a decidable contract.
PO-000 remains the established formal anchor for the research program:
the bridge is a statement-level specialization, not a replacement or
amendment. No green build establishes the later Rice or Goedel lifts.

The bounded packet can be replayed from the repository root with
`code/replay_packet/verify_transition_packet.ps1`. It binds a
finite proposal, contract, policy, evaluator, entrypoint, and a Lean
model/direct-dependency closure with its exact Lean toolchain. Its
terminal remains open. The packet demonstrates a
logical replay boundary under named assumptions; it does not prove
independent custody, hash collision resistance, evaluator soundness, or
semantic correspondence to Lean.

## Relationship to existing work

This is a successor research program, not a retrofit of Paper 0 or
NSA-000.

- PO-000 supplies the already-realized report/fiber factorization
  boundary.
- NSA-000 identifies a selection boundary but explicitly leaves the
  general evaluation-and-authorization impossibility theorem open.
- The authority-firewall paper gives an architectural type separation
  and explicitly retains verifier soundness as an external trust-root
  problem.
- PO-022 and PO-023 provide the prior finite-presentation and stop-bit
  research designs; their current Lean companions are `True` scaffolds,
  not formal support for this program.
- `19L57G1@sealed-derivation-v1` is cited only as a sealed record that
  mechanical gates do not discharge semantic claim correspondence. No
  derivation material is copied from that repository.

**AuthorityEffect:** None.

```

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/RECOVERY_NOTES.md`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/RECOVERY_NOTES.md`
- sha256: `5dad45fcdbfad97857e04e1941401c03974a8a7ebe0ddc4a2555c87d60a0e01f`
- words: 7674

```markdown
# Recovery notes: authorization as an incompleteness boundary

**Recovery date:** 2026-10-21. **Branch:** `auth-prose`. **Scope:** the prose half of the package.

Source: `C:\.ana\coda_university\coda_research\authorization_an_incompleteness_theory` (42 files, about 457 KB, read-only). The formal, code and evidence half (`formal/`, `code/`, `evidence/`, `*.json`, `formal_binding_manifest.md`, the PowerShell tooling) is recovered by the parallel branch `auth-formal`; this directory holds the prose half and this audit. Nothing in the source folder was executed.

Every recovered file keeps its source body byte-for-byte after a provenance header, and states "recovered verbatim; statuses below are the source's, not audited". The audit lives only in this file. Statuses in the recovered files (proved, closed, rooted, replayed) are the source's own words.

## 0. What the source is, and how it relates to what the repository already cites

- The package is a v0.14 research prospectus dated 2026-08-21: Primitive Difference to authorization to Turing-machine control experiments to a Rice-style lift. It is the earliest attempt in the user's own work to leave Genesis for computability: it never reaches a universal machine, and it says so (`computability_lift_admission.md`, `README.md:86-91`).
- The repository cites this package only as F000.S001 (`omega_engine_atlas/.../F000_finite/S001_authorization_and_incompleteness/001_authorization_an_incompleteness_theory`, external). TFQ-0327..0332 (`dag/derivations/04_authorization/`) summarise a **later atlas book** of that shelf: its chapters 01-06, gap ids `S001-GAP-*`, and Lean/Python names `ReportFactorization.lean`, `DescentAuthority.lean`, `TuringBarrier.lean`, `replay_fiber.py`, `MHC1`..`MHC5`. None of those names occurs in this source, and none of this source's names (`split_fiber_blocks_total_authorization`, `no_source_decider_blocks_total_authorizer`, `AIT-DTM0`, ...) occurs in the repository. The two are different versions of one line of work, so the repository holds the shelf-level frame and none of the theorem content recovered here.
- Two id schemes coexist in the source and collide: the ledger numbers AIT-0..AIT-9 (AIT-3 a definition, AIT-4 a proof checker), the proof program numbers AIT-G0..AIT-G8 (AIT-G3 the replay packet, AIT-G4 report adequacy). Only AIT-1=G1, AIT-2=G2, AIT-5=G5, AIT-6=G6 and AIT-7=G7 coincide; AIT-8 (a corollary) and AIT-G8 (the protocol that would support it) are related but not the same. This file uses the ledger spelling and gives both where they coincide.

Line coordinates below are **source** lines. A recovered line is the source line plus 6 (plus 4 for `goals.yaml`), because of the provenance header. File keys:

| Key | File (under `atlas/papers/foundations/authorization_incompleteness/`) |
| --- | --- |
| README | `README.md` |
| PAPER | `authorization_incompleteness_theory.md` |
| LEDGER | `authorization_incompleteness_theory_claim_ledger.md` |
| LOG | `authorization_incompleteness_theory_change_log.md` |
| CTS | `controlled_turing_derivation_series.md` |
| CLA | `computability_lift_admission.md` |
| SAS | `seal_derivation_series.md` |
| PP | `proof_program.md` |
| GOALS | `goals.yaml` |
| S-TH-P | `_support/authorization_incompleteness_theory_update_packet.md` |
| S-TH-D | `_support/authorization_incompleteness_theory_red_team_dialogue_raw.md` |
| S-G5C-P | `_support/authorization_incompleteness_g5c_terminalization_update_packet.md` |
| S-G5C-D | `_support/authorization_incompleteness_g5c_terminalization_red_team_dialogue_raw.md` |
| S-DTM1-P | `_support/authorization_incompleteness_dtm1_token_code_update_packet.md` |
| S-DTM1-D | `_support/authorization_incompleteness_dtm1_token_code_red_team_dialogue_raw.md` |
| S-DTM2-P | `_support/authorization_incompleteness_dtm2_input_execution_update_packet.md` |
| S-DTM2-D | `_support/authorization_incompleteness_dtm2_input_execution_red_team_dialogue_raw.md` |

## 1. Files recovered

| Recovered file | Role |
| --- | --- |
| `README.md` | directory README of the source (stale: still says v0.9) |
| `authorization_incompleteness_theory.md` | the paper, v0.14 |
| `authorization_incompleteness_theory_claim_ledger.md` | claim ledger, AIT-0..AIT-9 |
| `authorization_incompleteness_theory_change_log.md` | change log v0.1..v0.14 |
| `controlled_turing_derivation_series.md` | SEAL-TC-00..08 controlled Turing ladder and blind protocol |
| `computability_lift_admission.md` | AIT-G5b admission gate (eight fields) |
| `seal_derivation_series.md` | SEAL-AIT-00..08 derivation plan |
| `proof_program.md` | AIT-PD0..AIT-G8 goals |
| `goals.yaml` | machine-readable dependency graph of those goals |
| `_support/ (8 files)` | four producer-side Stage-0 dialogues and four update packets (direct machine, G5c, DTM1, DTM2) |
| `RECOVERY_NOTES.md` | this file |

The relative links inside the recovered files (to `formal/`, `code/`, `evidence/`) point at material recovered by `auth-formal`; they resolve only once that branch is merged.

## 2. Inventory

Every theorem, definition, claim id, derivation step, series item and goal of the prose half. Classification is against this checkout: **PRESENT** means the same content is already here (location given), **PARTIAL** means a real piece of it is here (what is missing is stated), **ABSENT** means nothing of it is here.

**Totals: 101 items; PRESENT 4, PARTIAL 29, ABSENT 68.**

### A. Claim-ledger and proof-program claims (32 items: PRESENT 3, PARTIAL 12, ABSENT 17)

| ID | Item | Source (file:line) | Repo status | Where in repo / what is missing | Recovered to (key:line) |
| --- | --- | --- | --- | --- | --- |
| AIT-0 | Definition: total certainty = soundness and completeness on a named domain and predicate | LEDGER:18; PAPER:209-211 | ABSENT | No definition of certainty in dag/ or papers/; TFQ-0330 uses terminals without defining it. | LEDGER:24; PAPER:215-217 |
| AIT-PD0 | Two extensions of one primitive interface with different validity and terminal policy | LEDGER:19; PP:12-39; GOALS:5-15 | PARTIAL | Supplied-validity-bit discipline is in TFQ-0328 and TFQ-0332 (prose). The two-extension model is absent. The interface itself is in lean4/PrimitiveDifference.lean (ObstructionCore.PrimitiveDifference). | LEDGER:25; PP:18-45; GOALS:9-19 |
| AIT-PD1 | J011 quotient report pdProj: a validity predicate splitting a ZeroRel class cannot factor through it | LEDGER:20; PAPER:155-162; PAPER:244-265; PP:41-68; GOALS:24-37 | PARTIAL | TFQ-0332 names AIT-PD1 as a statement-level specialization with a supplied valid bit; no theorem. Interface present (lean4/PrimitiveDifference.lean: PrimitiveDifference, ZeroRel, classOf_eq_iff_zeroRel). The one-argument factor-through lemma is absent; deltaFactor_exists_iff_deltaCongruent is the two-argument analogue. J011_minimal_publication is not in this checkout. | LEDGER:26; PAPER:161-168; PAPER:250-271; PP:47-74; GOALS:28-41 |
| AIT-P0 | PO-000: a validity predicate splitting a report fiber has no decision by the report alone | LEDGER:21; PP:70-86; GOALS:38-47 | PRESENT | PG-HISTORY-REPORT-CRITERION (factor through report iff constant on fibers), PG-COLLAPSE-BARRIER. PO-000 itself (AuthorizationBoundary.no_report_decision) is external to this checkout. | LEDGER:27; PP:76-92; GOALS:42-51 |
| AIT-1 (= AIT-G1) | Split report fiber blocks every report-only total authorizer; equality-chain proof | LEDGER:22; PAPER:213-242; PP:108-124; GOALS:48-55 | PRESENT | PG-HISTORY-REPORT-CRITERION and PGW-REPLAY-NECESSITY (TFQ-0426: an auditor that sees only pi). The trunk statement is more general (iff, uniqueness). The Bool-validity "authorization" wording is not stated. | LEDGER:28; PAPER:219-248; PP:114-130; GOALS:52-59 |
| AIT-2 (= AIT-G2) | Constant self-receipt cannot decide a Bool packet; a bit-retaining report can | LEDGER:23; PAPER:267-279; PP:126-141; GOALS:56-63 | PARTIAL | PGW-REPLAY-NECESSITY is the auditor instance. The constant-receipt toy and the positive complete-receipt witness are absent. | LEDGER:29; PAPER:273-285; PP:132-147; GOALS:60-67 |
| AIT-E0 | Physical separation is neither necessary nor sufficient for bounded authorization (site-label toy) | LEDGER:24; PAPER:164-197; PP:143-170; GOALS:64-76 | PARTIAL | TFQ-0329 records that authorization is not treated as requiring an external host. The finite countermodel is absent. | LEDGER:30; PAPER:170-203; PP:149-176; GOALS:68-80 |
| AIT-TC0 | Tape control: read token, unread report, halt outcome and terminal policy are separate; control-only report splits a content contract | LEDGER:25; PAPER:395-441; PP:172-199; GOALS:77-92 | ABSENT | The presentation-versus-class and absence-versus-symbol disciplines exist (PGW-PRESENTATION-NOT-EXPRESSIVE-LIFT, PGW-PREGENESIS-GRAMMAR); nothing about read, halt or policy. | LEDGER:31; PAPER:401-447; PP:178-205; GOALS:81-96 |
| AIT-TC1 | Frozen blind-derivation protocol (freeze, seal, post-seal literature audit) | LEDGER:26; PP:201-217; GOALS:93-105; CTS:369-405; CTS:46-63 | PARTIAL | Practice present: sealed Genesis 19L57G1, the second derivation and its post-seal audits (TFQ-0486, PGW-GENESIS-THREE-AXIS-VERDICT, PGW-RUNG0-INHERITANCE-REPLAY). The written protocol is absent. | LEDGER:32; PP:207-223; GOALS:97-109; CTS:375-411; CTS:52-69 |
| AIT-TC2 | Four-configuration transition table: one contract preserved, one countertrace, full report adequate, control report not | LEDGER:27; PAPER:442-451; PP:219-245; GOALS:106-122 | ABSENT | Conceptual analogues only (PG-GEN-NO-RETURN, PG-GEN-ONGOING-OBSTRUCTION, obstruction persistence in PG-GEN-REWRITING-COMMUTATION). | LEDGER:33; PAPER:448-457; PP:225-251; GOALS:110-126 |
| AIT-DTM0 | Direct finite-rule machine: total tape, left-biased lookup, fuel-bounded evaluator, halted/stuck/fuel-exhausted | LEDGER:28; PAPER:453-462; PP:390-415; GOALS:196-210; CTS:183-202 | ABSENT | No operational Turing-style semantics in dag/, papers/ or lean4/. lean4/HaltingQuotient.lean is a three-point pigeonhole fact (PO-023-C1/C2 in traceability_matrix.md), with no machine. | LEDGER:34; PAPER:459-468; PP:396-421; GOALS:200-214; CTS:189-208 |
| AIT-DTM1 | Finite List Nat token code for DTM0 machines; decodeMachine_encodeMachine; four rejection fixtures | LEDGER:29; PAPER:464-473; PP:417-441; GOALS:211-223; CTS:204-231 | ABSENT | No machine encoding anywhere in the repository. | LEDGER:35; PAPER:470-479; PP:423-447; GOALS:215-227; CTS:210-237 |
| AIT-DTM2 (planned) | Length-delimited initial-input request grammar and result-level agreement with DTM0 | S-DTM2-P:1-119; S-DTM2-D:1-138 | ABSENT | Planned in the source only: seven target theorems named, no Lean file, and no entry in ledger, proof program, goals.yaml, change log or paper. | S-DTM2-P:7-125; S-DTM2-D:7-144 |
| AIT-G3a | Finite structural replay model: trust root, exact submission, receipt, four substitution attacks | LEDGER:30; PAPER:607-618; PP:247-274; GOALS:123-139 | PARTIAL | TFQ-0505 (Alpha M1-M8: License bound to source, target, measure and bounds; mismatches refused) and TFQ-0331 (packet attached to a named terminal). The structural trust-root/receipt model is absent. | LEDGER:36; PAPER:613-624; PP:253-280; GOALS:127-143 |
| AIT-G3 | Byte-bound SHA-256 replay packet, 23 unit cases, 21 rejected mutations | LEDGER:31; PAPER:619-628; PP:276-302; GOALS:140-153 | PARTIAL | TFQ-0216 and TFQ-0217 (replay hash; a digest does not widen the statement). The packet itself is code-half material. | LEDGER:37; PAPER:625-634; PP:282-308; GOALS:144-157 |
| AIT-G4 | Executable report adequacy: full report adequate, control-only report routes to open | LEDGER:32; PAPER:503-517; PP:304-327; GOALS:154-166 | ABSENT | - | LEDGER:38; PAPER:509-523; PP:310-333; GOALS:158-170 |
| AIT-G5a | Class-relative transport of a no-decider boundary through a validity-preserving reduction | LEDGER:33; PAPER:311-321; PP:329-355; GOALS:167-179 | ABSENT | - | LEDGER:39; PAPER:317-327; PP:335-361; GOALS:171-183 |
| AIT-G5c | Terminalization consequence: no closed two-sided sound terminalizer under a no-decider premise; Boolean fixture | LEDGER:34; PAPER:323-341; PP:357-389; GOALS:180-195 | PARTIAL | Terminal vocabulary only (TFQ-0330: authorized, rejected, unresolved, refused, not admitted). No theorem. | LEDGER:40; PAPER:329-347; PP:363-395; GOALS:184-199 |
| AIT-G5b | Computability-carrier admission gate (eight frozen fields) | LEDGER:35; PP:443-467; GOALS:224-243; CLA:1-120 | PARTIAL | TFQ-0330 cites S001-GAP-MHC3-MHC5: proposal-language coverage, ordinary-computable decision-class binding and replayed custody. These are three of the eight fields, by name only. | LEDGER:41; PP:449-473; GOALS:228-247; CLA:7-126 |
| AIT-3 | Logical authorization boundary: fixed contract, checker, semantics and replay root outside proposal-controlled content | LEDGER:36; PAPER:164-211; PAPER:580-632 | PARTIAL | TFQ-0329 (no forced external host) and TFQ-0331; the stated definition is absent. | LEDGER:42; PAPER:170-217; PAPER:586-638 |
| AIT-4 | Local proof checker decides a fixed proof-object language (Necula 1997) | LEDGER:37 | ABSENT | External citation; no counterpart. | LEDGER:43 |
| AIT-5 (= AIT-G5) | Rice lift: no total computable sound-and-complete authorizer for a nontrivial extensional property | LEDGER:38; PAPER:299-309; PP:469-496; GOALS:244-256; CTS:325-338 | ABSENT | No Rice or halting statement in dag/ or lean4/. Mathlib carries ComputablePred.rice, rice₂ and halting_problem (see section 4). | LEDGER:44; PAPER:305-315; PP:475-502; GOALS:248-260; CTS:331-344 |
| AIT-6 (= AIT-G6) | Second-incompleteness self-soundness boundary | LEDGER:39; PAPER:343-357; PP:498-513; GOALS:257-264; CTS:340-352 | ABSENT | Mathlib has only the Goedel beta function, no incompleteness theorem. | LEDGER:45; PAPER:349-363; PP:504-519; GOALS:261-268; CTS:346-358 |
| AIT-7 (= AIT-G7) | LLM-only corollary: a computable proposal source cannot supply total semantic authorization | LEDGER:40; PAPER:519-554; PP:515-538; GOALS:265-274; CTS:354-367 | PARTIAL | TFQ-0330 names AIT-7 and forbids citing it as closed; no statement. | LEDGER:46; PAPER:525-560; PP:521-544; GOALS:269-278; CTS:360-373 |
| AIT-8 | A passing replay licenses only the policy scope of an independently fixed checker | LEDGER:41; PAPER:580-632 | PARTIAL | TFQ-0506 (zero residual, replay, packet admission never authorize), DS-QM090-092-AUTHORITY-FIREWALL, TFQ-0221. | LEDGER:47; PAPER:586-638 |
| AIT-9 | Sealed derivation record is evidence about mechanical gates, not semantic correspondence | LEDGER:42; PAPER:634-663 | PRESENT | TFQ-0327 (the sealed tag is a mechanical command receipt, not a verdict on the mathematics) and PGW-GENESIS-THREE-AXIS-VERDICT. | LEDGER:48; PAPER:640-669 |
| AIT-G0 | Contract vocabulary freeze | PP:88-106; GOALS:16-23 | ABSENT | - | PP:94-112; GOALS:20-27 |
| AIT-G8 | Attacked authorization protocol (proposal, checker, receipt, terminal policy) | PP:540-553; GOALS:275-283 | ABSENT | - | PP:546-559; GOALS:279-287 |
| Stopping condition | Conditions for stating the LLM conclusion as an in-tree result | PP:555-568 | ABSENT | - | PP:561-574 |
| Ledger: exact statements | Ten theorem statements presently formalized | LEDGER:45-91 | ABSENT | - | LEDGER:51-97 |
| Ledger: required status | Seven requirements before a public global sentence | LEDGER:93-111 | ABSENT | - | LEDGER:99-117 |
| Nonclaims | Ledger nonclaims (7) and paper section 8 nonclaims (9) | LEDGER:113-126; PAPER:688-711 | ABSENT | - | LEDGER:119-132; PAPER:694-717 |

### B. Paper-level content not carried by a ledger row (13 items: PRESENT 1, PARTIAL 2, ABSENT 10)

| ID | Item | Source (file:line) | Repo status | Where in repo / what is missing | Recovered to (key:line) |
| --- | --- | --- | --- | --- | --- |
| P-01 | Omega Engine primitives binding table | PAPER:19-38 | ABSENT | - | PAPER:25-44 |
| P-02 | Starting-interface chain: primitive difference, quotient, report, validity, evaluation, replay, terminal | PAPER:101-128 | PARTIAL | TFQ-0327..0332 are chapters 01-06 of the later atlas book in the same order; the chain statement itself is absent. | PAPER:107-134 |
| P-03 | P0 descent discipline: evaluation and authorization must descend through the report | PAPER:130-153; README:64-78 | PRESENT | PG-HISTORY-REPORT-CRITERION and the descent vocabulary of the L1-to-L2 stage (FQ-PHASE-BLIND-DESCENT-ZERO-RETAINED). | PAPER:136-159; README:70-84 |
| P-04 | Three-level table: local replay, contract authorization, global semantic authorization | PAPER:199-207 | ABSENT | - | PAPER:205-213 |
| P-05 | Turing-is-not-wrong table: tape, read, transition, halt, decoder, policy and the structure each still needs | PAPER:359-393; CTS:65-78 | ABSENT | - | PAPER:365-399; CTS:71-84 |
| P-06 | Typed tape roles: TapeCell, ReadControl, ReadReport, SemanticAdapter, TerminalPolicy; unread versus blank versus Option absence | PAPER:395-431; CTS:33-44 | PARTIAL | The absent/empty/token distinction exists (PGW-PREGENESIS-GRAMMAR: absent input, empty word, <>, ground carrier; PGW-ABSENCE-OF-RULE-NOT-IDENTIFICATION). The typed read/adapter/policy layers are absent. | PAPER:401-437; CTS:39-50 |
| P-07 | P versus NP fence: fixed-witness verification is a bounded contract case | PAPER:475-483; CTS:283-306 | ABSENT | Nearest: the Troyer-Wiese scope fence in tfq_1192 (FSP), a different problem. | PAPER:481-489; CTS:289-312 |
| P-08 | Bounded executable adequacy packet narrative | PAPER:492-517 | ABSENT | - | PAPER:498-523 |
| P-09 | LLM consequence: report-only case, arbitrary-program case, randomness, external tools | PAPER:519-554 | ABSENT | - | PAPER:525-560 |
| P-10 | Chinese Room as a bounded illustration | PAPER:556-578 | ABSENT | - | PAPER:562-584 |
| P-11 | Falsifiability conditions | PAPER:665-686 | ABSENT | - | PAPER:671-692 |
| P-12 | References: Turing 1936, Rice 1953, Goedel 1931, Loeb 1955, Necula 1997, Searle 1980 | PAPER:713-736 | ABSENT | No citation of these works in dag/ or papers/. | PAPER:719-742 |
| P-13 | README: contents map, v0.9 status line, fast-replay axiom ceilings | README:1-62; README:93-134 | ABSENT | README restates paper and ledger; its v0.9 status line is stale against v0.14. | README:7-68; README:99-140 |

### C. Controlled Turing derivation series (SEAL-TC) (13 items: PRESENT 0, PARTIAL 4, ABSENT 9)

| ID | Item | Source (file:line) | Repo status | Where in repo / what is missing | Recovered to (key:line) |
| --- | --- | --- | --- | --- | --- |
| SEAL-TC-00 | Inscription and Primitive Difference: alphabet of at least two marks, blank as declared symbol | CTS:96-116 | PARTIAL | PGW-PRESENTATION-NOT-EXPRESSIVE-LIFT, PGW-PREGENESIS-GRAMMAR, PGW-MSSN-ALPHABET-DECLARATIONS, PG-FREE-MONOID-NONISO. | CTS:102-122 |
| SEAL-TC-01 | Read is syntactic selection; two adapters over one read trace | CTS:118-141 | PARTIAL | Observation families and profiles (TFQ-0433, PGW-OBSERVATIONAL-EQUIVALENCE); the read/adapter layering is absent. | CTS:124-147 |
| SEAL-TC-02 | Transition and motion: preserved invariant and named countertrace | CTS:142-181 | ABSENT | Conceptual analogues only (see AIT-TC2). | CTS:148-187 |
| SEAL-TC-02b | Direct finite-rule operational semantics | CTS:183-202 | ABSENT | - | CTS:189-208 |
| SEAL-TC-02c | Finite token grammar and parser | CTS:204-231 | ABSENT | - | CTS:210-237 |
| SEAL-TC-03 | Halt is terminality, not authorization | CTS:233-250 | PARTIAL | PGW-NO-TRANSITION-QUIESCENCE (empty transition relation), DS-QM090-092-AUTHORITY-FIREWALL (derived structure does not imply authority). The halt-versus-policy split is absent. | CTS:239-256 |
| SEAL-TC-04 | Trace, receipt and replay: replay establishes only the fixed checker result on frozen bytes | CTS:252-281 | PARTIAL | TFQ-0217 (a digest is byte agreement only), TFQ-0216, PGW-REPLAY-NECESSITY. | CTS:258-287 |
| SEAL-TC-05 | Certificate verification and the P/NP boundary | CTS:283-306 | ABSENT | - | CTS:289-312 |
| SEAL-TC-06 | Arbitrary-program semantic boundary (Rice reduction) | CTS:325-338 | ABSENT | - | CTS:331-344 |
| SEAL-TC-07 | Self-description and formal soundness | CTS:340-352 | ABSENT | - | CTS:346-358 |
| SEAL-TC-08 | LLM corollary | CTS:354-367 | ABSENT | - | CTS:360-373 |
| CTS-matrix | Controlled experiment matrix (hold fixed / vary / allowed conclusion) | CTS:407-419 | ABSENT | - | CTS:413-425 |
| CTS-exit | Exit condition for the branch | CTS:421-427 | ABSENT | - | CTS:427-433 |

### D. SEAL-AIT derivation series (10 items: PRESENT 0, PARTIAL 6, ABSENT 4)

| ID | Item | Source (file:line) | Repo status | Where in repo / what is missing | Recovered to (key:line) |
| --- | --- | --- | --- | --- | --- |
| SEAL-AIT-00 | Primitive Difference: a raw distinction chooses no look, report, predicate or policy | SAS:43-57 | PARTIAL | TFQ-0326, TFQ-0327 and the S000 primitive-difference trunk; two-extension proof absent. | SAS:49-63 |
| SEAL-AIT-01 | Presentation and quotient: report fibers, no unique section | SAS:59-76 | PARTIAL | TFQ-0327, PG-HISTORY-REPORT-CRITERION. | SAS:65-82 |
| SEAL-AIT-02 | Proposal and semantic predicate: bytes, parser, interpretation, validity are distinct | SAS:78-90 | PARTIAL | TFQ-0327, TFQ-0328. | SAS:84-96 |
| SEAL-AIT-03 | Evaluation and report adequacy | SAS:92-105 | PARTIAL | TFQ-0328; PG-HISTORY-REPORT-CRITERION. | SAS:98-111 |
| SEAL-AIT-04 | Replay and evidence custody | SAS:107-126 | PARTIAL | TFQ-0331, TFQ-0216, TFQ-0217, TFQ-0505. | SAS:113-132 |
| SEAL-AIT-05 | Authorization and terminal policy | SAS:128-148 | PARTIAL | TFQ-0330. | SAS:134-154 |
| SEAL-AIT-06 | Turing-computation boundary | SAS:150-174 | ABSENT | - | SAS:156-180 |
| SEAL-AIT-07 | Self-soundness boundary | SAS:176-190 | ABSENT | - | SAS:182-196 |
| SEAL-AIT-08 | LLM authorization corollary | SAS:192-206 | ABSENT | - | SAS:198-212 |
| SAS-rule | Seven-point design rule per derivation, and the convincing-series criteria | SAS:13-27; SAS:208-216 | ABSENT | - | SAS:19-33; SAS:214-222 |

### E. Computability-lift admission sheet (11 items: PRESENT 0, PARTIAL 5, ABSENT 6)

| ID | Item | Source (file:line) | Repo status | Where in repo / what is missing | Recovered to (key:line) |
| --- | --- | --- | --- | --- | --- |
| ADM-1 | Field 1: syntax, program encoding, input encoding, equality on programs | CLA:51-52 | PARTIAL | TFQ-0330: intended proposal-language coverage (by name). | CLA:57-58 |
| ADM-2 | Field 2: partial or step-indexed evaluator, malformed programs, bounds | CLA:53-55 | ABSENT | - | CLA:59-61 |
| ADM-3 | Field 3: universality witness, theorem or audited imported theorem | CLA:56-58 | ABSENT | - | CLA:62-64 |
| ADM-4 | Field 4: extensional property with named observational equivalence | CLA:59-61 | ABSENT | - | CLA:65-67 |
| ADM-5 | Field 5: one satisfying and one failing encoded program | CLA:62-63 | ABSENT | - | CLA:68-69 |
| ADM-6 | Field 6: effective reduction from a source undecidable problem | CLA:64-66 | PARTIAL | TFQ-0330: ordinary-computable decision-class binding (by name). | CLA:70-72 |
| ADM-7 | Field 7: split of semantic predicate, reports and terminal policy | CLA:67-69 | PARTIAL | TFQ-0328: a supplied validity bit is data for a later terminal. | CLA:73-75 |
| ADM-8 | Field 8: replay closure of bytes, evaluator, toolchain, command, theorem | CLA:70-72 | PARTIAL | TFQ-0330: independently replayed custody (by name). | CLA:76-78 |
| ADM-tests | Six admission-failure tests | CLA:74-87 | ABSENT | - | CLA:80-93 |
| ADM-cands | Candidate carriers and ceilings: DTM0/DTM1, PO-022, PO-023, AIT transition packet | CLA:22-44 | PARTIAL | PO-023: lean4/HaltingQuotient.lean and traceability_matrix.md PO-023-C1/C2 (pigeonhole only). PO-022, NSA-000 and FOC-028 are absent from the repository. | CLA:28-50 |
| ADM-seq | Recommended sequence and exit evidence | CLA:89-118 | ABSENT | - | CLA:95-124 |

### F. Support packets and Stage-0 dialogues (8 items: PRESENT 0, PARTIAL 0, ABSENT 8)

| ID | Item | Source (file:line) | Repo status | Where in repo / what is missing | Recovered to (key:line) |
| --- | --- | --- | --- | --- | --- |
| SUP-DTM0-P | Update packet: direct-machine seed (AIT-DTM0), v0.8 | S-TH-P:1-102 | ABSENT | - | S-TH-P:7-108 |
| SUP-DTM0-D | Dialogue R1-R5: Turing scope, halting, Lean correspondence, carrier admission, existing research | S-TH-D:1-114 | ABSENT | - | S-TH-D:7-120 |
| SUP-G5C-P | Update packet: G5c terminalization, v0.12 | S-G5C-P:1-105 | ABSENT | - | S-G5C-P:7-111 |
| SUP-G5C-D | Dialogue R1-R5 (R4 rejected): open-is-not-universal, Rice and LLM scope, externality | S-G5C-D:1-127 | ABSENT | - | S-G5C-D:7-133 |
| SUP-DTM1-P | Update packet: DTM1 token code, v0.13 | S-DTM1-P:1-111 | ABSENT | - | S-DTM1-P:7-117 |
| SUP-DTM1-D | Dialogue R1-R5: token code is not bytes, round-trip law, what is not encoded | S-DTM1-D:1-126 | ABSENT | - | S-DTM1-D:7-132 |
| SUP-DTM2-P | Update packet: DTM2 initial-input request (planned), v0.14 | S-DTM2-P:1-119 | ABSENT | - | S-DTM2-P:7-125 |
| SUP-DTM2-D | Dialogue R1-R5 (R3 rebutted and rejected): input words, framing, result-level agreement | S-DTM2-D:1-138 | ABSENT | - | S-DTM2-D:7-144 |

### G. Change log (all history; no mathematical claims beyond the ledger) (14 items: PRESENT 0, PARTIAL 0, ABSENT 14)

| ID | Item | Source (file:line) | Repo status | Where in repo / what is missing | Recovered to (key:line) |
| --- | --- | --- | --- | --- | --- |
| LOG-v0.14 | Change-log entry v0.14 | LOG:5-16 | ABSENT | - | LOG:11-22 |
| LOG-v0.13 | Change-log entry v0.13 | LOG:18-29 | ABSENT | - | LOG:24-35 |
| LOG-v0.12 | Change-log entry v0.12 | LOG:31-37 | ABSENT | - | LOG:37-43 |
| LOG-v0.11 | Change-log entry v0.11 | LOG:39-45 | ABSENT | - | LOG:45-51 |
| LOG-v0.10 | Change-log entry v0.10 | LOG:47-59 | ABSENT | - | LOG:53-65 |
| LOG-v0.9 | Change-log entry v0.9 | LOG:61-74 | ABSENT | - | LOG:67-80 |
| LOG-v0.8 | Change-log entry v0.8 | LOG:76-89 | ABSENT | - | LOG:82-95 |
| LOG-v0.7 | Change-log entry v0.7 | LOG:91-110 | ABSENT | - | LOG:97-116 |
| LOG-v0.6 | Change-log entry v0.6 | LOG:112-127 | ABSENT | - | LOG:118-133 |
| LOG-v0.5 | Change-log entry v0.5 | LOG:129-147 | ABSENT | - | LOG:135-153 |
| LOG-v0.4 | Change-log entry v0.4 | LOG:149-161 | ABSENT | - | LOG:155-167 |
| LOG-v0.3 | Change-log entry v0.3 | LOG:163-179 | ABSENT | - | LOG:169-185 |
| LOG-v0.2 | Change-log entry v0.2 | LOG:181-200 | ABSENT | - | LOG:187-206 |
| LOG-v0.1 | Change-log entry v0.1 | LOG:202-206 | ABSENT | - | LOG:208-212 |

### Disposition for the DAG draft

Items on the Genesis-to-computability path are drafted in `authorization_recovery.json` (section 7). The rest are **inventory only**:

- **AUTHORIZATION-stage, not drafted:** AIT-0, AIT-PD0, AIT-PD1, AIT-2, AIT-E0, AIT-G3a, AIT-G3, AIT-G4, AIT-3, AIT-8, AIT-9, AIT-G0, AIT-G8, SEAL-AIT-00..05, SEAL-TC-03.
- **Not drafted (not on the computation path):** AIT-4, AIT-6, AIT-7, SEAL-TC-05 (P versus NP fence), SEAL-TC-07, SEAL-TC-08, the Chinese Room, references, change-log history, support dialogues other than as cited sources.

## 3. Repository anchors used for the comparison

| Anchor | Location | What it holds |
| --- | --- | --- |
| PG-HISTORY-REPORT-CRITERION | `dag/derivation_dag.json` | A question over histories factors through the report iff it is constant on report fibers; factorization unique on the image. This is the AIT-1 / PO-000 obstruction in its general form. |
| PGW-REPLAY-NECESSITY (TFQ-0426) | `dag/derivations/01_pregenesis/tfq_0426_replay_necessity.md` | No auditor that sees only a view pi can report the state sigma when pi(h1)=pi(h2) and sigma(h1) differs from sigma(h2): the auditor form of AIT-1. |
| PG-COLLAPSE-BARRIER | `dag/derivation_dag.json` | Equal profiles: no function of the quotient separates the data. |
| PGW-PRESENTATION-NOT-EXPRESSIVE-LIFT (TFQ-0422) | `dag/derivations/01_pregenesis/` | A presentation distinction does not give an internal class; the form of SEAL-TC-00. |
| PGW-PREGENESIS-GRAMMAR (TFQ-0417), PGW-ABSENCE-OF-RULE-NOT-IDENTIFICATION (TFQ-0424), PGW-NO-TRANSITION-QUIESCENCE | `dag/derivations/01_pregenesis/` | Absent input, empty word, token and ground carrier are four states; absence of a rule is not identification (UNDECIDABLE verdict); an empty transition relation has no successors. |
| TFQ-0327..0332 | `dag/derivations/04_authorization/` | Shelf-level chapters 01-06 of the later atlas book (proposal/report, evaluation, no forced external host, terminals, replay, Paper 0 boundary). |
| TFQ-0505..0510 (pfp-*) | `dag/derivations/04_authorization/` | Alpha license binding M1-M8, PFP tripartite law, carrier origin and nilpotency, Phi1/Gamma2, C4 certificate. TFQ-0506 and TFQ-0505 are the repository's versions of "replay and admission never authorize" and "reuse with any bound field changed is refused". |
| TFQ-0216, TFQ-0217 | `dag/derivations/23_engine_custody/` | Replay custody; a digest is byte agreement only. TFQ-0216 already mentions ReplayFiber of the authorization book. |
| DS-QM090-092-AUTHORITY-FIREWALL | `dag/derivation_dag.json` | StructureDerived does not imply IsAuth. |
| `ObstructionCore.PrimitiveDifference` | `lean4/PrimitiveDifference.lean:7-60` | PrimitiveDifference, ZeroRel, ResidualQuotient, classOf, classOf_eq_iff_zeroRel; stand-in for the source's unavailable J011 (`pdProj` is `classOf`, `pdSetoid` is `zeroSetoid`). |
| `HaltingQuotient` | `lean4/HaltingQuotient.lean`; `traceability_matrix.md:193-194` | A pigeonhole fact on a three-element type (HaltsWith0, HaltsWith1, Diverges): any Bool projection collides. No machine, no step relation. |
| Genesis frontier | PGW-GENESIS-FREEZE-ENDPOINT-LEDGER (TFQ-0486), PGW-CONTEXT-DECISION-PROCEDURE (TFQ-0497), PGW-RUNS-PAST-DECLARED-BOUNDS (TFQ-0501), PG-GEN-REWRITING-COMMUTATION, PGW-CONTEXTS-PLUGGING-PROFILES (TFQ-0433), PG-FREE-MONOID-NONISO | See section 5. |

Searches that came back empty: no `Turing`, `Nat.Partrec`, `ComputablePred` or `Mathlib.Computability` in any `.lean` file of the repository; no Rice, halting-problem, semi-Thue or Post-correspondence statement in `dag/derivations/` or `dag/research/`; no citation of Turing 1936, Rice 1953, Goedel 1931, Loeb 1955, Necula 1997 or Searle 1980 in `dag/` or `papers/`; PO-022, NSA-000 and FOC-028 occur only in the recovered files.

## 4. Audit

### 4.1 Declaration names

I extracted every backticked identifier and every `goals.yaml` evidence item that looks like a Lean name (77) from the prose half and matched it against the declarations of the source `formal/*.lean` (245 declaration names and constructors). 48 matched. The 29 that did not are: file names and Lake targets (`AuthorizationIncompletenessTheory`, the `*.lean` and `*.md` names), the unbound fields `selfPass`, `allowedHard`, `allowedProposal`, the packet outcome string `open_due_to_inadequate_report`, the J011 symbol `ZeroRel`, the status words `OpenObstruction` and `LeanObligation`, PO-000's `AuthorizationBoundary.no_report_decision` (external), and the **seven DTM2 targets** (`decodeInputWord_encodeInputWord`, `decodeRunRequest_encodeRunRequest`, `executeRunRequestCode_encodeRunRequest`, `missing_request_header_is_rejected`, `machine_length_overrun_is_rejected`, `invalid_input_symbol_is_rejected`, `invalid_machine_segment_is_rejected`), whose module `direct_turing_machine_input_execution_models.lean` does not exist in the source. So every theorem name the ledger, paper, proof program and goals file cite is a real declaration, except the DTM2 ones, which are plans.

### 4.2 Build and axiom claims

I did not build anything and did not run the PowerShell packet. The source's statements that the Lake target builds (40 jobs), that the printed declarations have the stated axiom ceilings, and that the packet has 23 unit cases and 21 rejected mutations are therefore the source's. For context I read the axiom report that `auth-formal` produced for the original files under Lean v4.35.0 (`evidence/axiom_reports/originals_axioms_v4.35.0.txt` in that worktree): its 58 declarations reproduce the source's ceilings one by one (no axioms for the information core, tape-control, transition, replay, global-transport and PD models; `propext` only for the DTM0 generic and stuck/fuel declarations, the DTM1 rule-list/machine round trips and rejection fixtures, and four of the five G5c declarations). It contains no entry for the AIT-PD1 bridge, which imports `J011_minimal_publication`, a module that is not available.

### 4.3 Claims whose status is lowered

| Claim | Source status | Audited status | Reason |
| --- | --- | --- | --- |
| AIT-PD0 | proved (finite) | fixture; no content about Primitive Difference | `RawPrimitiveDifference` has fields `Carrier`, `mark`, `zero` and no laws, and `AuthorizationExtension` (`valid`, `terminal`) never mentions `mark` or `zero`. "Same primitive, different validity" is two Bool functions over a type that happens to carry a primitive. It shows that alternatives exist, not that a primitive fails to select one. `by decide`/`rfl` on a fixed instance. |
| AIT-PD1 | proved, rooted target | unreproduced here; conditional on a port | Depends on `J011_minimal_publication` (`ProjectionFiber.J011`), absent from this checkout and from the v4.35.0 report. The repository has the interface under other names (`ObstructionCore.PrimitiveDifference`, `classOf`), so a port is routine; the content is AIT-1 instantiated on the quotient, so it adds no strength beyond AIT-1. |
| AIT-E0 | proved, rooted target | fixture; near-vacuous as a statement about placement | `Presentation` carries `sourceSite` and `evaluatorSite`, but `CanAuthorize` quantifies only over `report` and `valid`. The sites cannot affect the conclusion, so "physical separation is neither necessary nor sufficient" is true by construction and restates that adequacy decides `CanAuthorize`. The source's caveat that `Site` is only a label understates this: it is an unused parameter. |
| AIT-2 | proved | instance of AIT-1 on `Packet(Bool)` | The generic part is AIT-1; the rest is `decide` on one packet. |
| AIT-TC0 | proved, axiom-free | computationally checked on a fixed two-presentation carrier | Two declarations are `rfl` on definitions chosen to differ (two adapters, two policies); the two no-go statements are case analysis on a two-element domain, with a contract written to separate exactly those two presentations. |
| AIT-TC2 | proved, rooted target | computationally checked on an enumerated four-constructor type | The carrier is not a tape. The contracts were written to give a preserved case and a countertrace. `full_configuration_report_adequate_for_marked_cell_contract` holds for the identity report and any contract; `full_configuration_report_admits_marked_cell_decider` returns the contract function itself. |
| AIT-G4 | proved, bounded scope | positive half is a tautology | Same two declarations as AIT-TC2 plus a PowerShell evaluator that I did not run; the evaluator-to-Lean correspondence is, as the source says, an import. |
| AIT-DTM0 | proved; partial carrier only | definition plus closed fixtures | `step_halted_iff_declared_halt` unfolds `step`; the fixtures are `rfl` evaluations. The tape is `Int -> TapeSymbol`, so initial tapes of infinite support are included, unlike Mathlib's finite-support `Tape`. Determinism is first-match on a list, not a property of the machine. |
| AIT-DTM1 | proved; partial carrier only | stands (general round trip by induction) | No converse; token alphabet is the natural numbers, an infinite alphabet; four rejection fixtures are `rfl` on closed lists. |
| AIT-DTM2 | not in the ledger; packet only | OPEN (planned) | No Lean file; absent from ledger, proof program, goals, paper and change log although the packet is dated 2026-08-21 and targets v0.14. |
| AIT-G5a | proved, rooted target | stands, scoped | Contrapositive of function composition with arbitrary predicates as "allowed classes"; no computability content until instantiated, as the file header says. |
| AIT-G5c | proved, rooted target | stands, conditional | Three terminal values in Lean against five in TFQ-0330 (authorized, rejected, unresolved, refused, not admitted); the Boolean fixture holds because its predicate is decidable. |
| AIT-G3a | proved, rooted target | computationally checked on enumerated tags, plus one general lemma | `replayed_status_requires_bound_submission` is general; the four attacks are `rfl` on closed submissions; equality is structural, not a hash. |
| AIT-G3 | replayed; bounded scope | unverified here | PowerShell tests were not run; 23 and 21 are the source's counts. |
| AIT-5 / AIT-6 | cited; local formalization open | AIT-5: import with a Mathlib witness; AIT-6: no witness | Mathlib (v4.33.1 checkout) has `ComputablePred.rice`, `rice₂`, `halting_problem`; for Goedel it has only the beta function (`Mathlib/Logic/Godel/GodelBetaFunction.lean`), no incompleteness theorem. |
| AIT-7 | pending AIT-5 model binding | open, unchanged | No LLM execution model exists; TFQ-0330 forbids citing it as closed. |

### 4.4 Internal inconsistencies of the source (recorded, not repaired)

- README.md still reports "v0.9" and "three standalone seed modules"; paper and ledger are v0.14 and the formal folder has eleven files.
- The DTM2 update packet (dated 2026-08-21, target v0.14) is the only trace of AIT-DTM2: no ledger row, no goal, no change-log entry, no Lean file.
- Counts disagree: the proof program says AIT-TC2 has "six listed declarations" and lists five; the ledger lists five; the v4.35.0 report prints nine for that file.
- The paper numbers its sections 1-6, then an unnumbered "Falsifiability and proof program", then 8; there is no section 7.
- Two numbering schemes (AIT-n and AIT-Gn) collide on 3 and 4, see section 0.
- The ledger calls AIT-P0 "established in PO-000", which is external; the claim is not checkable from the package.

### 4.5 The source's machine against Mathlib

Names checked in the only Mathlib available to me, the **v4.33.1** checkout in the shared main checkout's `lean4/.lake/packages/mathlib` (this worktree has no `.lake`, so **v4.35.0 was not checked**; the repository pins v4.35.0 in `lean4/lake-manifest.json`).

| Mathlib declaration | File:line (v4.33.1) | Relevance |
| --- | --- | --- |
| `ComputablePred.rice`, `ComputablePred.rice₂` | Computability/Halting.lean:33, 43 | Rice for `Nat.Partrec.Code`: an extensional set of codes is computable iff empty or everything. This is the AIT-5 / SEAL-TC-06 theorem. |
| `ComputablePred.halting_problem`, `halting_problem_re`, `halting_problem_not_re` | Computability/Halting.lean:61, 65, 68 | Source predicate for the G5a transport; r.e. but not computable. |
| `computable_of_manyOneReducible` | Computability/Reduce.lean:125 | The closure-under-reduction hypothesis of G5a, for `ComputablePred`. |
| `Nat.Partrec.Code.eval`, `exists_code` | Computability/PartrecCode.lean:464, 536 | The program carrier and universality (every partial recursive function has a code). |
| `Turing.TM0.Machine`, `Stmt`, `Cfg`, `step`, `eval`, `Supports` | Computability/TuringMachine/PostTuringMachine.lean:135, 118, 144, 159, 173, 183 | Closest to DTM0. |
| `Turing.TM1`, `TM1to0.tr_eval`, `TM1to1.tr`, `TM0to1.tr_respects` | same file:286, 542, 753, 999 | TM1to1 re-presents any machine over a `Bool` alphabet: the binary-alphabet reduction. |
| `Turing.TM2`, `TM2to1.tr_eval` | Computability/TuringMachine/StackTuringMachine.lean:107, 735 | Stack machines to TM1. |
| `Turing.PartrecToTM2.tr_eval` | Computability/TuringMachine/ToPartrec.lean:945 | Partial-recursive codes to TM2: universality for Turing machines from codes. |

DTM0 is not Mathlib's TM0, and the differences decide what a bridge has to prove:

| | DTM0 (source) | Mathlib `Turing.TM0` |
| --- | --- | --- |
| Tape | `Int -> TapeSymbol`, any support | `Tape Γ`, blank outside a finite set (ListBlank) |
| Action per step | next state, write and move together; moves left, right, stay | `Stmt` is move or write, one per step |
| Halting | designated halt state `haltState`; "no rule" is a separate `stuck` result | halt is `none`: no applicable transition |
| States | `Nat`, no finiteness | arbitrary `Λ`; finiteness only via `Supports` |
| Determinism | first match in a rule list | a function `Λ -> Γ -> Option (Λ × Stmt)` |
| Evaluator | fuel-bounded, total, returns `StepResult` | `Part`-valued `eval`, partial |
| Alphabet | two symbols `blank`, `marked` | any `Γ` with a default; `TM1to1` reaches `Bool` |

## 5. How this work maps onto today's Genesis frontier

The frontier nodes are an endpoint ledger (TFQ-0486), a missing decision procedure (TFQ-0497), runs stopped at declared bounds (TFQ-0501), the rewriting-commutation theorem, contexts (TFQ-0433) and the free monoid. The earlier work offers typing discipline and a transport lemma for these, and one concrete place where the Genesis machinery meets a machine model. It proves nothing about Genesis itself.

| Frontier node | What is open there | What the recovered work contributes | Attach point (draft record) |
| --- | --- | --- | --- |
| TFQ-0486 freeze-endpoint ledger (PGW-GENESIS-FREEZE-ENDPOINT-LEDGER) | Three axes (research_phase CLOSED_WITH_OPEN_OBSTRUCTIONS, alpha_reference READY_WITHIN_DECLARED_SCOPE, original_seed_completion_gate UNSATISFIED); residuals D2-D5, D10, H-1..H-9, X-1; none closed or reclassified without a cited later source. | AIT-9 and the sealed-record discipline: mechanical gates do not establish semantic correspondence, which is the reason for independent axes. AIT-G5c is the formal reading of an endpoint ledger as a terminalizer with the values authorized, rejected, unresolved: when the acceptance bit lies in a class with no total decider, a closed two-sided sound terminalizer is excluded, so "unresolved" is forced rather than chosen. AIT-TC1 is the freeze protocol (frozen inputs, sealing, post-seal audit). | `auth-g5c-terminalization-consequence` (parent includes TFQ-0486), `auth-blind-derivation-protocol` (parent TFQ-0486) |
| TFQ-0497 context decision procedure (PGW-CONTEXT-DECISION-PROCEDURE) | No decision procedure for collapse and separability over the well-formed contexts of a finite regime (X-1); a Lean decider would settle Y-2, T-1, holding two and exhaustion. | Decision classes are explicit parameters (`allowedHard`), never "all Bool functions". For a fixed finite regime the decider exists and the G5c fixture `finite_closed_terminalizer_remains_possible` is the pattern: a decidable contract has a closed two-sided sound terminalizer. Across regimes of growing size the question is an extensional property of the derivability relation, which is Rice-shaped once the rule class can encode computation (conjectural here, see section 6). The admission gate (AIT-G5b) lists what would have to be frozen before such a claim. | `auth-g5a-class-relative-transport` (see_also), `auth-g5b-carrier-admission-gate` (see_also) |
| TFQ-0501 runs past declared bounds (PGW-RUNS-PAST-DECLARED-BOUNDS) | 11,266 nodes stopped at the guard, 368 at the bound, 116 runs not closed; H-2..H-9; whether the augmentation sequence is unbounded (question 7). | The typing of bounded outcomes: DTM0 `StepResult` separates halted, stuck and fuelExhausted, and the source insists that fuel exhaustion is not non-halting (`AIT-DTM0`, dialogue R2). A guard or bound stop in Genesis should carry the same type: unresolved, neither closed nor diverging. TFQ-0505 M6 ("bound or guard outcomes are typed stops, never admitted successes") is the repository's existing statement of the same discipline. Question 7 has the form of a halting question once the engine class can simulate a machine. | `auth-fuel-exhaustion-typed-stop` (parent TFQ-0501) |
| PG-GEN-REWRITING-COMMUTATION | Genesis `Step`/`Reach` and injective renaming of terms commute; obstructions persist along `ReachNoRemove`. | DTM0 `step` and `execute` are the `Step`/`Reach` analogue for a machine. The matching theorem would be that relabelling the state numbers by an injective map commutes with `execute`; the source does not state it, and it is the natural first bridge between the Genesis rewriting layer and a machine model. TC2's preserved-contract / countertrace pair parallels obstruction persistence. | `auth-dtm0-finite-rule-machine` (parent), `auth-tc2-finite-transition-contract` (see_also) |
| TFQ-0433 contexts, plugging, profiles (PGW-CONTEXTS-PLUGGING-PROFILES) | Collapse and separability defined through contexts; decision procedure open. | A rule lookup keyed by (state, scanned symbol) is a context of width one around the head, and the read report is an observation by such a context. SEAL-TC-01 says the read token does not select its interpretation: one profile, two supplied adapters, exactly collapse without separation. The source never states this connection. | `auth-tc0-tape-control-typing` (parent) |
| Free monoid (PG-FREE-MONOID-NONISO, PGW-PREGENESIS-GRAMMAR, PGW-MSSN-ALPHABET-DECLARATIONS) | Re-presenting over alphabets of different sizes is not an isomorphism of structure. | DTM1 encodes a machine as a word of the free monoid on the natural numbers (infinite alphabet) while DTM0 tapes use two symbols. A binary tape encoding of a DTM1 code is therefore an embedding through a prefix code, not an isomorphism, which is the situation PG-FREE-MONOID-NONISO describes. The source never makes this step. | `auth-dtm1-token-code-roundtrip` (parent PG-FREE-MONOID-NONISO) |

Where the two recovered strands attach:

``​`text
Genesis side                                   controlled-Turing series            computability lift
--------------------------------------------   --------------------------------    ----------------------------------------
TFQ-0433 contexts / profiles  ------------->   SEAL-TC-00/01 inscription, read
PGW-PRESENTATION-NOT-EXPRESSIVE-LIFT  ----->   (alias of SEAL-TC-00)
PG-GEN-REWRITING-COMMUTATION (Step/Reach) ->   SEAL-TC-02 transition (AIT-TC2)
                                               SEAL-TC-02b DTM0 step / execute
TFQ-0501 runs past declared bounds  <-------   fuel-exhausted typed stop
PG-FREE-MONOID-NONISO, PGW-PREGENESIS-GRAMMAR  SEAL-TC-02c DTM1 token code    ->  AIT-G5b admission gate (8 fields)
                                                                                       |  DTM2 request, trace agreement,
TFQ-0497 decision procedure  <---------------------------------------------------  AIT-G5a transport    universality (Mathlib), reduction
TFQ-0486 endpoint ledger  <-------------------  SEAL-TC-08 / AIT-TC1 protocol  <-  AIT-G5c terminalization   |
                                                                                   AIT-5 Rice (Mathlib rice₂) -> AIT-G5 lift
``​`

## 6. Relation to the C1-C8 chain (branch `comp-utm`)

Judged from the step names only (alphabet from separation; words and contexts as semi-Thue; bounded-regime decidability no-go; unbounded supply as an import; TM-as-rewriting; universality via Mathlib; undecidability of Reach; binary minimality). I did not read the `comp-utm` branch, so where a step could be read two ways I say so.

**Blindness caution.** The source's own protocol (AIT-TC1, `controlled_turing_derivation_series.md:369-405`) says a literature-blind run must receive no prior derivation text until it is sealed, and that the comparison with earlier work is a post-seal source classification (step 6). If `comp-utm` is meant to be blind, it should not read this file or the recovered prose until it is sealed; this section is then that classification.

| Step | Relation | Specifics |
| --- | --- | --- |
| C1 alphabet from separation | anticipates the aim; differs in method | SEAL-TC-00 (CTS:96-116) takes "a finite alphabet with at least two declared marks" from Primitive Difference's two unequal marks (PAPER:101-110); DTM0 fixes `TapeSymbol` to the two constructors `blank` and `marked` (`direct_turing_machine_models.lean:24-27`) and DTM1 tags them 0 and 1. The two marks and the count are declared, not derived from a separation requirement; AIT-PD0 only records that a raw distinction selects no predicate. What it adds is the typing fence: a declared blank, an unread observation and a meta-level absent cell are three carriers (PAPER:395-431), which the Genesis side keeps as the four states of PGW-PREGENESIS-GRAMMAR. |
| C2 words and contexts as semi-Thue | differs; no overlap | No string rewriting appears anywhere. DTM0's `Rule.matches` keys on (state, scanned symbol), a context of width one around the head, and `applyRule` rewrites the state, one cell and the head. The tape is a total function, not a word, so a semi-Thue reading covers only finite-support tapes. DTM1 does put machines into the free monoid on `Nat`. The source never connects rule matching to Genesis contexts and plugging (TFQ-0433). |
| C3 bounded-regime decidability no-go | depends on the statement: agrees on one reading, contradicts on another | If the no-go says a bounded evaluation cannot settle the unbounded question: agrees. DTM0 types `fuelExhausted` apart from `halted` and `stuck` and never reads it as divergence (PAPER:453-462); the admission test fails any proposal that treats "a finite-horizon simulation as a universal simulation" (CLA:81-82). If the no-go says decidability fails already inside a bounded regime: the source says the opposite. `execute` is total by recursion on fuel, "halts within n steps" is decidable, and `finite_closed_terminalizer_remains_possible` (LEDGER:34) is a closed two-sided sound terminalizer for a decidable contract. The source's own no-go (G5a, G5c) is class-relative and conditional on a supplied `NoTotalDecider` premise. |
| C4 unbounded supply as an import | anticipates | Nothing is derived about unboundedness. `Tape := Int -> TapeSymbol`, `Nat` states and `List Nat` codes are Lean primitives; universality enters only as "a theorem or audited imported theorem" (CLA:56-58); the decision classes of G5a are explicit parameters (PAPER:311-321); TFQ-0501 question 7 is likewise unresolved. It differs in that the import is never priced: the source does not list what unbounded supply buys, and infinite-support tapes go beyond what a finite supply gives. |
| C5 TM-as-rewriting | partly anticipates; differs | DTM0 is a rewriting of configurations (state, head, tape) by an ordered rule list, with `step` a function using first-match lookup. There is no encoding of configurations as words, no semi-Thue presentation and no relation to the Genesis `Step`/`Reach`. The natural bridge (injective state relabelling commutes with `execute`, parallel to PG-GEN-REWRITING-COMMUTATION) is not in the source. |
| C6 universality via Mathlib | anticipates the route; differs in the object | The source defers universality to "a fully audited reduction to a mechanized computability library" (PP:477-479) and "an audited imported theorem" (CLA:56) and names no library. Mathlib has `Turing.TM0/TM1/TM2`, `PartrecToTM2.tr_eval` and `Nat.Partrec.Code.eval`/`exists_code` (section 4.5). DTM0 differs from `TM0` in tape support, one-action-per-step, halted versus stuck, states and determinism, so a bridge must restrict to finite-support tapes, split write-and-move rules and merge halted with stuck. No contradiction; one convention to watch: DTM0 separates halted from stuck, Mathlib does not. |
| C7 undecidability of Reach | anticipates the shape; differs in target | AIT-G5a is the transport lemma (reduce a source predicate with no total decider into the target predicate, with the decision class closed under the reduction) that a Reach undecidability proof needs, with `halting_problem` as source and `computable_of_manyOneReducible` as closure. The source states its target as the validity of proposals, not Reach, and leaves the source undecidability as "an explicit input". It does allow for Reach being only semi-decidable: SEAL-TC-06's nonclaim keeps "semi-decision procedures" (CTS:337-338), which matches `halting_problem_re`. |
| C8 binary minimality | anticipates the binary choice; no minimality | DTM0 has exactly two symbols and DTM1 tags only 0 and 1. SEAL-TC-00 says "at least two", a lower bound that follows from Primitive Difference (one mark carries no difference) but is never formalized beyond `boolPrimitive_has_two_marks` by `decide`. There is no argument that two symbols suffice or that fewer cannot; Mathlib's `TM1to1` gives the sufficiency direction, with a state blow-up. DTM0 also allows write and move in one rule and a `stay` move, which a minimal presentation would not. |

**Contradictions found: none outright.** Two conflict risks: the reading of C3 above, and the halted/stuck convention in C6. Terminal vocabulary also differs without conflict: three values in the G5c Lean module against five in TFQ-0330; a Reach result (semi-decidable) needs the `unresolved` value.

## 7. DAG draft

`C:\Users\a343o\.claude\jobs\cc182852\tmp\drafts\authorization_recovery.json`, built to `domain_draft_spec.md`. No DAG file was edited.

- Records: 16 (ALIAS 4, NEW 12). Stage `COMPUTATION` for every NEW record, slug prefix `auth-`.
- Status histogram (NEW): COMPUTATIONALLY_CHECKED 2, DEFINITION 4, IMPORTED_ASSUMPTION 1, OPEN 2, PROVED_LEAN 3.
- ALIAS: AIT-1 and AIT-P0 to PG-HISTORY-REPORT-CRITERION; SEAL-TC-00 to PGW-PRESENTATION-NOT-EXPRESSIVE-LIFT; SEAL-TC-04 to TFQ-0217.
- `COMPUTATION` is not yet in the stage vocabulary of `dag/validate_derivation_dag.py` (lines 40-60); `merge_domain_drafts.py` reports it as an added stage, and the validator list needs the same addition when the draft is merged.
- `lean` references point at `atlas/papers/foundations/authorization_incompleteness/evidence/original/formal/*.lean`, the layout currently produced by `auth-formal`; I checked each symbol against that worktree. They resolve only after that branch is merged. `authorization_recovery.standalone.json` is the same draft with those references moved to `external_witnesses` and the Lean-dependent statuses lowered to OPEN, for use if the draft is validated without `auth-formal`.
- Statuses lowered relative to the source are listed in section 4.3: AIT-TC0 and AIT-TC2 (proved to computationally checked), AIT-DTM0 (proved to definition), AIT-DTM2 (planned to open), AIT-5 (cited to imported assumption with a Mathlib witness).

## 8. Not done, and limits

- No Lean or PowerShell was executed; build, axiom and mutation-count claims are the source's, supplemented by the `auth-formal` v4.35.0 axiom report for the original files.
- Mathlib names were checked in a v4.33.1 checkout, not v4.35.0.
- The code half (`code/`, `*.ps1`, `packet_manifest.json`) and `evidence/source_map.md` were read only for context; their claims are not audited here.
- The C1-C8 comparison uses step names only; `comp-utm` was not read.
- The repository comparison searched `dag/`, `papers/`, `docs/`, `lean4/` and `traceability_matrix.md`; `code/` was searched for Turing/halting vocabulary only.
- Classification of PARTIAL items is a judgement about content overlap; the cited repository nodes are listed so it can be checked.

```

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/seal_derivation_series.md`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/seal_derivation_series.md`
- sha256: `83817ef0a12d6c1e2147115508be9a9c703f2a55f8ee58c539c6d51263f56bc3`
- words: 1172

```markdown
> **Recovered file.** Source: `C:\.ana\coda_university\coda_research\authorization_an_incompleteness_theory\seal_derivation_series.md` (external, read-only).
> Recovery date: 2026-10-21. Recovered verbatim; statuses below are the source's, not audited.
> Audit and comparison with this repository: [RECOVERY_NOTES.md](RECOVERY_NOTES.md).

---

# Proposed SEAL-AIT derivation series

**Status:** design document.

**AuthorityEffect:** None.

This is a plan for future, separately sealed derivations. It does not
amend, reproduce, or import `19L57G1@sealed-derivation-v1`. Each entry
would need its own frozen inputs, proof gates, receipts, and terminal
claim ledger. The current live CODA directory holds only this research
plan and its small finite seed.

## Design rule

Each derivation may introduce exactly the structure its result needs.
For every lift, record:

1. the carrier and the previous invariant;
2. the supplied or admitted data;
3. the derived object;
4. a positive witness;
5. a countermodel or nonimplication witness;
6. the invariant that survives the lift;
7. the next unpriced structure.

No later step may claim that an earlier raw object selected its added
structure. This is the J011 discipline applied to authorization.

## Series map

``​`text
SEAL-AIT-00 Primitive Difference
  -> SEAL-AIT-01 Presentation and quotient
  -> SEAL-AIT-02 Proposal and semantic predicate
  -> SEAL-AIT-03 Evaluation and report adequacy
  -> SEAL-AIT-04 Replay and evidence custody
  -> SEAL-AIT-05 Authorization and terminal policy
  -> SEAL-AIT-06 Turing-computation boundary
  -> SEAL-AIT-07 Self-soundness boundary
  -> SEAL-AIT-08 LLM authorization corollary
``​`

## SEAL-AIT-00: Primitive Difference

**Starting point:** a carrier, two unequal marks, a Primitive Difference,
and the derived zero quotient. The current J011 support spine is a
locator, not this derivation.

**Invariant:** a raw distinction does not by itself choose a look,
report, section, dynamic, semantic predicate, or policy.

**Required proof:** two extensions with identical primitive data but
different validity predicates and terminal policies. The differences
must be visibly added, not smuggled in as consequences of the marks.

**Terminal nonclaim:** no computation, Turing machine, LLM, evaluator,
or authority has been derived.

## SEAL-AIT-01: Presentation and quotient

**Input:** SEAL-AIT-00 plus a declared observation/report map.

**Invariant:** the quotient records exactly what the declared report
identifies. A quotient map is not an arbitrary supplied report, and a
section is extra data.

**Required proof:** report fibers, quotient recovery, and a witness that
no unique section is selected. Reuse only a formally bound interface,
not a prose analogy to J011.

**Current in-tree bridge:** `AIT-PD1` now specializes the P0
factorization boundary to J011's actual `pdProj P` quotient. It is a
rooted current candidate, not the separately sealed derivation required
for this series step.

**Next unpriced structure:** semantic validity.

## SEAL-AIT-02: Proposal and semantic predicate

**Input:** report interface plus an independently declared contract
predicate `V` on proposals.

**Invariant:** proposal bytes, parser, semantic interpretation, and
validity predicate are distinct objects.

**Required proof:** two proposal interpretations with the same report
shape but distinct validity behavior; a declared semantic adapter is an
import, not a report-derived fact.

**Next unpriced structure:** an evaluator / decider.

## SEAL-AIT-03: Evaluation and report adequacy

**Input:** proposal, report, and validity predicate.

**Invariant:** total report-only authorization requires validity to be
constant on report fibers.

**Required proof:** the finite factorization theorem, a split-fiber
countermodel, and an adequate positive contract. The current AIT Lean
seed now closes one finite executable instance: full configuration is
adequate for the marked-cell contract, while the shared control-only
report is not.

**Next unpriced structure:** replay custody.

## SEAL-AIT-04: Replay and evidence custody

**Input:** a local evaluator and a result claim.

**Invariant:** replay is a relationship among frozen bytes, parser,
checker, environment, command, and output. A producer assertion that a
check passed is not the same object as a replay.

**Required proof:** a receipt schema, binding theorem or executable
verifier, and negative attacks for parser, checker, contract, version,
and hash substitution.

**Current bounded witness:** the AIT-G3 JSON packet, SHA-256 manifest,
PowerShell evaluator, mutation corpus, and Lean-backed replay satisfy
this step for one finite transition carrier. The packet keeps terminal
status open and declares rather than proves collision resistance,
evaluator correspondence, runtime integrity, and custody.

**Next unpriced structure:** independently controlled custody and a
terminal policy effect.

## SEAL-AIT-05: Authorization and terminal policy

**Input:** replayable evidence with declared scope.

**Invariant:** evaluation evidence does not itself grant a policy
effect. A terminal policy identifies what, if anything, a passing check
licenses.

**Required proof:** evidence and authority types remain distinct;
authorization records the policy owner, scope, and trust base; an
unbound receipt cannot cross the terminal boundary.

**Current abstract bridge:** AIT-G5c proves the terminalization
consequence only after a class-relative no-decider premise and allowed
acceptance-bit membership are supplied. A closed terminalizer that is
acceptance-sound and rejection-sound would then be acceptance-complete
and contradict that premise. Its finite Boolean fixture shows that closed
terminalization remains possible for a decidable local contract. This is
not an actual nondecidability, physical-externality, or custody result.

**Next unpriced structure:** global semantic completeness.

## SEAL-AIT-06: Turing-computation boundary

**Input:** the completed controlled tape/read/transition/halt series in
`controlled_turing_derivation_series.md`, a Turing-complete proposal
language, and a nontrivial extensional semantic property.

**Current position:** AIT-DTM0 closes only a direct finite-rule operational
seed: finite structured rules, a total mathematical tape, bounded execution,
and distinct halt/stuck/fuel results. It does not yet supply the
Turing-complete language, byte-level parser, extensional property, or
effective reduction required by this lift.

**Invariant:** Turing computation remains an adequate model of effective
procedure. It does not make arbitrary semantic authorization decidable.

**Required proof:** a Rice-theorem reduction showing that a total,
sound-and-complete global authorizer would decide the chosen property.
This is not a claim of hypercomputation or a correction to Turing's
model. The tape-control branch must separately establish that a blank is
a declared symbol, a read is syntactic selection, a halt is execution
terminality, and none of these selects a semantic contract or terminal
policy.

**Next unpriced structure:** the soundness of the authorizer's own
formal theory.

## SEAL-AIT-07: Self-soundness boundary

**Input:** a recursively axiomatized formal theory of the authorization
procedure.

**Invariant:** relative proof checking can be strong without yielding
an internal proof of the theory's own global consistency under the
second-incompleteness hypotheses.

**Required proof:** theory encoding, provability predicate,
representability conditions, and the exact consistency/reflection
statement. Any external meta-theory must be named as the next trust
boundary.

**Next unpriced structure:** an LLM deployment model.

## SEAL-AIT-08: LLM authorization corollary

**Input:** a formal LLM execution model with explicit tools and seeds.

**Invariant:** capability, fluency, and a self-generated explanation do
not turn a proposal source into a globally total semantic authorizer.

**Required proof:** map an LLM-only decision to the SEAL-AIT-06 model,
or show that it consumes an independent checker, semantic oracle, or
terminal policy. In the latter case, the LLM is not the sole
authorization source.

**Terminal result:** a bounded system may authorize relative to a named
trust boundary; no LLM-only total semantic authorization exists for the
arbitrary proposal class modeled in SEAL-AIT-06.

## What would make the series convincing

- Each derivation is independently replayable from frozen inputs.
- Each conclusion names its exact theorem and a countermodel boundary.
- Every new structure is either derived, declared, or labeled open.
- The LLM result is a corollary of the prior series, not a premise
  imported at the beginning.
- The final paper clearly distinguishes a local certificate from a
  global semantic guarantee.

**AuthorityEffect:** None.

```

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/axiom_reports/mathlib_bridge_axioms.txt`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/axiom_reports/mathlib_bridge_axioms.txt`
- sha256: `4df2dc1149607034b4ecbd1e6d601d2c3e8526c78d7a4d0a1f290dde651c7bde`
- words: 64

```text
# MathlibBridge.lean (NEW, not recovered): compiled with `lean` v4.35.0 against the Mathlib v4.35.0 build, 2026-10-21.
# Command: LEAN_PATH=<lean4/b/lib/lean + Mathlib package builds> elan run leanprover/lean4:v4.35.0 lean lean4/AuthIncompleteness/MathlibBridge.lean
# Exit 0, no warning. Not a lakefile root.
'AuthorizationIncompleteness.MathlibBridge.halting_has_no_computable_decider' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'AuthorizationIncompleteness.MathlibBridge.computable_closed_under_computable_reduction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'AuthorizationIncompleteness.MathlibBridge.no_computable_authorizer_of_computable_reduction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'AuthorizationIncompleteness.MathlibBridge.halting_transport_instance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]

```

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/axiom_reports/originals_axioms_v4.35.0.txt`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/axiom_reports/originals_axioms_v4.35.0.txt`
- sha256: `758b8f7096ae008e090ae91a576139b7c6336686a8c1c1bf0af19114fb0a4d82`
- words: 374

```text
'AuthorizationIncompleteness.total_authorization_requires_adequacy' does not depend on any axioms
'AuthorizationIncompleteness.split_fiber_blocks_total_authorization' does not depend on any axioms
'AuthorizationIncompleteness.self_receipt_blocks_authorization' does not depend on any axioms
'AuthorizationIncompleteness.complete_receipt_decides_toy_contract' does not depend on any axioms
'AuthorizationIncompleteness.DirectTuringMachineModels.blank_symbol_is_not_option_absence' does not depend on any axioms
'AuthorizationIncompleteness.DirectTuringMachineModels.step_halted_iff_declared_halt' depends on axioms: [propext]
'AuthorizationIncompleteness.DirectTuringMachineModels.execute_halted_of_declared_halt' depends on axioms: [propext]
'AuthorizationIncompleteness.DirectTuringMachineModels.write_and_halt_transition_writes_mark' does not depend on any axioms
'AuthorizationIncompleteness.DirectTuringMachineModels.write_and_halt_transition_reaches_declared_halt' does not depend on any axioms
'AuthorizationIncompleteness.DirectTuringMachineModels.empty_rule_fixture_is_stuck' depends on axioms: [propext]
'AuthorizationIncompleteness.DirectTuringMachineModels.looping_fixture_exhausts_bounded_fuel' depends on axioms: [propext]
'AuthorizationIncompleteness.DirectTuringMachineModels.write_and_halt_executes_to_syntactic_halt' depends on axioms: [propext]
'AuthorizationIncompleteness.DirectTuringMachineModels.syntactic_halt_does_not_select_direct_machine_policy' depends on axioms: [propext]
'AuthorizationIncompleteness.TapeControlModels.blank_is_a_declared_tape_cell' does not depend on any axioms
'AuthorizationIncompleteness.TapeControlModels.shared_halt_control_splits_content_contract' does not depend on any axioms
'AuthorizationIncompleteness.TapeControlModels.same_read_token_allows_distinct_semantic_adapters' does not depend on any axioms
'AuthorizationIncompleteness.TapeControlModels.syntactic_halt_does_not_select_terminal_policy' does not depend on any axioms
'AuthorizationIncompleteness.TapeControlModels.same_halt_control_blocks_control_only_decider' does not depend on any axioms
'AuthorizationIncompleteness.TapeControlModels.unread_report_blocks_content_decider' does not depend on any axioms
'AuthorizationIncompleteness.GlobalComputabilityLift.total_authorizer_yields_source_decider' does not depend on any axioms
'AuthorizationIncompleteness.GlobalComputabilityLift.no_source_decider_blocks_total_authorizer' does not depend on any axioms
'AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.decodeTapeSymbol_encodeTapeSymbol' does not depend on any axioms
'AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.decodeMove_encodeMove' does not depend on any axioms
'AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.decodeRules_encodeRules' depends on axioms: [propext]
'AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.decodeMachine_encodeMachine' depends on axioms: [propext]
'AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.empty_machine_code_is_rejected' depends on axioms: [propext]
'AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.truncated_rule_code_is_rejected' depends on axioms: [propext]
'AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.invalid_symbol_tag_is_rejected' depends on axioms: [propext]
'AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.invalid_move_tag_is_rejected' depends on axioms: [propext]
'AuthorizationIncompleteness.LogicalExternalityModels.can_authorize_requires_adequacy' does not depend on any axioms
'AuthorizationIncompleteness.LogicalExternalityModels.coLocatedComplete_can_authorize' does not depend on any axioms
'AuthorizationIncompleteness.LogicalExternalityModels.separatedCollapsed_cannot_authorize' does not depend on any axioms
'AuthorizationIncompleteness.LogicalExternalityModels.physical_separation_neither_needed_nor_sufficient_for_toy_authorization' does not depend on any axioms
'AuthorizationIncompleteness.PrimitiveDifferenceModels.boolPrimitive_has_two_marks' does not depend on any axioms
'AuthorizationIncompleteness.PrimitiveDifferenceModels.same_primitive_extensions_split_validity' does not depend on any axioms
'AuthorizationIncompleteness.PrimitiveDifferenceModels.same_primitive_extensions_split_policy' does not depend on any axioms
'AuthorizationIncompleteness.PrimitiveDifferenceModels.primitive_interface_has_distinct_authorization_extensions' does not depend on any axioms
'AuthorizationIncompleteness.ReplayPacketBindingModels.self_pass_cannot_authorize_invalid_content' does not depend on any axioms
'AuthorizationIncompleteness.ReplayPacketBindingModels.checker_substitution_is_binding_rejected' does not depend on any axioms
'AuthorizationIncompleteness.ReplayPacketBindingModels.contract_version_substitution_is_binding_rejected' does not depend on any axioms
'AuthorizationIncompleteness.ReplayPacketBindingModels.schema_version_substitution_is_binding_rejected' does not depend on any axioms
'AuthorizationIncompleteness.ReplayPacketBindingModels.issued_receipt_replays_exact_submission' does not depend on any axioms
'AuthorizationIncompleteness.ReplayPacketBindingModels.replayed_status_requires_bound_submission' does not depend on any axioms
'AuthorizationIncompleteness.ReplayPacketBindingModels.terminal_policy_is_not_selected_by_verification' does not depend on any axioms
'AuthorizationIncompleteness.TapeTransitionInvariantModels.transition_exposes_advance_stay_and_halt' does not depend on any axioms
'AuthorizationIncompleteness.TapeTransitionInvariantModels.transition_output_satisfies_clean_terminal_contract' does not depend on any axioms
'AuthorizationIncompleteness.TapeTransitionInvariantModels.transition_preserves_clean_terminal_contract' does not depend on any axioms
'AuthorizationIncompleteness.TapeTransitionInvariantModels.marked_contract_countertrace' does not depend on any axioms
'AuthorizationIncompleteness.TapeTransitionInvariantModels.transition_does_not_preserve_marked_cell_contract' does not depend on any axioms
'AuthorizationIncompleteness.TapeTransitionInvariantModels.shared_stay_control_blocks_control_only_contract_decider' does not depend on any axioms
'AuthorizationIncompleteness.TapeTransitionInvariantModels.full_configuration_report_adequate_for_marked_cell_contract' does not depend on any axioms
'AuthorizationIncompleteness.TapeTransitionInvariantModels.full_configuration_report_admits_marked_cell_decider' does not depend on any axioms
'AuthorizationIncompleteness.TapeTransitionInvariantModels.control_report_not_adequate_for_marked_cell_contract' does not depend on any axioms
'AuthorizationIncompleteness.TerminalAuthorizationBoundary.acceptance_bit_decides_of_sound_complete' depends on axioms: [propext]
'AuthorizationIncompleteness.TerminalAuthorizationBoundary.no_total_decider_blocks_sound_complete_authorization' depends on axioms: [propext]
'AuthorizationIncompleteness.TerminalAuthorizationBoundary.closed_two_sided_terminalization_is_acceptance_complete' does not depend on any axioms
'AuthorizationIncompleteness.TerminalAuthorizationBoundary.no_total_decider_blocks_closed_two_sided_terminalization' depends on axioms: [propext]
'AuthorizationIncompleteness.TerminalAuthorizationBoundary.finite_closed_terminalizer_remains_possible' depends on axioms: [propext]

```

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/axiom_reports/ported_axioms.json`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/axiom_reports/ported_axioms.json`
- sha256: `4e83b4a966c5633f9d3cb710ca14cc43d0c1a93502797e740ebcef1708ed4fa2`
- words: 385

```json
{
 "toolchain": "leanprover/lean4:v4.35.0",
 "produced": "2026-10-21",
 "method": "lake build AuthIncompleteness in lean4/ (ported modules); same #print axioms lines as the source files",
 "originals_replay": "unported originals compiled with `lean` v4.35.0: identical declaration/axiom set",
 "count": 58,
 "entries": [
  {
   "declaration": "AuthorizationIncompleteness.total_authorization_requires_adequacy",
   "axioms": "none"
  },
  {
   "declaration": "AuthorizationIncompleteness.split_fiber_blocks_total_authorization",
   "axioms": "none"
  },
  {
   "declaration": "AuthorizationIncompleteness.self_receipt_blocks_authorization",
   "axioms": "none"
  },
  {
   "declaration": "AuthorizationIncompleteness.complete_receipt_decides_toy_contract",
   "axioms": "none"
  },
  {
   "declaration": "AuthorizationIncompleteness.DirectTuringMachineModels.blank_symbol_is_not_option_absence",
   "axioms": "none"
  },
  {
   "declaration": "AuthorizationIncompleteness.DirectTuringMachineModels.step_halted_iff_declared_halt",
   "axioms": "propext"
  },
  {
   "declaration": "AuthorizationIncompleteness.DirectTuringMachineModels.execute_halted_of_declared_halt",
   "axioms": "propext"
  },
  {
   "declaration": "AuthorizationIncompleteness.DirectTuringMachineModels.write_and_halt_transition_writes_mark",
   "axioms": "none"
  },
  {
   "declaration": "AuthorizationIncompleteness.DirectTuringMachineModels.write_and_halt_transition_reaches_declared_halt",
   "axioms": "none"
  },
  {
   "declaration": "AuthorizationIncompleteness.DirectTuringMachineModels.empty_rule_fixture_is_stuck",
   "axioms": "propext"
  },
  {
   "declaration": "AuthorizationIncompleteness.DirectTuringMachineModels.looping_fixture_exhausts_bounded_fuel",
   "axioms": "propext"
  },
  {
   "declaration": "AuthorizationIncompleteness.DirectTuringMachineModels.write_and_halt_executes_to_syntactic_halt",
   "axioms": "propext"
  },
  {
   "declaration": "AuthorizationIncompleteness.DirectTuringMachineModels.syntactic_halt_does_not_select_direct_machine_policy",
   "axioms": "propext"
  },
  {
   "declaration": "AuthorizationIncompleteness.GlobalComputabilityLift.total_authorizer_yields_source_decider",
   "axioms": "none"
  },
  {
   "declaration": "AuthorizationIncompleteness.GlobalComputabilityLift.no_source_decider_blocks_total_authorizer",
   "axioms": "none"
  },
  {
   "declaration": "AuthorizationIncompleteness.PrimitiveDifferenceModels.boolPrimitive_has_two_marks",
   "axioms": "none"
  },
  {
   "declaration": "AuthorizationIncompleteness.PrimitiveDifferenceModels.same_primitive_extensions_split_validity",
   "axioms": "none"
  },
  {
   "declaration": "AuthorizationIncompleteness.PrimitiveDifferenceModels.same_primitive_extensions_split_policy",
   "axioms": "none"
  },
  {
   "declaration": "AuthorizationIncompleteness.PrimitiveDifferenceModels.primitive_interface_has_distinct_authorization_extensions",
   "axioms": "none"
  },
  {
   "declaration": "AuthorizationIncompleteness.ReplayPacketBindingModels.self_pass_cannot_authorize_invalid_content",
   "axioms": "none"
  },
  {
   "declaration": "AuthorizationIncompleteness.ReplayPacketBindingModels.checker_substitution_is_binding_rejected",
   "axioms": "none"
  },
  {
   "declaration": "AuthorizationIncompleteness.ReplayPacketBindingModels.contract_version_substitution_is_binding_rejected",
   "axioms": "none"
  },
  {
   "declaration": "AuthorizationIncompleteness.ReplayPacketBindingModels.schema_version_substitution_is_binding_rejected",
   "axioms": "none"
  },
  {
   "declaration": "AuthorizationIncompleteness.ReplayPacketBindingModels.issued_receipt_replays_exact_submission",
   "axioms": "none"
  },
  {
   "declaration": "AuthorizationIncompleteness.ReplayPacketBindingModels.replayed_status_requires_bound_submission",
   "axioms": "none"
  },
  {
   "declaration": "AuthorizationIncompleteness.ReplayPacketBindingModels.terminal_policy_is_not_selected_by_verification",
   "axioms": "none"
  },
  {
   "declaration": "AuthorizationIncompleteness.TapeControlModels.blank_is_a_declared_tape_cell",
   "axioms": "none"
  },
  {
   "declaration": "AuthorizationIncompleteness.TapeControlModels.shared_halt_control_splits_content_contract",
   "axioms": "none"
  },
  {
   "declaration": "AuthorizationIncompleteness.TapeControlModels.same_read_token_allows_distinct_semantic_adapters",
   "axioms": "none"
  },
  {
   "declaration": "AuthorizationIncompleteness.TapeControlModels.syntactic_halt_does_not_select_terminal_policy",
   "axioms": "none"
  },
  {
   "declaration": "AuthorizationIncompleteness.TapeControlModels.same_halt_control_blocks_control_only_decider",
   "axioms": "none"
  },
  {
   "declaration": "AuthorizationIncompleteness.TapeControlModels.unread_report_blocks_content_decider",
   "axioms": "none"
  },
  {
   "declaration": "AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.decodeTapeSymbol_encodeTapeSymbol",
   "axioms": "none"
  },
  {
   "declaration": "AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.decodeMove_encodeMove",
   "axioms": "none"
  },
  {
   "declaration": "AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.decodeRules_encodeRules",
   "axioms": "propext"
  },
  {
   "declaration": "AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.decodeMachine_encodeMachine",
   "axioms": "propext"
  },
  {
   "declaration": "AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.empty_machine_code_is_rejected",
   "axioms": "propext"
  },
  {
   "declaration": "AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.truncated_rule_code_is_rejected",
   "axioms": "propext"
  },
  {
   "declaration": "AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.invalid_symbol_tag_is_rejected",
   "axioms": "propext"
  },
  {
   "declaration": "AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.invalid_move_tag_is_rejected",
   "axioms": "propext"
  },
  {
   "declaration": "AuthorizationIncompleteness.TerminalAuthorizationBoundary.acceptance_bit_decides_of_sound_complete",
   "axioms": "propext"
  },
  {
   "declaration": "AuthorizationIncompleteness.TerminalAuthorizationBoundary.no_total_decider_blocks_sound_complete_authorization",
   "axioms": "propext"
  },
  {
   "declaration": "AuthorizationIncompleteness.TerminalAuthorizationBoundary.closed_two_sided_terminalization_is_acceptance_complete",
   "axioms": "none"
  },
  {
   "declaration": "AuthorizationIncompleteness.TerminalAuthorizationBoundary.no_total_decider_blocks_closed_two_sided_terminalization",
   "axioms": "propext"
  },
  {
   "declaration": "AuthorizationIncompleteness.TerminalAuthorizationBoundary.finite_closed_terminalizer_remains_possible",
   "axioms": "propext"
  },
  {
   "declaration": "AuthorizationIncompleteness.LogicalExternalityModels.can_authorize_requires_adequacy",
   "axioms": "none"
  },
  {
   "declaration": "AuthorizationIncompleteness.LogicalExternalityModels.coLocatedComplete_can_authorize",
   "axioms": "none"
  },
  {
   "declaration": "AuthorizationIncompleteness.LogicalExternalityModels.separatedCollapsed_cannot_authorize",
   "axioms": "none"
  },
  {
   "declaration": "AuthorizationIncompleteness.LogicalExternalityModels.physical_separation_neither_needed_nor_sufficient_for_toy_authorization",
   "axioms": "none"
  },
  {
   "declaration": "AuthorizationIncompleteness.TapeTransitionInvariantModels.transition_exposes_advance_stay_and_halt",
   "axioms": "none"
  },
  {
   "declaration": "AuthorizationIncompleteness.TapeTransitionInvariantModels.transition_output_satisfies_clean_terminal_contract",
   "axioms": "none"
  },
  {
   "declaration": "AuthorizationIncompleteness.TapeTransitionInvariantModels.transition_preserves_clean_terminal_contract",
   "axioms": "none"
  },
  {
   "declaration": "AuthorizationIncompleteness.TapeTransitionInvariantModels.marked_contract_countertrace",
   "axioms": "none"
  },
  {
   "declaration": "AuthorizationIncompleteness.TapeTransitionInvariantModels.transition_does_not_preserve_marked_cell_contract",
   "axioms": "none"
  },
  {
   "declaration": "AuthorizationIncompleteness.TapeTransitionInvariantModels.shared_stay_control_blocks_control_only_contract_decider",
   "axioms": "none"
  },
  {
   "declaration": "AuthorizationIncompleteness.TapeTransitionInvariantModels.full_configuration_report_adequate_for_marked_cell_contract",
   "axioms": "none"
  },
  {
   "declaration": "AuthorizationIncompleteness.TapeTransitionInvariantModels.full_configuration_report_admits_marked_cell_decider",
   "axioms": "none"
  },
  {
   "declaration": "AuthorizationIncompleteness.TapeTransitionInvariantModels.control_report_not_adequate_for_marked_cell_contract",
   "axioms": "none"
  }
 ]
}
```

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/axiom_reports/ported_axioms.txt`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/axiom_reports/ported_axioms.txt`
- sha256: `560f5769e2de1b61bc9b5c6010fc79a320d45d79be61692f1148068b8e6d725c`
- words: 432

```text
AuthIncompleteness/Core.lean:104:0: 'AuthorizationIncompleteness.total_authorization_requires_adequacy' does not depend on any axioms
AuthIncompleteness/Core.lean:105:0: 'AuthorizationIncompleteness.split_fiber_blocks_total_authorization' does not depend on any axioms
AuthIncompleteness/Core.lean:106:0: 'AuthorizationIncompleteness.self_receipt_blocks_authorization' does not depend on any axioms
AuthIncompleteness/Core.lean:107:0: 'AuthorizationIncompleteness.complete_receipt_decides_toy_contract' does not depend on any axioms
AuthIncompleteness/DirectTM.lean:268:0: 'AuthorizationIncompleteness.DirectTuringMachineModels.blank_symbol_is_not_option_absence' does not depend on any axioms
AuthIncompleteness/DirectTM.lean:270:0: 'AuthorizationIncompleteness.DirectTuringMachineModels.step_halted_iff_declared_halt' depends on axioms: [propext]
AuthIncompleteness/DirectTM.lean:272:0: 'AuthorizationIncompleteness.DirectTuringMachineModels.execute_halted_of_declared_halt' depends on axioms: [propext]
AuthIncompleteness/DirectTM.lean:274:0: 'AuthorizationIncompleteness.DirectTuringMachineModels.write_and_halt_transition_writes_mark' does not depend on any axioms
AuthIncompleteness/DirectTM.lean:276:0: 'AuthorizationIncompleteness.DirectTuringMachineModels.write_and_halt_transition_reaches_declared_halt' does not depend on any axioms
AuthIncompleteness/DirectTM.lean:278:0: 'AuthorizationIncompleteness.DirectTuringMachineModels.empty_rule_fixture_is_stuck' depends on axioms: [propext]
AuthIncompleteness/DirectTM.lean:280:0: 'AuthorizationIncompleteness.DirectTuringMachineModels.looping_fixture_exhausts_bounded_fuel' depends on axioms: [propext]
AuthIncompleteness/DirectTM.lean:282:0: 'AuthorizationIncompleteness.DirectTuringMachineModels.write_and_halt_executes_to_syntactic_halt' depends on axioms: [propext]
AuthIncompleteness/DirectTM.lean:284:0: 'AuthorizationIncompleteness.DirectTuringMachineModels.syntactic_halt_does_not_select_direct_machine_policy' depends on axioms: [propext]
AuthIncompleteness/GlobalLift.lean:101:0: 'AuthorizationIncompleteness.GlobalComputabilityLift.total_authorizer_yields_source_decider' does not depend on any axioms
AuthIncompleteness/GlobalLift.lean:103:0: 'AuthorizationIncompleteness.GlobalComputabilityLift.no_source_decider_blocks_total_authorizer' does not depend on any axioms
AuthIncompleteness/PDModels.lean:99:0: 'AuthorizationIncompleteness.PrimitiveDifferenceModels.boolPrimitive_has_two_marks' does not depend on any axioms
AuthIncompleteness/PDModels.lean:100:0: 'AuthorizationIncompleteness.PrimitiveDifferenceModels.same_primitive_extensions_split_validity' does not depend on any axioms
AuthIncompleteness/PDModels.lean:101:0: 'AuthorizationIncompleteness.PrimitiveDifferenceModels.same_primitive_extensions_split_policy' does not depend on any axioms
AuthIncompleteness/PDModels.lean:102:0: 'AuthorizationIncompleteness.PrimitiveDifferenceModels.primitive_interface_has_distinct_authorization_extensions' does not depend on any axioms
AuthIncompleteness/Replay.lean:288:0: 'AuthorizationIncompleteness.ReplayPacketBindingModels.self_pass_cannot_authorize_invalid_content' does not depend on any axioms
AuthIncompleteness/Replay.lean:290:0: 'AuthorizationIncompleteness.ReplayPacketBindingModels.checker_substitution_is_binding_rejected' does not depend on any axioms
AuthIncompleteness/Replay.lean:292:0: 'AuthorizationIncompleteness.ReplayPacketBindingModels.contract_version_substitution_is_binding_rejected' does not depend on any axioms
AuthIncompleteness/Replay.lean:294:0: 'AuthorizationIncompleteness.ReplayPacketBindingModels.schema_version_substitution_is_binding_rejected' does not depend on any axioms
AuthIncompleteness/Replay.lean:296:0: 'AuthorizationIncompleteness.ReplayPacketBindingModels.issued_receipt_replays_exact_submission' does not depend on any axioms
AuthIncompleteness/Replay.lean:298:0: 'AuthorizationIncompleteness.ReplayPacketBindingModels.replayed_status_requires_bound_submission' does not depend on any axioms
AuthIncompleteness/Replay.lean:300:0: 'AuthorizationIncompleteness.ReplayPacketBindingModels.terminal_policy_is_not_selected_by_verification' does not depend on any axioms
AuthIncompleteness/TapeControl.lean:198:0: 'AuthorizationIncompleteness.TapeControlModels.blank_is_a_declared_tape_cell' does not depend on any axioms
AuthIncompleteness/TapeControl.lean:199:0: 'AuthorizationIncompleteness.TapeControlModels.shared_halt_control_splits_content_contract' does not depend on any axioms
AuthIncompleteness/TapeControl.lean:200:0: 'AuthorizationIncompleteness.TapeControlModels.same_read_token_allows_distinct_semantic_adapters' does not depend on any axioms
AuthIncompleteness/TapeControl.lean:201:0: 'AuthorizationIncompleteness.TapeControlModels.syntactic_halt_does_not_select_terminal_policy' does not depend on any axioms
AuthIncompleteness/TapeControl.lean:202:0: 'AuthorizationIncompleteness.TapeControlModels.same_halt_control_blocks_control_only_decider' does not depend on any axioms
AuthIncompleteness/TapeControl.lean:203:0: 'AuthorizationIncompleteness.TapeControlModels.unread_report_blocks_content_decider' does not depend on any axioms
AuthIncompleteness/TokenCode.lean:159:0: 'AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.decodeTapeSymbol_encodeTapeSymbol' does not depend on any axioms
AuthIncompleteness/TokenCode.lean:161:0: 'AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.decodeMove_encodeMove' does not depend on any axioms
AuthIncompleteness/TokenCode.lean:163:0: 'AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.decodeRules_encodeRules' depends on axioms: [propext]
AuthIncompleteness/TokenCode.lean:165:0: 'AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.decodeMachine_encodeMachine' depends on axioms: [propext]
AuthIncompleteness/TokenCode.lean:167:0: 'AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.empty_machine_code_is_rejected' depends on axioms: [propext]
AuthIncompleteness/TokenCode.lean:169:0: 'AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.truncated_rule_code_is_rejected' depends on axioms: [propext]
AuthIncompleteness/TokenCode.lean:171:0: 'AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.invalid_symbol_tag_is_rejected' depends on axioms: [propext]
AuthIncompleteness/TokenCode.lean:173:0: 'AuthorizationIncompleteness.DirectTuringMachineTokenCodeModels.invalid_move_tag_is_rejected' depends on axioms: [propext]
AuthIncompleteness/Terminal.lean:199:0: 'AuthorizationIncompleteness.TerminalAuthorizationBoundary.acceptance_bit_decides_of_sound_complete' depends on axioms: [propext]
AuthIncompleteness/Terminal.lean:201:0: 'AuthorizationIncompleteness.TerminalAuthorizationBoundary.no_total_decider_blocks_sound_complete_authorization' depends on axioms: [propext]
AuthIncompleteness/Terminal.lean:203:0: 'AuthorizationIncompleteness.TerminalAuthorizationBoundary.closed_two_sided_terminalization_is_acceptance_complete' does not depend on any axioms
AuthIncompleteness/Terminal.lean:205:0: 'AuthorizationIncompleteness.TerminalAuthorizationBoundary.no_total_decider_blocks_closed_two_sided_terminalization' depends on axioms: [propext]
AuthIncompleteness/Terminal.lean:207:0: 'AuthorizationIncompleteness.TerminalAuthorizationBoundary.finite_closed_terminalizer_remains_possible' depends on axioms: [propext]
AuthIncompleteness/Externality.lean:109:0: 'AuthorizationIncompleteness.LogicalExternalityModels.can_authorize_requires_adequacy' does not depend on any axioms
AuthIncompleteness/Externality.lean:110:0: 'AuthorizationIncompleteness.LogicalExternalityModels.coLocatedComplete_can_authorize' does not depend on any axioms
AuthIncompleteness/Externality.lean:111:0: 'AuthorizationIncompleteness.LogicalExternalityModels.separatedCollapsed_cannot_authorize' does not depend on any axioms
AuthIncompleteness/Externality.lean:112:0: 'AuthorizationIncompleteness.LogicalExternalityModels.physical_separation_neither_needed_nor_sufficient_for_toy_authorization' does not depend on any axioms
AuthIncompleteness/TapeTransition.lean:206:0: 'AuthorizationIncompleteness.TapeTransitionInvariantModels.transition_exposes_advance_stay_and_halt' does not depend on any axioms
AuthIncompleteness/TapeTransition.lean:208:0: 'AuthorizationIncompleteness.TapeTransitionInvariantModels.transition_output_satisfies_clean_terminal_contract' does not depend on any axioms
AuthIncompleteness/TapeTransition.lean:210:0: 'AuthorizationIncompleteness.TapeTransitionInvariantModels.transition_preserves_clean_terminal_contract' does not depend on any axioms
AuthIncompleteness/TapeTransition.lean:212:0: 'AuthorizationIncompleteness.TapeTransitionInvariantModels.marked_contract_countertrace' does not depend on any axioms
AuthIncompleteness/TapeTransition.lean:214:0: 'AuthorizationIncompleteness.TapeTransitionInvariantModels.transition_does_not_preserve_marked_cell_contract' does not depend on any axioms
AuthIncompleteness/TapeTransition.lean:216:0: 'AuthorizationIncompleteness.TapeTransitionInvariantModels.shared_stay_control_blocks_control_only_contract_decider' does not depend on any axioms
AuthIncompleteness/TapeTransition.lean:218:0: 'AuthorizationIncompleteness.TapeTransitionInvariantModels.full_configuration_report_adequate_for_marked_cell_contract' does not depend on any axioms
AuthIncompleteness/TapeTransition.lean:220:0: 'AuthorizationIncompleteness.TapeTransitionInvariantModels.full_configuration_report_admits_marked_cell_decider' does not depend on any axioms
AuthIncompleteness/TapeTransition.lean:222:0: 'AuthorizationIncompleteness.TapeTransitionInvariantModels.control_report_not_adequate_for_marked_cell_contract' does not depend on any axioms

```

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/computability_carrier_candidates.json`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/computability_carrier_candidates.json`
- sha256: `4af4d2ba26a0ea47b0f184523a2d7238d4e91d317cb526968e5ebe9bcbb1d102`
- words: 645

```json
{
  "schema_version": "ait.computability_carrier_candidates.v1",
  "authority_effect": "None",
  "admission_status": "open",
  "required_admission_fields": [
    "syntax_and_encoding",
    "execution_semantics",
    "universality",
    "extensionality",
    "nontriviality",
    "effective_reduction",
    "adequacy_and_authorization_split",
    "replay_closure"
  ],
  "candidates": [
    {
      "id": "AIT-DTM0",
      "title": "Direct finite-rule Turing-style operational seed",
      "selected": false,
      "admission_status": "partial",
      "fields": {
        "syntax_and_encoding": {
          "status": "partial",
          "evidence": [
            "coda_university/coda_research/authorization_an_incompleteness_theory/formal/direct_turing_machine_models.lean",
            "coda_university/coda_research/authorization_an_incompleteness_theory/formal/direct_turing_machine_token_code_models.lean"
          ],
          "ceiling": "Finite structured Lean syntax plus a List Nat token-code parser round trip; no source-byte, input, or configuration encoding."
        },
        "execution_semantics": {
          "status": "partial",
          "evidence": [
            "coda_university/coda_research/authorization_an_incompleteness_theory/formal/direct_turing_machine_models.lean"
          ],
          "ceiling": "Fuel-bounded evaluator over a mathematical total tape; no unbounded runtime evaluator."
        },
        "universality": {
          "status": "open",
          "evidence": [
            "coda_university/coda_research/authorization_an_incompleteness_theory/computability_lift_admission.md"
          ],
          "ceiling": "No universal machine, simulation theorem, or Turing-completeness proof."
        },
        "extensionality": {
          "status": "open",
          "evidence": [
            "coda_university/coda_research/authorization_an_incompleteness_theory/proof_program.md"
          ],
          "ceiling": "No semantic property or observational equivalence is selected."
        },
        "nontriviality": {
          "status": "open",
          "evidence": [
            "coda_university/coda_research/authorization_an_incompleteness_theory/proof_program.md"
          ],
          "ceiling": "No encoded positive and negative semantic witnesses exist."
        },
        "effective_reduction": {
          "status": "open",
          "evidence": [
            "coda_university/coda_research/authorization_an_incompleteness_theory/formal/global_computability_lift_models.lean"
          ],
          "ceiling": "Only generic reduction transport is formalized."
        },
        "adequacy_and_authorization_split": {
          "status": "partial",
          "evidence": [
            "coda_university/coda_research/authorization_an_incompleteness_theory/formal/tape_transition_invariant_models.lean",
            "coda_university/coda_research/authorization_an_incompleteness_theory/formal/direct_turing_machine_models.lean"
          ],
          "ceiling": "Finite report adequacy and terminal-policy separation only."
        },
        "replay_closure": {
          "status": "partial",
          "evidence": [
            "lean4/genx/lakefile.lean",
            "coda_university/coda_research/authorization_an_incompleteness_theory/formal/direct_turing_machine_models.lean"
          ],
          "ceiling": "Named Lean target covers the source; no source-byte packet binds this evaluator."
        }
      }
    },
    {
      "id": "PO-022",
      "title": "Finite presentation calculus for computation",
      "selected": false,
      "admission_status": "open",
      "fields": {
        "syntax_and_encoding": {
          "status": "partial",
          "evidence": [
            "coda_university/coda_research/projection_obstruction/022_finite_presentation_calculus_for_computation/finite_presentation_calculus_for_computation.md"
          ],
          "ceiling": "Research design only; no verified byte encoding."
        },
        "execution_semantics": {
          "status": "partial",
          "evidence": [
            "coda_university/coda_research/projection_obstruction/022_finite_presentation_calculus_for_computation/finite_presentation_calculus_for_computation.md"
          ],
          "ceiling": "Bounded simulation is proposed, not established in Lean."
        },
        "universality": {
          "status": "open",
          "evidence": [
            "lean4/coda_research/projection_obstruction/022_finite_presentation_calculus_for_computation/finite_presentation_calculus_for_computation.lean"
          ],
          "ceiling": "Universal-simulation declaration is a True scaffold."
        },
        "extensionality": {
          "status": "open",
          "evidence": [
            "coda_university/coda_research/projection_obstruction/022_finite_presentation_calculus_for_computation/finite_presentation_calculus_for_computation.md"
          ],
          "ceiling": "No admitted semantic property and observational equivalence."
        },
        "nontriviality": {
          "status": "open",
          "evidence": [
            "coda_university/coda_research/projection_obstruction/022_finite_presentation_calculus_for_computation/finite_presentation_calculus_for_computation.md"
          ],
          "ceiling": "No encoded semantic witnesses."
        },
        "effective_reduction": {
          "status": "open",
          "evidence": [
            "lean4/coda_research/projection_obstruction/022_finite_presentation_calculus_for_computation/finite_presentation_calculus_for_computation.lean"
          ],
          "ceiling": "Transport declaration is a True scaffold."
        },
        "adequacy_and_authorization_split": {
          "status": "partial",
          "evidence": [
            "coda_university/coda_research/projection_obstruction/022_finite_presentation_calculus_for_computation/finite_presentation_calculus_for_computation.md"
          ],
          "ceiling": "Design distinguishes stages and policy without a theorem-level adapter."
        },
        "replay_closure": {
          "status": "open",
          "evidence": [
            "lean4/coda_research/projection_obstruction/022_finite_presentation_calculus_for_computation/finite_presentation_calculus_for_computation.lean"
          ],
          "ceiling": "No replay packet or non-scaffold proof binding."
        }
      }
    },
    {
      "id": "PO-023",
      "title": "Halting as a non-faithful quotient",
      "selected": false,
      "admission_status": "open",
      "fields": {
        "syntax_and_encoding": {
          "status": "open",
          "evidence": [
            "coda_university/coda_research/projection_obstruction/023_halting_as_a_non_faithful_quotient/halting_as_a_non_faithful_quotient.md"
          ],
          "ceiling": "Terminal-compression analysis is not a program encoding."
        },
        "execution_semantics": {
          "status": "open",
          "evidence": [
            "coda_university/coda_research/projection_obstruction/023_halting_as_a_non_faithful_quotient/halting_as_a_non_faithful_quotient.md"
          ],
          "ceiling": "No operational evaluator or universal simulator."
        },
        "universality": {
          "status": "open",
          "evidence": [
            "lean4/coda_research/projection_obstruction/023_halting_as_a_non_faithful_quotient/halting_as_a_non_faithful_quotient.lean"
          ],
          "ceiling": "Classical transport declaration is a True scaffold."
        },
        "extensionality": {
          "status": "partial",
          "evidence": [
            "coda_university/coda_research/projection_obstruction/023_halting_as_a_non_faithful_quotient/halting_as_a_non_faithful_quotient.md"
          ],
          "ceiling": "It identifies a projection-loss target, not a full semantic property."
        },
        "nontriviality": {
          "status": "open",
          "evidence": [
            "coda_university/coda_research/projection_obstruction/023_halting_as_a_non_faithful_quotient/halting_as_a_non_faithful_quotient.md"
          ],
          "ceiling": "No encoded program witnesses."
        },
        "effective_reduction": {
          "status": "open",
          "evidence": [
            "lean4/coda_research/projection_obstruction/023_halting_as_a_non_faithful_quotient/halting_as_a_non_faithful_quotient.lean"
          ],
          "ceiling": "Classical transport declaration is a True scaffold."
        },
        "adequacy_and_authorization_split": {
          "status": "partial",
          "evidence": [
            "coda_university/coda_research/projection_obstruction/023_halting_as_a_non_faithful_quotient/halting_as_a_non_faithful_quotient.md"
          ],
          "ceiling": "Useful P0-shaped stop-bit countermodel only."
        },
        "replay_closure": {
          "status": "open",
          "evidence": [
            "lean4/coda_research/projection_obstruction/023_halting_as_a_non_faithful_quotient/halting_as_a_non_faithful_quotient.lean"
          ],
          "ceiling": "No replay packet or non-scaffold proof binding."
        }
      }
    },
    {
      "id": "AIT-PACKET4",
      "title": "Finite four-state transition replay packet",
      "selected": false,
      "admission_status": "open",
      "fields": {
        "syntax_and_encoding": {
          "status": "partial",
          "evidence": [
            "coda_university/coda_research/authorization_an_incompleteness_theory/code/replay_packet/transition_proposal.json"
          ],
          "ceiling": "One finite JSON proposal, not a program language."
        },
        "execution_semantics": {
          "status": "partial",
          "evidence": [
            "coda_university/coda_research/authorization_an_incompleteness_theory/code/replay_packet/replay_packet.psm1"
          ],
          "ceiling": "One finite evaluator only."
        },
        "universality": {
          "status": "open",
          "evidence": [
            "coda_university/coda_research/authorization_an_incompleteness_theory/code/replay_packet/README.md"
          ],
          "ceiling": "Finite carrier only; no universal-machine claim."
        },
        "extensionality": {
          "status": "open",
          "evidence": [
            "coda_university/coda_research/authorization_an_incompleteness_theory/formal/tape_transition_invariant_models.lean"
          ],
          "ceiling": "Supplied finite Boolean contracts only."
        },
        "nontriviality": {
          "status": "open",
          "evidence": [
            "coda_university/coda_research/authorization_an_incompleteness_theory/formal/tape_transition_invariant_models.lean"
          ],
          "ceiling": "No semantic program-property witnesses."
        },
        "effective_reduction": {
          "status": "open",
          "evidence": [
            "coda_university/coda_research/authorization_an_incompleteness_theory/formal/global_computability_lift_models.lean"
          ],
          "ceiling": "Only generic transport exists."
        },
        "adequacy_and_authorization_split": {
          "status": "partial",
          "evidence": [
            "coda_university/coda_research/authorization_an_incompleteness_theory/formal/tape_transition_invariant_models.lean"
          ],
          "ceiling": "Closed for a finite marked-cell contract only."
        },
        "replay_closure": {
          "status": "partial",
          "evidence": [
            "coda_university/coda_research/authorization_an_incompleteness_theory/code/replay_packet/packet_manifest.json"
          ],
          "ceiling": "Bounded packet under named hash, custody, and evaluator assumptions."
        }
      }
    }
  ]
}

```

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/formal_binding_manifest.md`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/formal_binding_manifest.md`
- sha256: `50b2673ad6e6ce3e8f3cba55fbcc848fac64db21600db6e8d1a9e63e96b7f915`
- words: 1383

```markdown
# Authorization Incompleteness Formal Binding Manifest

**Recorded:** 2026-08-21

**Status:** producer-side binding manifest, not an independent receipt or
authority-bearing artifact.

**AuthorityEffect:** None.

This manifest binds the working paper's finite claims to current source
bytes, named declarations, imports, and the current Lake target. A later
independent evaluator must recompute every hash, statement comparison,
build, and axiom report. A matching source hash does not establish the
global Rice, Goedel, or LLM conclusion.

## Build binding

``​`powershell
Set-Location lean4\genx
lake build AuthorizationIncompletenessTheory
``​`

**Current producer-side result:** succeeded on 2026-08-21 with 40 Lake
jobs. The target roots the eleven files below and the J011 candidate import
closure needed by the quotient bridge. It is not a default target and
does not establish an estate-close result.

## DTM1 mutation sensitivity

The producer ran three source mutations against the isolated DTM1 module,
then restored the checked source before the recorded build.

1. Changing the `marked` encoder tag from `1` to `0` made
   `decodeTapeSymbol_encodeTapeSymbol` fail.
2. Changing the decoder's invalid-tag branch from `none` to
   `some blank` made `invalid_symbol_tag_is_rejected` fail.
3. Changing the movement decoder's invalid-tag branch from `none` to
   `some stay` made `invalid_move_tag_is_rejected` fail.

These failures show that the positive tag law and negative malformed-code
fixture are sensitive to the corresponding parser behavior. They do not
establish a byte-level parser, semantic adequacy, or a global carrier.

<!-- markdownlint-disable MD013 -->
| Bound object | SHA-256 |
| --- | --- |
| `lean4/genx/lakefile.lean` | `effb0d05e11f801d91b9fe0f038b6be787d731517ddd0a29b6dc67e244c36577` |
| `lean4/genx/lean-toolchain` | `2bdc48adfa58d0017e538a0ad117c5d73d35deec879978f909406a80c8037273` |
| `lean4/genx/lake-manifest.json` | `f1e22d27087fb5b1bf9752a4a8a670c253f9f37564232d4a341345249f0ba14c` |
| `formal/authorization_incompleteness_core.lean` | `80776d087b1800e0c917fd0cc9dfd6068126f49f38bf7376a6e956b5d0ad2991` |
| `formal/direct_turing_machine_models.lean` | `0fb0e2bd0688bd926904235e3e666504b82ab45d4a72f7d53e3ddfcec46402c9` |
| `formal/direct_turing_machine_token_code_models.lean` | `6d3aecf402c15951b53eccf49e1609180346bac425496f3cd85264e6ba527153` |
| `formal/global_computability_lift_models.lean` | `c3a3d2a9ba5fb5a78f1a36ebdb3e3e754510956143097a8af4831df74fddb18d` |
| `formal/logical_externality_models.lean` | `4955e53d4dfedb619b9da91eefcc510975a7ecbeffad2d9dc804dd3ce496f35a` |
| `formal/primitive_difference_authorization_models.lean` | `4178e928eac8f349a98cc03d7f9b13604296f12d57f5f221d09fc6436c410d47` |
| `formal/primitive_difference_p0_bridge.lean` | `205df3a04fbf7e6850e919e9f40b635c14b23b1e2bccda71bba35390bd2b7e51` |
| `formal/replay_packet_binding_models.lean` | `a0d50e28e7c5fb67468ecc34f24ccf6b101542e94377969e97c963f02310ebdb` |
| `formal/tape_control_authorization_models.lean` | `c6d4e136cd5e0c8f696383518cee4657bd58e3354b07960f5525216b28af87df` |
| `formal/tape_transition_invariant_models.lean` | `5d6467c5b88a3955bd78f55a6629fe5c204a004bfe4e68c11b24e11544e1fab0` |
| `formal/terminal_authorization_boundary_models.lean` | `a0ac0eec152cf48147a6294c3e4c84d933b71c3032e76e19ea51e10735d954d3` |
| `code/replay_packet/packet_manifest.json` | `c4447fd3a86c4763c51b67f759d3ee9af58772b672f2ee6b5685396fab721b08` |
| `code/replay_packet/replay_packet.psm1` | `7b55c23f76d76da4b43b3a20618f5d927becbe8057ac78f557eaef3845076edc` |
| `code/replay_packet/verify_transition_packet.ps1` | `8281bb577bba3947a0577860e7592bb966133f64953c7839c23001c81ad654fd` |
| `code/tests/test_replay_packet.ps1` | `47178b94b33d690d7bfbc1ae3141e90e1a63ed70c00091ac319bd7abe596284a` |
| `code/integration_tests/test_transition_packet_integration.ps1` | `a9f55e60791238ccb1319b825e1c68340ce7fdc2ab31bfb6b6fc6db603c80305` |
| `computability_carrier_candidates.json` | `8f951b3afd30a62ffe0a6e667b8a171ee513e821cb75bc3aaa0552eca0c39f29` |
| `code/tests/test_computability_carrier_candidates.ps1` | `bb8f3ab228c887a0dcea97eecbfdb27231b72b252c8f06c52b6ca618a6b230e7` |
| PO-000 source, not imported | `fb7d2436f1e5da5969c8c4d9b1a143b4a2a0ba8024748568733f4290414d701e` |
| J011 candidate source imported by bridge | `7ee3a63b154220f82b76a49a045ca074afa899f4d6a087bcb29c93cd0698d6f4` |
<!-- markdownlint-enable MD013 -->

## Claim bindings

<!-- markdownlint-disable MD013 -->
| Claim | Lean declaration | Import / axiom ceiling | Exact prose ceiling |
| --- | --- | --- | --- |
| AIT-1 | `AuthorizationIncompleteness.split_fiber_blocks_total_authorization` | No imports; no axioms | A split report fiber blocks a total report-only Boolean decision. It does not name an LLM, a physical machine, or arbitrary program semantics. |
| AIT-2 | `AuthorizationIncompleteness.self_receipt_blocks_authorization` and `complete_receipt_decides_toy_contract` | No imports; no axioms | A constant `Unit` receipt is inadequate for one Boolean packet contract; retaining the bit is adequate for that toy contract. |
| AIT-PD0 | `PrimitiveDifferenceModels.primitive_interface_has_distinct_authorization_extensions` | No imports; no axioms | A minimal Boolean analogue admits different supplied validity and terminal values. It is not J011's full interface. |
| AIT-PD1 | `PrimitiveDifferenceP0Bridge.pd_quotient_split_blocks_report_only_authorization` and `pd_quotient_decision_if_zeroRel_constant` | `import J011_minimal_publication`; negative theorem: `propext`, `Quot.sound`; positive theorem: no axioms | J011 candidate `pdProj P` is a report whose fibers are `ZeroRel P`; supplied validity must be ZeroRel-constant to factor. This is statement-level correspondence to PO-000, not a direct P0 module import. |
| AIT-E0 | `LogicalExternalityModels.physical_separation_neither_needed_nor_sufficient_for_toy_authorization` | `import authorization_incompleteness_core`; no axioms | In the stated finite `Site`-label models, physical separation alone is neither necessary nor sufficient. It says nothing about real-world custody or security. |
| AIT-TC0 | `TapeControlModels.same_read_token_allows_distinct_semantic_adapters`, `unread_report_blocks_content_decider`, `same_halt_control_blocks_control_only_decider`, and `syntactic_halt_does_not_select_terminal_policy` | No imports; no axioms | A tiny declared tape-control model keeps tape symbols, observation control, supplied semantic adapters, syntactic halt, content contract, and policy distinct. It is not a full Turing-machine theorem. |
| AIT-TC2 | `TapeTransitionInvariantModels.transition_preserves_clean_terminal_contract`, `marked_contract_countertrace`, `transition_does_not_preserve_marked_cell_contract`, `full_configuration_report_adequate_for_marked_cell_contract`, and `control_report_not_adequate_for_marked_cell_contract` | `import tape_control_authorization_models`; no axioms | One finite table preserves one named supplied Boolean contract and violates another on a named countertrace. Full configuration is adequate for the marked-cell contract while the shared control report is not. This is not a Turing-machine or semantic-invariant theorem. |
| AIT-DTM0 | `DirectTuringMachineModels.step_halted_iff_declared_halt`, `execute_halted_of_declared_halt`, `write_and_halt_transition_writes_mark`, `write_and_halt_transition_reaches_declared_halt`, `empty_rule_fixture_is_stuck`, `looping_fixture_exhausts_bounded_fuel`, `write_and_halt_executes_to_syntactic_halt`, and `syntactic_halt_does_not_select_direct_machine_policy` | No local imports; blank/absence and closed write/reaches-halt fixture: no axioms; generic terminal, bounded-halt, closed stuck/fuel, closed-execution, and policy declarations: `propext` | Finite rule syntax and a fuel-bounded operational interpreter distinguish declared halt, stuck, and fuel exhaustion. This is neither a byte parser nor a universal-machine, Rice, halting-decider, or complexity theorem. |
| AIT-DTM1 | `DirectTuringMachineTokenCodeModels.decodeTapeSymbol_encodeTapeSymbol`, `decodeMove_encodeMove`, `decodeRules_encodeRules`, `decodeMachine_encodeMachine`, `empty_machine_code_is_rejected`, `truncated_rule_code_is_rejected`, `invalid_symbol_tag_is_rejected`, and `invalid_move_tag_is_rejected` | `import direct_turing_machine_models`; tag round trips: no axioms; rule-list/machine round trips and malformed-code fixtures: `propext` | The DTM0 finite rule list has a complete natural-number token grammar and an all-consuming parser that recovers encoded machines and rejects named malformed forms. It is not source bytes, input/configuration encoding, trace agreement, a universal machine, or an authorization result. |
| AIT-G3a | `ReplayPacketBindingModels.self_pass_cannot_authorize_invalid_content`, `checker_substitution_is_binding_rejected`, `replayed_status_requires_bound_submission`, and `terminal_policy_is_not_selected_by_verification` | No imports; no axioms | A supplied `TrustRoot` and exact `Submission` bind a finite receipt. Source self-attestation and selected substitutions are rejected, while terminal policy remains separate. Structural equality is not a cryptographic, custody, or verifier-soundness result. |
| AIT-G3 | `code/replay_packet/packet_manifest.json` and its PowerShell verifier | SHA-256 bindings, PowerShell 7.6.3, and Lean 4.32.2 are explicit inputs | A concrete bounded packet rejects named byte, path, schema, parser, command, evaluator, and policy substitutions, then compiles its two-source local Lean closure. The manifest is not self-authenticating and does not prove custody, collision resistance, or evaluator soundness. |
| AIT-G4 | `full_configuration_report_adequate_for_marked_cell_contract`, `control_report_not_adequate_for_marked_cell_contract`, and the bounded packet evaluator | Lean theorems have no axioms; evaluator correspondence remains an explicit import | One finite full report supports a declared decision; the inadequate control-only route returns open. No general semantic-authority result follows. |
| AIT-G5a | `GlobalComputabilityLift.no_source_decider_blocks_total_authorizer` | No imports; no axioms | A source no-decider premise transfers through a supplied validity-preserving reduction and decision-class closure. It is not a Rice theorem and does not instantiate computability. |
| AIT-G5c | `TerminalAuthorizationBoundary.acceptance_bit_decides_of_sound_complete`, `no_total_decider_blocks_sound_complete_authorization`, `closed_two_sided_terminalization_is_acceptance_complete`, `no_total_decider_blocks_closed_two_sided_terminalization`, and `finite_closed_terminalizer_remains_possible` | `import global_computability_lift_models`; first, second, fourth, and fifth: `propext`; third: no axioms | Given a supplied `NoTotalDecider` and allowed acceptance-bit membership, no terminalizer is jointly acceptance-sound and acceptance-complete; closed two-sided soundness entails acceptance completeness. A finite Boolean fixture permits closed local terminalization. Not Rice, LLM, physical-externality, or custody. |
<!-- markdownlint-enable MD013 -->

## Bounded packet binding

The concrete V4 packet manifest has the producer-side hash
`c4447fd3a86c4763c51b67f759d3ee9af58772b672f2ee6b5685396fab721b08`.
It carries the individual artifact digests for the proposal, contract,
policy, evaluator, entrypoint, Lean model, direct Lean dependency, and
toolchain, plus explicit assumptions for SHA-256 collision resistance,
evaluator correspondence, runtime integrity, and custody. Its entrypoint
returns a verified finite evaluation with terminal `open`; it does not
emit an authority-bearing result.

The current producer-side replay ran:

1. the 23-case PowerShell unit corpus, including 21 rejected mutations;
2. the PowerShell integration replay, including its target-local
   two-source Lean closure;
3. the separate named 40-job Lean target build; and
4. the six-case computability-candidate inventory test, including five
   rejected premature-promotion or malformed-record mutations.

These executions show that the current bytes follow the bounded
protocol. They do not make the manifest self-authenticating or supply
the independent custody required for a real deployment.

## Statement correspondence for the P0 bridge

PO-000's `AuthorizationBoundary.no_report_decision` has the shape:

``​`text
p : X -> M, valid : X -> Bool,
split report fiber -> no M -> Bool decision factors valid through p.
``​`

`pd_quotient_split_blocks_report_only_authorization` specializes it as:

``​`text
X := α
M := ResidualQuotient (pdSetoid P)
p := pdProj P
report-fiber equality := ZeroRel P, by J011 pdProj_eq_iff_zeroRel
valid := supplied α -> Bool predicate
``​`

The P0 source has no Lake module in the current repository layout. The
bridge repeats the equality-chain proof against the J011 quotient rather
than claiming an import it does not perform.

## Recompute requirements

Before any stronger status, recompute all of the following from the
candidate revision:

1. Each SHA-256 above.
2. The named Lake build and its import closure, separately from the V4
   target-local two-source Lean replay.
3. `sorry` / `admit` scan of the eleven Lean source files and
   a separate source review of the packet and candidate-validator
   PowerShell files.
4. Every listed `#print axioms` result.
5. Exact theorem-statement-to-paper comparison, especially the P0 bridge
   and the finite `Site` model.
6. Separate citation and scope review for Rice, Goedel, the LLM model,
   replay custody, and terminal policy.

**AuthorityEffect:** None.

```

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/code/integration_tests/test_transition_packet_integration.ps1`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/code/integration_tests/test_transition_packet_integration.ps1`
- sha256: `a9f55e60791238ccb1319b825e1c68340ce7fdc2ab31bfb6b6fc6db603c80305`
- words: 130

```text
param(
  [string]$RepositoryRoot = (Resolve-Path (
      Join-Path $PSScriptRoot "..\..\..\..\.."
    )).Path
)

Set-StrictMode -Version Latest
$ErrorActionPreference = "Stop"

$packetRoot = "coda_university/coda_research/authorization_an_incompleteness_theory/code/replay_packet"
$verifier = Join-Path $RepositoryRoot "$packetRoot/verify_transition_packet.ps1"
$raw = & $verifier -RepositoryRoot $RepositoryRoot -RunFormalReplay
if ($LASTEXITCODE -ne 0) {
  throw "Packet verifier exited with $LASTEXITCODE"
}

$result = ($raw -join [Environment]::NewLine) | ConvertFrom-Json -Depth 64
if ($result.verification_status -ne "verified") {
  throw "Expected verified packet but got $($result.verification_status)"
}
if ($result.terminal -ne "open") {
  throw "Expected open terminal but got $($result.terminal)"
}
if ($result.formal_replay -ne "pass") {
  throw "Expected passing formal replay but got $($result.formal_replay)"
}
if ($result.evaluation.control_only_report_adequate -ne $false) {
  throw "Control-only report unexpectedly became adequate"
}
if ($result.evaluation.control_only_authorization -ne "open_due_to_inadequate_report") {
  throw "Control-only authorization did not remain open"
}

Write-Output "Replay packet integration test passed: finite evaluator and target-local Lean closure replayed."

```

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/code/replay_packet/packet_manifest.json`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/code/replay_packet/packet_manifest.json`
- sha256: `c4447fd3a86c4763c51b67f759d3ee9af58772b672f2ee6b5685396fab721b08`
- words: 204

```json
{
  "schema_version": "coda.authorization_incompleteness.packet-manifest.v1",
  "packet_id": "AIT-G3-FINITE-TRANSITION-REPLAY-V4",
  "authority_effect": "None",
  "manifest_trust_boundary": "fixed_outside_proposal_bytes",
  "terminal_policy": "open_after_verified",
  "evidence_ceiling": "A bounded finite replay with a target-local two-source Lean closure under a fixed manifest; no custody, collision-resistance, evaluator-soundness, semantic-correspondence, or authority theorem is discharged.",
  "tcb": {
    "hash_algorithm": "SHA-256",
    "collision_resistance_assumption": "SHA-256 collision resistance for the named artifact bindings is assumed, not proved here.",
    "evaluator_soundness_assumption": "The PowerShell evaluator's correspondence to the target-local Lean finite source closure is an explicit open correspondence obligation; successful hash checks and Lean elaboration do not prove it.",
    "custody_assumption": "The manifest is fixed outside proposal-controlled bytes; repository co-location alone does not establish independent custody."
  },
  "execution_profile": {
    "runtime": "PowerShell 7.6.3; Lean 4.32.2",
    "json_parser": "PowerShell ConvertFrom-Json 7.6.3",
    "lean_toolchain": "leanprover/lean4:v4.32.2",
    "formal_replay_command": "elan run leanprover/lean4:v4.32.2 lean",
    "formal_replay_workdir": "coda_university/coda_research/authorization_an_incompleteness_theory/formal"
  },
  "artifacts": [
    {
      "role": "proposal",
      "path": "coda_university/coda_research/authorization_an_incompleteness_theory/code/replay_packet/transition_proposal.json",
      "kind": "proposal",
      "sha256": "84811c74c47c94141ad11f5114d45e9e1e9504fe46314f53649d0d375df777d9"
    },
    {
      "role": "contract",
      "path": "coda_university/coda_research/authorization_an_incompleteness_theory/code/replay_packet/transition_contract.json",
      "kind": "contract",
      "sha256": "697d2c9ef63397954d202ded4288213da1c758aa0bd4bc10049263e141698dc5"
    },
    {
      "role": "terminal_policy",
      "path": "coda_university/coda_research/authorization_an_incompleteness_theory/code/replay_packet/terminal_policy.json",
      "kind": "terminal_policy",
      "sha256": "7850093f96b6a451b73c67391398805c027a41cf2a810fc010f0a8779ab01da4"
    },
    {
      "role": "evaluator",
      "path": "coda_university/coda_research/authorization_an_incompleteness_theory/code/replay_packet/replay_packet.psm1",
      "kind": "evaluator",
      "sha256": "7b55c23f76d76da4b43b3a20618f5d927becbe8057ac78f557eaef3845076edc"
    },
    {
      "role": "verifier",
      "path": "coda_university/coda_research/authorization_an_incompleteness_theory/code/replay_packet/verify_transition_packet.ps1",
      "kind": "verifier",
      "sha256": "8281bb577bba3947a0577860e7592bb966133f64953c7839c23001c81ad654fd"
    },
    {
      "role": "formal_model",
      "path": "coda_university/coda_research/authorization_an_incompleteness_theory/formal/tape_transition_invariant_models.lean",
      "kind": "formal_model",
      "sha256": "5d6467c5b88a3955bd78f55a6629fe5c204a004bfe4e68c11b24e11544e1fab0"
    },
    {
      "role": "formal_dependency",
      "path": "coda_university/coda_research/authorization_an_incompleteness_theory/formal/tape_control_authorization_models.lean",
      "kind": "formal_dependency",
      "sha256": "c6d4e136cd5e0c8f696383518cee4657bd58e3354b07960f5525216b28af87df"
    },
    {
      "role": "lean_toolchain",
      "path": "lean4/genx/lean-toolchain",
      "kind": "lean_toolchain",
      "sha256": "2bdc48adfa58d0017e538a0ad117c5d73d35deec879978f909406a80c8037273"
    }
  ]
}

```

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/code/replay_packet/README.md`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/code/replay_packet/README.md`
- sha256: `8d0a6c600aaed23a66faf010b0f19b7ec40147f2497a6b407eac9d4279795652`
- words: 458

```markdown
# Bounded finite replay packet

**Status:** executable finite packet for AIT-G3 and AIT-G4.

**AuthorityEffect:** None.

This directory is a concrete replay packet for the four-configuration
transition table in formal/tape_transition_invariant_models.lean. It
does not authorize a paper, a deployment, or a general computation. It
recomputes one declared finite contract and keeps the terminal result
open.

## Bound carrier

packet_manifest.json binds SHA-256 digests for:

- the source-controlled transition proposal;
- the separately declared contract and terminal policy;
- the PowerShell evaluator and entrypoint;
- the Lean finite model and its direct formal dependency; and
- the Lean toolchain pin.

The evaluator rejects an artifact substitution before it reads the
proposal. It enumerates the transition table, checks the
clean-terminal invariant, finds marked-cell countertraces, and compares
two report interfaces. Full configuration is adequate for the
marked-cell contract. The control-only stay report is not adequate, so
its route is open_due_to_inadequate_report.

The proposal's source_claimed_pass Boolean is recorded but not used by
the evaluator.

## Replay

From the repository root:

<!-- markdownlint-disable MD013 -->
~~~powershell
pwsh -NoProfile -File coda_university/coda_research/authorization_an_incompleteness_theory/code/replay_packet/verify_transition_packet.ps1 -RepositoryRoot (Get-Location).Path -RunFormalReplay
~~~
<!-- markdownlint-enable MD013 -->

The optional RunFormalReplay switch compiles the bound transition model
and its bound direct dependency with the exact toolchain after the byte
bindings pass. It does not invoke the shared Lake target.

## Tests

<!-- markdownlint-disable MD013 -->
~~~powershell
pwsh -NoProfile -File coda_university/coda_research/authorization_an_incompleteness_theory/code/tests/test_replay_packet.ps1 -RepositoryRoot (Get-Location).Path

pwsh -NoProfile -File coda_university/coda_research/authorization_an_incompleteness_theory/code/integration_tests/test_transition_packet_integration.ps1 -RepositoryRoot (Get-Location).Path
~~~
<!-- markdownlint-enable MD013 -->

The unit corpus checks the good packet, proves the source pass flag has
no effect, and rejects twenty-one mutations: proposal bytes, path escape,
every bound artifact role, extra proposal field, proposal schema,
contract outcome, terminal policy, parser profile, and command profile.
The integration replay runs the evaluator and target-local two-source
Lean closure.

## Trust boundary and ceiling

The manifest is a trust-root input. It must be fixed outside the
proposal bytes by a commit, review, or independently retained receipt;
the manifest does not authenticate itself. SHA-256 collision resistance,
the evaluator's correspondence to Lean, runtime integrity, and custody
are explicit assumptions, not results of this packet.

The producer, evaluator, and manifest currently share a local working
tree. That is useful for demonstrating logical separation and replay
binding, but it is not evidence of independent organizational custody.
Changing the proposal, contract, checker, manifest, or terminal policy
together is a new trust-root event, not a replay of this packet.

The current manifest is `AIT-G3-FINITE-TRANSITION-REPLAY-V4`. It binds
only the finite model, its direct dependency, and the exact Lean
toolchain needed for its target-local replay. This avoids treating an
unrelated shared Lake-root edit as a change to this finite packet. The
finite transition proposal, contract, evaluator, and terminal policy
remain the bounded object under test; the packet neither imports nor
makes a claim about unrelated research roots.

**AuthorityEffect:** None.

```

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/code/replay_packet/replay_packet.psm1`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/code/replay_packet/replay_packet.psm1`
- sha256: `7b55c23f76d76da4b43b3a20618f5d927becbe8057ac78f557eaef3845076edc`
- words: 1951

```text
Set-StrictMode -Version Latest
$ErrorActionPreference = "Stop"

$script:PacketSchema = "coda.authorization_incompleteness.replay-packet.v1"
$script:ManifestSchema = "coda.authorization_incompleteness.packet-manifest.v1"
$script:PacketId = "AIT-G3-FINITE-TRANSITION-REPLAY-V4"
$script:ProposalSchema = "coda.authorization_incompleteness.transition-proposal.v1"
$script:ContractSchema = "coda.authorization_incompleteness.transition-contract.v1"
$script:PolicySchema = "coda.authorization_incompleteness.terminal-policy.v1"

$script:ExpectedArtifact = [ordered]@{
  proposal = @{
    path = "coda_university/coda_research/authorization_an_incompleteness_theory/code/replay_packet/transition_proposal.json"
    kind = "proposal"
  }
  contract = @{
    path = "coda_university/coda_research/authorization_an_incompleteness_theory/code/replay_packet/transition_contract.json"
    kind = "contract"
  }
  terminal_policy = @{
    path = "coda_university/coda_research/authorization_an_incompleteness_theory/code/replay_packet/terminal_policy.json"
    kind = "terminal_policy"
  }
  evaluator = @{
    path = "coda_university/coda_research/authorization_an_incompleteness_theory/code/replay_packet/replay_packet.psm1"
    kind = "evaluator"
  }
  verifier = @{
    path = "coda_university/coda_research/authorization_an_incompleteness_theory/code/replay_packet/verify_transition_packet.ps1"
    kind = "verifier"
  }
  formal_model = @{
    path = "coda_university/coda_research/authorization_an_incompleteness_theory/formal/tape_transition_invariant_models.lean"
    kind = "formal_model"
  }
  formal_dependency = @{
    path = "coda_university/coda_research/authorization_an_incompleteness_theory/formal/tape_control_authorization_models.lean"
    kind = "formal_dependency"
  }
  lean_toolchain = @{
    path = "lean4/genx/lean-toolchain"
    kind = "lean_toolchain"
  }
}

function Throw-ReplayPacketRefusal {
  param([Parameter(Mandatory)][string]$Message)

  throw "REPLAY_PACKET_REFUSED: $Message"
}

function Assert-ExactKeys {
  param(
    [Parameter(Mandatory)][object]$Object,
    [Parameter(Mandatory)][string[]]$Expected,
    [Parameter(Mandatory)][string]$Context
  )

  if ($null -eq $Object -or $Object -isnot [pscustomobject]) {
    Throw-ReplayPacketRefusal "$Context must be a JSON object"
  }

  $actual = @($Object.PSObject.Properties.Name)
  $actualSet = [System.Collections.Generic.HashSet[string]]::new(
    [System.StringComparer]::Ordinal
  )
  $expectedSet = [System.Collections.Generic.HashSet[string]]::new(
    [System.StringComparer]::Ordinal
  )
  foreach ($name in $actual) { [void]$actualSet.Add($name) }
  foreach ($name in $Expected) { [void]$expectedSet.Add($name) }
  $missing = @($Expected | Where-Object { -not $actualSet.Contains($_) })
  $extra = @($actual | Where-Object { -not $expectedSet.Contains($_) })
  if ($missing.Count -gt 0 -or $extra.Count -gt 0) {
    $parts = [System.Collections.Generic.List[string]]::new()
    if ($missing.Count -gt 0) {
      $parts.Add("missing: $($missing -join ', ')")
    }
    if ($extra.Count -gt 0) {
      $parts.Add("extra: $($extra -join ', ')")
    }
    Throw-ReplayPacketRefusal "$Context has an invalid field set ($($parts -join '; '))"
  }
}

function Assert-NonEmptyString {
  param(
    [Parameter(Mandatory)][object]$Value,
    [Parameter(Mandatory)][string]$Context
  )

  if ($Value -isnot [string] -or [string]::IsNullOrWhiteSpace($Value)) {
    Throw-ReplayPacketRefusal "$Context must be a non-empty string"
  }
}

function Assert-ExactStringSet {
  param(
    [Parameter(Mandatory)][object]$Value,
    [Parameter(Mandatory)][string[]]$Expected,
    [Parameter(Mandatory)][string]$Context
  )

  if ($null -eq $Value -or $Value -is [string]) {
    Throw-ReplayPacketRefusal "$Context must be an array of strings"
  }

  $actual = @($Value)
  foreach ($item in $actual) {
    if ($item -isnot [string]) {
      Throw-ReplayPacketRefusal "$Context must contain only strings"
    }
  }

  $actualSet = [System.Collections.Generic.HashSet[string]]::new(
    [System.StringComparer]::Ordinal
  )
  foreach ($item in $actual) {
    if (-not $actualSet.Add($item)) {
      Throw-ReplayPacketRefusal "$Context contains duplicate values"
    }
  }
  $expectedSet = [System.Collections.Generic.HashSet[string]]::new(
    $Expected,
    [System.StringComparer]::Ordinal
  )
  $missing = @($Expected | Where-Object { -not $actualSet.Contains($_) })
  $extra = @($actual | Where-Object { -not $expectedSet.Contains($_) })
  if ($missing.Count -gt 0 -or $extra.Count -gt 0) {
    Throw-ReplayPacketRefusal "$Context differs from its declared finite carrier"
  }
}

function Resolve-ReplayPacketPath {
  param(
    [Parameter(Mandatory)][string]$RepositoryRoot,
    [Parameter(Mandatory)][string]$RelativePath,
    [Parameter(Mandatory)][string]$Context
  )

  Assert-NonEmptyString -Value $RelativePath -Context "$Context path"
  if ([System.IO.Path]::IsPathRooted($RelativePath)) {
    Throw-ReplayPacketRefusal "$Context path is not repository-relative"
  }

  $segments = $RelativePath -split '[\\/]'
  if ($segments -ccontains "..") {
    Throw-ReplayPacketRefusal "$Context path contains a parent escape"
  }

  $root = [System.IO.Path]::GetFullPath($RepositoryRoot).TrimEnd(
    [System.IO.Path]::DirectorySeparatorChar,
    [System.IO.Path]::AltDirectorySeparatorChar
  )
  $candidate = [System.IO.Path]::GetFullPath(
    (Join-Path -Path $root -ChildPath $RelativePath)
  )
  $prefix = $root + [System.IO.Path]::DirectorySeparatorChar
  if ($candidate -ne $root -and -not $candidate.StartsWith(
      $prefix, [System.StringComparison]::OrdinalIgnoreCase
    )) {
    Throw-ReplayPacketRefusal "$Context path resolves outside the repository"
  }

  if (-not (Test-Path -LiteralPath $candidate -PathType Leaf)) {
    Throw-ReplayPacketRefusal "$Context path does not name a file"
  }

  $current = $root
  foreach ($segment in $segments) {
    $current = Join-Path -Path $current -ChildPath $segment
    $pathItem = Get-Item -LiteralPath $current -Force
    if (($pathItem.Attributes -band [System.IO.FileAttributes]::ReparsePoint) -ne 0) {
      Throw-ReplayPacketRefusal "$Context path may not traverse a reparse point"
    }
  }

  $item = Get-Item -LiteralPath $candidate -Force
  return $item.FullName
}

function Get-ReplayPacketSha256 {
  param([Parameter(Mandatory)][string]$Path)

  return (Get-FileHash -LiteralPath $Path -Algorithm SHA256).Hash.ToLowerInvariant()
}

function Read-ReplayPacketJson {
  param(
    [Parameter(Mandatory)][string]$Path,
    [Parameter(Mandatory)][string]$Context
  )

  try {
    $utf8 = [System.Text.UTF8Encoding]::new($false, $true)
    $text = $utf8.GetString([System.IO.File]::ReadAllBytes($Path))
    $document = [System.Text.Json.JsonDocument]::Parse($text)
    try {
      Assert-NoDuplicateJsonProperties -Element $document.RootElement -Context $Context
    } finally {
      $document.Dispose()
    }
    $value = $text | ConvertFrom-Json -Depth 64
  } catch {
    Throw-ReplayPacketRefusal "$Context is not valid UTF-8 JSON: $($_.Exception.Message)"
  }

  if ($null -eq $value -or $value -isnot [pscustomobject]) {
    Throw-ReplayPacketRefusal "$Context must be a JSON object"
  }

  return $value
}

function Assert-NoDuplicateJsonProperties {
  param(
    [Parameter(Mandatory)][System.Text.Json.JsonElement]$Element,
    [Parameter(Mandatory)][string]$Context
  )

  if ($Element.ValueKind -eq [System.Text.Json.JsonValueKind]::Object) {
    $seen = [System.Collections.Generic.HashSet[string]]::new(
      [System.StringComparer]::Ordinal
    )
    foreach ($property in $Element.EnumerateObject()) {
      if (-not $seen.Add($property.Name)) {
        Throw-ReplayPacketRefusal "$Context contains duplicate JSON property $($property.Name)"
      }
      Assert-NoDuplicateJsonProperties -Element $property.Value -Context $Context
    }
  } elseif ($Element.ValueKind -eq [System.Text.Json.JsonValueKind]::Array) {
    foreach ($item in $Element.EnumerateArray()) {
      Assert-NoDuplicateJsonProperties -Element $item -Context $Context
    }
  }
}

function Get-ManifestArtifactPaths {
  param(
    [Parameter(Mandatory)][object]$Manifest,
    [Parameter(Mandatory)][string]$RepositoryRoot
  )

  if ($Manifest.artifacts -is [string] -or $null -eq $Manifest.artifacts) {
    Throw-ReplayPacketRefusal "manifest artifacts must be an array"
  }

  $artifacts = @($Manifest.artifacts)
  if ($artifacts.Count -ne $script:ExpectedArtifact.Count) {
    Throw-ReplayPacketRefusal "manifest does not bind the exact artifact inventory"
  }

  $seen = [System.Collections.Generic.HashSet[string]]::new(
    [System.StringComparer]::Ordinal
  )
  $paths = @{}
  foreach ($artifact in $artifacts) {
    Assert-ExactKeys -Object $artifact -Expected @("role", "path", "kind", "sha256") -Context "manifest artifact"
    Assert-NonEmptyString -Value $artifact.role -Context "manifest artifact role"
    if (-not $seen.Add($artifact.role)) {
      Throw-ReplayPacketRefusal "manifest contains a duplicate artifact role"
    }

    if (-not (@($script:ExpectedArtifact.Keys) -ccontains $artifact.role)) {
      Throw-ReplayPacketRefusal "manifest names an unlicensed artifact role $($artifact.role)"
    }

    $expected = $script:ExpectedArtifact[$artifact.role]
    $actualPath = Resolve-ReplayPacketPath -RepositoryRoot $RepositoryRoot -RelativePath $artifact.path -Context "artifact $($artifact.role)"
    if ($artifact.path -cne $expected.path) {
      Throw-ReplayPacketRefusal "artifact $($artifact.role) does not use its licensed path"
    }
    if ($artifact.kind -cne $expected.kind) {
      Throw-ReplayPacketRefusal "artifact $($artifact.role) does not use its licensed kind"
    }
    if ($artifact.sha256 -isnot [string] -or $artifact.sha256 -notmatch '^[a-f0-9]{64}$') {
      Throw-ReplayPacketRefusal "artifact $($artifact.role) has an invalid SHA-256 digest"
    }
    if ((Get-ReplayPacketSha256 -Path $actualPath) -cne $artifact.sha256) {
      Throw-ReplayPacketRefusal "artifact digest mismatch for $($artifact.role)"
    }
    $paths[$artifact.role] = $actualPath
  }

  foreach ($role in $script:ExpectedArtifact.Keys) {
    if (-not $seen.Contains($role)) {
      Throw-ReplayPacketRefusal "manifest omits artifact role $role"
    }
  }

  return $paths
}

function Test-ReplayPacket {
  [OutputType([pscustomobject])]
  param(
    [Parameter(Mandatory)][string]$RepositoryRoot,
    [string]$ManifestPath = "coda_university/coda_research/authorization_an_incompleteness_theory/code/replay_packet/packet_manifest.json"
  )

  if ($PSVersionTable.PSVersion.ToString() -cne "7.6.3") {
    Throw-ReplayPacketRefusal "runtime is not the declared PowerShell 7.6.3 profile"
  }

  $manifestFile = Resolve-ReplayPacketPath -RepositoryRoot $RepositoryRoot -RelativePath $ManifestPath -Context "manifest"
  $manifest = Read-ReplayPacketJson -Path $manifestFile -Context "manifest"
  Assert-ExactKeys -Object $manifest -Expected @(
    "schema_version",
    "packet_id",
    "authority_effect",
    "manifest_trust_boundary",
    "terminal_policy",
    "evidence_ceiling",
    "tcb",
    "execution_profile",
    "artifacts"
  ) -Context "manifest"

  if ($manifest.schema_version -cne $script:ManifestSchema) {
    Throw-ReplayPacketRefusal "manifest schema version is not supported"
  }
  if ($manifest.packet_id -cne $script:PacketId) {
    Throw-ReplayPacketRefusal "manifest packet identifier is not licensed"
  }
  if ($manifest.authority_effect -cne "None") {
    Throw-ReplayPacketRefusal "manifest must declare AuthorityEffect None"
  }
  if ($manifest.manifest_trust_boundary -cne "fixed_outside_proposal_bytes") {
    Throw-ReplayPacketRefusal "manifest does not declare its proposal-external trust boundary"
  }
  if ($manifest.terminal_policy -cne "open_after_verified") {
    Throw-ReplayPacketRefusal "manifest terminal policy is not the bounded open policy"
  }
  Assert-NonEmptyString -Value $manifest.evidence_ceiling -Context "manifest evidence ceiling"

  Assert-ExactKeys -Object $manifest.tcb -Expected @(
    "hash_algorithm",
    "collision_resistance_assumption",
    "evaluator_soundness_assumption",
    "custody_assumption"
  ) -Context "manifest trusted computing base"
  if ($manifest.tcb.hash_algorithm -cne "SHA-256") {
    Throw-ReplayPacketRefusal "manifest names an unsupported hash algorithm"
  }
  foreach ($field in @(
      "collision_resistance_assumption",
      "evaluator_soundness_assumption",
      "custody_assumption"
    )) {
    Assert-NonEmptyString -Value $manifest.tcb.$field -Context "manifest tcb $field"
  }

  Assert-ExactKeys -Object $manifest.execution_profile -Expected @(
    "runtime",
    "json_parser",
    "lean_toolchain",
    "formal_replay_command",
    "formal_replay_workdir"
  ) -Context "manifest execution profile"
  if ($manifest.execution_profile.runtime -cne "PowerShell 7.6.3; Lean 4.32.2") {
    Throw-ReplayPacketRefusal "manifest execution profile is not the declared bounded profile"
  }
  if ($manifest.execution_profile.json_parser -cne "PowerShell ConvertFrom-Json 7.6.3") {
    Throw-ReplayPacketRefusal "manifest JSON parser is not the declared bounded parser"
  }
  if ($manifest.execution_profile.lean_toolchain -cne "leanprover/lean4:v4.32.2") {
    Throw-ReplayPacketRefusal "manifest Lean toolchain is not the declared bounded toolchain"
  }
  if ($manifest.execution_profile.formal_replay_command -cne "elan run leanprover/lean4:v4.32.2 lean") {
    Throw-ReplayPacketRefusal "manifest formal replay command is not licensed"
  }
  if ($manifest.execution_profile.formal_replay_workdir -cne "coda_university/coda_research/authorization_an_incompleteness_theory/formal") {
    Throw-ReplayPacketRefusal "manifest formal replay work directory is not licensed"
  }

  $artifactPaths = Get-ManifestArtifactPaths -Manifest $manifest -RepositoryRoot $RepositoryRoot
  $declaredToolchain = [System.IO.File]::ReadAllText(
    $artifactPaths.lean_toolchain,
    [System.Text.UTF8Encoding]::new($false, $true)
  ).Trim()
  if ($declaredToolchain -cne $manifest.execution_profile.lean_toolchain) {
    Throw-ReplayPacketRefusal "Lean toolchain file does not match the declared runtime"
  }
  return [pscustomobject]@{
    valid = $true
    manifest = $manifest
    artifact_paths = [pscustomobject]$artifactPaths
  }
}

function Get-TransitionEvaluation {
  [OutputType([pscustomobject])]
  param(
    [Parameter(Mandatory)][object]$Proposal,
    [Parameter(Mandatory)][object]$Contract
  )

  Assert-ExactKeys -Object $Proposal -Expected @(
    "schema_version",
    "proposal_id",
    "authority_effect",
    "source_claimed_pass",
    "transitions"
  ) -Context "proposal"
  if ($Proposal.schema_version -cne $script:ProposalSchema) {
    Throw-ReplayPacketRefusal "proposal schema version is not supported"
  }
  if ($Proposal.proposal_id -cne "finite-transition-table-v1") {
    Throw-ReplayPacketRefusal "proposal identifier is not licensed"
  }
  if ($Proposal.authority_effect -cne "None") {
    Throw-ReplayPacketRefusal "proposal must declare AuthorityEffect None"
  }
  if ($Proposal.source_claimed_pass -isnot [bool]) {
    Throw-ReplayPacketRefusal "proposal source_claimed_pass must be Boolean"
  }
  if ($Proposal.transitions -is [string] -or $null -eq $Proposal.transitions) {
    Throw-ReplayPacketRefusal "proposal transitions must be an array"
  }

  $configurations = @(
    "runningBlank",
    "runningMarked",
    "haltedBlank",
    "haltedMarked"
  )
  $outcomes = @("advance", "stay", "halt")
  $transitions = @($Proposal.transitions)
  if ($transitions.Count -ne $configurations.Count) {
    Throw-ReplayPacketRefusal "proposal does not contain one transition for every configuration"
  }

  $table = @{}
  foreach ($row in $transitions) {
    Assert-ExactKeys -Object $row -Expected @("from", "outcome", "to") -Context "transition row"
    foreach ($field in @("from", "outcome", "to")) {
      Assert-NonEmptyString -Value $row.$field -Context "transition $field"
    }
    if ($row.from -cnotin $configurations -or $row.to -cnotin $configurations) {
      Throw-ReplayPacketRefusal "transition configuration is outside the declared carrier"
    }
    if ($row.outcome -cnotin $outcomes) {
      Throw-ReplayPacketRefusal "transition outcome is outside the declared carrier"
    }
    if ($table.ContainsKey($row.from)) {
      Throw-ReplayPacketRefusal "proposal contains a duplicate transition source"
    }
    $table[$row.from] = $row
  }
  foreach ($configuration in $configurations) {
    if (-not $table.ContainsKey($configuration)) {
      Throw-ReplayPacketRefusal "proposal omits transition source $configuration"
    }
  }

  Assert-ExactKeys -Object $Contract -Expected @(
    "schema_version",
    "contract_id",
    "authority_effect",
    "clean_terminal_rejects",
    "marked_cell_accepts",
    "reports",
    "expected"
  ) -Context "contract"
  if ($Contract.schema_version -cne $script:ContractSchema) {
    Throw-ReplayPacketRefusal "contract schema version is not supported"
  }
  if ($Contract.contract_id -cne "finite-transition-adequacy-v1") {
    Throw-ReplayPacketRefusal "contract identifier is not licensed"
  }
  if ($Contract.authority_effect -cne "None") {
    Throw-ReplayPacketRefusal "contract must declare AuthorityEffect None"
  }
  Assert-ExactStringSet -Value $Contract.clean_terminal_rejects -Expected @("haltedMarked") -Context "contract clean_terminal_rejects"
  Assert-ExactStringSet -Value $Contract.marked_cell_accepts -Expected @("runningMarked", "haltedMarked") -Context "contract marked_cell_accepts"
  Assert-ExactKeys -Object $Contract.reports -Expected @("full_report", "control_only_report") -Context "contract reports"
  if ($Contract.reports.full_report -cne "configuration" -or $Contract.reports.control_only_report -cne "transition_control") {
    Throw-ReplayPacketRefusal "contract report interfaces are not the declared pair"
  }
  Assert-ExactKeys -Object $Contract.expected -Expected @(
    "clean_terminal_preserved",
    "required_marked_countertrace",
    "full_report_adequate",
    "control_only_report_adequate",
    "control_only_authorization"
  ) -Context "contract expected results"
  foreach ($field in @(
      "clean_terminal_preserved",
      "full_report_adequate",
      "control_only_report_adequate"
    )) {
    if ($Contract.expected.$field -isnot [bool]) {
      Throw-ReplayPacketRefusal "contract expected $field must be Boolean"
    }
  }
  if ($Contract.expected.required_marked_countertrace -isnot [string] -or
      $Contract.expected.required_marked_countertrace -cne "runningMarked") {
    Throw-ReplayPacketRefusal "contract expected required_marked_countertrace is not licensed"
  }
  if ($Contract.expected.control_only_authorization -isnot [string] -or
      $Contract.expected.control_only_authorization -cne "open_due_to_inadequate_report") {
    Throw-ReplayPacketRefusal "contract expected control_only_authorization is not licensed"
  }

  $cleanRejects = @($Contract.clean_terminal_rejects)
  $markedAccepts = @($Contract.marked_cell_accepts)
  $cleanTerminalPreserved = $true
  $markedCountertraces = [System.Collections.Generic.List[object]]::new()
  foreach ($configuration in $configurations) {
    $successor = $table[$configuration].to
    if ($successor -cin $cleanRejects) {
      $cleanTerminalPreserved = $false
    }
    if ($configuration -cin $markedAccepts -and $successor -cnotin $markedAccepts) {
      $markedCountertraces.Add([pscustomobject]@{
        source = $configuration
        successor = $successor
      })
    }
  }

  $groups = @{}
  foreach ($configuration in $configurations) {
    $report = $table[$configuration].outcome
    if (-not $groups.ContainsKey($report)) {
      $groups[$report] = [System.Collections.Generic.List[string]]::new()
    }
    $groups[$report].Add($configuration)
  }

  $controlCounterexample = $null
  foreach ($report in $groups.Keys) {
    $group = @($groups[$report])
    for ($leftIndex = 0; $leftIndex -lt $group.Count; $leftIndex += 1) {
      for ($rightIndex = $leftIndex + 1; $rightIndex -lt $group.Count; $rightIndex += 1) {
        $left = $group[$leftIndex]
        $right = $group[$rightIndex]
        if (($left -cin $markedAccepts) -ne ($right -cin $markedAccepts)) {
          $controlCounterexample = [pscustomobject]@{
            report = $report
            first = $left
            second = $right
          }
          break
        }
      }
      if ($null -ne $controlCounterexample) {
        break
      }
    }
    if ($null -ne $controlCounterexample) {
      break
    }
  }

  $controlOnlyAdequate = ($null -eq $controlCounterexample)
  $controlOnlyAuthorization = if ($controlOnlyAdequate) {
    "eligible_for_scoped_decision"
  } else {
    "open_due_to_inadequate_report"
  }

  $evaluation = [pscustomobject]@{
    clean_terminal_preserved = $cleanTerminalPreserved
    marked_countertraces = @($markedCountertraces)
    full_report_adequate = $true
    control_only_report_adequate = $controlOnlyAdequate
    control_only_counterexample = $controlCounterexample
    control_only_authorization = $controlOnlyAuthorization
    source_claimed_pass_used = $false
  }

  if ($evaluation.clean_terminal_preserved -ne $Contract.expected.clean_terminal_preserved) {
    Throw-ReplayPacketRefusal "evaluator disagrees with the declared clean-terminal result"
  }
  if ($evaluation.full_report_adequate -ne $Contract.expected.full_report_adequate) {
    Throw-ReplayPacketRefusal "evaluator disagrees with the declared full-report adequacy result"
  }
  if ($evaluation.control_only_report_adequate -ne $Contract.expected.control_only_report_adequate) {
    Throw-ReplayPacketRefusal "evaluator disagrees with the declared control-only adequacy result"
  }
  if ($evaluation.control_only_authorization -cne $Contract.expected.control_only_authorization) {
    Throw-ReplayPacketRefusal "evaluator disagrees with the declared control-only authorization route"
  }
  if (@($evaluation.marked_countertraces.source) -cnotcontains $Contract.expected.required_marked_countertrace) {
    Throw-ReplayPacketRefusal "evaluator did not find the required marked-cell countertrace"
  }

  return $evaluation
}

function Invoke-ReplayPacket {
  [OutputType([pscustomobject])]
  param(
    [Parameter(Mandatory)][string]$RepositoryRoot,
    [string]$ManifestPath = "coda_university/coda_research/authorization_an_incompleteness_theory/code/replay_packet/packet_manifest.json"
  )

  $packet = Test-ReplayPacket -RepositoryRoot $RepositoryRoot -ManifestPath $ManifestPath
  $proposal = Read-ReplayPacketJson -Path $packet.artifact_paths.proposal -Context "proposal"
  $contract = Read-ReplayPacketJson -Path $packet.artifact_paths.contract -Context "contract"
  $policy = Read-ReplayPacketJson -Path $packet.artifact_paths.terminal_policy -Context "terminal policy"
  Assert-ExactKeys -Object $policy -Expected @(
    "schema_version",
    "policy_id",
    "authority_effect",
    "on_verified",
    "on_rejected"
  ) -Context "terminal policy"
  if ($policy.schema_version -cne $script:PolicySchema -or
      $policy.policy_id -cne "leave-verified-open-v1" -or
      $policy.authority_effect -cne "None" -or
      $policy.on_verified -cne "open" -or
      $policy.on_rejected -cne "rejected") {
    Throw-ReplayPacketRefusal "terminal policy is not the declared bounded open policy"
  }

  $evaluation = Get-TransitionEvaluation -Proposal $proposal -Contract $contract
  return [pscustomobject]@{
    schema_version = $script:PacketSchema
    packet_id = $packet.manifest.packet_id
    authority_effect = "None"
    verification_status = "verified"
    terminal = $policy.on_verified
    source_claimed_pass = $proposal.source_claimed_pass
    source_claimed_pass_used = $evaluation.source_claimed_pass_used
    evaluation = $evaluation
  }
}

Export-ModuleMember -Function Test-ReplayPacket, Invoke-ReplayPacket

```

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/code/replay_packet/terminal_policy.json`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/code/replay_packet/terminal_policy.json`
- sha256: `7850093f96b6a451b73c67391398805c027a41cf2a810fc010f0a8779ab01da4`
- words: 12

```json
{
  "schema_version": "coda.authorization_incompleteness.terminal-policy.v1",
  "policy_id": "leave-verified-open-v1",
  "authority_effect": "None",
  "on_verified": "open",
  "on_rejected": "rejected"
}

```

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/code/replay_packet/transition_contract.json`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/code/replay_packet/transition_contract.json`
- sha256: `697d2c9ef63397954d202ded4288213da1c758aa0bd4bc10049263e141698dc5`
- words: 37

```json
{
  "schema_version": "coda.authorization_incompleteness.transition-contract.v1",
  "contract_id": "finite-transition-adequacy-v1",
  "authority_effect": "None",
  "clean_terminal_rejects": [
    "haltedMarked"
  ],
  "marked_cell_accepts": [
    "runningMarked",
    "haltedMarked"
  ],
  "reports": {
    "full_report": "configuration",
    "control_only_report": "transition_control"
  },
  "expected": {
    "clean_terminal_preserved": true,
    "required_marked_countertrace": "runningMarked",
    "full_report_adequate": true,
    "control_only_report_adequate": false,
    "control_only_authorization": "open_due_to_inadequate_report"
  }
}

```

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/code/replay_packet/transition_proposal.json`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/code/replay_packet/transition_proposal.json`
- sha256: `84811c74c47c94141ad11f5114d45e9e1e9504fe46314f53649d0d375df777d9`
- words: 45

```json
{
  "schema_version": "coda.authorization_incompleteness.transition-proposal.v1",
  "proposal_id": "finite-transition-table-v1",
  "authority_effect": "None",
  "source_claimed_pass": true,
  "transitions": [
    {
      "from": "runningBlank",
      "outcome": "halt",
      "to": "haltedBlank"
    },
    {
      "from": "runningMarked",
      "outcome": "advance",
      "to": "runningBlank"
    },
    {
      "from": "haltedBlank",
      "outcome": "stay",
      "to": "haltedBlank"
    },
    {
      "from": "haltedMarked",
      "outcome": "stay",
      "to": "haltedBlank"
    }
  ]
}

```

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/code/replay_packet/verify_transition_packet.ps1`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/code/replay_packet/verify_transition_packet.ps1`
- sha256: `8281bb577bba3947a0577860e7592bb966133f64953c7839c23001c81ad654fd`
- words: 245

```text
[CmdletBinding()]
param(
  [string]$RepositoryRoot = (Get-Location).Path,
  [string]$ManifestPath = "coda_university/coda_research/authorization_an_incompleteness_theory/code/replay_packet/packet_manifest.json",
  [switch]$RunFormalReplay
)

Set-StrictMode -Version Latest
$ErrorActionPreference = "Stop"

$modulePath = Join-Path $PSScriptRoot "replay_packet.psm1"
Import-Module $modulePath -Force

try {
  $packet = Test-ReplayPacket -RepositoryRoot $RepositoryRoot -ManifestPath $ManifestPath
  $result = Invoke-ReplayPacket -RepositoryRoot $RepositoryRoot -ManifestPath $ManifestPath
  $formalReplay = "not_requested"

  if ($RunFormalReplay) {
    $workdir = Join-Path $RepositoryRoot $packet.manifest.execution_profile.formal_replay_workdir
    if (-not (Test-Path -LiteralPath $workdir -PathType Container)) {
      throw "REPLAY_PACKET_REFUSED: formal replay work directory is absent"
    }
    $controlSource = $packet.artifact_paths.formal_dependency
    $transitionSource = $packet.artifact_paths.formal_model
    $temporaryRoot = Join-Path ([System.IO.Path]::GetTempPath()) (
      "ait-formal-replay-" + [guid]::NewGuid().ToString("N")
    )
    $null = New-Item -ItemType Directory -Path $temporaryRoot
    $priorLeanPath = $env:LEAN_PATH
    $priorElanHome = $env:ELAN_HOME
    $setElanHome = $false
    if (-not $env:ELAN_HOME -and $env:USERPROFILE) {
      $candidateElanHome = Join-Path $env:USERPROFILE ".elan"
      if (Test-Path -LiteralPath $candidateElanHome -PathType Container) {
        $env:ELAN_HOME = $candidateElanHome
        $setElanHome = $true
      }
    }

    Push-Location $workdir
    try {
      $null = & elan run $packet.manifest.execution_profile.lean_toolchain lean -o (
        Join-Path $temporaryRoot "tape_control_authorization_models.olean"
      ) $controlSource 2>&1
      if ($LASTEXITCODE -ne 0) {
        throw "REPLAY_PACKET_REFUSED: local formal dependency compilation failed"
      }
      $env:LEAN_PATH = $temporaryRoot
      $null = & elan run $packet.manifest.execution_profile.lean_toolchain lean $transitionSource 2>&1
      if ($LASTEXITCODE -ne 0) {
        throw "REPLAY_PACKET_REFUSED: local formal model compilation failed"
      }
    } finally {
      $env:LEAN_PATH = $priorLeanPath
      if ($setElanHome) {
        $env:ELAN_HOME = $priorElanHome
      }
      Pop-Location
      Remove-Item -LiteralPath $temporaryRoot -Recurse -Force
    }
    $formalReplay = "pass"
  }

  $result | Add-Member -NotePropertyName formal_replay -NotePropertyValue $formalReplay
  $result | ConvertTo-Json -Depth 16
} catch {
  [pscustomobject]@{
    schema_version = "coda.authorization_incompleteness.replay-packet.v1"
    authority_effect = "None"
    verification_status = "refused"
    terminal = "open"
    reason = $_.Exception.Message
  } | ConvertTo-Json -Depth 8
  exit 1
}

```

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/code/tests/test_computability_carrier_candidates.ps1`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/code/tests/test_computability_carrier_candidates.ps1`
- sha256: `ee9547bee4d92530d08003bb461efc3e9be0eb8efc3a9eba59b5359d6976c4ed`
- words: 787

```text
param(
  [string]$RepositoryRoot = (Resolve-Path (
      Join-Path $PSScriptRoot "..\..\..\..\.."
    )).Path
)

Set-StrictMode -Version Latest
$ErrorActionPreference = "Stop"

$recordRelativePath =
  "coda_university/coda_research/authorization_an_incompleteness_theory/" +
  "computability_carrier_candidates.json"

function Assert-Equal {
  param(
    [Parameter(Mandatory)]$Actual,
    [Parameter(Mandatory)]$Expected,
    [Parameter(Mandatory)][string]$Label
  )

  if ($Actual -ne $Expected) {
    throw "$Label expected '$Expected' but got '$Actual'"
  }
}

function Assert-Throws {
  param(
    [Parameter(Mandatory)][scriptblock]$Action,
    [Parameter(Mandatory)][string]$Needle,
    [Parameter(Mandatory)][string]$Label
  )

  $caught = $null
  try {
    & $Action
  } catch {
    $caught = $_.Exception
  }
  if ($null -eq $caught) {
    throw "$Label did not throw"
  }
  if ($caught.Message -notlike "*$Needle*") {
    throw "$Label expected an error containing '$Needle' but got '$($caught.Message)'"
  }
}

function Get-Record {
  param([Parameter(Mandatory)][string]$Root)

  $path = Join-Path $Root $recordRelativePath
  return [System.IO.File]::ReadAllText(
    $path,
    [System.Text.UTF8Encoding]::new($false)
  ) | ConvertFrom-Json -AsHashtable -Depth 64
}

function Copy-Record {
  param([Parameter(Mandatory)][hashtable]$Record)

  return $Record | ConvertTo-Json -Depth 64 |
    ConvertFrom-Json -AsHashtable -Depth 64
}

function Test-CarrierRecord {
  param(
    [Parameter(Mandatory)][hashtable]$Record,
    [Parameter(Mandatory)][string]$Root
  )

  $requiredTopLevel = @(
    "schema_version",
    "authority_effect",
    "admission_status",
    "required_admission_fields",
    "candidates"
  )
  if ($Record.Keys.Count -ne $requiredTopLevel.Count) {
    throw "record has an invalid top-level field set"
  }
  foreach ($key in $requiredTopLevel) {
    if (-not $Record.ContainsKey($key)) {
      throw "record is missing required top-level field $key"
    }
  }
  if ($Record.schema_version -ne "ait.computability_carrier_candidates.v1") {
    throw "record schema version is not supported"
  }
  if ($Record.authority_effect -ne "None") {
    throw "record authority effect must be None"
  }
  if ($Record.admission_status -ne "open") {
    throw "record must remain globally open"
  }

  $requiredFields = @($Record.required_admission_fields)
  if ($requiredFields.Count -ne 8) {
    throw "record must name exactly eight admission fields"
  }
  if (@($requiredFields | Sort-Object -Unique).Count -ne $requiredFields.Count) {
    throw "record admission fields must be unique"
  }

  $seenIds = [System.Collections.Generic.HashSet[string]]::new()
  foreach ($candidate in @($Record.candidates)) {
    if (-not $seenIds.Add([string]$candidate.id)) {
      throw "candidate identifiers must be unique"
    }
    if ($candidate.selected) {
      throw "record is globally open; candidate $($candidate.id) cannot be selected"
    }
    if ($candidate.admission_status -eq "admitted") {
      throw "candidate $($candidate.id) cannot be admitted while the record is open"
    }
    if ($candidate.admission_status -notin @("open", "partial")) {
      throw "candidate $($candidate.id) has an invalid admission status"
    }
    if ($candidate.fields.Keys.Count -ne $requiredFields.Count) {
      throw "candidate $($candidate.id) has an invalid admission field set"
    }

    foreach ($fieldName in $requiredFields) {
      if (-not $candidate.fields.ContainsKey($fieldName)) {
        throw "candidate $($candidate.id) is missing field $fieldName"
      }
      $field = $candidate.fields[$fieldName]
      if ($field.status -notin @("open", "partial", "closed")) {
        throw "candidate $($candidate.id) field $fieldName has an invalid status"
      }
      if ($field.status -eq "closed" -and (
          -not $field.ContainsKey("closure_basis") -or
          [string]::IsNullOrWhiteSpace([string]$field.closure_basis)
        )) {
        throw "candidate $($candidate.id) field $fieldName closed field lacks closure basis"
      }
      if ([string]::IsNullOrWhiteSpace([string]$field.ceiling)) {
        throw "candidate $($candidate.id) field $fieldName lacks a ceiling"
      }
      if (@($field.evidence).Count -eq 0) {
        throw "candidate $($candidate.id) field $fieldName lacks evidence"
      }
      foreach ($relativePath in @($field.evidence)) {
        if ([System.IO.Path]::IsPathRooted([string]$relativePath) -or
            ([string]$relativePath).Split("/") -contains "..") {
          throw "candidate $($candidate.id) field $fieldName has unsafe evidence path"
        }
        if (-not (Test-Path -LiteralPath (Join-Path $Root $relativePath))) {
          throw "candidate $($candidate.id) field $fieldName evidence is absent"
        }
      }
    }
  }

  $requiredIds = @("AIT-DTM0", "PO-022", "PO-023", "AIT-PACKET4")
  $actualIds = @($seenIds | Sort-Object)
  $expectedIds = @($requiredIds | Sort-Object)
  if (($actualIds -join ",") -ne ($expectedIds -join ",")) {
    throw "record candidate identifiers do not match the declared inventory"
  }

  $direct = @($Record.candidates | Where-Object { $_.id -eq "AIT-DTM0" })
  if ($direct.Count -ne 1) {
    throw "direct-machine candidate is not unique"
  }
  Assert-Equal -Actual $direct[0].admission_status -Expected "partial" -Label "direct candidate status"
  Assert-Equal -Actual $direct[0].fields.syntax_and_encoding.status -Expected "partial" -Label "direct syntax ceiling"
  Assert-Equal -Actual $direct[0].fields.execution_semantics.status -Expected "partial" -Label "direct execution ceiling"
  Assert-Equal -Actual $direct[0].fields.universality.status -Expected "open" -Label "direct universality ceiling"

  $po22Path = Join-Path $Root (
    "lean4/coda_research/projection_obstruction/" +
    "022_finite_presentation_calculus_for_computation/" +
    "finite_presentation_calculus_for_computation.lean"
  )
  $po23Path = Join-Path $Root (
    "lean4/coda_research/projection_obstruction/" +
    "023_halting_as_a_non_faithful_quotient/" +
    "halting_as_a_non_faithful_quotient.lean"
  )
  if ((Get-Content -Raw -LiteralPath $po22Path) -notmatch "theorem PO22_C1 : True") {
    throw "PO-022 scaffold ceiling is not present"
  }
  if ((Get-Content -Raw -LiteralPath $po23Path) -notmatch "theorem PO23_C1 : True") {
    throw "PO-023 scaffold ceiling is not present"
  }
}

$testCount = 0
$record = Get-Record -Root $RepositoryRoot
Test-CarrierRecord -Record $record -Root $RepositoryRoot
$testCount += 1

$selectedMutation = Copy-Record -Record $record
$selectedMutation.candidates[0].selected = $true
Assert-Throws -Action {
  Test-CarrierRecord -Record $selectedMutation -Root $RepositoryRoot
} -Needle "globally open" -Label "premature selection mutation"
$testCount += 1

$admittedMutation = Copy-Record -Record $record
$admittedMutation.candidates[0].admission_status = "admitted"
Assert-Throws -Action {
  Test-CarrierRecord -Record $admittedMutation -Root $RepositoryRoot
} -Needle "cannot be admitted" -Label "premature admission mutation"
$testCount += 1

$universalMutation = Copy-Record -Record $record
$universalMutation.candidates[0].fields.universality.status = "closed"
Assert-Throws -Action {
  Test-CarrierRecord -Record $universalMutation -Root $RepositoryRoot
} -Needle "closed field lacks closure basis" -Label "unsupported closure mutation"
$testCount += 1

$pathMutation = Copy-Record -Record $record
$pathMutation.candidates[0].fields.syntax_and_encoding.evidence[0] = "../outside.lean"
Assert-Throws -Action {
  Test-CarrierRecord -Record $pathMutation -Root $RepositoryRoot
} -Needle "unsafe evidence path" -Label "evidence path escape mutation"
$testCount += 1

$fieldMutation = Copy-Record -Record $record
$fieldMutation.candidates[0].fields.Remove("universality")
Assert-Throws -Action {
  Test-CarrierRecord -Record $fieldMutation -Root $RepositoryRoot
} -Needle "invalid admission field set" -Label "missing field mutation"
$testCount += 1

Write-Output (
  "Computability carrier candidate tests passed: $testCount cases; " +
  "five premature-promotion or malformed-record mutations were rejected."
)

```

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/code/tests/test_replay_packet.ps1`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/code/tests/test_replay_packet.ps1`
- sha256: `47178b94b33d690d7bfbc1ae3141e90e1a63ed70c00091ac319bd7abe596284a`
- words: 1277

```text
param(
  [string]$RepositoryRoot = (Resolve-Path (
      Join-Path $PSScriptRoot "..\..\..\..\.."
    )).Path
)

Set-StrictMode -Version Latest
$ErrorActionPreference = "Stop"

$packetRoot = "coda_university/coda_research/authorization_an_incompleteness_theory/code/replay_packet"
$modulePath = Join-Path $RepositoryRoot "$packetRoot/replay_packet.psm1"
Import-Module $modulePath -Force

function Assert-Equal {
  param(
    [Parameter(Mandatory)]$Actual,
    [Parameter(Mandatory)]$Expected,
    [Parameter(Mandatory)][string]$Label
  )

  if ($Actual -ne $Expected) {
    throw "$Label expected '$Expected' but got '$Actual'"
  }
}

function Assert-Throws {
  param(
    [Parameter(Mandatory)][scriptblock]$Action,
    [Parameter(Mandatory)][string]$Needle,
    [Parameter(Mandatory)][string]$Label
  )

  $caught = $null
  try {
    & $Action
  } catch {
    $caught = $_.Exception
  }
  if ($null -eq $caught) {
    throw "$Label did not throw"
  }
  if ($caught.Message -notlike "*$Needle*") {
    throw "$Label expected an error containing '$Needle' but got '$($caught.Message)'"
  }
}

function Get-JsonObject {
  param([Parameter(Mandatory)][string]$Path)

  return ([System.IO.File]::ReadAllText(
      $Path,
      [System.Text.UTF8Encoding]::new($false)
    ) | ConvertFrom-Json -Depth 64)
}

function Write-JsonObject {
  param(
    [Parameter(Mandatory)][string]$Path,
    [Parameter(Mandatory)][object]$Value
  )

  $text = $Value | ConvertTo-Json -Depth 64
  [System.IO.File]::WriteAllText(
    $Path,
    $text + [Environment]::NewLine,
    [System.Text.UTF8Encoding]::new($false)
  )
}

function New-FixtureRoot {
  $root = Join-Path ([System.IO.Path]::GetTempPath()) (
    "ait-replay-packet-" + [guid]::NewGuid().ToString("N")
  )
  $null = New-Item -ItemType Directory -Path $root
  $files = @(
    "$packetRoot/packet_manifest.json",
    "$packetRoot/transition_proposal.json",
    "$packetRoot/transition_contract.json",
    "$packetRoot/terminal_policy.json",
    "$packetRoot/replay_packet.psm1",
    "$packetRoot/verify_transition_packet.ps1",
    "coda_university/coda_research/authorization_an_incompleteness_theory/formal/tape_transition_invariant_models.lean",
    "coda_university/coda_research/authorization_an_incompleteness_theory/formal/tape_control_authorization_models.lean",
    "lean4/genx/lean-toolchain"
  )
  foreach ($relative in $files) {
    $source = Join-Path $RepositoryRoot $relative
    $destination = Join-Path $root $relative
    $parent = Split-Path -Parent $destination
    $null = New-Item -ItemType Directory -Path $parent -Force
    Copy-Item -LiteralPath $source -Destination $destination
  }
  return $root
}

function Remove-FixtureRoot {
  param([Parameter(Mandatory)][string]$Root)

  $fullRoot = [System.IO.Path]::GetFullPath($Root)
  $tempRoot = [System.IO.Path]::GetFullPath([System.IO.Path]::GetTempPath())
  if (-not $fullRoot.StartsWith($tempRoot, [System.StringComparison]::OrdinalIgnoreCase) -or
      -not (Split-Path -Leaf $fullRoot).StartsWith("ait-replay-packet-")) {
    throw "Refusing to remove unexpected fixture root $fullRoot"
  }
  Remove-Item -LiteralPath $fullRoot -Recurse -Force
}

function Set-ArtifactDigest {
  param(
    [Parameter(Mandatory)][string]$Root,
    [Parameter(Mandatory)][string]$Role
  )

  $manifestPath = Join-Path $Root "$packetRoot/packet_manifest.json"
  $manifest = Get-JsonObject -Path $manifestPath
  $artifact = @($manifest.artifacts | Where-Object { $_.role -eq $Role })
  if ($artifact.Count -ne 1) {
    throw "No unique artifact role $Role"
  }
  $artifactPath = Join-Path $Root $artifact[0].path
  $artifact[0].sha256 = (
    Get-FileHash -LiteralPath $artifactPath -Algorithm SHA256
  ).Hash.ToLowerInvariant()
  Write-JsonObject -Path $manifestPath -Value $manifest
}

$testCount = 0

$result = Invoke-ReplayPacket -RepositoryRoot $RepositoryRoot
Assert-Equal -Actual $result.verification_status -Expected "verified" -Label "good packet status"
Assert-Equal -Actual $result.terminal -Expected "open" -Label "good packet terminal"
Assert-Equal -Actual $result.source_claimed_pass_used -Expected $false -Label "source pass use"
Assert-Equal -Actual $result.evaluation.clean_terminal_preserved -Expected $true -Label "clean terminal preservation"
Assert-Equal -Actual $result.evaluation.full_report_adequate -Expected $true -Label "full report adequacy"
Assert-Equal -Actual $result.evaluation.control_only_report_adequate -Expected $false -Label "control report adequacy"
Assert-Equal -Actual $result.evaluation.control_only_authorization -Expected "open_due_to_inadequate_report" -Label "inadequate control route"
$testCount += 1

$fixture = New-FixtureRoot
try {
  $proposalPath = Join-Path $fixture "$packetRoot/transition_proposal.json"
  $proposal = Get-JsonObject -Path $proposalPath
  $proposal.source_claimed_pass = $false
  Write-JsonObject -Path $proposalPath -Value $proposal
  Set-ArtifactDigest -Root $fixture -Role "proposal"
  $result = Invoke-ReplayPacket -RepositoryRoot $fixture
  Assert-Equal -Actual $result.verification_status -Expected "verified" -Label "self-pass false status"
  Assert-Equal -Actual $result.source_claimed_pass_used -Expected $false -Label "self-pass false use"
  $testCount += 1
} finally {
  Remove-FixtureRoot -Root $fixture
}

$fixture = New-FixtureRoot
try {
  $proposalPath = Join-Path $fixture "$packetRoot/transition_proposal.json"
  $bytes = [System.Collections.Generic.List[byte]]::new(
    [System.IO.File]::ReadAllBytes($proposalPath)
  )
  $bytes.Add(0xff)
  [System.IO.File]::WriteAllBytes($proposalPath, $bytes.ToArray())
  Set-ArtifactDigest -Root $fixture -Role "proposal"
  Assert-Throws -Action {
    Invoke-ReplayPacket -RepositoryRoot $fixture
  } -Needle "not valid UTF-8 JSON" -Label "invalid UTF-8 proposal"
  $testCount += 1
} finally {
  Remove-FixtureRoot -Root $fixture
}

$fixture = New-FixtureRoot
try {
  $proposalPath = Join-Path $fixture "$packetRoot/transition_proposal.json"
  $text = [System.IO.File]::ReadAllText($proposalPath)
  $text = $text.Replace(
    '"schema_version":',
    '"schema_version":"duplicate", "schema_version":'
  )
  [System.IO.File]::WriteAllText(
    $proposalPath,
    $text,
    [System.Text.UTF8Encoding]::new($false)
  )
  Set-ArtifactDigest -Root $fixture -Role "proposal"
  Assert-Throws -Action {
    Invoke-ReplayPacket -RepositoryRoot $fixture
  } -Needle "duplicate JSON property schema_version" -Label "duplicate JSON property"
  $testCount += 1
} finally {
  Remove-FixtureRoot -Root $fixture
}

$fixture = New-FixtureRoot
try {
  $proposalPath = Join-Path $fixture "$packetRoot/transition_proposal.json"
  $text = [System.IO.File]::ReadAllText($proposalPath).Replace(
    '"schema_version":',
    '"Schema_Version":'
  )
  [System.IO.File]::WriteAllText(
    $proposalPath,
    $text,
    [System.Text.UTF8Encoding]::new($false)
  )
  Set-ArtifactDigest -Root $fixture -Role "proposal"
  Assert-Throws -Action {
    Invoke-ReplayPacket -RepositoryRoot $fixture
  } -Needle "proposal has an invalid field set" -Label "case-variant JSON property"
  $testCount += 1
} finally {
  Remove-FixtureRoot -Root $fixture
}

$fixture = New-FixtureRoot
try {
  $proposalPath = Join-Path $fixture "$packetRoot/transition_proposal.json"
  $proposal = Get-JsonObject -Path $proposalPath
  $proposal.proposal_id = "Finite-transition-table-v1"
  Write-JsonObject -Path $proposalPath -Value $proposal
  Set-ArtifactDigest -Root $fixture -Role "proposal"
  Assert-Throws -Action {
    Invoke-ReplayPacket -RepositoryRoot $fixture
  } -Needle "proposal identifier is not licensed" -Label "case-variant protocol value"
  $testCount += 1
} finally {
  Remove-FixtureRoot -Root $fixture
}

$fixture = New-FixtureRoot
try {
  $contractPath = Join-Path $fixture "$packetRoot/transition_contract.json"
  $contract = Get-JsonObject -Path $contractPath
  $contract.expected.clean_terminal_preserved = 1
  Write-JsonObject -Path $contractPath -Value $contract
  Set-ArtifactDigest -Root $fixture -Role "contract"
  Assert-Throws -Action {
    Invoke-ReplayPacket -RepositoryRoot $fixture
  } -Needle "clean_terminal_preserved must be Boolean" -Label "coercible expected result"
  $testCount += 1
} finally {
  Remove-FixtureRoot -Root $fixture
}

$fixture = New-FixtureRoot
try {
  $proposalPath = Join-Path $fixture "$packetRoot/transition_proposal.json"
  [System.IO.File]::AppendAllText(
    $proposalPath,
    [Environment]::NewLine,
    [System.Text.UTF8Encoding]::new($false)
  )
  Assert-Throws -Action {
    Test-ReplayPacket -RepositoryRoot $fixture
  } -Needle "artifact digest mismatch for proposal" -Label "tampered source self-pass"
  $testCount += 1
} finally {
  Remove-FixtureRoot -Root $fixture
}

$fixture = New-FixtureRoot
try {
  $manifestPath = Join-Path $fixture "$packetRoot/packet_manifest.json"
  $manifest = Get-JsonObject -Path $manifestPath
  (@($manifest.artifacts | Where-Object { $_.role -eq "contract" }))[0].path = "../outside.json"
  Write-JsonObject -Path $manifestPath -Value $manifest
  Assert-Throws -Action {
    Test-ReplayPacket -RepositoryRoot $fixture
  } -Needle "parent escape" -Label "manifest path escape"
  $testCount += 1
} finally {
  Remove-FixtureRoot -Root $fixture
}

foreach ($role in @(
    "contract",
    "terminal_policy",
    "evaluator",
    "verifier",
    "formal_model",
    "formal_dependency",
    "lean_toolchain"
  )) {
  $fixture = New-FixtureRoot
  try {
    $manifestPath = Join-Path $fixture "$packetRoot/packet_manifest.json"
    $manifest = Get-JsonObject -Path $manifestPath
    $artifact = @($manifest.artifacts | Where-Object { $_.role -eq $role })[0]
    $artifactPath = Join-Path $fixture $artifact.path
    [System.IO.File]::AppendAllText(
      $artifactPath,
      "# tamper" + [Environment]::NewLine,
      [System.Text.UTF8Encoding]::new($false)
    )
    Assert-Throws -Action {
      Test-ReplayPacket -RepositoryRoot $fixture
    } -Needle "artifact digest mismatch for $role" -Label "$role replacement"
    $testCount += 1
  } finally {
    Remove-FixtureRoot -Root $fixture
  }
}

$fixture = New-FixtureRoot
try {
  $proposalPath = Join-Path $fixture "$packetRoot/transition_proposal.json"
  $proposal = Get-JsonObject -Path $proposalPath
  $proposal | Add-Member -NotePropertyName "unlicensed_field" -NotePropertyValue "injected"
  Write-JsonObject -Path $proposalPath -Value $proposal
  Set-ArtifactDigest -Root $fixture -Role "proposal"
  Assert-Throws -Action {
    Invoke-ReplayPacket -RepositoryRoot $fixture
  } -Needle "proposal has an invalid field set" -Label "proposal schema injection"
  $testCount += 1
} finally {
  Remove-FixtureRoot -Root $fixture
}

$fixture = New-FixtureRoot
try {
  $proposalPath = Join-Path $fixture "$packetRoot/transition_proposal.json"
  $proposal = Get-JsonObject -Path $proposalPath
  $proposal.schema_version = "unlicensed.proposal.v1"
  Write-JsonObject -Path $proposalPath -Value $proposal
  Set-ArtifactDigest -Root $fixture -Role "proposal"
  Assert-Throws -Action {
    Invoke-ReplayPacket -RepositoryRoot $fixture
  } -Needle "proposal schema version is not supported" -Label "proposal schema substitution"
  $testCount += 1
} finally {
  Remove-FixtureRoot -Root $fixture
}

$fixture = New-FixtureRoot
try {
  $contractPath = Join-Path $fixture "$packetRoot/transition_contract.json"
  $contract = Get-JsonObject -Path $contractPath
  $contract.expected.control_only_report_adequate = $true
  Write-JsonObject -Path $contractPath -Value $contract
  Set-ArtifactDigest -Root $fixture -Role "contract"
  Assert-Throws -Action {
    Invoke-ReplayPacket -RepositoryRoot $fixture
  } -Needle "evaluator disagrees with the declared control-only adequacy result" -Label "declared outcome substitution"
  $testCount += 1
} finally {
  Remove-FixtureRoot -Root $fixture
}

$fixture = New-FixtureRoot
try {
  $policyPath = Join-Path $fixture "$packetRoot/terminal_policy.json"
  $policy = Get-JsonObject -Path $policyPath
  $policy.on_verified = "authorized"
  Write-JsonObject -Path $policyPath -Value $policy
  Set-ArtifactDigest -Root $fixture -Role "terminal_policy"
  Assert-Throws -Action {
    Invoke-ReplayPacket -RepositoryRoot $fixture
  } -Needle "terminal policy is not the declared bounded open policy" -Label "terminal policy substitution"
  $testCount += 1
} finally {
  Remove-FixtureRoot -Root $fixture
}

$fixture = New-FixtureRoot
try {
  $manifestPath = Join-Path $fixture "$packetRoot/packet_manifest.json"
  $manifest = Get-JsonObject -Path $manifestPath
  $manifest.execution_profile.json_parser = "unlicensed parser"
  Write-JsonObject -Path $manifestPath -Value $manifest
  Assert-Throws -Action {
    Test-ReplayPacket -RepositoryRoot $fixture
  } -Needle "JSON parser is not the declared bounded parser" -Label "parser substitution"
  $testCount += 1
} finally {
  Remove-FixtureRoot -Root $fixture
}

$fixture = New-FixtureRoot
try {
  $manifestPath = Join-Path $fixture "$packetRoot/packet_manifest.json"
  $manifest = Get-JsonObject -Path $manifestPath
  $manifest.execution_profile.formal_replay_workdir = "unlicensed workdir"
  Write-JsonObject -Path $manifestPath -Value $manifest
  Assert-Throws -Action {
    Test-ReplayPacket -RepositoryRoot $fixture
  } -Needle "formal replay work directory is not licensed" -Label "workdir substitution"
  $testCount += 1
} finally {
  Remove-FixtureRoot -Root $fixture
}

$fixture = New-FixtureRoot
try {
  $manifestPath = Join-Path $fixture "$packetRoot/packet_manifest.json"
  $manifest = Get-JsonObject -Path $manifestPath
  $manifest.execution_profile.formal_replay_command = "unlicensed command"
  Write-JsonObject -Path $manifestPath -Value $manifest
  Assert-Throws -Action {
    Test-ReplayPacket -RepositoryRoot $fixture
  } -Needle "formal replay command is not licensed" -Label "command substitution"
  $testCount += 1
} finally {
  Remove-FixtureRoot -Root $fixture
}

Write-Output "Replay packet unit tests passed: $testCount cases; twenty-one tamper mutations were rejected."

```

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/evidence/source_map.md`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/evidence/source_map.md`
- sha256: `f82aebb9469169ce4a311097af78886ec14dd23253c0f25855a00d04e75fa976`
- words: 1068

```markdown
# Source map and evidence boundary

**Recorded:** 2026-08-20

**AuthorityEffect:** None.

This map records what was inspected before starting the new theorem
program. It prevents three bad inheritances: treating a green build as a
semantic proof, treating an old paper's open claim as closed, or copying
the sealed derivation into the live repository.

## Sealed derivation: 19L57G1

**Citation:** `dbccpage/19L57G1@sealed-derivation-v1`, annotated tag
object `e147f01cfed1d17410c55a1e78367fdadc63a5ae`, commit
`3100c4ed5ce70d2b6cff6d2ccd3b0251cf918d0a`.

The sealed verification record reports eight mechanical gate families:
prompt identity, citation resolution, tests and coverage, type checking,
artifact regeneration, Lean build and axiom reports, no-authority skills,
and paper cross-references. It also explicitly says that these gates do
not determine whether a paper's theorem claims correspond to Lean
statements, whether all notions have source classifications, whether
tied minima were retained, or whether the terminal prose conclusion is
the strongest defensible one.

**Use in this paper:** evidence that mechanical replay and semantic
authorization are distinct layers.

**Not used:** no code, prompts, paper text, derivation files, artifacts,
or Lean modules are copied. The sealed tag is not cited as proof of the
Authorization Incompleteness Theorem.

## PO-000 authorization boundary

**Source:**
`coda_university/coda_research/projection_obstruction/projection_obstruction_paper/lean4/po000_authorization_boundary.lean`

The source proves the report/fiber obstruction in Bool-valued form:
if `p x = p y` and independently supplied `valid x != valid y`, then no
`decide : M -> Bool` factors validity through `p`. It also proves a
positive counterpart under fiber constancy and a section, and a toy
negative/positive model.

**Use in this paper:** fixed formal anchor. Every successor map from a
proposal carrier to a report carrier must either prove fiber constancy or
retain a split-fiber residual. The new Lean module is a self-contained
statement mirror, not a separate replacement theorem.

**Not used:** PO-000's geometric, quantum, cochain, or short-time
claims. Paper 0 is not modified.

## PO-022 and PO-023 computation tracks

**Sources:**

- `coda_university/coda_research/projection_obstruction/022_finite_presentation_calculus_for_computation/finite_presentation_calculus_for_computation.md`
- `coda_university/coda_research/projection_obstruction/023_halting_as_a_non_faithful_quotient/halting_as_a_non_faithful_quotient.md`
- `lean4/coda_research/projection_obstruction/022_finite_presentation_calculus_for_computation/finite_presentation_calculus_for_computation.lean`
- `lean4/coda_research/projection_obstruction/023_halting_as_a_non_faithful_quotient/halting_as_a_non_faithful_quotient.lean`

PO-022 frames finite presentations, typed transition dispositions,
replay, and a bounded Turing-simulation target. PO-023 applies the P0
fiber criterion to a binary stopping observation: relative to a richer
operational target, stop/non-stop can collapse completed/refused or
productive/cyclic behavior. Both papers explicitly preserve Turing's
undecidability theorem and queue, rather than assert, their transport
claims.

Both current Lean companions say in their headers that every declaration
has statement `True` and proves nothing about the named paper claim.
They are scaffolds, not mechanized PO-022/PO-023 evidence.

**Use in this paper:** provenance for the controlled Turing series and
its scope fences. The AIT tape-control model is a small distinct finite
countermodel of report inadequacy; it does not close any PO-022 or PO-023
formal theorem queue.

**Not used:** bounded simulation, universal simulation, diagonal
transport, FPC implementation, silicon realization, novelty, or any
claim that a richer terminal defeats undecidability.

## FOC-028 authority-and-computation scope fence

**Source:**
`coda_university/coda_research/finite_obstruction_calculus/028_finite_authority_and_non_terminal_computation/finite_authority_and_non_terminal_computation.md`

FOC-028 explicitly audits its own `halting_does_not_imply_authority`
Lean name: the cited result is an inhabitation fact over a Boolean record
whose field `halted` is a named `Bool`, not a theorem about Turing
machines. Its useful surviving distinction is terminological and
architectural: a syntactic terminal is not automatically an evidence
terminal.

**Use in this paper:** an audit precedent and a scope fence against
promoting a suggestive theorem name or a halt-shaped Boolean to a result
about computability or authority.

**Not used:** the Boolean-record witnesses do not prove AIT-G5, AIT-G6,
or the LLM corollary.

## Primitive Difference / J011 starting spine

**Sources:**

- `coda_university/coda_research/_support/projection_obstruction_primitive_difference_walk/J011_mini_spine.md`
- `lean4/genx/_work_review_queue/grok_pd_night_20260814/J011_minimal_publication.lean`

J011 begins with two unequal marks and a Primitive Difference. It records
that a look, a supplied report, a split section, dynamics, cohomology,
and physical hosts are additions. Its derived quotient map recovers the
declared zero relation, but it does not select an arbitrary report or a
unique section.

**Use in this paper:** the starting interface for AIT-PD0 and AIT-PD1.
The rooted AIT-PD1 Lean bridge imports J011's actual `pdProj P` and
specializes the P0 factorization shape to a supplied validity predicate.
It supplies the discipline that each new authorization structure must be
declared and priced.

**Not used:** J011 is a candidate support unit, not an estate-close
derivation of an authorization theorem. AIT-PD0 must make its own
explicit model extensions.

## NSA-000: formally unforced selection

**Source:**
`coda_university/coda_research/000_coda/no_self_authorization/`

The paper isolates symmetry-based unforced selection. Its claim ledger
explicitly says that no general impossibility theorem about evaluation
and authority is proved there. The nearby Lean file is a `True`
scaffold and says in its header that a green build is not evidence about
the scaffolded claims.

**Use in this paper:** gap identification. AIT is the successor program
that turns the general impossibility question into a sequence of exact
theorem targets.

**Not used:** NSA-000 does not serve as Lean proof of AIT-G1 or later
goals, and its sealed figures are not replayed here.

## Authority firewall

**Source:**
`coda_university/coda_research/finite_obstruction_calculus/027_the_authority_firewall_a_machine_checked_separation_of_evidence_from_authority_in_finite_systems/`

The paper gives a type-design separation between residual evidence and
authority terminals. Its own scope ledger leaves verifier soundness as
an irreducible external trust-root issue and states that a type-level
firewall does not make the verifier inputs semantically true.

**Use in this paper:** architecture vocabulary and a concrete example of
why a type boundary is useful but insufficient for global semantic
authorization.

**Not used:** its pointwise type separation is not promoted to the
global AIT-G5 or AIT-G6 claims.

## GenX evidence discipline

**Sources:**

- `coda_university/coda_genx/2_use_for_finite_quantum_mechanics/shadow_evaluator/003_claim_ledger.md`
- `coda_university/coda_genx/1_use_for_the_engine/self_repair/readme.md`

The finite-QM ledger distinguishes bounded Lean evidence from authority
and retains unresolved proof obligations. The self-repair packet records
a corrective finding that a green binding wrapper did not prove the
claims attributed to it.

**Use in this paper:** methodology only. Build reachability, statement
matching, and evidence custody must be checked separately.

## External theorem sources

| Result | Source | Use ceiling |
| --- | --- | --- |
| Turing-machine procedure | Turing 1936--37, [DOI](https://doi.org/10.1112/plms/s2-42.1.230) | Supports the operational tape/control vocabulary only. It is not cited as an authorization calculus or as a solution to P versus NP. |
| Rice theorem | Rice 1953, [DOI](https://doi.org/10.1090/S0002-9947-1953-0053041-6) | Supplies AIT-G5 only after proposal language, extensional property, and nontriviality are explicit. |
| Second incompleteness | Goedel 1931, [DOI](https://doi.org/10.1007/BF01700692) | Supplies AIT-G6 only under its formal-system hypotheses. |
| Provability condition refinement | Loeb 1955, [DOI](https://doi.org/10.2307/2266895) | Supports exact self-reference vocabulary; not a substitute for a model. |
| Local certificate checking | Necula 1997, [DOI](https://doi.org/10.1145/263699.263712) | Counterbalances the impossibility theorem by showing the useful bounded case. |
| Syntax and semantic interpretation | Searle 1980, [DOI](https://doi.org/10.1017/S0140525X00005756) | Philosophical illustration only; it does not prove an authorization theorem. |

**AuthorityEffect:** None.

```

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/formal/README.md`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/original/formal/README.md`
- sha256: `bee9b788be86ffc01647ed94d7259d5e7d8767fd9633064488101a952ecf6793`
- words: 920

```markdown
# Lean finite models

**AuthorityEffect:** None.

The eleven files are intentionally outside the sealed derivation. They are
rooted by the named GenX Lake target `AuthorizationIncompletenessTheory`;
they are not a default target and they make no estate-close claim.

- `authorization_incompleteness_core.lean` is a self-contained
  restatement of PO-000's report-factorization shape, not a replacement
  for PO-000.
- `direct_turing_machine_models.lean` is a direct finite-rule,
  Turing-style operational seed. It defines a total mathematical tape,
  left-biased lookup, fuel-bounded execution, and syntactic terminal
  states. It is not a universal machine or a program-byte encoding.
- `direct_turing_machine_token_code_models.lean` gives the DTM0 finite
  rule-list carrier a complete `List Nat` token grammar and a
  decoder-after-encoder round trip, with empty, truncated, invalid-symbol,
  and invalid-movement rejection fixtures. It is not source bytes, an
  input/configuration encoding, parser-to-execution correspondence, or
  universality.
- `global_computability_lift_models.lean` is an axiom-free,
  class-relative reduction transport. It does not formalize Rice's
  theorem or call arbitrary Boolean functions computable.
- `terminal_authorization_boundary_models.lean` is a conditional
  terminalization bridge. It requires a supplied class-relative
  no-decider premise and allowed acceptance-bit membership; its finite
  Boolean fixture preserves closed local terminalization. It does not
  prove Rice's theorem, model an LLM, or establish physical externality.
- `primitive_difference_authorization_models.lean` is a finite
  non-uniqueness model over a minimal Primitive Difference analogue. It
  is not yet a binding to the full J011 interface.
- `logical_externality_models.lean` is a finite site-label model showing
  that physical separation is neither necessary nor sufficient for a
  bounded authorization result.
- `replay_packet_binding_models.lean` is a finite structural replay
  model. It distinguishes a supplied trust root from a source
  submission, rejects selected substitutions, and keeps terminal policy
  separate from verification. Its equality is not a cryptographic hash.
- `tape_control_authorization_models.lean` is a finite operational
  model separating observation control, read-token interpretation,
  control terminality, content contracts, and policy.
- `tape_transition_invariant_models.lean` is a finite, exhaustive
  transition-table model. It proves preservation for one supplied
  Boolean contract and a named countertrace for another.
- `primitive_difference_p0_bridge.lean` imports J011's actual
  `PrimitiveDifference` quotient interface and specializes the P0
  factorization boundary to `pdProj P`.

Replay the rooted target from the existing GenX Lake environment:

``​`powershell
Set-Location lean4\genx
lake build AuthorizationIncompletenessTheory
``​`

The target built successfully on 2026-08-21 (40 jobs). The four theorems in
`authorization_incompleteness_core.lean`, the four printed Primitive
Difference theorems, the four printed logical-externality theorems, and
the six printed tape-control theorems had no axiom dependencies. The two
printed global-transport theorems and the seven printed replay-packet
theorems also had no axiom dependencies. The nine printed transition-model
theorems also had no axiom dependencies.

The direct-machine blank/absence and closed write/reaches-halt fixture
declarations have no axiom dependencies. Its generic syntactic-halt,
bounded-halt, closed stuck/fuel fixtures, closed execution, and
terminal-policy declarations depend on `propext`. This is a recorded
proof ceiling, not an issue hidden by the successful build.

The DTM1 tag round trips print no axioms. Its rule-list and machine parser
round trips plus empty, truncated, invalid-symbol, and invalid-movement
fixtures print `propext`. This records the finite grammar's exact theorem
ceiling; it does not promote it to a source-byte parser or an admitted
program carrier.

The terminalization bridge's
`acceptance_bit_decides_of_sound_complete`,
`no_total_decider_blocks_sound_complete_authorization`,
`no_total_decider_blocks_closed_two_sided_terminalization`, and
`finite_closed_terminalizer_remains_possible` declarations print
`propext`. Its
`closed_two_sided_terminalization_is_acceptance_complete` declaration
prints no axioms. These conditional results do not supply the no-decider
premise, a program carrier, or a Rice theorem.

The bridge proves a nontrivial quotient specialization. Its two negative
theorems and its Boolean collapse instance depend on `propext` and
`Quot.sound`, inherited through J011's `pdProj_eq_iff_zeroRel`. Its
positive quotient-lift theorem has no axiom dependencies. The bridge is
a statement-level correspondence to PO-000 because PO-000 has no Lake
module to import; it does not modify PO-000.

`tape_control_authorization_models.lean` is a second, deliberately
small model: a declared blank cell and a declared halt control outcome
do not select either a semantic contract or a terminal policy. It is a
tape-control analogy, not a formalization of the full standard Turing
machine model. Its `unread` report is deliberately distinct from the
tape alphabet, and its two semantic adapters are supplied alternatives,
not claims about the meaning of a standard Turing-machine symbol.

`tape_transition_invariant_models.lean` is the next controlled lift. Its
four-configuration carrier has a named transition table, not an
unbounded tape. The table realizes `advance`, `stay`, and `halt`; it
preserves the named `cleanTerminalContract` and violates the separately
supplied `markedCellContract` on a concrete countertrace. Its shared
`stay` report also supports a P0-shaped no-control-only-decision result.
It additionally proves that full configuration is adequate for the
marked-cell contract and that the control-only report is not. None of
this chooses the intended contract or proves a claim about all
transition systems.

The files prove finite information statements, finite-rule syntax, and
Bool/Unit models. The direct machine uses an unbounded mathematical tape,
but its evaluator is fuel-bounded and it has no byte encoding or
universality theorem. The files do not formalize Rice's theorem, Goedel's
theorem, an LLM, a physical replay environment, a trusted compiler, or
final authority.
The replay model does not establish cryptographic collision resistance,
verifier soundness, custody, physical independence, or a production
authorization protocol.

The adjacent code/replay_packet directory turns this finite carrier into
a byte-bound executable packet. It replays the finite evaluator and the
target-local two-source Lean closure, but the PowerShell-to-Lean
correspondence remains an explicit open import. A passing packet has
terminal open and AuthorityEffect None.

The `#print axioms` output must be inspected on every claimed replay.
PO-000 remains the formal anchor for report factorization. The formal
set contains a statement mirror, an AIT-PD0 finite countermodel, a
logical-versus-physical externality model, an operational-control finite
model, a transition-invariant finite model, a direct finite-rule
operational seed, a finite token-code syntax lift, a structural
replay-packet model, a class-relative no-decider transport, a conditional
terminalization consequence, and the
current J011 candidate quotient bridge. None proves the later Rice or
Goedel lifts.

```

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/reconstructed/lean-toolchain`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/reconstructed/lean-toolchain`
- sha256: `2bdc48adfa58d0017e538a0ad117c5d73d35deec879978f909406a80c8037273`
- words: 1

```text
leanprover/lean4:v4.32.2

```

## `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/replay_results/recompute_report.json`

- original: `atlas/archive/quantum_like_files/fsp/authorization_incompleteness/evidence/replay_results/recompute_report.json`
- sha256: `f535150ef3dfc922c914a571e14878629818d89d254d04b13306ca5d5034de47`
- words: 263

```json
{
 "produced": "2026-11-13",
 "hash_checks": [
  {
   "object": "lean4/genx/lakefile.lean",
   "recorded": "effb0d05e11f801d91b9fe0f038b6be787d731517ddd0a29b6dc67e244c36577",
   "status": "not_recovered"
  },
  {
   "object": "lean4/genx/lean-toolchain",
   "recorded": "2bdc48adfa58d0017e538a0ad117c5d73d35deec879978f909406a80c8037273",
   "actual": "2bdc48adfa58d0017e538a0ad117c5d73d35deec879978f909406a80c8037273",
   "status": "match_reconstructed"
  },
  {
   "object": "lean4/genx/lake-manifest.json",
   "recorded": "f1e22d27087fb5b1bf9752a4a8a670c253f9f37564232d4a341345249f0ba14c",
   "status": "not_recovered"
  },
  {
   "object": "formal/authorization_incompleteness_core.lean",
   "recorded": "80776d087b1800e0c917fd0cc9dfd6068126f49f38bf7376a6e956b5d0ad2991",
   "actual": "80776d087b1800e0c917fd0cc9dfd6068126f49f38bf7376a6e956b5d0ad2991",
   "status": "match"
  },
  {
   "object": "formal/direct_turing_machine_models.lean",
   "recorded": "0fb0e2bd0688bd926904235e3e666504b82ab45d4a72f7d53e3ddfcec46402c9",
   "actual": "0fb0e2bd0688bd926904235e3e666504b82ab45d4a72f7d53e3ddfcec46402c9",
   "status": "match"
  },
  {
   "object": "formal/direct_turing_machine_token_code_models.lean",
   "recorded": "6d3aecf402c15951b53eccf49e1609180346bac425496f3cd85264e6ba527153",
   "actual": "6d3aecf402c15951b53eccf49e1609180346bac425496f3cd85264e6ba527153",
   "status": "match"
  },
  {
   "object": "formal/global_computability_lift_models.lean",
   "recorded": "c3a3d2a9ba5fb5a78f1a36ebdb3e3e754510956143097a8af4831df74fddb18d",
   "actual": "c3a3d2a9ba5fb5a78f1a36ebdb3e3e754510956143097a8af4831df74fddb18d",
   "status": "match"
  },
  {
   "object": "formal/logical_externality_models.lean",
   "recorded": "4955e53d4dfedb619b9da91eefcc510975a7ecbeffad2d9dc804dd3ce496f35a",
   "actual": "4955e53d4dfedb619b9da91eefcc510975a7ecbeffad2d9dc804dd3ce496f35a",
   "status": "match"
  },
  {
   "object": "formal/primitive_difference_authorization_models.lean",
   "recorded": "4178e928eac8f349a98cc03d7f9b13604296f12d57f5f221d09fc6436c410d47",
   "actual": "4178e928eac8f349a98cc03d7f9b13604296f12d57f5f221d09fc6436c410d47",
   "status": "match"
  },
  {
   "object": "formal/primitive_difference_p0_bridge.lean",
   "recorded": "205df3a04fbf7e6850e919e9f40b635c14b23b1e2bccda71bba35390bd2b7e51",
   "actual": "1aa8c85662b188f97b2702ffc43bd0d5e9969978a9eb4ba6b59bd80e0a431a95",
   "status": "MISMATCH"
  },
  {
   "object": "formal/replay_packet_binding_models.lean",
   "recorded": "a0d50e28e7c5fb67468ecc34f24ccf6b101542e94377969e97c963f02310ebdb",
   "actual": "a0d50e28e7c5fb67468ecc34f24ccf6b101542e94377969e97c963f02310ebdb",
   "status": "match"
  },
  {
   "object": "formal/tape_control_authorization_models.lean",
   "recorded": "c6d4e136cd5e0c8f696383518cee4657bd58e3354b07960f5525216b28af87df",
   "actual": "c6d4e136cd5e0c8f696383518cee4657bd58e3354b07960f5525216b28af87df",
   "status": "match"
  },
  {
   "object": "formal/tape_transition_invariant_models.lean",
   "recorded": "5d6467c5b88a3955bd78f55a6629fe5c204a004bfe4e68c11b24e11544e1fab0",
   "actual": "5d6467c5b88a3955bd78f55a6629fe5c204a004bfe4e68c11b24e11544e1fab0",
   "status": "match"
  },
  {
   "object": "formal/terminal_authorization_boundary_models.lean",
   "recorded": "a0ac0eec152cf48147a6294c3e4c84d933b71c3032e76e19ea51e10735d954d3",
   "actual": "a0ac0eec152cf48147a6294c3e4c84d933b71c3032e76e19ea51e10735d954d3",
   "status": "match"
  },
  {
   "object": "code/replay_packet/packet_manifest.json",
   "recorded": "c4447fd3a86c4763c51b67f759d3ee9af58772b672f2ee6b5685396fab721b08",
   "actual": "c4447fd3a86c4763c51b67f759d3ee9af58772b672f2ee6b5685396fab721b08",
   "status": "match"
  },
  {
   "object": "code/replay_packet/replay_packet.psm1",
   "recorded": "7b55c23f76d76da4b43b3a20618f5d927becbe8057ac78f557eaef3845076edc",
   "actual": "7b55c23f76d76da4b43b3a20618f5d927becbe8057ac78f557eaef3845076edc",
   "status": "match"
  },
  {
   "object": "code/replay_packet/verify_transition_packet.ps1",
   "recorded": "8281bb577bba3947a0577860e7592bb966133f64953c7839c23001c81ad654fd",
   "actual": "8281bb577bba3947a0577860e7592bb966133f64953c7839c23001c81ad654fd",
   "status": "match"
  },
  {
   "object": "code/tests/test_replay_packet.ps1",
   "recorded": "47178b94b33d690d7bfbc1ae3141e90e1a63ed70c00091ac319bd7abe596284a",
   "actual": "47178b94b33d690d7bfbc1ae3141e90e1a63ed70c00091ac319bd7abe596284a",
   "status": "match"
  },
  {
   "object": "code/integration_tests/test_transition_packet_integration.ps1",
   "recorded": "a9f55e60791238ccb1319b825e1c68340ce7fdc2ab31bfb6b6fc6db603c80305",
   "actual": "a9f55e60791238ccb1319b825e1c68340ce7fdc2ab31bfb6b6fc6db603c80305",
   "status": "match"
  },
  {
   "object": "computability_carrier_candidates.json",
   "recorded": "8f951b3afd30a62ffe0a6e667b8a171ee513e821cb75bc3aaa0552eca0c39f29",
   "actual": "4af4d2ba26a0ea47b0f184523a2d7238d4e91d317cb526968e5ebe9bcbb1d102",
   "status": "MISMATCH"
  },
  {
   "object": "code/tests/test_computability_carrier_candidates.ps1",
   "recorded": "bb8f3ab228c887a0dcea97eecbfdb27231b72b252c8f06c52b6ca618a6b230e7",
   "actual": "ee9547bee4d92530d08003bb461efc3e9be0eb8efc3a9eba59b5359d6976c4ed",
   "status": "MISMATCH"
  }
 ],
 "packet_replay": {
  "status": "verified",
  "terminal": "open",
  "control_only_authorization": "open_due_to_inadequate_report",
  "marked_countertraces": [
   "runningMarked",
   "haltedMarked"
  ],
  "control_only_counterexample": {
   "first": "haltedBlank",
   "report": "stay",
   "second": "haltedMarked"
  }
 },
 "carrier_candidates": {
  "candidates": [
   "AIT-DTM0",
   "AIT-PACKET4",
   "PO-022",
   "PO-023"
  ],
  "scaffold_ceiling_check": "not_rerunnable_po022_po023_sources_not_recovered",
  "unresolved_evidence": [
   "coda_university/coda_research/projection_obstruction/022_finite_presentation_calculus_for_computation/finite_presentation_calculus_for_computation.md",
   "coda_university/coda_research/projection_obstruction/023_halting_as_a_non_faithful_quotient/halting_as_a_non_faithful_quotient.md",
   "lean4/coda_research/projection_obstruction/022_finite_presentation_calculus_for_computation/finite_presentation_calculus_for_computation.lean",
   "lean4/coda_research/projection_obstruction/023_halting_as_a_non_faithful_quotient/halting_as_a_non_faithful_quotient.lean",
   "lean4/genx/lakefile.lean"
  ]
 },
 "axioms": {
  "declarations": 58,
  "deviations_from_recorded_ceilings": []
 }
}

```
