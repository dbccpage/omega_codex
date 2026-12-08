# Witnessed Reasoning Swarm

**Status** Proposed engineering design

**AuthorityEffect** `None`

One swarm takes a frozen mathematical claim from a requester, develops candidate arguments and counterexamples, and returns a finding at the grade supported by its checks. Its first task is finite compatibility and gluing. A catalogue audit and a phase-kernel problem use the same controller with different family contracts and checkers. Each run returns a replayable finding, refusal, or stop, including unresolved terms, the price paid, and the evidence that could change the outcome.

The execution path is independent of Woland. It consists of the Alpha replay boundary, a deterministic controller, a proposal port, and separately supplied checkers. The first implementation uses local response fixtures and verifier-owned exact finite checks. A later live proposal adapter needs its own reviewed provider, accounting, and data terms.

## Parties and seats

The requester supplies the claim and the terms on which a finding will count. The checker receives that claim on those terms and returns a receipt the requester can replay. Each handoff identifies the sender and receiver, the distinctions they agree to preserve, and the record they exchange. A check speaks for that relation and scope. Further terms can be supplied when a new demand or witness needs them.

| Seat | Reads | Returns |
| --- | --- | --- |
| Construct | Frozen claim, family contract, and permitted source excerpts | A candidate witness, proof route, or named gap |
| Discriminate | The same frozen inputs in a separate context | A counterexample candidate, a pair the observer conflates, or a proposed stronger observation |
| Check | Sealed candidate, frozen evaluator, and bounded worker terms | A receipt for the check performed, with loss and residuals |
| Critique | One sealed candidate and its evidence index | Candidate-bound objections that request a check or name an uncovered term |
| Integrate | Checked branches, objections, and remaining budget | One revised candidate or a request to stop |

Construct and Discriminate stay isolated until both slots reach a recorded outcome. Model identity, context isolation, and shared prompt lineage are recorded separately. Critique examines each branch independently. Integrate can reuse a witness by digest. Any material change creates a new candidate with its own checks and critique. Seat agreement can steer the search. A verdict requires replay of the evidence bound to that claim and its terms.

```mermaid
flowchart TD
    A[Requester and frozen terms] --> B[Controller]
    B --> C[Construct]
    B --> D[Discriminate]
    C --> E[Seal candidate bytes]
    D --> E
    E --> F[Independent check and candidate-bound critique]
    F --> G[Integrate]
    G -->|revised candidate| E
    F -->|close the tape| H[Replayable finding or refusal]
    H --> I[Separate human authorization for external effects]
```

After the final critique, the host checks any new objection. If its requested test is outside the run's terms or budget, the objection stays open on the terminal receipt.

## Terms, packets, and receipts

The family contract is frozen separately from the claim. It supplies the carrier schema, permitted observations, equality, witness formats, evaluator identities, evidence requirements, and refusal codes. An input binds exactly one family contract and one claim version. The requester and checker select the evaluator from the registered family before the first proposal. The parties can extend a family by supplying a new version and explicit transport terms.

| Record | Contents required for replay |
| --- | --- |
| `Terms` | ID, version, parties and handoff, task and locus, carrier and equality, permitted observations and costs, required distinctions and scope, record format, and checker revision |
| Claim | ID, version, exact statement bytes, formal target or finite predicate where supplied, demanded evidence, `holds_on`, and named obligations |
| Terms link | `supplies_terms` from the supplying node to the receiving node, binding the term digest and its witness at that interface |
| Candidate | Claim version, parent candidate IDs, operation, canonical payload, source references, expected checker, and declared choices |
| Check receipt | Exact claim, terms, event and candidate digests, checker and toolchain identity, inputs, coverage, witness or counterexample, result, raw trace references, residual vector, costs, and evidence grade |
| Run record | Event sequence, predecessor digest, reserved and settled charges by resource, sealed requests and replies, and licensed local state transitions |
| Authorization record | Separate human-issued grant binding the exact evaluation digest, artifact, action, destination, issuer, expiry, and one-use nonce |

A mathematical packet identifies its carrier, relation, observer, witness, residual, quotient, and completion law. To use a quotient, the checker establishes that the required readout is constant on each report fiber in scope. A `supplies_terms` link carries the transport witness when two parties use different presentations. Each result records its effective `holds_on` and any distinction erased at an interface.

Retrieval supplies a locator and a candidate excerpt. Evidence use binds the source revision, raw bytes and digest, selected range, and a checked relation between that range and the proposition. Fetching bytes and checking the proposition produce separate receipts. Changing the carrier, equivalence relation, witness obligation, or target creates a new version with a link to its predecessor. Closing the earlier version requires its own evidence or a checked implication from the new result and its terms to that earlier target.

## The check and transition perimeter

| Stage | Deterministic control |
| --- | --- |
| 1. Intake | Parse one closed, versioned envelope. Resolve the locus, claim, family, and source hashes. Record any projection loss and the scope of the retained view. |
| 2. Local declarations | Check the locus, carrier, observer, difference, zero relation, witness, and quotient in that order. A typed refusal names the first incompatible declaration. |
| 3. Proposed change | Apply a registered operation to frozen scratch inputs. Verify its local map and residuals before and after. Record the witness for a consequence, or the scope and price of a declared branch choice or lift. |
| 4. Independent check | Use a verifier-owned exact checker for finite claims. Bind elaborated declaration type, dependency closure, and toolchain for a formal claim. Require a witness for each declared handoff and an end-to-end check for a composed claim. |
| 5. Guard review | Evaluate the frozen applicable guards. Retain false alarms and uncovered cases. Emit newly learned guards as proposals with their witnessed defects and control results. |
| 6. Continuation | Compare progress on fixed terms. Record every branch and enforce the resource caps. Preserve tied options whose reachable outcomes differ. |
| 7. Close | Replay the tape and emit the scoped finding, refusal, or stop with its costs and residuals. Repository, registry, or publication effects require a separate grant checked at the action boundary. |

For a supplied finite cochain complex, verify the matrices and \(d_{k+1}d_k=0\) on the declared carrier before taking its quotient. A repair rule may require a certified strict decrease in the exact quotient residual and a bound on closure damage, both on the same complex. A lift has its own map and price and starts a new comparison class. For a finite table task, the controller uses the table checker's obligations directly.

For a rational linear defect operator \(D\) and report \(Q\), an exact check of \(\operatorname{rank}(QD)=\operatorname{rank}D\) tests whether that report sees all defects in the declared image. Failure carries a nonzero \(Dx\) with \(QDx=0\). For a finite nonlinear presentation, search for two cases with equal reports and different required readouts. A finding covers the declared handoffs and the scope of the detector check. Store positive and negative residual coordinates even when their aggregate cancels.

The controller moves from a frozen task to sealed branches, then to checks and critique, then to integration or a terminal. Each transition is a typed event accepted against an expected predecessor digest and a unique action ID. Only a replayed check can close an obligation. Under fixed terms an integration can replace the incumbent when it closes an obligation and preserves checked obligations and coverage. Otherwise it stays a candidate. A repeated state with the same unresolved obligations triggers the declared stall rule. Conflicting verifier outcomes under identical bindings stop the run and preserve both receipts.

### Evidence and terminal records

| Grade | Required evidence |
| --- | --- |
| `PROPOSED_ONLY` | Candidate and claim bindings, including unchecked witnesses and model critique |
| `PROCESS_OBSERVED` | Captured execution, exit and tool identity. A test transcript supplied by a candidate stays at this grade pending an independent check of its meaning. |
| `FINITE_CHECKED` | Verifier-owned computation or witness replay over the exact carrier and readout. The grade records the actual coverage. |
| `DECLARATION_REPLAYED` | The selected declaration elaborated and its dependency closure met the run's policy. |
| `CLAIM_BOUND_FORMAL` | A replayed declaration and a checked match to the frozen formal target and terms. Correspondence between prose and that target has its own review. |

Terminals are `VERIFIED_ON_TERMS`, `REFUTED_ON_TERMS`, `REFUSED`, and `STOPPED`. Verification needs the demanded evidence and named handoff receipts. Refutation needs a witness of failure of the requested version's predicate on its terms. A refusal records an invalid envelope, incompatible term, or prohibited operation. A stop records an incomplete check, including `BUDGET_EXHAUSTED`, `STATEMENT_BINDING_MISSING`, `CHECKER_DISAGREEMENT`, `UNRESOLVED_TIE`, and `STALLED`. Every terminal carries the same receipt envelope, the scope, the spent and remaining resources, and the evidence needed to continue. Every terminal carries `AuthorityEffect = None`.

### Budget and recovery

Track logical turns, paid launches, tokens, retrieved bytes, verifier work, wall time, and money separately. Freeze the caps before opening seats. Paid spend starts at zero. Keep an unsettled charge for a dispatch with unknown usage. Preserve measured times and costs for replay as recorded observations.

Swarm3's two initial proposals, two branch critiques, and \(R\) integration-and-critique rounds require \(2R+4\) model-turn slots for \(R\geq 1\) on the complete path. Two rounds reserve eight. Reserve both parallel slots before opening that batch. Reserve the final check and critique before opening integration. An unfinished revision stays pending. An earlier candidate can be presented with its own receipts. Failed or missing attempts stay in the ledger.

Store the immutable request and its reservation before dispatch. Duplicate delivery of an identical result is idempotent. A different result under the same action ID is a conflict. An ambiguous launch remains unsettled for reconciliation rather than being resent. Persist raw replies, stderr, and associated digests as untrusted data. A worker for candidate code requires filesystem and network isolation, credential exclusion, descendant control, and time and output caps. Candidate code execution defaults to disabled. Holdout inputs and grants are outside proposal contexts.

Replay checks stored bytes and event order, re-folds typed events, and reruns verifier-owned deterministic checks when the exact checker and inputs are available. Recorded model replies are read as retained inputs. A missing checker or inconsistent fold stays visible. A replay receipt identifies separately what was recovered, executed and checked against the mathematical target.

## Self-maintenance under the same controller

| Pillar | Operational rule |
| --- | --- |
| P1 · Abstention | Preserve obstructions, uncovered terms, and unresolved ties. Check feasibility and observation limits before licensing any choice. |
| P2 · Measurement provenance | Bind each reported numeral to its input, method, unit, calibration, and replay where applicable. Retain the raw observation when quantitative terms are missing. |
| P3 · Guard transfer | Index a reproduced defect with harmful and benign fixtures, provenance, and a transfer witness. A source-specific finding retains its own terms. Track false alarms per family. |
| P4 · Observation budget | Among permitted one-step probes, compare cost against the protected distinction each separates. A compressed arena must preserve target readouts, available actions, their costs, and successors. A claim of optimal policy requires a certificate for the declared comparison class. |
| P5 · Claim ledger | Bind each result to its version, `holds_on`, `supplies_terms`, and receipts. Keep failed checks and superseded findings with their original scopes. |

A residual can supply evidence for a proposed new task. Re-entry requires the old residual, a requester-selected demand, and the terms for its carrier and checker. The same controller evaluates requests to change a guard, planner, or checker. Freeze the development pool and a disjoint held-out manifest. Run the incumbent and proposed configurations over the same cases with independent checker custody and per-case receipts. Stage 9's committed adaptive-16 and held-out-16 split is a recorded fixture. A prospective transfer experiment needs a fresh unseen split. Stage 10's check of a candidate checker is evidence under its stated bounds. Activation requires human review of the exact configuration, scope, and rollback.

## Deciding examples

### Local compatibility with an empty global join

The first fixture has three binary sites \(a,b,c\). Tables `AB` and `BC` contain \(00,11\) and `AC` contains \(01,10\). Each pair agrees on the common site's possible values \(\{0,1\}\). The deciding readout is the existence of one compatible triple. The checker enumerates all eight triples and rejects the existence claim with zero matches. A second witness sums \(a+b=0\), \(b+c=0\), \(a+c=1\) over \(\mathbb F_2\) and obtains \(0=1\). Replace `AC` with \(00,11\) and require exactly \(000\) and \(111\) as the positive control.

The TFQ-2520 pilot supplies the larger counterexample and a transcription control. Its recorded finite example has 22 positive local sections with compatible families in both coefficient systems used there, and zero of 256 global assignments. Retain the coefficient terms, check global support, and reject the literal missing `(1,0)` section in the transcribed path. Give no-signalling, compatible-family, and global-section checks separate receipts. [TFQ-2520 pilot](swarm3_pilot_evidence.md#tfq-2520)

### Catalogue rows and frozen witnesses

Keep the same seats and replace the family contract. The DER-10568 checker binds a row snapshot and recomputes distinct member IDs, unit-kind predicates, and graph-link coverage. The pilot records 27,073 catalogue members against a 27,109-node reviewed snapshot, 259 single-member source-group rows, and zero nonempty graph-link rows out of 8,526. Check all three separately. Switching the snapshot or altering a row must produce the corresponding typed mismatch. [DER-10568 pilot](swarm3_pilot_evidence.md#der-10568)

For phase kernels, freeze the named shift coordinate and replay the recorded \(p=5\) counterexample before proposing a normalization. Relabeling requires a transport witness for both target predicates. A reduced enumeration requires coverage evidence. Replacing a selected Lean statement with `True`, omitting a row, or changing a reconstruction sign must fail the relevant independent check. [Swarm3 review](swarm3/review_293.md)

## Implementation and verification

Keep one controller in the existing Operations package. Use cases depend on domain ports for replay, a journal, proposal input, source reading, checking, and optional worker execution. Use the Alpha crate with its offline feature set over `omega_wdp::primitives`. The crate's `real_api` feature currently brings in Woland, so exclude that feature from this execution profile. Verify the Python import graph and the selected native features and subprocess routes. Exercise an end-to-end fixture with Woland unavailable. [Alpha crate manifest](../../omega_engine/crates_rs/alpha_engine/Cargo.toml)

The current base-swarm rule assigns research swarms to the Woland base. This design proposes a separate ownership decision for a non-Woland runtime. Implementation requires an explicit decision about that rule's scope. The present artifact specifies the alternative. [Base-swarm rule](../../omega_engine_operads/rules/swarms/rl_woland_base_swarm_specialization.md)

| Slice | Acceptance evidence |
| --- | --- |
| Replay and layout | Two sealed proposals, one integrated candidate, exact receipt replay, and typed stops. Mutate event order, a scope digest, and a candidate's critique binding. |
| Independent evidence | Positive and negative gluing controls above, with the demanded readout checked. Suppress a handoff or offer a matching hash with a false witness. The corresponding control must fail. |
| Accounting and recovery | Exercise a crash before reservation, an ambiguous reserved dispatch, and a settled dispatch. Recovery preserves usage. Insufficient final slots leave a pending revision. |
| Guard and observation review | Replay a harmful and benign fixture, reject a leaking held-out case, retain per-family false positives, and test grant reuse and scope mismatch. An equal-report collision keeps the distinction open or requests a priced probe. |
| New family | Run catalogue and phase-kernel checks using the same controller and terminal schema. Account for changes to family data, registered checker, and fixture. |

## Source decisions

| Source | Design decision |
| --- | --- |
| [Alpha Engine definition](099_project_anomalon/000_the_alpha_engine_replayable_harness/DEFINITION.md) and [paper](099_project_anomalon/000_the_alpha_engine_replayable_harness/paper.md) | Finite fold, declared choices, and symmetric refusal receipts |
| [Governed and auditable agentic AI systems](099_project_anomalon/001_fully_governed_and_auditable_agentic_ai_systems/fully_governed_and_auditable_agentic_ai_systems.md) | Seven-stage perimeter, handoff witnesses, vector residuals, and separate authorization |
| [Typed audit engine](099_project_anomalon/self_derivation_sigma_omega.md) | Packet signature, scope-relative quotient and completion, and typed re-entry |
| [Self-maintaining reasoning architecture](099_project_anomalon/self_maintaining_reasoning_architecture.md) | P1–P5 in one controller and reuse of existing package ownership |
| [Swarm3 README](swarm3/README.md), [contract](swarm3/contract.md), [Stage 9 manifest](swarm3/problems/learning_swarm_03_heldout_32_manifest.md), and [Stage 10 update problem](swarm3/problems/self_improvement_01_adoption_gate_and_diagonal.md) | Complementary seats, versioned claims, final-check reservation, holdout custody, and configuration review |

The Swarm3 source files were relocated byte-for-byte from the pinned Omega Codex tree. Historical records retain their original paths and wording. The archived runner retains the toolchain, source, and execution terms of its recorded runs. [Swarm3 source revision](https://github.com/dbccpage/omega_codex/tree/13b2038047214bbb70fc225136fd3caa6ead497a/experiments/swarm3)
