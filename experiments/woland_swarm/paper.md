# woland_swarm specification

**AuthorityEffect:** None.
**authorized_by:** None.
**GenesisEffect:** None.

**Terms:** This paper `holds_on` the files named in the claims below, opened in this seat, together with the row checks against `experiments/anomalon/MASTER_FILE_LIST.tsv` for those source paths. It `supplies_terms` the winning stack already selected in `experiments/woland_swarm/DECISION_CLOSURE_REGISTER.md`. A `Receipt` from this paper is an inspection record of that reading. It is not a `lake` result, a pytest result, a Cargo result, or a promotion.

Losing mechanisms stay in `experiments/woland_swarm/LOSING_IDEAS.md` (`LOSS-001` through `LOSS-043`). They are not restated here as parts of the winning design.

## Winning stack

The stack is the eight-part selection in the decision register, plus the Terms record and the two-graph genome split that the same register places under the PCIV rows.

1. **Terms.** A result has force only on declared `Terms`. `holds_on` binds the record to those terms. `supplies_terms` names what the record hands to the next interface. `Receipt` stores the check. `AuthorityEffect` stays `None`. `authorized_by` stays `None`.
2. **Five-seat blind topology.** Seats are Construct, Discriminate, Check, Critique, and Integrate. Construct and Discriminate stay isolated until both have a recorded outcome.
3. **Seven-stage perimeter.** Intake, Local declarations, Proposed change, Independent check, Guard review, Continuation, Close. Repository or publication effects stay outside stage 7.
4. **Eight-letter tape.** `{E, R, C, I, Λ, D, M, T}`. Motif `CP` is not a letter of this tape. `OBS-04` stays OPEN.
5. **Thin executable seam.** The default shell does not link math, quantum, or homology crates. `woland_protocol`, `woland_core`, and `woland_cli` are names in the crate-boundary review. A search of `Cargo.toml` files under `code/rust/` found no package with those names. Those crate names are `PROPOSED_NEW_ARTIFACT`. The executable present in this tree is the offline Python seam.
6. **Three-stratum operads.** Stratum 1 is the closed ten colours plus the eight-letter `DdcOp`. Stratum 2 is the five-tier theory, estate kernel, and workflow quotient. Stratum 3 is prompt colour, `OperadTree`, and hosted families.
7. **Two-signal gate.** A quarantine decision requires both the pattern signal and an independent danger signal. Signal 2 alone is not the selected live rule. `OBS-07`, `OBS-11`, and `CHAL-12` stay OPEN. The legacy Signal-2-alone lockdown is `LOSS-025`, not this gate.
8. **Two-graph genome split.** `PromptGenomeV1` is the content-addressed genome. `InheritanceEdgeV1` is the causal graph. `RetrievedPrecedent` is the non-causal graph and carries zero causal weight.
9. **Four-move tower.** The legal moves are discharge, build, enlarge, and refuse. An `xrx` change routes to refuse and does not write `s - d + b`.
10. **Three-state ledger.** `PreflightRefused` spends 0 and releases the reservation. `OutcomeUnknown` holds the reservation and has no refund. `Settled` records the observed integer spend.

Hashes, prices, ranks, and grades on the reference modules use `int` or `fractions.Fraction`. Float, NaN, and Inf are refused on those channels.

## What was read, and what was not run

Present as source text, and read far enough to name their contents:

- `experiments/woland_swarm/lean4/lean-toolchain` pins `leanprover/lean4:v4.33.0`.
- `experiments/woland_swarm/lean4/lakefile.toml` names libraries `WolandSwarmCore` and `WolandSwarmMachine`.
- `experiments/woland_swarm/lean4/WolandSwarmCore.lean` imports `Init` only. It defines `Terms`, `Receipt`, `holds_on`, and `supplies_terms`, with `authorized_by` and `AuthorityEffect` fixed to `none`. It states quotient factorization, the coordinate-sum collision, the empty three-bit join and its positive control, a tag-width lower bound, an edge-versus-loop component split, a strict-improvement horizon, and `lggr_defect_neg_one`.
- `experiments/woland_swarm/lean4/WolandSwarmMachine.lean` imports `Init` only. It defines the four moves, `demandStep`, the four-bit `Receipt`, and `HostStep` indexed by `AuthorityEffect.none`. `no_kernel_host` branches on that constructor.
- `experiments/woland_swarm/code/woland_swarm/seats.py` names the five seats, `StimulusProjectionV1`, and `FiveSeatRun`.
- `experiments/woland_swarm/code/woland_swarm/ledger.py` names `BudgetLedger` and the three outcome states, plus a reserved row that is not a fourth outcome.
- `experiments/woland_swarm/code/woland_swarm/machine.py` names the demand step, the closed tape, nine up-lift bits, and `NoLiftLaundering`.
- `experiments/woland_swarm/code/woland_swarm/fold.py` names the predecessor-digest fold.
- `experiments/woland_swarm/code/woland_swarm/checkers.py` names exact rational rank, coboundary, three-bit, and `QR06` through `QR10` checks.
- `experiments/woland_swarm/code/woland_swarm/operad_eis_pciv.py` names the workflow quotient, `TwoSignalDangerGate`, Hill bounds `1` through `16`, `TregSupervisor`, `PromptGenomeV1`, `ProtectedSpanV1`, and the inheritance-versus-precedent split.
- `experiments/woland_swarm/code/woland_swarm/woland_port.py` names `SwarmSpecializationV1`, `RuntimeRefusalV1`, `offline_seam`, and `sandbox_result`.

`experiments/woland_swarm/code/tests/` is not in the tree. A pytest module for these files is `PROPOSED_NEW_ARTIFACT`. This seat did not run `lake` and did not run pytest. The `#print axioms` lines in `WolandSwarmCore.lean` are source text. They are not a stored axiom `Receipt`.

`experiments/woland_swarm/README.md` still says the Lean tree and `experiments/woland_swarm/code/tests` are `PROPOSED_NEW_ARTIFACT`. That sentence is stale for the Lean sources and the Python package, which are on disk. It still matches the missing test directory.

## Terms

The non-Woland design record at `experiments/anomalon/architecture_review/non_woland_swarm_design.md` (lines 41–55, opened) requires a `Terms` record with identity, version, parties, locus, carrier, equality, observations, costs, distinctions, scope, record format, and checker revision. A claim carries `holds_on`. A terms link carries `supplies_terms`. Every terminal in that file carries `AuthorityEffect = None` (line 87).

`WolandSwarmCore.lean` stores the same vocabulary on a finite `TermId`. `coreReceipt` sets `authorized_by` and `authorityEffect` to `none`. `WolandSwarmMachine.lean` stores `Terms` as prior demand, discharged count, and born count, and stores a `Receipt` as `passedLocally`, `holdsJointly`, `authorized`, and `actuallyRan`. `localClearReceipt` sets the local bit and the ran bit, and leaves the joint bit and `authorized` unset.

## Five-seat blind topology

The same design file (lines 15–23) assigns:

| Seat | Reads | Returns |
| --- | --- | --- |
| Construct | Frozen claim, family contract, permitted excerpts | Candidate witness, route, or named gap |
| Discriminate | The same frozen inputs in a separate context | Counterexample candidate, conflated pair, or stronger observation |
| Check | Sealed candidate, frozen evaluator, bounded worker terms | Check `Receipt`, with loss and residuals |
| Critique | One sealed candidate and its evidence index | Candidate-bound objections |
| Integrate | Checked branches, objections, remaining budget | One revised candidate, or a request to stop |

Construct and Discriminate stay isolated until both slots have a recorded outcome. Integrate may reuse a witness by digest. A material byte change is a new candidate.

`seats.py` defines `SEATS` as those five names. `FiveSeatRun.seal` refuses to seal until both Construct and Discriminate have digests (`SEAL_BEFORE_BOTH_OUTCOMES`). `record_outcome` accepts raw text only from those two proposal seats. `open_context` for Integrate calls `integrate_view`. The module header says that view is built only after seal and carries no other seat's raw text. This seat did not execute that method.

## Seven-stage perimeter

The check and transition perimeter in the same design file (lines 59–69) is:

1. Intake. Parse one closed envelope. Record projection loss.
2. Local declarations. A typed refusal names the first incompatible declaration.
3. Proposed change. Apply one registered operation to frozen scratch inputs.
4. Independent check. Use a verifier-owned exact checker for a finite claim.
5. Guard review. Retain false alarms and uncovered cases.
6. Continuation. Compare progress on fixed terms and enforce resource caps.
7. Close. Replay the tape. Emit the scoped finding, refusal, or stop. External effects need a separate grant.

This perimeter is not a merge of `WF_RESEARCH_PFP`, `OEARS`, and Teamwork. `RQ-WOL-04` stays OPEN. The cardinality clash among those schedulers is `LOSS-007`.

The Python seat module does not define these seven stage names. The perimeter is the design term. A stage-machine module that walks these seven names is `PROPOSED_NEW_ARTIFACT`.

## Eight-letter tape

`experiments/anomalon/operads/DESIGN.md` (line 53, opened) names `DdcOp` as `E`, `R`, `C`, `I`, `Λ`, `D`, `M`, `T`. The same file (line 55) records `operand_ddc_motif: "CP"` as drift: `P` is not a letter. The decision register leaves `OBS-04` OPEN.

`machine.py` stores `CLOSED_TAPE` as `E`, `R`, `C`, `I`, `Lambda`, `D`, `M`, `T`. `normalize_letter` accepts `Λ` and `Lambda` and returns `Lambda`. Any other string raises `Refusal("closed_alphabet")`. `UP_LIFT_BITS` has nine names. A missing bit map raises `NoLiftLaundering`. `REFUSAL_REASONS` is a closed set of ten codes. `s_next` is `s - d + b` on `int` or `fractions.Fraction`.

The tape parser in this package is that Python module. It is not a claim that `code/rust/protocol/operad_canon/types.rs` was edited. That Rust file was not opened.

## Thin executable seam

`experiments/anomalon/WOLAND_CRATE_BOUNDARY_REVIEW.md` (lines 42–46, opened) specifies four cuts: `woland_protocol` with opaque payloads and a single `AuthorityEffect::None`; `woland_core` without the five math-calling files; `woland_cli` / daemon / mcp with no direct or transitive math, quantum, or homology dependency; optional `woland_adapter_*` behind features. The decision register records that `woland.exe` is not a compiled World B binary in this checkout. The package-name search above did not find those three crates. They remain `PROPOSED_NEW_ARTIFACT`.

The seam that is on disk is `woland_port.py`. `offline_seam` returns `RuntimeRefusalV1` and does not dispatch. Cost `0` is `PAID_DISPATCH_DISABLED` at `PRE_DISPATCH_REFUSED`. Any other exact non-negative `int` still returns `ISOLATION_UNAVAILABLE` at `PRE_DISPATCH_REFUSED`. `sandbox_result` returns `IsolationUnavailable`, with `command_executed` false and `isolation_applied` false. `PortName` has eleven members. `RoutingTerminal` has seven members. `WOLAND_ANCESTOR` is `omega.woland.swarm.v1`.

`experiments/anomalon/operating_system/DECOMPOSITION_MANIFEST.yaml` (lines 36–40, opened) records the World B sandbox posture as `IsolationUnavailable` before any child spawn. `W-05` is CLOSED as that posture. It is not a passed isolation audit. `OS-DEC-01` and `OS-DEC-02` stay OPEN.

## Three-stratum operads

`experiments/anomalon/operads/DESIGN.md` (lines 49–75, opened) partitions typing into three strata.

Stratum 1. Closed colours `Audit`, `Code`, `Contract`, `Diagram`, `Ledger`, `Paper`, `Post`, `Proof`, `Receipt`, `State`, plus the eight-letter `DdcOp`. Eight subcolour schemas and six family namespaces are named in that section. `OBS-03` stays OPEN: the design text says `OperadColour::new` accepts a non-empty trimmed string. `colour.rs` was not opened in this seat. The open constructor is `LOSS-017`.

Stratum 2. Five tiers from `foundation` through `applications`, an estate kernel, and `OperationalWorkflowQuotient`: adjacent identical idempotent stages collapse, and order of distinct operations is kept. `OBS-10` stays OPEN. Float gating in the skill garden is `LOSS-024`, not a grade channel of this design.

Stratum 3. `PromptColour` with seven built-in variants plus a custom colour that the design text says is refused when undeclared; `OperadTree` with `Leaf`, `Node`, and `NullTree`; hosted `pfp_operads` families. `OP-DEC-03` selects `pfp_operads` as the owner of `ImmuneScreenPort` with no EIS crate dependency. `OP-DEC-04` stays OPEN on whether `wf19`, `wf41`, and `wf51` are hosted. Those three files were not opened here.

`operad_eis_pciv.py` names `OperationalWorkflowQuotient` and `idempotent_collapse_and_order_split`. The function builds a concrete `A` then `A` collapse, and a concrete `A` then `B` order split, on colour `Code`. This seat did not call it.

## Two-signal gate

`experiments/anomalon/eis/DESIGN.md` (lines 61–67, opened) describes a four-part conjunction: an admitted status, a Signal 1 match, an independent danger signal, and a non-suspended finding. The same paragraph says the OEEIS path keeps Signal 2 alone diagnostic, with host predicate refusals separate from an EIS lockdown. Lines 101–105 leave the legacy Signal-2-alone `DEFENSIVE_LOCKDOWN` and the Hill coefficient `1024` as open quarantine work (`OBS-07`, `OBS-11`, `CHAL-12`). That legacy path is `LOSS-025`.

`TwoSignalDangerGate.evaluate` in `operad_eis_pciv.py` is the reference object in this tree:

- Signal 2 with Signal 1 false returns `TWO_SIGNAL_COLLAPSE` and does not call the both-signals branch.
- A forbidden observer on Signal 2 also returns `TWO_SIGNAL_COLLAPSE`.
- Signal 1 alone returns `DIAGNOSTIC_ONLY`.
- Neither signal returns `TOLERATED`.
- Both signals call `_both_signals`. `HIGH` and `CRITICAL` set `QUARANTINED`. `LOW` and `MEDIUM` set the decision string `DEFENSIVE_LOCKDOWN` on that both-signals branch only.

That last string is a reference-module token on the both-signals branch. It is not the Signal-2-alone rule in `LOSS-025`. The reference code was not compared, in this seat, to `experiments/pfp/eis/domain/danger_gate.py`. That file was not opened here.

`require_hill_coefficient` accepts integers `1` through `16`. `TregSupervisor` uses `FP / (TP + FP)`, `min_samples` `10`, and bound `Fraction(1, 10)`. The class docstring says true-negative counts are not in that ratio. `EIS-DEC-04` selected that label. `regulation.rs` was not opened here.

## Two-graph genome split

`experiments/anomalon/pciv/DESIGN.md` (lines 40–69, opened) names `PromptGenomeV1` with eight fields and `authority_effect = "None"`. Custody tiers named there are `Wild`, `Candidate`, `Reviewed`, then `Admitted`, `Suspended`, or `Revoked`. `ProtectedSpanV1` is the canalized byte interval. The causal graph is `InheritanceEdgeV1` with relationships `DirectMutation`, `Repair`, and `Retry`, a sealed witness, no self-edge, and `max_depth <= 5` in that design text. The non-causal graph is `RetrievedPrecedent`. The design text says reference edges are skipped by taint, attenuation, and the page-rank solver.

`operad_eis_pciv.py` stores `GENOME_FIELD_NAMES` as those eight fields and `BIRTH_CUSTODY` as the six tier names. `InheritanceEdgeV1` requires a digest from `causal_witness_digest` and refuses a self-edge. `RetrievedPrecedent.causal` is false. `attenuation` returns `Fraction(1, 2) ** hop` for a causal edge when the hop is an int from `1` through `10`, and `Fraction(0)` for a retrieved precedent. `split_lineage` separates the two types. `UNMEASURED_CURVATURE` stays fail-closed (`PCIV-DEC-03`). This module does not synthesize curvature.

The Rust genealogy file named by the design text was not opened. The Python types are the reference split in this tree, not a byte match to that Rust file.

## Four-move tower

`experiments/myasi/README.md` (lines 9–13, opened) states four legal moves: discharge a witnessed obstruction, record a witnessed structure, enlarge the glyph inventory by a forced positive cost, or refuse. The same file says the package does not authorize the next demand, and that `authorized` stays false. The S(2) to S(3) glyph bridge stays open in that README. This seat did not re-run the commands named there.

`WolandSwarmMachine.lean` defines `Move` as `discharge`, `build`, `enlarge`, and `refuse`. `demandAfterMove` writes `demandStep` for discharge and build, and keeps the prior demand for enlarge and refuse. `changeIsXrx` on `addXrx` forces the prior demand through `demandAfterChange`. `enlarge` increments `stage`. `HostStep` has one constructor family, indexed by `AuthorityEffect.none`. `no_kernel_host` is the empty match on `AuthorityEffect.kernelCertified`. `passedLocally_does_not_force_joint_or_authorized` states that the local-clear receipt can have the local bit set while the joint bit and `authorized` stay false.

`machine.py` screens `xrx` and `add_xrx` apart from `identify`, `remove_assertion`, `add_term`, and `add_assertion`. The Lean demand step and the Python `s_next` use the same arithmetic expression. They were not executed against each other in this seat.

## Three-state ledger

`experiments/anomalon/WOLAND_CRATE_BOUNDARY_REVIEW.md` (lines 53–56, opened) locks three states. `PreflightRefused` is before the intent write: spend `0`, reservation released. `DispatchedInFlight` / `OutcomeUnknown` is after the intent is persisted: reservation held, no auto-refund. `Settled` records the observed cost after the raw reply is stored.

`BudgetLedger` in `ledger.py` uses integer microusd only. `preflight_refuse` sets spend `0`, releases the quote, and sets `model_calls_delta` to `0`. `mark_outcome_unknown` leaves the hold in place. `refund` raises `OUTCOME_UNKNOWN_NO_REFUND` on that state. `settle` records an integer spend that is not above the reserved integer. `schedule_slots` checks `2 * rounds + 4` for `rounds >= 1`. A row may sit in `Reserved` before one of the three outcomes. That reserved row is not a fourth settled outcome. `max_cost_microusd == 0` disables a positive paid quote. This seat did not call these methods.

## Numbered claims

### WS-01

**Checked:** `non_woland_swarm_design.md` lines 41–55 and 87; `WolandSwarmCore.lean` lines 14–63; `WolandSwarmMachine.lean` lines 1–22 and 102–140. `authorized_by` and `AuthorityEffect` are `None` / `none` on those receipts.

**Not checked:** No `lake` run. No pytest run. No check that every later module copies the Lean `Terms` shape. The machine `Terms` are three integers. The core `Terms` are a `TermId`. Those two shapes were not unified.

**Narrowest claim:** On these opened lines, a `Receipt` in the Lean sources carries `holds_on` or the four bits, and neither source constructs a kernel-certified host step as its ordinary receipt.

**Next test:** A single fixture that builds `coreReceipt` and `localClearReceipt` and checks `authorized_by` is `none` and `authorized` is false. The test file is `PROPOSED_NEW_ARTIFACT`.

### WS-02

**Checked:** Design lines 15–23. `seats.py` lines 1–45 and 512–578. Seal requires both proposal digests. Integrate is not a proposal seat.

**Not checked:** `integrate_view` was not executed. No model was called. Blindness of a live provider transport was not inspected.

**Narrowest claim:** The winning topology is the five named seats, with Construct and Discriminate recorded before seal, and with Integrate excluded from proposal raw-text recording in `seats.py`.

**Next test:** Record two distinct proposal texts, call the Integrate view before seal, then seal, and confirm those raw texts are absent from the view. That test is `PROPOSED_NEW_ARTIFACT`.

### WS-03

**Checked:** Design lines 59–69. Decision register row `RQ-WOL-04`. `LOSS-007` in `LOSING_IDEAS.md` lines 78–87, opened.

**Not checked:** No replay of the three research schedules. No hysteresis interval was evaluated. The Python package has no seven-stage walker.

**Narrowest claim:** The winning perimeter is those seven check stages. It does not identify the 7-act, 8-stage, and 11/12-stage stacks with one another.

**Next test:** One transition table whose stage count is the integer 7, refusing a foreign stage count before any shared scheduler is selected. That table is `PROPOSED_NEW_ARTIFACT`.

### WS-04

**Checked:** `operads/DESIGN.md` lines 53 and 55. `machine.py` lines 32–60 and 248–260. Decision register row `OBS-04`.

**Not checked:** `types.rs` was not opened, so the live motif `CP` was not re-read from Rust. The Python refusal of `CP` was not executed.

**Narrowest claim:** The winning alphabet is the eight letters in the design line. The reference normalizer stores `Lambda` for `Λ` and refuses a string outside that set. `CP` remains an open live-path drift, not a winning letter.

**Next test:** Feed `CP` and `Λ` to `normalize_letter` under `py -3.12` and record the refusal and the `Lambda` result. That test is `PROPOSED_NEW_ARTIFACT`.

### WS-05

**Checked:** Crate review lines 42–46 and 53–56. Operating-system manifest lines 36–40. `woland_port.py` lines 49–137 and 678–825. A `Cargo.toml` name search under `code/rust/` returned no `woland_protocol`, `woland_core`, or `woland_cli` package.

**Not checked:** No `cargo tree`. No child process. `windows.rs` and `posix.rs` were not opened. `W-04`, `OS-DEC-01`, and `OS-DEC-02` stay OPEN.

**Narrowest claim:** The winning seam is a zero-math shell plus an offline refusal. The shell crates are `PROPOSED_NEW_ARTIFACT`. The Python seam that is present returns `RuntimeRefusalV1` and `IsolationUnavailable`, with `authorized_by` None.

**Next test:** After a crate add, `cargo tree` on the shell shows none of the math crate names listed in the review, and `sandbox_result` still returns `IsolationUnavailable`. The crate add is `PROPOSED_NEW_ARTIFACT`.

### WS-06

**Checked:** `operads/DESIGN.md` lines 49–75 and 96–97. `operad_eis_pciv.py` lines 177–213. Decision rows `OP-DEC-01`, `OP-DEC-03`, `OP-DEC-05`, `OP-DEC-06`, `OBS-03`, `OBS-10`.

**Not checked:** No operad crate was opened. `OP-DEC-04` files were not listed. `idempotent_collapse_and_order_split` was not called. Float sites in `skill_garden.rs` were not re-read; they remain `LOSS-024`.

**Narrowest claim:** The winning typing is the three strata in the design section. The reference quotient states adjacent idempotent collapse and order separation on two concrete stages. Open colour and float repairs are not landed by this paper.

**Next test:** Call `idempotent_collapse_and_order_split` and compare the reduced ids to the design rule `A` composed with `A` is `A`. That test is `PROPOSED_NEW_ARTIFACT`.

### WS-07

**Checked:** `eis/DESIGN.md` lines 61–67 and 101–105. `operad_eis_pciv.py` lines 216–336. `LOSS-025` lines 276–285.

**Not checked:** `danger_gate.rs`, `pfp_turn_loop.rs`, and `experiments/pfp/eis/domain/danger_gate.py` were not opened. `evaluate` was not called. `CHAL-12` parity was not run. Hill `1024` was not shown absent from the live path.

**Narrowest claim:** The winning rule is conjunction of the two signals. The reference gate codes Signal 2 alone as `TWO_SIGNAL_COLLAPSE`. The legacy Signal-2-alone lockdown remains `LOSS-025` and an open live-path edit.

**Next test:** One fixture with Signal 2 only, severity `CRITICAL`, expecting `TWO_SIGNAL_COLLAPSE` and `both_signals_path` false; plus a both-signals `HIGH` fixture expecting `QUARANTINED`. That test is `PROPOSED_NEW_ARTIFACT`.

### WS-08

**Checked:** `pciv/DESIGN.md` lines 40–69. `operad_eis_pciv.py` lines 27–44 and 528–621. Decision row `PCIV-DEC-03`.

**Not checked:** `record.rs` and `genealogy.rs` were not opened. No digest was computed. No cycle longer than a self-edge was constructed. Page-rank weight was not computed.

**Narrowest claim:** The winning split is an eight-field genome, a witnessed causal edge, and a non-causal precedent whose reference attenuation in the Python function is `Fraction(0)`. Curvature extracted from an AST stays fail-closed.

**Next test:** Build one `InheritanceEdgeV1` and one `RetrievedPrecedent` at hop `1`, and check the weights `Fraction(1, 2)` and `Fraction(0)`. That test is `PROPOSED_NEW_ARTIFACT`.

### WS-09

**Checked:** `experiments/myasi/README.md` lines 9–19 and 44–46. `WolandSwarmMachine.lean` lines 35–40, 59–100, 170–208, and 331–345. `machine.py` lines 29–33 and 66–70.

**Not checked:** No `lake` run. No call to `myasi.py`. The S(2) to S(3) bridge named in the README was not constructed. Demand equality between Lean `Int` and Python `Fraction` was not executed.

**Narrowest claim:** The winning tower has four moves. Discharge and build write `s - d + b`. Enlarge and refuse keep the prior demand. An `xrx` change keeps the prior demand. `authorized` on the local-clear receipt is false. The host constructor used by `runHost` is `AuthorityEffect.none`.

**Next test:** Run the Lean file under `leanprover/lean4:v4.33.0` with `-DwarningAsError=true`, store `#print axioms` for `no_kernel_host` and `demandStep_eq`, and only then treat that output as a `Receipt`. This seat did not do that.

### WS-10

**Checked:** Crate review lines 53–56. `ledger.py` lines 1–35 and 98–273.

**Not checked:** No scripted quote was applied. No wire send. No provider price. `raw_store.rs` was not opened. Idempotent conflict on `settle` was not executed.

**Narrowest claim:** The winning ledger has three recorded outcomes. Preflight releases spend at `0` and does not increment model calls. `OutcomeUnknown` has no refund method. `Settled` stores an integer spend. Amounts in this module are `int`, not float.

**Next test:** Reserve a positive quote, mark `OutcomeUnknown`, call `refund`, and expect `OUTCOME_UNKNOWN_NO_REFUND`. That test is `PROPOSED_NEW_ARTIFACT`.

### WS-11

**Checked:** Module headers of `checkers.py`, `fold.py`, `woland_port.py`, and `operad_eis_pciv.py`, plus `WolandSwarmCore.lean` lines 69–106, 141–149, and 489–508. `fold.py` lists `price`, `rank`, and `grade` among exact fields.

**Not checked:** No function in those modules was executed. `coordinate_sum_collision` and `lggr_defect_neg_one` were read as statements, not compiled. `QR06` through `QR10` were not given inputs.

**Narrowest claim:** The reference checkers and the canonical fold refuse float on the channels they name, and the Lean file states a coordinate-sum collision and a defect value `-1` for inputs `0`, `1`, `1`. Those statements are source text until a toolchain `Receipt` exists.

**Next test:** The missing `experiments/woland_swarm/code/tests/` suite, then `py -3.12 -m pytest` with an explicit basetemp that is deleted afterward. Do not record a pass from this paper.

### WS-12

**Checked:** `LOSING_IDEAS.md` lines 1–10 and the `LOSS-001` through `LOSS-043` headings. Decision-register OPEN rows named in this paper: `W-04`, `OP-DEC-04`, `WOL-DEC-01`, `COG-DEC-02`, `OS-DEC-01`, `OS-DEC-02`, `DX1`, `RQ-WOL-04`, `OBS-03`, `OBS-04`, `OBS-06`, `OBS-07`, `OBS-10`, `OBS-11`, `CHAL-12`, and Wave 1 manifest drift.

**Not checked:** The 43 losing rows were not all re-opened in this seat. `LOSS-001` through `LOSS-006` and `LOSS-025` were read. The other rows were identified by heading only.

**Narrowest claim:** Layer B float grades, auto-promotion labels, the unmerged schedulers, the Signal-2-alone lockdown, and the other `LOSS-*` rows are outside the winning stack. Their register is `experiments/woland_swarm/LOSING_IDEAS.md`.

**Next test:** A claim-ledger pass that rejects any later sentence which treats a `LOSS-*` row as a winning component. `experiments/woland_swarm/paper_claim_ledger.md` is `PROPOSED_NEW_ARTIFACT` for this seat. This paper is not allowed to create it.

## Claim boundary

1. **What this supports:** A source-backed description of the winning `woland_swarm` stack: Terms, the five-seat blind topology, the seven-stage perimeter, the eight-letter tape, the thin executable seam, three-stratum operads, the two-signal gate, the two-graph genome split, the four-move tower, and the three-state ledger, with `WS-01` through `WS-12`.
2. **What this does not support:** That `lake` or pytest has run, that the proposed shell crates exist, that OPEN register rows are repaired, that the reference Python matches unopened Rust files, or that `authorized_by` is anything but None.
3. **Narrowest defensible claim:** On the inspection `Terms` above, the winning design is that stack, the losing rows stay in `LOSING_IDEAS.md`, and the only executable seam present in this tree is the offline Python refusal path.
4. **Next test needed:** The per-claim next tests, then a toolchain run whose output is stored as a separate `Receipt` with `AuthorityEffect: None`. This paper is not that `Receipt`.
