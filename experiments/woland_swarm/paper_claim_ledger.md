# woland_swarm paper claim ledger

**AuthorityEffect:** None.
**authorized_by:** None.

**Terms:** This ledger `holds_on` the files opened in this seat: `experiments/woland_swarm/paper.md`, `experiments/woland_swarm/lean4/WolandSwarmCore.lean`, `experiments/woland_swarm/lean4/WolandSwarmMachine.lean`, `experiments/woland_swarm/code/tests/test_woland_swarm.py`, `experiments/woland_swarm/code/tests/test_adversarial_bypasses.py`, and `experiments/woland_swarm/verification_receipt.json`. A search of `experiments/anomalon/MASTER_FILE_LIST.tsv` for `experiments/woland_swarm/` returned no row. This ledger `supplies_terms` one row per numbered paper claim `WS-01` through `WS-12`. Each row names one theorem and one test function opened in this seat, or records that no such theorem or test was opened. A `Receipt` for the toolchain is the opened verification file: `lean_ok` true, `pytest_ok` true, Lean exit `0`, pytest exit `0`, `28` passed. That `Receipt` does not by itself close a row whose paper sentence is wider than the named pair. No row below is marked checked.

`paper.md` was not edited. Wider sentences stay in the paper. The narrowed reading is the `supplies_terms` line of the row, and the row status stays `OPEN`.

## WS-01

- **status:** OPEN
- **paper sentence:** `experiments/woland_swarm/paper.md` line 160.
- **theorem:** `WolandSwarmMachine.passedLocally_does_not_force_joint_or_authorized` at `experiments/woland_swarm/lean4/WolandSwarmMachine.lean` lines 136–140. Receipt print: does not depend on any axioms.
- **test:** `test_passed_locally_does_not_set_authorized` at `experiments/woland_swarm/code/tests/test_adversarial_bypasses.py` lines 403–408.
- **holds_on:** the theorem statement and the test function above, plus `WolandSwarmCore.lean` lines 14–63 and `WolandSwarmMachine.lean` lines 26–29 and 336–341, which were opened and are not the named pair.
- **supplies_terms:** The theorem states `localClearReceipt.passedLocally = true`, `holdsJointly = false`, and `authorized = false`. The test states that `local_clear_receipt()` returns `passedLocally` True, `authorized` False, and `authorized_by` None. The test does not assert `holdsJointly`.
- **downgrade:** Line 160 also says a `Receipt` carries `holds_on` or the four bits, and that neither Lean source constructs a kernel-certified host step as its ordinary receipt. `core_receipt_on_terms` (Core lines 59–63) and `no_kernel_host` (Machine lines 340–341) are separate opened theorems. Core `AuthorityEffect` has only `none` (lines 14–16). Machine `AuthorityEffect` has `none` and `kernelCertified` (lines 26–29). The named pair does not cover that split. Lines 158 and 162 say no `lake` run, no pytest run, and that the test file is `PROPOSED_NEW_ARTIFACT`. Those sentences exceed the opened tests and the `Receipt`.

## WS-02

- **status:** OPEN
- **paper sentence:** `experiments/woland_swarm/paper.md` line 170.
- **theorem:** none opened. No theorem in either Lean file states the five seat names.
- **test:** `test_five_seat_blind_seal_hides_raw_text` at `experiments/woland_swarm/code/tests/test_woland_swarm.py` lines 348–404.
- **holds_on:** that test function.
- **supplies_terms:** The test states `integrate_view` before seal raises `INTEGRATE_BEFORE_SEAL`, `open_context("Check")` before seal raises `SEAT_BEFORE_SEAL`, and `seal` after only Construct raises `SEAL_BEFORE_BOTH_OUTCOMES`. After both proposal texts, the sealed view string omits those raw texts. `record_critique` of the construct raw text raises `RAW_TEXT_TO_INTEGRATE`. `authorized_by` on the stop result is None.
- **downgrade:** Line 170 calls this the winning topology and says Integrate is excluded from proposal raw-text recording. The test does not assert a five-name tuple, and no opened theorem states the seats. Design-file lines cited in the paper were not opened in this seat.

## WS-03

- **status:** OPEN
- **paper sentence:** `experiments/woland_swarm/paper.md` line 180.
- **theorem:** none opened. No theorem in either Lean file states seven stage names.
- **test:** none opened. Neither test file defines a function that walks Intake, Local declarations, Proposed change, Independent check, Guard review, Continuation, and Close.
- **holds_on:** the two test files and both Lean files, searched for those stage names and not found as a theorem or test.
- **supplies_terms:** No pair was opened for this sentence.
- **downgrade:** Line 180 identifies the seven check stages and says they do not identify the 7-act, 8-stage, and 11/12-stage stacks with one another. That sentence has no opened theorem and no opened test. Line 182 calls the transition table `PROPOSED_NEW_ARTIFACT`. That part matches the absence of a test function. The positive identification in line 180 stays `OPEN`.

## WS-04

- **status:** OPEN
- **paper sentence:** `experiments/woland_swarm/paper.md` line 190.
- **theorem:** none opened. `move_four` (Machine lines 180–186) states four tower moves, not the eight-letter tape.
- **test:** `test_eight_letter_tape_reaches_terminal_t` at `experiments/woland_swarm/code/tests/test_woland_swarm.py` lines 211–299.
- **holds_on:** that test function.
- **supplies_terms:** The test states `CLOSED_TAPE` has length 8 and equals the set `E`, `R`, `C`, `I`, `Lambda`, `D`, `M`, `T`; `normalize_letter("Λ")` and `normalize_letter("Lambda")` return `Lambda`; `normalize_letter("CP")` raises `closed_alphabet`; a full letter walk ends with `terminal` True and `authorized_by` None.
- **downgrade:** Line 190 also says the winning alphabet is the design line, that the normalizer refuses a string outside the set, and that `CP` remains an open live-path drift. The test refuses the string `CP`. It does not quantify over every other string, and it does not read a Rust motif. No opened theorem states the eight letters.

## WS-05

- **status:** OPEN
- **paper sentence:** `experiments/woland_swarm/paper.md` line 200.
- **theorem:** none opened for `IsolationUnavailable` or `RuntimeRefusalV1`. `host_effect_is_none` (Machine lines 336–338) and `runHost_effect` (lines 343–344) state that a `HostStep` index is `AuthorityEffect.none`. Receipt print: neither depends on any axioms. They do not state the Python seam.
- **test:** `test_sandbox_returns_isolation_unavailable` at `experiments/woland_swarm/code/tests/test_woland_swarm.py` lines 995–1021.
- **holds_on:** that test function.
- **supplies_terms:** The test states `sandbox_result()` has outcome `IsolationUnavailable`, code `ISOLATION_UNAVAILABLE`, `command_executed` False, `isolation_applied` False, `authority_effect` `None`, and `authorized_by` None. `offline_seam(max_cost_microusd=5)` returns code `ISOLATION_UNAVAILABLE` at `PRE_DISPATCH_REFUSED` with `is_budget_chargeable` False and `authorized_by` None.
- **downgrade:** Line 200 adds a zero-math shell, shell crates as `PROPOSED_NEW_ARTIFACT`, and a `Cargo.toml` name search. Those clauses were not the named test, and the HostStep theorems are a different object. The crate paths cited in the paper were not opened in this seat.

## WS-06

- **status:** OPEN
- **paper sentence:** `experiments/woland_swarm/paper.md` line 210.
- **theorem:** none opened for three typing strata or `OperationalWorkflowQuotient`. `quotient_factorization_iff` (Core lines 69–83) states report-fiber constancy for `Quot`. Receipt print: depends on `Quot.sound`. It is not the workflow-stage quotient.
- **test:** `test_two_signal_collapse_does_not_take_both_signals_path` at `experiments/woland_swarm/code/tests/test_woland_swarm.py` lines 582–614. The function calls `run_operad_controls` and asserts `controls[0].authority_effect is None`. It does not assert collapsed ids in the test body.
- **holds_on:** that test function. `run_declared_controls` at `experiments/woland_swarm/code/woland_swarm/operad_eis_pciv.py` lines 623–720 was opened because the test calls it. On mismatch it raises `OPERAD_EIS_PCIV_CONTROL_MISMATCH`. One check there is `collapsed_ids` equal to `("A",)` and unequal forward and reverse payloads.
- **supplies_terms:** The test assertion opened in the test file is `authority_effect is None` on `controls[0]`. The callee check that was opened requires the quotient receipt to be accepted, with `authority_effect` None, collapsed id `A`, and distinct order payloads.
- **downgrade:** Line 210 says the winning typing is the three strata in the design section, and that open colour and float repairs are not landed. No opened theorem states the strata. The design section was not opened in this seat. The test body does not state the collapse.

## WS-07

- **status:** OPEN
- **paper sentence:** `experiments/woland_swarm/paper.md` line 220.
- **theorem:** none opened. Neither Lean file states `TwoSignalDangerGate` or `TWO_SIGNAL_COLLAPSE`.
- **test:** `test_two_signal_collapse_does_not_take_both_signals_path` at `experiments/woland_swarm/code/tests/test_woland_swarm.py` lines 582–614. Related opened test: `test_signal_two_alone_is_not_defensive_lockdown` at `experiments/woland_swarm/code/tests/test_adversarial_bypasses.py` lines 337–361.
- **holds_on:** those two test functions.
- **supplies_terms:** For signal pair `(False, True)` and severity `CRITICAL`, the first test states code and decision `TWO_SIGNAL_COLLAPSE`, `both_signals_path` False, and `authorized_by` None. For `(True, True)`, severity `HIGH`, observer `HOST`, it states `QUARANTINED` and `both_signals_path` True. For `(True, True)`, severity `LOW`, observer `HOST`, it states decision `DEFENSIVE_LOCKDOWN` on the both-signals path. The second test states that signal 2 alone, including severity `CRITICAL`, has decision not equal to `DEFENSIVE_LOCKDOWN`.
- **downgrade:** Line 220 also says the legacy Signal-2-alone lockdown remains `LOSS-025` and an open live-path edit. `LOSING_IDEAS.md` was not opened in this seat. No theorem was opened for the gate. The both-signals token `DEFENSIVE_LOCKDOWN` in the first test is not a Signal-2-alone result.

## WS-08

- **status:** OPEN
- **paper sentence:** `experiments/woland_swarm/paper.md` line 230.
- **theorem:** none opened. Neither Lean file states `PromptGenomeV1`, `InheritanceEdgeV1`, or `RetrievedPrecedent`.
- **test:** `test_genome_has_eight_fields_and_protected_span_refuses_overlap` at `experiments/woland_swarm/code/tests/test_woland_swarm.py` lines 662–691.
- **holds_on:** that test function. A search of `operad_eis_pciv.py` for `UNMEASURED_CURVATURE` returned no match.
- **supplies_terms:** The test states a `PromptGenomeV1` with 8 fields, first field name `prompt_id`, `authority_effect` None, `generation` 0, `birth_custody` `Wild`, and an id prefix `genome_` plus 64 hex characters. A mutation outside the span bytes `0` through `4` returns `abcdXY`. An overlap raises `PROTECTED_SPAN_MUTATION_REFUSED`.
- **downgrade:** Line 230 also requires a witnessed causal edge, reference attenuation `Fraction(0)` for a retrieved precedent, and fail-closed curvature. The named test does not call those operations. `run_declared_controls` (opened at lines 679–716) checks hop `2` weights `Fraction(1, 4)` and `Fraction(0)`, which is not the paper's hop-`1` pair `Fraction(1, 2)` and `Fraction(0)`, and it does not name curvature.

## WS-09

- **status:** OPEN
- **paper sentence:** `experiments/woland_swarm/paper.md` line 240.
- **theorem:** `WolandSwarmMachine.demandStep_eq` at `experiments/woland_swarm/lean4/WolandSwarmMachine.lean` line 62. Receipt print: does not depend on any axioms.
- **test:** `test_demand_step_uses_s_minus_d_plus_b` at `experiments/woland_swarm/code/tests/test_woland_swarm.py` lines 148–188.
- **holds_on:** that theorem and that test. Also opened, and not sufficient to close line 240: `move_four` (lines 180–186), `discharge_writes_demand` (lines 227–231), `build_writes_demand` (lines 221–225), `enlarge_advances_stage` (lines 215–219), `refuse_keeps_state` (lines 210–213), `xrx_respond_keeps` (lines 233–236), `xrx_concrete_split` (lines 97–100), `runHost_effect` (lines 343–344), and `test_xrx_change_is_refused` (test lines 190–208).
- **supplies_terms:** The theorem states `demandStep s d b = s - d + b` on `Int`. The test states `s_next(5, 2, 1)` is `int` `4`, and `s_next(Fraction(5, 2), Fraction(1, 2), Fraction(1, 2))` is `Fraction` `5/2`.
- **downgrade:** Line 240 adds four moves, discharge and build as the writers, enlarge and refuse as the keepers, an `xrx` keep, `authorized` false on the local-clear receipt, and `runHost` indexed by `AuthorityEffect.none`. Line 142 matches `passedLocally_does_not_force_joint_or_authorized` and is narrower than line 240. `test_xrx_change_is_refused` states that `screen_change("xrx")` and `screen_change("add_xrx")` raise code `xrx`. It does not state that demand stays at the prior integer. The Lean `Int` step and the Python `Fraction` step were not one comparison in the opened test.

## WS-10

- **status:** OPEN
- **paper sentence:** `experiments/woland_swarm/paper.md` line 250.
- **theorem:** none opened. Neither Lean file states `BudgetLedger`, `PreflightRefused`, `OutcomeUnknown`, or `Settled`.
- **test:** `test_three_state_ledger_refuses_outcome_unknown_refund` at `experiments/woland_swarm/code/tests/test_woland_swarm.py` lines 459–539. Related opened test: `test_outcome_unknown_does_not_refund` at `experiments/woland_swarm/code/tests/test_adversarial_bypasses.py` lines 304–335.
- **holds_on:** those two test functions.
- **supplies_terms:** The first test states `schedule_slots(1)` slots `6`, equal to `2 * rounds + 4`. A ledger with `max_cost_microusd` `0` reserves into `PreflightRefused` with `spent_microusd` `0`, `model_calls_delta` `0`, and `model_calls` `0`. After `mark_outcome_unknown`, `refund` raises `OUTCOME_UNKNOWN_NO_REFUND` and the hold stays `30`. `settle` of `12` records state `Settled`, `spent_microusd` `12`, and `released_microusd` `18`. `preflight_refuse` then shows `spent_microusd` `0` and `model_calls` `0`. `authorized_by` on the refused quote is None. Amounts in these asserts are `int`.
- **downgrade:** Line 250 says `OutcomeUnknown` has no refund method. The opened tests call `refund` and record the refusal code. That is a present method that refuses, not an absent method. No opened theorem states the three states. The same test also records a `Reserved` row before the three outcome states. Line 150 of the paper already separates that row from a fourth settled outcome. Line 250 does not.

## WS-11

- **status:** OPEN
- **paper sentence:** `experiments/woland_swarm/paper.md` line 260.
- **theorem:** `WolandSwarmCore.coordinate_sum_collision` at `experiments/woland_swarm/lean4/WolandSwarmCore.lean` lines 98–101. Receipt print: does not depend on any axioms. The same sentence also needs `lggr_defect_neg_one` (Core lines 507–509), which the receipt print says does not depend on any axioms. One row names the collision theorem. The defect theorem was opened and is not the same statement.
- **test:** `test_float_values_are_refused_on_canonical_paths` at `experiments/woland_swarm/code/tests/test_woland_swarm.py` lines 760–794. Related opened test: `test_float_inside_a_canonical_term_is_refused` at `experiments/woland_swarm/code/tests/test_adversarial_bypasses.py` lines 192–216.
- **holds_on:** the collision theorem and the two float tests. No opened test asserts `coordSum (0, 0) = coordSum (1, -1)` or `globalMinusLocal 0 1 1 = -1`.
- **supplies_terms:** The collision theorem states `coordSum (0, 0) = coordSum (1, -1)` and `vectorZero (0, 0) ≠ vectorZero (1, -1)`. The defect theorem states `localProduct 1 1 = 1` and `globalMinusLocal 0 1 1 = -1`. The float tests state refusal codes `float_refused` and `CANONICAL_FLOAT_REFUSED` for float, NaN, and Inf on the channels those functions call, and `authorized_by` None on the offline refusal. They do not state the collision or the defect value.
- **downgrade:** Line 260 joins the float refusals with both Lean statements, then says those statements are source text until a toolchain `Receipt` exists. The opened `Receipt` already has `lean_ok` true and `pytest_ok` true. Pytest does not supply the collision or the defect integers. Lean does not supply the float refusals. The sentence is wider than either half.

## WS-12

- **status:** OPEN
- **paper sentence:** `experiments/woland_swarm/paper.md` line 270.
- **theorem:** none opened. Neither Lean file states a `LOSS-*` row.
- **test:** none opened. Neither test file rejects a `LOSS-*` row as a winning component.
- **holds_on:** the two Lean files and the two test files. `LOSING_IDEAS.md` was not opened in this seat.
- **supplies_terms:** No pair was opened for line 270.
- **downgrade:** Line 270 places Layer B float grades, auto-promotion labels, unmerged schedulers, the Signal-2-alone lockdown, and the other `LOSS-*` rows outside the winning stack. That sentence was not paired with an opened theorem or test. Line 272 calls this ledger `PROPOSED_NEW_ARTIFACT`. This file is the ledger, so that absence sentence exceeds this artifact. The loss register itself was not re-read here.

## Claim boundary notes

Line 277 says the paper does not support that `lake` or pytest has run. The opened `Receipt` records both exit codes as `0`, `lean_ok` true, and `pytest_ok` true. That non-support sentence exceeds the `Receipt`. The paper file is still not that `Receipt`.

Line 44 says `experiments/woland_swarm/code/tests/` is not in the tree and that a pytest module is `PROPOSED_NEW_ARTIFACT`. Both test files were opened.

Line 24 says hashes, prices, ranks, and grades on the reference modules use `int` or `fractions.Fraction`, and that float, NaN, and Inf are refused on those channels. The float tests above cover the channels they call. No opened theorem states that refusal. The sentence stays outside a checked row.
