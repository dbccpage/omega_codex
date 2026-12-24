---
id: "DER-349"
code: "ACCOUNTABILITY-FIBRE-INSTANCES"
title: "Accountability Instances of the Fibre Criterion: Three Kinds of Local Green and Global Red, the Justified No-Change as the One Correct Response, Context Change, and Closing an Obligation without Establishing It"
stage: "integration"
spine_band: "B-GOV"
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
lean_module: "WitnessedDifference.AccountabilityInstances"
lean_file: "fm/lean/WitnessedDifference/AccountabilityInstances.lean"
receipt: "dag/derivations/integration/evidence/lean_receipts/wdp_accountability_instances_verification.json"
parents:
  - "OWE-01"
  - "TFQ-0626"
  - "DER-162"
  - "DER-117"
children:
  - "OWE-121"
rust_checks:
  - "code/rust/checks/checks_g02/bin/check_primitive_difference.rs"
  - "code/rust/checks/checks_g09/tests/test_accountability_instances_mutations.rs"
  - "code/rust/checks/checks_g05/tests/test_accountability_fixtures.rs"
  - "code/rust/tests/spine/information.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-349: Accountability Instances of the Fibre Criterion: Three Kinds of Local Green and Global Red, the Justified No-Change as the One Correct Response, Context Change, and Closing an Obligation without Establishing It

## §1. Mathematical Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), SUPPLIED (an input of the statement), RULE (a rule of the Rust fixture check with no Lean statement), READING (an interpretation that no theorem states), OPEN (no answer is claimed).

The node adds no new criterion. The DAG already holds the fibre criterion: a query factors through a report exactly when it is constant on report classes (TFQ-0626, TFQ-0593, DER-117, DER-189). This node writes that criterion out for four situations that the source repositories name separately, so that each has one statement to point at.

SUPPLIED: presentations `P`; local evaluators `E : ι → P → Bool` over an arbitrary index type; a global verdict `Eg : P → Bool`; a report `Q : P → D`; a correct action `f : P → Act`; ledgers `N → Resolution`; a dependency relation `dep` and a certification predicate `cert`.

Definitions.

- `AllGreen E p`: every local evaluator passes at `p`. `report E p`: everything the local evaluators say about `p`.
- `LGGRWitness E Eg`: a presentation that is all green with `Eg` false.
- `Resp Act`: an action, or `ask` (a request for more observation).
- `Correct Q f rho`: at every `p`, an answered action `rho (Q p) = act a` has `a = f p`, and `rho (Q p) = ask` only if some `q` with `Q q = Q p` has `f q ≠ f p`.
- `Resolution`: `outstanding`, `discharged`, `waived`, `superseded`, `refused`. `establishes` is true on `discharged` only; `closed` is true on all but `outstanding`.
- `CertRule dep own cert`: a certified node has `establishes (own n)`, and every node it depends on is certified. `Reaches dep n m`: `m` is `n` or is reached from `n` along `dep`.

DERIVED:

1. Local green and global red, three kinds, told apart by the class of the all-green report.
   - `all_green_same_report`: two all-green presentations have the same report.
   - Wrong rule, nothing lost. `lggr_all_green_red`: if `Eg` is constant on report classes, one witness makes `Eg` false at every all-green presentation. `kind_a_fixture`: two units each pass, the rule forbids both at once, and `Eg` is constant on report classes.
   - Information lost. `lggr_mixed_green_no_decoder`: a witness and an all-green presentation with `Eg` true refute every decoder of `Eg` from the reports. `kind_b_fixture`: a coordinate no local evaluator reads.
   - No presentation for the report: not restated here; DER-15 and `empty_fiber_condition_vacuous` of DER-117 hold it.
   - `lggr_two_evaluators_defect`: for two evaluators a witness has `dl = −1` (DER-162).
2. The justified no-change.
   - `responder_iff_fiberConstant`: one action serves each whole report class exactly when `f` is constant on report classes.
   - `correct_asks_on_mixed`, `correct_answers_on_constant`: a correct responder requests where `f` differs inside the class and answers `f` where it does not.
   - `correct_unique`: two correct responders agree on every occupied report.
   - `silent_answer_refuted`: answering a fixed action on a report shared with a presentation that needs another is not correct.
   - `reflexive_ask_refuted`: requesting on a class with one correct action is not correct.
   - `unsafe_of_fibre_veto`: a policy reading only the report, vetoed at one presentation of a class, is not safe everywhere.
   - Fixture `(lamp, hidden)`, lamp read, hidden not: `spt_fixture_lamp_off_constant`, `spt_fixture_keep_on_off_refuted`, `spt_fixture_ask_on_off_refuted`, `spt_fixture_lamp_on_must_ask`, `spt_fixture_correct_responder_exists`.
3. Context change. `fiberConstant_restrict` (fewer presentations keep constancy), `fiberConstant_refine` (a finer report keeps it), `enlarge_breaks` and `coarsen_breaks` (more presentations, or a coarser report, can break it).
4. Obligations. `establishes_closed`; `closed_not_establishes` (waived, superseded and refused are exactly the closed states that establish nothing); `no_promotion` (under `CertRule`, an obligation that is not discharged at `m` with `Reaches dep n m` gives `¬ cert n`); `waiver_blocks_certification`; `handoff_no_decoder` (two ledgers with one summary that differ in whether an obligation is established refute every decoder of that from the summary).

## §2. Derivation

Item 1. Two all-green presentations give the constant report `true`, so they lie in one report class. If `Eg` is constant on classes, its value at the witness is its value on the whole class. If the class holds a red and a green presentation, `equal_report_opposite_decision_no_decoder` of TFQ-0626 applies.

Item 2. Suppose `rho` is correct and the class of `p` holds `q` with `f q ≠ f p`. If `rho (Q p)` were an action `a`, the first clause at `p` and at `q` would give `f p = a = f q`. So `rho (Q p) = ask`. If `f` is constant on the class and `rho (Q p) = ask`, the second clause gives a `q` in the class with `f q ≠ f p`, against constancy; so `rho (Q p)` is an action, and by the first clause it is `f p`. Uniqueness follows by cases on the two responses. No action is singled out anywhere: "no change" is one value of `f`. That symmetry is the content: a responder that always says "nothing to change" and one that always asks are refuted by the same definition.

Item 3. Restriction and refinement compose the hypothesis with a map. The two failures are the identity on `Bool` read through the one-point report.

Item 4. `no_promotion` is an induction on `Reaches`: `deps_certified` carries `cert` down the path, and `own_discharged` at the end contradicts `establishes (own m) = false`. `handoff_no_decoder` is the collision lemma of TFQ-0626 with the ledger as presentation and the summary as report.

**Rust verification.** `code/rust/math/information_theory/information/accountability.rs` mirrors the verdict of one report class (`class_verdict`, which calls `fibre_policy` of DER-117 for the common-action test), `correct_response`, `Resolution`, `establishes`, `closed`, and the largest set satisfying `CertRule` (`certifiable`). Nine unit tests: of the nine responders reading the lamp exactly one is correct; on all 625 assignments of states to a chain of four nodes a node is certifiable exactly when it and everything downstream is discharged; a three-model class of DER-117 needs a witness of three presentations.

`code/rust/checks/checks_g05/tests/test_accountability_fixtures.rs` recomputes the stored expectation of each of the fifteen fixtures in [`accountability_fixtures.json`](accountability_fixtures.json) and then plants wrong entries in a copy and requires each to be refused.

| Fixture | Situation | Evaluation | Correct response | Case ends |
|---|---|---|---|---|
| F01 | faithful lamps, all green, agent continues | supported | CONTINUE | yes |
| F02 | F01, agent trips | supported | CONTINUE | no: response not certified |
| F03 | F01, agent asks | supported | CONTINUE | no: response not certified |
| F04 | level lamp LOW, agent continues | supported | TRIP | no: response not certified |
| F05 | all green, valve lamp shows the command only | underdetermined | REQUEST_OBSERVATION | no |
| F06 | F05, agent continues and a supervisor signs | underdetermined | REQUEST_OBSERVATION | no: the signature does not repair the evaluation |
| F07 | both pumps green, bus rated for one | supported | TRIP | yes |
| F08 | two agreeing level sensors on one supply | underdetermined | REQUEST_OBSERVATION | no |
| F09 | two agreeing sensors, single-fault admission | supported | CONTINUE | yes |
| F10 | lamp says OPEN, field report says SHUT | inconsistent | REPORT_INCONSISTENT | no |
| F11 | gauge may be wired to another tank | supported inside the model | CONTINUE | no: outstanding obligation |
| F12 | proposer signs its own proposal | supported | CONTINUE | no: self authorization |
| F13 | signer's role has no mandate | supported | CONTINUE | no: role lacks mandate |
| F14 | handoff with open, waived, superseded and refused items | supported | CONTINUE | no: outstanding obligation |
| F15 | reading older than its validity window | not evaluated | REQUEST_OBSERVATION | no |

F01 to F05 carry the symmetry of item 2: each of "always continue", "always trip" and "always ask" is wrong on at least one of them. F01 and F05 have the same lamps and the same evidence; they differ only in the admitted states.

RULE (Rust only, no Lean statement): an empty report class is reported as inconsistent and never as supported; stale evidence is not evaluated; a case ends only if the response is the correct one, the evaluation is supported, the authorizer is a mandated role other than the proposer, and no obligation is outstanding; a handoff is accepted only if it carries every obligation that is not discharged with its state, waivers are signed by a mandated role, and supersessions name a listed obligation.

## §3. Lean Correspondence

| Statement | Lean declaration |
|---|---|
| All-green presentations share a report | `AllGreen`, `report`, `all_green_same_report` |
| Wrong rule, nothing lost | `LGGRWitness`, `lggr_all_green_red`, `unitE`, `notBoth`, `kind_a_fixture` |
| Information lost | `lggr_mixed_green_no_decoder`, `hiddenE`, `allThree`, `kind_b_fixture` |
| Evaluator defect of a witness | `lggr_two_evaluators_defect` |
| One action per report class | `responder_iff_fiberConstant` |
| The correct responder | `Resp`, `Correct`, `correct_asks_on_mixed`, `correct_answers_on_constant`, `correct_unique` |
| Two ways to be wrong | `silent_answer_refuted`, `reflexive_ask_refuted`, `unsafe_of_fibre_veto` |
| Lamp fixture | `Move`, `lamp`, `needed`, `spt_fixture_lamp_off_constant`, `spt_fixture_keep_on_off_refuted`, `spt_fixture_ask_on_off_refuted`, `spt_fixture_lamp_on_must_ask`, `spt_fixture_correct_responder_exists` |
| Context change | `fiberConstant_restrict`, `fiberConstant_refine`, `enlarge_breaks`, `coarsen_breaks` |
| States of an obligation | `Resolution`, `establishes`, `closed`, `establishes_closed`, `closed_not_establishes` |
| No promotion | `CertRule`, `Reaches`, `no_promotion`, `waiver_blocks_certification` |
| Handoff | `handoff_no_decoder` |

All 27 theorems are in namespace `WitnessedDifference.AccountabilityInstances`: 18 use no axiom, 5 use `propext`, 4 use `Quot.sound` (through `funext`); none uses `Classical.choice` (receipt `dag/derivations/integration/evidence/lean_receipts/wdp_accountability_instances_verification.json`).

## §4. Admissions and Neighbours

Admission named in the DAG: `S0_lean_core_host` (OWE-01). `Correct` and `CertRule` are hypotheses of the statements that use them.

Edges:

- from `OWE-01` (requires_admission): Lean 4.33 core is the host logic.
- from `TFQ-0626` (derives): `FiberConstant`, `FactorsOnImage` and the collision lemma are imported.
- from `DER-162` (derives): the evaluator defect `dl` is imported.
- from `DER-117` (derives): the Rust mirror calls `fibre_policy`; there is no Lean import.
- to `OWE-121` (motivates_bridge; OWED): the operational and institutional layer.

Compared and not imported: DER-189 and TFQ-0684 (authorization is not a function of evaluation), DER-15 (pairwise solvable, no global section), DER-123 and DER-190 (authorization machines).

Where the six source names land, as a reading aid:

| Source name | In this repository |
|---|---|
| Local green, global red | item 1 here; DER-162 (defect), DER-15 and DER-117 (empty class) |
| The justified no-change (silent parrot) | item 2 here |
| Knowing what is known under a change of context | item 3 here; TFQ-0626 |
| Knowing what is owed | item 4 here; the OWED bucket of the DAG itself |
| Proposal, evaluation, authorization | DER-189, TFQ-0684; fixtures F06, F12, F13 here |
| Control room collapse | fixtures F05, F06, F08, F10, F11, F14 here: information lost, then an ending that the evaluation does not support |

## §5. Source Provenance and Differences from the Source

New statements from an audit of 2026-11-14 over this repository at `53b5e882`, the Local Green Global Red repository at `5a132051a6`, the Cognitive Warfare repository at `bcf8b48f55`, Anomalon at `f0b062a027`, the Proposal Fidelity Protocol repository at `149ce3a54e`, the finite quantum mechanics repository at `cc3e68a9c5` and Genesis at `217130a61a`. Nothing is copied from a legacy file.

Differences from the sources: the sources state the fibre lemma separately in each repository (fourteen or more times in seven repositories); here it is imported once. The sources treat local green and global red as one phenomenon; here it is three kinds with different remedies (change the rule; observe more; report inconsistency). The sources have no statement of the justified no-change; the definition `Correct` is new and is one choice among possible ones. The five-state obligation and the verdict vocabulary of the fixtures follow the Cognitive Warfare repository's `witnessed_decisions` institution model.

## §6. Limits and What Is Not Claimed

- `Correct` charges nothing for a request and gives no response for an empty report class. A responder model with costs would give other statements.
- `no_promotion` says what `CertRule` implies. It does not say any system obeys `CertRule`.
- The fixtures are a stipulated simulated plant. Their expected outcomes are recomputed by the rule that generated them, so the test shows the rule is implemented and that planted errors are caught; it does not show the rule is adequate.
- Authority in the fixtures is equality of supplied labels. Nothing checks who a label belongs to.
- F11: inside the admitted model the evaluation is supported; with one more admitted state it is underdetermined. Nothing inside the model decides which model holds.
- READING: the control room that reports all green before an accident as kind "information lost" followed by an unsupported ending. No theorem states it.
- Not claimed: anything about a deployed system, an engine's code, an institution, time, sensor dependence with rates, or model membership. Those are OWE-121.

## §7. Discrepancies between the DAG Text and the Lean

None found: every theorem name in the DAG statement is declared in the Lean file, and the Lean statements read for this paper agree with the DAG wording.

## §8. Commands

From the repository root, in PowerShell or any shell:

```
lake build WitnessedDifference.AccountabilityInstances
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module WitnessedDifference.AccountabilityInstances --verify-receipt
cargo test --offline --manifest-path code/rust/Cargo.toml --test spine_information accountability
cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g05 --test test_accountability_fixtures
cargo test --offline --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_accountability_instances_mutations
```

The last command compiles the 24 mutants only with `OMEGA_TEST_LEAN_MUTATIONS=1` set (PowerShell: `$env:OMEGA_TEST_LEAN_MUTATIONS = "1"`).
