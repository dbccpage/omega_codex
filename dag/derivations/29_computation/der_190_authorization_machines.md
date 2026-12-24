---
id: "DER-190"
code: "COMP-AUTHORIZATION-MACHINES"
title: "Authorization Machines: Direct Machine Halt, Token Code Round Trip, Tape-Control Reports and Replay Binding"
stage: "07_computation"
status: "DERIVED"
status_detail: "LEAN4_AND_PYTHON_VERIFIED"
placeholder: "C07M"
lean_module: "Computation.AuthorizationMachines"
lean_file: "../../../fm/lean/Math/Computation/AuthorizationMachines.lean"
receipt: "dag/derivations/29_computation/evidence/lean_receipts/computation_authorization_machines_verification.json"
parents:
  - "OWE-01"
  - "DER-189"
  - "DER-187"
children:
python_checks:
  - "scripts/check_primitive_difference.py"
  - "tests/test_authorization_machines_mutations.py"
claim_hygiene: "STRICT_COMPLIANT"
---

# DER-190: Authorization Machines: Direct Machine Halt, Token Code Round Trip, Tape-Control Reports and Replay Binding

## §1. Mathematical Statement

**Claim label: DERIVED.** Labels used in this paper: DERIVED (a Lean statement checked in core Lean 4.33 under propext and Quot.sound, in the stated model), CONDITIONAL (checked, with a premise that is an owed node), IMPORTED (a literature result that is cited and not carried), OPEN (no answer is claimed), READING (an interpretation with no theorem).

In ../../../fm/lean/Math/Computation/AuthorizationMachines.lean (core-only reconstruction of TFQM@fdf9bbd6e793378f2fb11b0fc715c0a7fa3e1b4d:fm/lean/Authorization/AuthIncompleteness/DirectTM.lean, TokenCode.lean, TapeControl.lean, TapeTransition.lean, Replay.lean, and atlas 090_computation_complexity_pvnp/computation_proofs.md sections 3.3 items 3 and 4, 3.4 items 1, 3 and 4, 3.5; layer operational specification with finite structural obstructions; no Turing completeness, no fixed interpreter, no halting, Rice or P versus NP statement): for a direct machine with a halt state, a left-biased finite rule list and a total tape Int -> {blank, marked}, one step returns halted iff the configuration state is the halt state (step_halted_iff_declared_halt), and then the fuel-bounded evaluator returns halted at every fuel (execute_halted_of_declared_halt); fixtures write a mark, get stuck with no rule, and exhaust fuel; a halted result gets true from acceptHalted and false from leaveAllOpen (syntactic_halt_does_not_select_direct_machine_policy). With a machine encoded as its halt-state token followed by one five-token frame per rule, decoding inverts encoding on symbols, moves, rule lists and machines (decodeRules_encodeRules, decodeMachine_encodeMachine), so the encoder is injective and has length 5 * rules + 1 (encodeMachine_injective, encodeMachine_length), and the decoder rejects [], [0,0,0,1], [0,0,2,1,0,0] and [0,0,0,1,0,3] (four fixture evaluations). In the tape-control model the control-only report and the always-unread report each take one value on two halting presentations that the content contract separates, so neither decides it (same_halt_control_blocks_control_only_decider, unread_report_blocks_content_decider), while the reading observer does on halting presentations (read_report_decides_content_on_halt); the same read token gets opposite verdicts from two adapters and halt gets opposite values from two policies (fixture evaluations). On the four-configuration table every successor is accepted by the clean-terminal contract, so it is preserved (transition_preserves_clean_terminal_contract), the marked-cell contract is not (transition_does_not_preserve_marked_cell_contract, running marked to running blank), the identity report is adequate for it and the control report is not since halted blank and halted marked both report stay (full_configuration_report_adequate_for_marked_cell_contract, control_report_not_adequate_for_marked_cell_contract, shared_stay_control_blocks_control_only_contract_decider). In the finite replay model a replayed status implies the observed submission equals the bound one (replayed_status_requires_bound_submission), a receipt issued for a submission replays it for every root (issued_receipt_replays_own_submission), verification ignores the self-pass field for every root and submission (verify_ignores_selfPass), substitution fixtures are binding-rejected, and a verified result gets authorized or open from the two policies (terminal_policy_is_not_selected_by_verification). Replay equality is structural, not a digest. Differences from the source: simp replaced by case analysis, rfl or noConfusion, except four simp only calls; full_configuration_report_admits_marked_cell_decider is changed to read through the report (the legacy statement did not mention it) and holds by definition, the report being the identity; blank_symbol_is_not_option_absence is carried but is Option constructor disjointness with no model content; encodeMachine_injective, encodeMachine_length, read_report_decides_content_on_halt, verify_ignores_selfPass and issued_receipt_replays_own_submission are new; fixture evaluations kept and marked. Admissions: Lean core host, Nat tokens, Int heads, total tapes, left-biased lookup, the fuel bound, the declared fixtures. No minimum is claimed.

## §2. Lean Correspondence

Module `Computation.AuthorizationMachines` in `../../../fm/lean/Math/Computation/AuthorizationMachines.lean`, receipt `dag/derivations/29_computation/evidence/lean_receipts/computation_authorization_machines_verification.json`: 51 theorems, axiom tally none: 35; propext: 16. No `Classical.choice`, no `sorry`, no Mathlib.

Main statements (DERIVED):

- `OmegaCodex.Computation.AuthorizationMachines.DirectTM.step_halted_iff_declared_halt`
- `OmegaCodex.Computation.AuthorizationMachines.DirectTM.execute_halted_of_declared_halt`
- `OmegaCodex.Computation.AuthorizationMachines.DirectTM.syntactic_halt_does_not_select_direct_machine_policy`
- `OmegaCodex.Computation.AuthorizationMachines.TokenCode.decodeRules_encodeRules`
- `OmegaCodex.Computation.AuthorizationMachines.TokenCode.decodeMachine_encodeMachine`
- `OmegaCodex.Computation.AuthorizationMachines.TokenCode.encodeMachine_injective`
- `OmegaCodex.Computation.AuthorizationMachines.TokenCode.encodeMachine_length`
- `OmegaCodex.Computation.AuthorizationMachines.TokenCode.empty_machine_code_is_rejected`
- `OmegaCodex.Computation.AuthorizationMachines.TokenCode.truncated_rule_code_is_rejected`
- `OmegaCodex.Computation.AuthorizationMachines.TokenCode.invalid_symbol_tag_is_rejected`
- `OmegaCodex.Computation.AuthorizationMachines.TokenCode.invalid_move_tag_is_rejected`
- `OmegaCodex.Computation.AuthorizationMachines.TapeControl.same_halt_control_blocks_control_only_decider`
- `OmegaCodex.Computation.AuthorizationMachines.TapeControl.unread_report_blocks_content_decider`
- `OmegaCodex.Computation.AuthorizationMachines.TapeControl.same_read_token_allows_distinct_semantic_adapters`
- `OmegaCodex.Computation.AuthorizationMachines.TapeControl.syntactic_halt_does_not_select_terminal_policy`
- `OmegaCodex.Computation.AuthorizationMachines.TapeControl.read_report_decides_content_on_halt`
- `OmegaCodex.Computation.AuthorizationMachines.TapeTransition.transition_preserves_clean_terminal_contract`
- `OmegaCodex.Computation.AuthorizationMachines.TapeTransition.transition_does_not_preserve_marked_cell_contract`
- `OmegaCodex.Computation.AuthorizationMachines.TapeTransition.full_configuration_report_adequate_for_marked_cell_contract`
- `OmegaCodex.Computation.AuthorizationMachines.TapeTransition.control_report_not_adequate_for_marked_cell_contract`
- `OmegaCodex.Computation.AuthorizationMachines.TapeTransition.shared_stay_control_blocks_control_only_contract_decider`
- `OmegaCodex.Computation.AuthorizationMachines.Replay.replayed_status_requires_bound_submission`
- `OmegaCodex.Computation.AuthorizationMachines.Replay.terminal_policy_is_not_selected_by_verification`
- `OmegaCodex.Computation.AuthorizationMachines.Replay.verify_ignores_selfPass`
- `OmegaCodex.Computation.AuthorizationMachines.Replay.issued_receipt_replays_own_submission`

All 51 theorems of the receipt are bound to this node (surjective coverage).

## §3. Admissions, Neighbours and Labelled Claims

Admissions in the DAG: `S0_lean_core_host`.

Named modelling inputs (hypotheses or declared carriers, not Lean axioms):

- Lean core host
- Nat tokens, Int head positions, total tapes Int -> TapeSymbol
- left-biased rule lookup and fuel-bounded evaluator
- declared rule lists, contracts, adapters, policies, trust roots and submissions of the fixtures
- structural equality in replay (no digest, custody or cryptographic claim)

Edges:

- from `OWE-01` (requires_admission): DER-190 names S0_lean_core_host, provided by OWE-01.
- from `DER-189` (extends_to): machine-level fixtures for the boundary statements; cited, not imported.
- from `DER-187` (extends_to): a direct machine model next to the TM0 of the Turing node; cited, not imported.

## §4. Legacy Differences and Falsification Boundary

simp replaced by case analysis, rfl or noConfusion, except four simp only calls (execute_halted_of_declared_halt twice, decodeRules_encodeRules, decodeMachine_encodeMachine; axioms checked: propext only); full_configuration_report_admits_marked_cell_decider restated to read through fullConfigurationReport (legacy: exists decide with decide c = accepts c, which does not mention the report; the restated form still holds by definition, closed by rfl); blank_symbol_is_not_option_absence carried unchanged and marked as Option constructor disjointness with no model content; new: encodeMachine_injective, encodeRules_length, encodeMachine_length, read_report_decides_content_on_halt, verify_ignores_selfPass, issued_receipt_replays_own_submission; namespaces DirectTM, TokenCode, TapeControl, TapeTransition, Replay replace the legacy long namespaces; id replaced by an explicit lambda.

Falsification boundary: the receipt fails if a theorem is removed, renamed or gains an axiom; the statement mutations in `tests/test_authorization_machines_mutations.py` must each fail to compile (run with `OMEGA_TEST_LEAN_MUTATIONS=1`). Nothing here is stated about P versus NP beyond the declared model, and no physical reading is claimed.
