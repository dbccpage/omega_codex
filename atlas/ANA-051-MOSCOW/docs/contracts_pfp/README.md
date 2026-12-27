# Symbol Game packet contract index

**AuthorityEffect:** None. This page names files and quotes their `title` or `status` fields. It does not certify a contract, promote a status, or merge homes.

## Two homes

The documentation strategy named `contracts_packets/symbol_game/` and
`contracts_omega_engine_crates/symbol_game/`, and left merging them as an
open author decision. Neither directory is on disk. This page does not
create them, does not move files, and does not merge homes.

This directory, `contracts_pfp/`, is the corpus that is present.
Excluding this README, it holds 152 files: 151 `*.contract.yaml` files and
`UNCONTRACTED.md`. The catalog below indexes those 152 files. The strategy
figure of 145 is not this listing.

The product-boundary file in this directory is
[symbol_game.contract.yaml](symbol_game.contract.yaml). Its `status` field
is `mathematical_wip`. The same directory holds
[llm_symbol_game_interface.contract.yaml](llm_symbol_game_interface.contract.yaml),
also `kind: product_contract`, also `status: mathematical_wip`.

## Where the packet files are

Python packet checks read this directory when it exists, and otherwise
the absent fallback `contracts_packets/symbol_game/`. The check lives in
[test_packet_contracts.py](../../../omega_engine_pfp/tests/test_packet_contracts.py).
This directory exists, so that fallback is unused. A listing excluding this
README has 152 files, and the catalog indexes those 152. This README is not
one of them.

Of the 151 YAML files, 149 have `kind: packet_contract`, `layer: 40_packets`, and `status: active`. The other two are the product contracts named above (`kind: product_contract`, `layer: 07_products`).

Each purpose is that file's YAML `title`, or the first heading of `UNCONTRACTED.md`.

## Catalog

### Product contracts

| File | Purpose |
| --- | --- |
| [llm_symbol_game_interface.contract.yaml](llm_symbol_game_interface.contract.yaml) | LLMSymbolGameInterface (`status: mathematical_wip`) |
| [symbol_game.contract.yaml](symbol_game.contract.yaml) | SymbolGame (`status: mathematical_wip`) |

### Packet contracts

| File | Purpose |
| --- | --- |
| [anti_pattern.contract.yaml](anti_pattern.contract.yaml) | Anti-Pattern |
| [anti_pattern_catalog.contract.yaml](anti_pattern_catalog.contract.yaml) | Anti-Pattern Catalog |
| [arm_spec_v1.contract.yaml](arm_spec_v1.contract.yaml) | Arm Specification v1 |
| [budget.contract.yaml](budget.contract.yaml) | Budget |
| [budget_summary_v1.contract.yaml](budget_summary_v1.contract.yaml) | Budget Summary v1 |
| [candidate_artifact_v1.contract.yaml](candidate_artifact_v1.contract.yaml) | Candidate Artifact v1 |
| [candidate_binding_v1.contract.yaml](candidate_binding_v1.contract.yaml) | Candidate Binding v1 |
| [candidate_move_packet.contract.yaml](candidate_move_packet.contract.yaml) | Candidate Move Packet |
| [candidate_proposal.contract.yaml](candidate_proposal.contract.yaml) | Candidate Proposal |
| [candidate_relation_v1.contract.yaml](candidate_relation_v1.contract.yaml) | Candidate Relation v1 |
| [carrier_input_v1.contract.yaml](carrier_input_v1.contract.yaml) | Carrier Input v1 |
| [carrier_manifest_summary_v1.contract.yaml](carrier_manifest_summary_v1.contract.yaml) | Carrier Manifest Summary v1 |
| [coboundary_score_result.contract.yaml](coboundary_score_result.contract.yaml) | Coboundary Score Result |
| [coda_evaluate_receipt_v1.contract.yaml](coda_evaluate_receipt_v1.contract.yaml) | CODA Evaluate Receipt v1 |
| [coda_evaluate_request_v1.contract.yaml](coda_evaluate_request_v1.contract.yaml) | CODA Evaluate Request v1 |
| [coda_verify_request_v1.contract.yaml](coda_verify_request_v1.contract.yaml) | CODA Verify Request v1 |
| [code_change_gate_receipt_input_v1.contract.yaml](code_change_gate_receipt_input_v1.contract.yaml) | Code Change Gate Receipt Input v1 |
| [code_change_patch_artifact_v1.contract.yaml](code_change_patch_artifact_v1.contract.yaml) | Code Change Patch Artifact v1 |
| [code_change_proposal_payload_v1.contract.yaml](code_change_proposal_payload_v1.contract.yaml) | Code Change Proposal Payload v1 |
| [code_change_rules_request_v1.contract.yaml](code_change_rules_request_v1.contract.yaml) | Code Change Rules Request v1 |
| [code_change_run_root_v1.contract.yaml](code_change_run_root_v1.contract.yaml) | Code Change Run Root v1 |
| [code_change_terminal_request_v1.contract.yaml](code_change_terminal_request_v1.contract.yaml) | Code Change Terminal Request v1 |
| [commitment_check_v1.contract.yaml](commitment_check_v1.contract.yaml) | Commitment Check v1 |
| [critical_pair.contract.yaml](critical_pair.contract.yaml) | Host-Derived Critical Pair |
| [critical_peak_claim.contract.yaml](critical_peak_claim.contract.yaml) | Claimed Critical Peak |
| [ddc_tape_state_wire.contract.yaml](ddc_tape_state_wire.contract.yaml) | DDC Tape State Wire |
| [ddc_tape_step_wire.contract.yaml](ddc_tape_step_wire.contract.yaml) | DDC Tape Step Wire |
| [ddc_tape_witness_wire.contract.yaml](ddc_tape_witness_wire.contract.yaml) | DDC Tape Witness Wire |
| [ddc_verify_tape_outcome_v1.contract.yaml](ddc_verify_tape_outcome_v1.contract.yaml) | DDC Verify Tape Outcome v1 |
| [demand_item_v1.contract.yaml](demand_item_v1.contract.yaml) | Demand Item v1 |
| [disposition.contract.yaml](disposition.contract.yaml) | Disposition |
| [elimination_receipt_v1.contract.yaml](elimination_receipt_v1.contract.yaml) | Elimination Receipt v1 |
| [exact_rational_wire_v1.contract.yaml](exact_rational_wire_v1.contract.yaml) | Exact Rational Wire v1 |
| [exact_stage_summary_v1.contract.yaml](exact_stage_summary_v1.contract.yaml) | Exact Stage Summary v1 |
| [exhaustion_basis.contract.yaml](exhaustion_basis.contract.yaml) | Exhaustion Basis |
| [f2_error.contract.yaml](f2_error.contract.yaml) | F2 Error |
| [finding.contract.yaml](finding.contract.yaml) | Finding |
| [frontier_state.contract.yaml](frontier_state.contract.yaml) | Frontier State |
| [functional_evaluate_request_v1.contract.yaml](functional_evaluate_request_v1.contract.yaml) | Functional Evaluate Request v1 |
| [functional_receipt_v1.contract.yaml](functional_receipt_v1.contract.yaml) | Functional Receipt v1 |
| [functional_verify_request_v1.contract.yaml](functional_verify_request_v1.contract.yaml) | Functional Verify Request v1 |
| [gate_receipt_v1.contract.yaml](gate_receipt_v1.contract.yaml) | Gate Receipt v1 |
| [gauge_board.contract.yaml](gauge_board.contract.yaml) | Gauge Board |
| [gauge_verdict.contract.yaml](gauge_verdict.contract.yaml) | Gauge Verdict |
| [healthy_operation.contract.yaml](healthy_operation.contract.yaml) | Healthy Operation |
| [host_admission_summary.contract.yaml](host_admission_summary.contract.yaml) | Admission Summary (Host Wire) |
| [host_budgets_v1.contract.yaml](host_budgets_v1.contract.yaml) | Host Budgets v1 |
| [host_carrier_declaration.contract.yaml](host_carrier_declaration.contract.yaml) | Carrier Declaration (Host Wire) |
| [host_carrier_edge_wire.contract.yaml](host_carrier_edge_wire.contract.yaml) | Carrier Edge (Host Wire) |
| [host_cochain_window_wire.contract.yaml](host_cochain_window_wire.contract.yaml) | Host Cochain Window Wire |
| [host_ddc_verify_tape.contract.yaml](host_ddc_verify_tape.contract.yaml) | Host DDC Verify Tape Request |
| [host_description_v1.contract.yaml](host_description_v1.contract.yaml) | Host Description v1 |
| [host_outcome_v1.contract.yaml](host_outcome_v1.contract.yaml) | Host Outcome v1 |
| [host_permutation_order_evidence.contract.yaml](host_permutation_order_evidence.contract.yaml) | Exact permutation order evidence (native runtime) |
| [host_pinned_permutation_evaluation.contract.yaml](host_pinned_permutation_evaluation.contract.yaml) | Pinned permutation evaluation alternatives (native runtime) |
| [host_pinned_permutation_order_observation.contract.yaml](host_pinned_permutation_order_observation.contract.yaml) | Pinned permutation order observation (native runtime result) |
| [host_pinned_permutation_order_request.contract.yaml](host_pinned_permutation_order_request.contract.yaml) | Pinned permutation order request (native runtime payload) |
| [host_prime_admit.contract.yaml](host_prime_admit.contract.yaml) | Host Prime Admit Request |
| [host_prime_admit_outcome_v1.contract.yaml](host_prime_admit_outcome_v1.contract.yaml) | Host Prime Admit Outcome v1 |
| [host_prime_replay_decide.contract.yaml](host_prime_replay_decide.contract.yaml) | Host Prime Replay Decide Request |
| [host_prime_replay_decide_outcome_v1.contract.yaml](host_prime_replay_decide_outcome_v1.contract.yaml) | Host Prime Replay Decide Outcome v1 |
| [host_refusal_summary.contract.yaml](host_refusal_summary.contract.yaml) | Refusal Summary (Host Wire) |
| [host_request_v1.contract.yaml](host_request_v1.contract.yaml) | Host Request v1 |
| [host_runtime_outcome.contract.yaml](host_runtime_outcome.contract.yaml) | Runtime Outcome (Host Wire) |
| [host_runtime_outcome_v2.contract.yaml](host_runtime_outcome_v2.contract.yaml) | Runtime Outcome v2 (Host Wire) |
| [host_runtime_refusal_v1.contract.yaml](host_runtime_refusal_v1.contract.yaml) | Runtime Refusal v1 (Host Wire) |
| [host_runtime_request.contract.yaml](host_runtime_request.contract.yaml) | Runtime Request (Host Wire) |
| [judge_packet_v1.contract.yaml](judge_packet_v1.contract.yaml) | Judge Packet v1 |
| [lggr_classify_receipt_v1.contract.yaml](lggr_classify_receipt_v1.contract.yaml) | LGGR Classify Receipt v1 |
| [lggr_classify_request_v1.contract.yaml](lggr_classify_request_v1.contract.yaml) | LGGR Classify Request v1 |
| [lggr_soundness_receipt_v1.contract.yaml](lggr_soundness_receipt_v1.contract.yaml) | LGGR Soundness Receipt v1 |
| [lggr_soundness_request_v1.contract.yaml](lggr_soundness_request_v1.contract.yaml) | LGGR Soundness Request v1 |
| [llm_turn_rules_request_v1.contract.yaml](llm_turn_rules_request_v1.contract.yaml) | LLM Turn Rules Request v1 |
| [llm_turn_terminal_request_v1.contract.yaml](llm_turn_terminal_request_v1.contract.yaml) | LLM Turn Terminal Request v1 |
| [local_replay_status.contract.yaml](local_replay_status.contract.yaml) | Local Replay Status |
| [mined_clause.contract.yaml](mined_clause.contract.yaml) | Mined Clause |
| [mined_operation.contract.yaml](mined_operation.contract.yaml) | Mined Operation |
| [model_outcome.contract.yaml](model_outcome.contract.yaml) | Model Outcome |
| [move_kind.contract.yaml](move_kind.contract.yaml) | Move Kind |
| [objective_typed_v1.contract.yaml](objective_typed_v1.contract.yaml) | Objective Typed v1 |
| [obligation.contract.yaml](obligation.contract.yaml) | Obligation |
| [obstruction_hint_v1.contract.yaml](obstruction_hint_v1.contract.yaml) | Obstruction Hint v1 |
| [oesos_summary_v1.contract.yaml](oesos_summary_v1.contract.yaml) | Oesos Summary v1 |
| [opposed_pair.contract.yaml](opposed_pair.contract.yaml) | Opposed Pair |
| [packet_envelope_wire_v2.contract.yaml](packet_envelope_wire_v2.contract.yaml) | Packet Envelope Wire V2 |
| [parse_result.contract.yaml](parse_result.contract.yaml) | Parse Result |
| [participant_packet_v1.contract.yaml](participant_packet_v1.contract.yaml) | Participant Packet v1 |
| [peak_evaluation.contract.yaml](peak_evaluation.contract.yaml) | Critical Peak Evaluation |
| [peak_verdict.contract.yaml](peak_verdict.contract.yaml) | Critical Peak Verdict |
| [presentation.contract.yaml](presentation.contract.yaml) | Finite Rewrite Presentation |
| [presentation_authority.contract.yaml](presentation_authority.contract.yaml) | Presentation Authority |
| [prime000_conformance_v1.contract.yaml](prime000_conformance_v1.contract.yaml) | Prime000 Conformance v1 |
| [prime000_summary_v1.contract.yaml](prime000_summary_v1.contract.yaml) | Prime000 Summary v1 |
| [prime001_summary_v1.contract.yaml](prime001_summary_v1.contract.yaml) | Prime001 Summary v1 |
| [prime002_profile_v1.contract.yaml](prime002_profile_v1.contract.yaml) | Prime002 Profile v1 |
| [prime002_summary_v1.contract.yaml](prime002_summary_v1.contract.yaml) | Prime002 Summary v1 |
| [prime_profiles_v1.contract.yaml](prime_profiles_v1.contract.yaml) | Prime Profiles v1 |
| [prime_replay_step_wire.contract.yaml](prime_replay_step_wire.contract.yaml) | Prime Replay Step Wire |
| [prompt_artifact_v1.contract.yaml](prompt_artifact_v1.contract.yaml) | Prompt Artifact v1 |
| [py_calculus_receipt.contract.yaml](py_calculus_receipt.contract.yaml) | Calculus Receipt (Python) |
| [py_carrier.contract.yaml](py_carrier.contract.yaml) | Carrier (Python) |
| [py_carrier_authority.contract.yaml](py_carrier_authority.contract.yaml) | Carrier Authority (Python) |
| [py_carrier_member.contract.yaml](py_carrier_member.contract.yaml) | Carrier Member (Python) |
| [py_claim_kind.contract.yaml](py_claim_kind.contract.yaml) | Claim Kind (Python) |
| [py_constraint_mode.contract.yaml](py_constraint_mode.contract.yaml) | Decode Constraint Mode (Python) |
| [py_corpus_file_ref.contract.yaml](py_corpus_file_ref.contract.yaml) | Corpus File Reference (Python) |
| [py_decider_context.contract.yaml](py_decider_context.contract.yaml) | Decider Context (Python) |
| [py_decoding_receipt.contract.yaml](py_decoding_receipt.contract.yaml) | Decoding Receipt (Python) |
| [py_derivation.contract.yaml](py_derivation.contract.yaml) | Row Derivation (Python) |
| [py_evidence_ceiling.contract.yaml](py_evidence_ceiling.contract.yaml) | Evidence Ceiling (Python) |
| [py_finding.contract.yaml](py_finding.contract.yaml) | Refusal Finding (Python) |
| [py_frozen_corpus.contract.yaml](py_frozen_corpus.contract.yaml) | Frozen Research Corpus (Python) |
| [py_functional_receipt.contract.yaml](py_functional_receipt.contract.yaml) | Functional Receipt (Python) |
| [py_glyph_reply_verdict.contract.yaml](py_glyph_reply_verdict.contract.yaml) | Glyph Reply Verdict (Python) |
| [py_pinned_presentation.contract.yaml](py_pinned_presentation.contract.yaml) | Pinned Presentation (Python) |
| [py_pinned_rule.contract.yaml](py_pinned_rule.contract.yaml) | Pinned Rewrite Rule (Python) |
| [py_presentation_pins.contract.yaml](py_presentation_pins.contract.yaml) | Presentation Pin Registry (Python) |
| [py_receipt_row.contract.yaml](py_receipt_row.contract.yaml) | Calculus Receipt Row (Python) |
| [py_replay_trace_packet.contract.yaml](py_replay_trace_packet.contract.yaml) | Replay Trace Packet (Python) |
| [py_research_claim.contract.yaml](py_research_claim.contract.yaml) | Research Claim (Python) |
| [py_research_mode.contract.yaml](py_research_mode.contract.yaml) | Research Mode (Python) |
| [py_research_proposal.contract.yaml](py_research_proposal.contract.yaml) | Research Proposal Packet (Python) |
| [py_research_seed_packet.contract.yaml](py_research_seed_packet.contract.yaml) | Research Seed Packet (Python) |
| [py_research_step_packet.contract.yaml](py_research_step_packet.contract.yaml) | Research Step Packet (Python) |
| [py_row_outcome.contract.yaml](py_row_outcome.contract.yaml) | Row Outcome (Python) |
| [py_step_realization.contract.yaml](py_step_realization.contract.yaml) | Step Realization (Python) |
| [py_symbol_game_research_packet.contract.yaml](py_symbol_game_research_packet.contract.yaml) | Symbol Game Research Packet (Python) |
| [py_terminal.contract.yaml](py_terminal.contract.yaml) | Receipt Terminal (Python) |
| [reduction_path.contract.yaml](reduction_path.contract.yaml) | Reduction Path |
| [reduction_step.contract.yaml](reduction_step.contract.yaml) | Rule Application At A Redex |
| [residual_drop_v1.contract.yaml](residual_drop_v1.contract.yaml) | Residual Drop v1 |
| [residual_input_v1.contract.yaml](residual_input_v1.contract.yaml) | Residual Input v1 |
| [review_checks.contract.yaml](review_checks.contract.yaml) | Review Checks |
| [review_hygiene_extra.contract.yaml](review_hygiene_extra.contract.yaml) | Review Hygiene Extra |
| [review_op_def.contract.yaml](review_op_def.contract.yaml) | Review Operation Definition |
| [review_unit.contract.yaml](review_unit.contract.yaml) | Review Unit |
| [rule.contract.yaml](rule.contract.yaml) | Oriented Rewrite Rule |
| [rules_decision_v1.contract.yaml](rules_decision_v1.contract.yaml) | Rules Decision v1 |
| [run_folder_v1.contract.yaml](run_folder_v1.contract.yaml) | Run Folder v1 |
| [simplicial_boundary_report.contract.yaml](simplicial_boundary_report.contract.yaml) | Simplicial Boundary Report |
| [simplicial_composition_record.contract.yaml](simplicial_composition_record.contract.yaml) | Simplicial Composition Record |
| [skill_operand_v1.contract.yaml](skill_operand_v1.contract.yaml) | Skill Operand v1 |
| [source_artifact_v1.contract.yaml](source_artifact_v1.contract.yaml) | Source Artifact v1 |
| [source_binding_checks_v1.contract.yaml](source_binding_checks_v1.contract.yaml) | Source Binding Checks v1 |
| [source_bindings_v1.contract.yaml](source_bindings_v1.contract.yaml) | Source Bindings v1 |
| [source_intake_bundle_v1.contract.yaml](source_intake_bundle_v1.contract.yaml) | Source Intake Bundle v1 |
| [source_intake_receipt_v1.contract.yaml](source_intake_receipt_v1.contract.yaml) | Source Intake Receipt v1 |
| [stop_reason.contract.yaml](stop_reason.contract.yaml) | Stop Reason |
| [terminal_proposal.contract.yaml](terminal_proposal.contract.yaml) | Terminal Proposal |

### Non-contract note

| File | Purpose |
| --- | --- |
| [UNCONTRACTED.md](UNCONTRACTED.md) | Types this directory deliberately does not contract |
