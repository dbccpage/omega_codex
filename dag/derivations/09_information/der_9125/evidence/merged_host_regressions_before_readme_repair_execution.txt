warning: function `gcd` is never used
   --> src\spine\succession\quadratic_path_sum.rs:115:4
    |
115 | fn gcd(a: i128, b: i128) -> i128 {
    |    ^^^
    |
    = note: `#[warn(dead_code)]` (part of `#[warn(unused)]`) on by default

warning: `omega_codex_kernels` (lib) generated 1 warning
   Compiling checks_g03 v0.1.0 (C:\Users\a343o\source\repos\lggr\.lake\omega-b2-import\code\rust\checks\checks_g03)
    Finished `test` profile [unoptimized] target(s) in 12.18s
     Running tests\wdp_adversarial_critiques.rs (code\rust\target\debug\deps\wdp_adversarial_critiques-dd3bb746419ed941.exe)

running 11 tests
test dag_cross_checks_on_a_small_dag ... ok
test data_file_bytes_match_the_conversion ... ok
test data_file_has_documented_shape ... ok
test entry_counts_match_the_catalog ... ok
test every_id_is_a_dag_node ... ok
test forbidden_matcher_follows_the_generator_pattern ... ok
test no_forbidden_words_in_the_data ... ok
test shape_checker_accepts_a_well_formed_table ... ok
test shape_checker_rejects_each_kind_of_damage ... ok
test spot_values_survived_the_conversion ... ok
test top_level_must_be_exactly_the_two_tables ... ok

test result: ok. 11 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.24s

     Running tests\test_adversarial_dag_stress.rs (code\rust\target\debug\deps\test_adversarial_dag_stress-fb3728a28da117a1.exe)

running 21 tests
test a_mutated_copy_does_not_leak_into_a_fresh_read ... ok
test cycle_across_four_layers_fails_and_recovers ... ok
test cycle_across_three_layers_fails_and_recovers ... ok
test deep_six_node_cycle_fails_and_recovers ... ok
test disk_file_is_not_changed_by_validation_of_mutated_copies ... ok
test duplicate_derives_edge_fails ... ok
test duplicate_requires_admission_edge_fails ... ok
test epistemic_ordering_preempts_imagined_cycle ... ok
test imagined_bucket_count_tampering_fails ... ok
test lean_inventory_theorems_checked_tampering_fails ... ok
test multi_hop_cross_bucket_cycle_fails ... ok
test owed_bucket_count_tampering_fails ... ok
test partial_bridge_debt_token_drop_on_multi_debt_node_fails ... ok
test self_loop_on_derived_node_fails ... ok
test self_loop_on_imagined_node_fails ... ok
test self_loop_on_owed_node_fails ... ok
test stealth_debt_stripping_on_conditional_derivation_fails ... ok
test swap_provider_nodes_in_catalog_fails ... ok
test swap_providers_in_both_catalog_and_defines_fails_downstream_edges ... ok
test three_node_cycle_within_imagined_bucket_fails ... ok
test two_node_cross_bucket_cycle_owed_derived_fails ... ok

test result: ok. 21 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 20.59s

     Running tests\test_build_dag.rs (code\rust\target\debug\deps\test_build_dag-cf4352760f2d8269.exe)

running 3 tests
test rebuild_is_idempotent_and_keeps_the_node_set ... ok
test rust_modules_survive_a_rebuild ... ok
test validator_accepts_existing_rust_modules_and_refuses_others ... ok

test result: ok. 3 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 2.71s

     Running tests\test_dag_mutations.rs (code\rust\target\debug\deps\test_dag_mutations-c63922ef0861c22f.exe)

running 32 tests
test admission_edge_drop_bridge_debts_fails_and_recovers ... ok
test admission_edge_drop_path_amplitude_fails_and_recovers ... ok
test admission_edge_drop_s0_host_fails_and_recovers ... ok
test admission_edge_drop_with_compensating_edge_fails_and_recovers ... ok
test admissions_catalog_provider_bucket_tampering_fails_and_recovers ... ok
test all_admission_edges_come_from_owed_providers ... ok
test bridge_obligation_status_revocation_fails_and_recovers ... ok
test cycle_injection_2node_fails_and_recovers ... ok
test cycle_injection_layer4_to_layer6_fails_and_recovers ... ok
test cycle_injection_layer6_cross_depth_fails_and_recovers ... ok
test cycle_injection_multihop_fails_and_recovers ... ok
test cycle_injection_terminal_sinks_reports_exactly_those_nodes ... ok
test dangling_node_reference_in_edge_note_fails_and_recovers ... ok
test dangling_node_reference_in_node_statement_fails_and_recovers ... ok
test dangling_node_reference_in_node_title_fails_and_recovers ... ok
test discharged_obligation_needs_a_checked_result ... ok
test disconnected_bridge_node_deletion_fails_and_recovers ... ok
test epistemic_ordering_imagined_to_derived_fails_and_recovers ... ok
test epistemic_ordering_imagined_to_owed_fails_and_recovers ... ok
test invalid_edge_kind_fails_and_recovers ... ok
test invalid_node_bucket_label_fails_and_recovers ... ok
test nonexistent_child_node_fails_and_recovers ... ok
test nonexistent_parent_node_fails_and_recovers ... ok
test s0_host_removal_fails_and_recovers ... ok
test self_loop_fails_and_recovers ... ok
test spurious_admission_edge_fails_and_recovers ... ok
test substrate_admission_token_removal_fails_and_recovers ... ok
test top_level_bucket_count_mismatch_fails_and_recovers ... ok
test unearned_promotion_of_conditional_derivations_fails_closed ... ok
test unearned_promotion_of_open_bridge_obligations_fails_closed ... ok
test unpriced_debt_injection_fails_and_recovers ... ok
test unresolved_admission_token_fails_and_recovers ... ok

test result: ok. 32 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 61.27s

     Running tests\test_e2e_wdp_suite.rs (code\rust\target\debug\deps\test_e2e_wdp_suite-912b9a6a0b57908f.exe)

running 126 tests
test tier1_f01_trotter_calculator_dimension_and_trace ... ok
test tier1_f01_trotter_closed_form_m1 ... ok
test tier1_f01_trotter_closed_form_m2 ... ok
test tier1_f01_trotter_response_matrix_is_symmetric ... ok
test tier1_f01_trotter_staggered_rayleigh_quotient ... ok
test tier1_f02_m1_characteristic_polynomial_roots ... ok
test tier1_f03_auxiliary_cost_linear_scaling ... ok
test tier1_f03_budget_compensation_identity ... ok
test tier1_f03_budget_inequality_saturation ... ok
test tier1_f03_positive_cost_trace_admissibility ... ok
test tier1_f03_zero_cost_baseline_equivalence ... ok
test tier1_f04_event_trace_projection_preservation ... ok
test tier1_f04_hworld_to_represented_commutation ... ok
test tier1_f04_multi_round_step_invariance ... ok
test tier1_f04_projection_keeps_the_data_count ... ok
test tier1_f04_refusal_sequence_exact_agreement ... ok
test tier1_f05_capacity_decrement_safety ... ok
test tier1_f05_five_gate_guard_schedule_execution ... ok
test tier1_f05_prefix_safe_criterion_evaluation ... ok
test tier1_f05_schedule_endpoint_ordering ... ok
test tier1_f05_two_state_retention_automaton ... ok
test tier1_f06_cancellation_property_simulation ... ok
test tier1_f06_embedding_of_positive_elements ... ok
test tier1_f06_formal_inverse_addition ... ok
test tier1_f06_grothendieck_group_equivalence_classes ... ok
test tier1_f07_conjugate_symmetry_property ... ok
test tier1_f07_dagger_involution_identity ... ok
test tier1_f07_gram_matrix_of_an_orthonormal_pair ... ok
test tier1_f07_sesquilinear_pairing_additivity ... ok
test tier1_f07_zero_vector_pairs_to_zero ... ok
test tier1_f08_discrete_bianchi_identity ... ok
test tier1_f08_discrete_gauss_bonnet_tetrahedron ... ok
test tier1_f08_exactness_d1_circ_d0_eq_zero ... ok
test tier1_f08_regge_deficit_equilateral_formula ... ok
test tier1_f09_batch_transport_composition_associativity ... ok
test tier1_f09_identity_transport_preservation ... ok
test tier1_f09_thirteen_steps_scale_the_total_by_the_column_sum ... ok
test tier1_f09_transport_norm_contraction_bound ... ok
test tier1_f10_admission_edges_exact_count ... ok
test tier1_f10_bucket_counts_exact_partition ... ok
test tier1_f10_canonical_dag_is_acyclic ... ok
test tier1_f10_total_edges_exact_count ... ok
test tier1_f11_allowed_axioms_within_propext_and_quot_sound ... ok
test tier1_f11_direct_imports_hash_validation ... ok
test tier1_f11_every_inventory_receipt_is_marked_verified ... ok
test tier1_f11_source_to_receipt_sha256_binding ... ok
test tier1_f11_theorem_census_exact_enumeration ... ok
test tier1_f12_conditional_nodes_exact_enumeration ... ok
test tier1_f12_dag_and_audit_hold_the_same_nodes ... ok
test tier1_f12_non_perfected_nodes_exact_count ... ok
test tier1_f12_owed_nodes_exact_enumeration ... ok
test tier1_f12_perfected_nodes_exact_count ... ok
test tier1_f13_all_receipt_files_marked_verified ... ok
test tier1_f13_audit_theorem_total ... ok
test tier1_f13_module_receipt_census ... ok
test tier1_f13_no_classical_choice_in_any_receipt ... ok
test tier1_f13_no_sorry_axiom_in_any_receipt ... ok
test tier1_f14_eight_open_bridge_obligations_are_not_perfected ... ok
test tier1_f14_narrowest_defensible_claim_presence ... ok
test tier1_f14_no_forbidden_terms_in_audit_text ... ok
test tier1_f14_no_forbidden_terms_in_dag_text ... ok
test tier1_f14_no_forbidden_terms_in_gap_catalog ... ok
test tier2_f01_trotter_boundary_singular_coupling ... ok
test tier2_f01_trotter_boundary_zero_and_negative_m ... ok
test tier2_f01_trotter_boundary_zero_coupling_limit ... ok
test tier2_f02_negative_variance_decays_from_m1_to_m2 ... ok
test tier2_f02_number_operator_trace_on_fock_space ... ok
test tier2_f02_staggered_rayleigh_quotient_is_negative ... ok
test tier2_f03_boundary_budget_exhaustion_at_exact_step ... ok
test tier2_f03_boundary_empty_trace_preservation ... ok
test tier2_f03_boundary_extreme_large_costs ... ok
test tier2_f03_boundary_negative_cost_rejection ... ok
test tier2_f03_boundary_zero_budget_rejection ... ok
test tier2_f04_boundary_alternating_accept_refuse ... ok
test tier2_f04_boundary_empty_world_projection ... ok
test tier2_f04_boundary_hundred_rounds ... ok
test tier2_f04_boundary_instance_without_forms_is_refused ... ok
test tier2_f04_boundary_single_event_spends_the_whole_budget ... ok
test tier2_f05_boundary_capacity_overflow_refusal ... ok
test tier2_f05_boundary_illegal_bypass_attempt ... ok
test tier2_f05_boundary_negative_capacity_refusal ... ok
test tier2_f05_boundary_zero_initial_supply ... ok
test tier2_f06_boundary_adding_zero_changes_nothing ... ok
test tier2_f06_boundary_distinct_differences_are_not_equivalent ... ok
test tier2_f06_boundary_equal_sides_cancel ... ok
test tier2_f06_boundary_fifty_distinct_words_do_not_cancel ... ok
test tier2_f06_boundary_zero_plus_zero ... ok
test tier2_f07_boundary_anti_linear_scalar_scaling ... ok
test tier2_f07_boundary_orthogonal_vectors ... ok
test tier2_f07_boundary_squared_norm_of_the_identity ... ok
test tier2_f08_boundary_constant_potential_has_zero_differences ... ok
test tier2_f08_boundary_single_vertex_potential_is_closed ... ok
test tier2_f09_boundary_composition_does_not_commute ... ok
test tier2_f09_boundary_identity_step ... ok
test tier2_f09_boundary_norm_of_a_permutation_is_one ... ok
test tier2_f09_boundary_singular_transport_operator ... ok
test tier2_f09_boundary_swap_squared_is_the_identity ... ok
test tier2_f10_mutation_back_edge_and_self_loop_are_cycles ... ok
test tier2_f11_unregistered_module_is_not_in_the_inventory ... ok
test tier2_f12_boundary_admissions_catalog_providers_are_owe_or_img ... ok
test tier2_f12_boundary_audit_summary_total ... ok
test tier2_f12_boundary_no_node_named_owe_99 ... ok
test tier2_f12_boundary_perfected_and_conditional_lists_are_disjoint ... ok
test tier2_f13_boundary_corrupted_json_is_refused ... ok
test tier2_f13_boundary_every_module_has_at_least_one_theorem ... ok
test tier2_f13_boundary_missing_receipt_file ... ok
test tier2_f14_boundary_case_insensitive_forbidden_terms ... ok
test tier2_f14_boundary_continuum_claim_refusal ... ok
test tier2_f14_boundary_owe_12_is_not_perfected ... ok
test tier2_f14_boundary_unhedged_claim_fails_closed ... ok
test tier2_f14_boundary_word_boundary_detection ... ok
test tier3_cross01_trotter_matrix_feeds_its_characteristic_polynomial ... ok
test tier3_cross02_compensated_budget_under_step_transitions ... ok
test tier3_cross03_schedule_state_and_one_transport_step ... ok
test tier3_cross04_simplified_pair_sizes_a_gram_entry ... ok
test tier3_cross06_acyclic_dag_matches_the_audit_node_census ... ok
test tier3_cross07_first_ten_receipts_count_and_axioms ... ok
test tier3_cross08_audit_node_titles_pass_claim_hygiene ... ok
test tier3_cross09_owe_12_is_owed_and_non_perfected_in_the_audit ... ok
test tier3_cross10_scope_says_constructive_and_refuses_the_continuum ... ok
test tier4_scenario01_dag_and_tripartite_audit_census ... ok
test tier4_scenario02_budget_compensated_replay ... ok
test tier4_scenario03_trotter_zero_modes_and_closed_forms ... ok
test tier4_scenario04_transport_composition_and_cochain_identities ... ok
test tier4_scenario05_claim_hygiene_and_receipt_gate ... ok
test tier4_scenario06_wdp_lean_files_and_education_levels ... ok

test result: ok. 126 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.25s

     Running tests\test_derivation_dag.rs (code\rust\target\debug\deps\test_derivation_dag-4c1232841d7393fa.exe)

running 22 tests
test bucket_count_mismatch_fails_closed ... ok
test canonical_dag_validates ... ok
test claim_hygiene_violations_fail_closed ... ok
test cycle_detection_fails_closed ... ok
test dangling_node_id_reference_in_statement_fails_closed ... ok
test derived_conditionally_without_bridge_provider_fails_closed ... ok
test derived_node_without_executable_artifacts_fails_closed ... ok
test derived_without_s0_host_admission_fails_closed ... ok
test epistemic_ordering_violations_fail_closed ... ok
test missing_artifact_files_fail_closed ... ok
test missing_lean_module_fails_closed ... ok
test missing_research_map_ref_fails_closed ... ok
test missing_theorem_in_receipt_fails_closed ... ok
test removing_all_requires_admission_edges_fails_closed ... ok
test removing_single_requires_admission_edge_with_compensating_edge_fails_closed ... ok
test self_loop_and_duplicate_edge_fail_closed ... ok
test tfq_0609_conditional_short_time_bound_binding ... ok
test three_digit_node_references_are_validated ... ok
test unreferenced_theorem_in_module_fails_closed ... ok
test unresolved_admission_identifier_fails_closed ... ok
test wrong_existing_lean_file_fails_closed ... ok
test wrong_lean_module_fails_closed ... ok

test result: ok. 22 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 7.50s

     Running tests\test_test_gap_catalog.rs (code\rust\target\debug\deps\test_test_gap_catalog-7e23e65727374d07.exe)

running 13 tests
test adversary_critique_text_non_empty ... ok
test all_gap_categories_contain_valid_items_or_execution_evidence ... ok
test artifacts_exist_and_non_empty ... ok
test both_adversaries_represented_in_test_categories ... ok
test census_summary_arithmetic_consistency ... ok
test claim_hygiene_across_json_catalog ... ok
test claim_hygiene_across_markdown_catalog ... ok
test covers_all_derivation_dag_nodes ... ok
test forbidden_term_scanner_matches_whole_words_only ... ok
test key_vulnerabilities_populated ... ok
test node_schema_completeness ... ok
test systemic_vulnerabilities_coverage ... ok
test top_level_metadata ... ok

test result: ok. 13 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 20.97s

     Running tests\test_codex_spine.rs (code\rust\target\debug\deps\test_codex_spine-d7bb4bcafc77846c.exe)

running 7 tests
test test_assignment_to_a_missing_node_is_a_defect ... ok
test test_check_mode_passes ... ok
test test_every_node_id_named_in_a_rung_text_exists ... ok
test test_page_is_current ... ok
test test_seven_rungs_each_with_an_exit_test ... ok
test test_spine_file_has_no_defects ... ok
test test_unsorted_node_is_listed_not_refused ... ok

test result: ok. 7 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.39s

     Running tests\test_dag_scope_counts.rs (code\rust\target\debug\deps\test_dag_scope_counts-fbbbfaa242032f4a.exe)

running 5 tests
test buckets_block ... ok
test claim_hygiene_scope ... ok
test readme_conditional_bridges ... ok
test readme_conditional_list ... ok
test readme_summary ... FAILED

failures:

---- readme_summary stdout ----

thread 'readme_summary' (22888) panicked at checks\checks_g09\tests\test_dag_scope_counts.rs:70:9:
assertion `left == right` failed: ["nodes", "derived", "owed", "imagined", "edges", "admission_edges", "modules", "theorems"]: text says [564, 474, 80, 10, 1800, 688, 357, 9900], the DAG has [565, 475, 80, 10, 1803, 689, 358, 9945]
  left: [564, 474, 80, 10, 1800, 688, 357, 9900]
 right: [565, 475, 80, 10, 1803, 689, 358, 9945]
note: run with `RUST_BACKTRACE=1` environment variable to display a backtrace


failures:
    readme_summary

test result: FAILED. 4 passed; 1 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.13s

error: test failed, to rerun pass `-p checks_g09 --test test_dag_scope_counts`
