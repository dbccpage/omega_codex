# Terms ledger

Generated from `dag/derivation_dag.json` and `dag/codex_spine.json` by
`cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g03 --bin terms_ledger`.
Do not edit by hand; `terms_ledger --check` refuses a stale copy.

Each row records one key of `terms_catalog`, the node that `supplies_terms` for it,
the supplier `status_detail`, how many nodes list the key in `holds_on`, which main-line
spine rungs (`R1`..`R7`) and non-main-line bands hold on it, and its retirement receipt fate.

A supplier can have a checked price or a discharged obligation while its term still has
an `OPEN` retirement fate. Retiring a term requires its own retirement receipt.

## Summary

- Main-line `R1..R7` nodes: 476
- Distinct terms on main line `R1..R7`: 75
- Main-line `OPEN` terms: 54
- Main-line retired terms: 21
- Per-rung distinct terms: `R1`: 7, `R2`: 12, `R3`: 23, `R4`: 16, `R5`: 12, `R6`: 22, `R7`: 21
- Per-rung `OPEN` terms: `R1`: 5, `R2`: 10, `R3`: 20, `R4`: 12, `R5`: 10, `R6`: 15, `R7`: 17
- Catalog terms: 120 (`OPEN`: 94, retired: 26)
- `S0_lean_core_host` holders: 2231
- `recovered_claim_intake_2026_11_16` holders: 2401
- Open obligations (`next_owed`): 1352 open, 1069 ready

## Catalog

| Term | Supplier | Status | Nodes Holding | Main-Line Rungs | Bands | Fate |
|---|---|---|---:|---|---|---|
| M1_carrier_multiplicity | OWE-04 | UNFREEZING_CHOICE | 41 | R3, R4, R5, R6 | B-GEO, B-PHYS, B-AUDIT | OPEN |
| M2_indexed_context_family | OWE-04 | UNFREEZING_CHOICE | 31 | R2, R3, R4, R5, R6, R7 | B-PHYS, B-AUDIT | OPEN |
| M3_step_history_dynamics | OWE-04 | UNFREEZING_CHOICE | 69 | R1, R2, R3, R4, R5, R6, R7 | B-GEO, B-AUDIT | OPEN |
| S0_lean_core_host | OWE-01 | SUPPLIED_HOST_TERMS | 2231 | R1, R2, R3, R4, R5, R6, R7 | B-GEO, B-PHYS, B-GOV, B-AUDIT, B-EXT, B-BRANCH, NONE | OPEN |
| S1_off_diagonal_pair_witness | OWE-02 | SUPPLIED_HOST_TERMS | 9 | R1, R2, R3, R7 | - | NEEDED DER-14101 |
| S2_symmetric_closure | OWE-03 | SUPPLIED_HOST_TERMS | 4 | R2, R3 | - | OPEN |
| S3_endomorphism_composition | OWE-03 | SUPPLIED_HOST_TERMS | 5 | R1, R2, R3 | B-GEO | OPEN |
| S4_retention_state_bit | OWE-03 | SUPPLIED_HOST_TERMS | 18 | R1, R2, R3, R4, R5, R6 | B-AUDIT | OPEN |
| S5_additive_cost_target | OWE-03 | SUPPLIED_HOST_TERMS | 87 | R2, R3, R4, R5, R6 | B-GEO, B-PHYS, B-GOV, B-AUDIT, NONE | OPEN |
| U0_free_single_orbit | OWE-203 | SUPPLIED_HOST_TERMS | 12 | R1 | B-PHYS, B-BRANCH | NEEDED DER-14100 |
| accountability_operational_binding_terms | OWE-121 | OPEN_PROOF_OBLIGATION | 1 | - | B-GOV | OPEN |
| action_continuum_bridge_terms | OWE-120 | DISCHARGED_PROOF_OBLIGATION | 1 | R3 | - | OPEN |
| ast06_shared_probe_fixture_terms | OWE-8040 | SUPPLIED_HOST_TERMS | 2 | - | NONE | OPEN |
| at_most_n_probe_count_terms | OWE-19 | DISCHARGED_PROOF_OBLIGATION | 1 | R4 | - | DISCHARGED_BY DER-14850 |
| atomic_shared_unit_terms | OWE-10307 | SUPPLIED_HOST_TERMS | 1 | - | B-PHYS | OPEN |
| bath_partition_terms | IMG-09 | PLANNED_STAGE | 1 | - | B-PHYS | OPEN |
| box_angle_terms | OWE-10700 | OPEN_PROOF_OBLIGATION | 2 | - | B-GEO | OPEN |
| canonical_admissibility_pricing_functional_terms | OWE-09 | DISCHARGED_PROOF_OBLIGATION | 1 | - | B-GEO | OPEN |
| capacity_conservation_terms | OWE-15 | PRICED_PROOF_OBLIGATION | 2 | R4 | - | NEEDED DER-14600 |
| carrying_criterion_sufficiency_terms | OWE-26 | DISCHARGED_PROOF_OBLIGATION | 1 | R3 | - | OPEN |
| causal_poset_window_terms | IMG-02 | PLANNED_STAGE | 1 | - | B-PHYS | OPEN |
| circle_haar_integral_terms | OWE-48 | OPEN_PROOF_OBLIGATION | 1 | R5 | - | OPEN |
| class_count_representative_length_terms | OWE-27 | DISCHARGED_PROOF_OBLIGATION | 1 | R7 | - | DISCHARGED_BY DER-14851 |
| clock_phase_calibration_terms | OWE-10709 | SUPPLIED_HOST_TERMS | 2 | - | NONE | OPEN |
| complex_matrix_host_terms | OWE-61 | DISCHARGED_PROOF_OBLIGATION | 1 | - | B-PHYS | OPEN |
| composite_tensor_pairing_terms | IMG-05 | PLANNED_STAGE | 1 | - | B-PHYS | OPEN |
| computable_decider_class_bridge | OWE-63 | DISCHARGED_PROOF_OBLIGATION | 1 | R7 | - | OPEN |
| cook_levin_import | OWE-52 | DISCHARGED_PROOF_OBLIGATION | 1 | R7 | - | OPEN |
| coprime_counting_terms | OWE-10306 | SUPPLIED_HOST_TERMS | 2 | - | B-PHYS | NEEDED DER-14601 |
| cost_bound_attainment_terms | OWE-41 | DISCHARGED_PROOF_OBLIGATION | 1 | R3 | - | OPEN |
| de_bruijn_window_sequence_terms | OWE-43 | DISCHARGED_PROOF_OBLIGATION | 1 | R4 | - | OPEN |
| decidable_carrier_equality_terms | OWE-45 | DISCHARGED_PROOF_OBLIGATION | 1 | R2 | - | DISCHARGED_BY DER-403 |
| declared_regularity_constant_terms | OWE-50 | DISCHARGED_PROOF_OBLIGATION | 1 | - | B-EXT | OPEN |
| declared_scalar_walk_terms | OWE-10601 | OPEN_PROOF_OBLIGATION | 2 | - | B-PHYS | NEEDED DER-14702 |
| demand_decidability_terms | OWE-21 | DISCHARGED_PROOF_OBLIGATION | 1 | R7 | - | DISCHARGED_BY DER-14851 |
| discrete_fisher_form_open_items | OWE-116 | PRICED_PROOF_OBLIGATION | 1 | R4 | - | OPEN |
| discrete_variational_stationarity_terms | IMG-06 | PLANNED_STAGE | 1 | - | B-PHYS | OPEN |
| dyadic_integer_thread_selection_terms | OWE-47 | PRICED_PROOF_OBLIGATION | 2 | R5 | - | NEEDED DER-14703 |
| eighth_seed_named_forms_terms | OWE-42 | DISCHARGED_PROOF_OBLIGATION | 1 | R3 | - | OPEN |
| engine_simulation_morphism_terms | OWE-24 | DISCHARGED_PROOF_OBLIGATION | 1 | R7 | - | OPEN |
| exchange_linear_forest_terms | OWE-20 | DISCHARGED_PROOF_OBLIGATION | 1 | R2 | - | OPEN |
| exchange_observation_character_connector | OWE-110 | DISCHARGED_PROOF_OBLIGATION | 1 | R2 | - | OPEN |
| exhaustion_step_keep_terms | OWE-40 | DISCHARGED_PROOF_OBLIGATION | 1 | R3 | - | OPEN |
| external_witness_selD | OWE-117 | OPEN_PROOF_OBLIGATION | 1 | - | B-BRANCH | OPEN |
| f3_mean_value_witness_terms | OWE-204 | DISCHARGED_PROOF_OBLIGATION | 1 | - | B-EXT | OPEN |
| f4_real_gibbs_weight_terms | OWE-205 | OPEN_PROOF_OBLIGATION | 1 | - | B-EXT | OPEN |
| family_arrow_relations_terms | OWE-31 | DISCHARGED_PROOF_OBLIGATION | 1 | R6 | - | DISCHARGED_BY DER-14401 |
| finite_quantum_gate_model | OWE-60 | DISCHARGED_PROOF_OBLIGATION | 1 | - | B-PHYS | OPEN |
| fixed_interpreter_in_rewriting_model | OWE-55 | DISCHARGED_PROOF_OBLIGATION | 4 | R7 | - | OPEN |
| fold_transport_receipt | OWE-9300 | OPEN_PROOF_OBLIGATION | 1 | - | B-GEO | OPEN |
| frame_additivity_terms | IMG-04 | PLANNED_STAGE | 1 | - | B-PHYS | OPEN |
| gauge_group_fiber_terms | IMG-07 | PLANNED_STAGE | 1 | - | B-PHYS | OPEN |
| heterogeneous_crossing_carrier_terms | OWE-29 | DISCHARGED_PROOF_OBLIGATION | 1 | R6 | - | DISCHARGED_BY DER-14301 |
| heterogeneous_family_closure_terms | OWE-32 | DISCHARGED_PROOF_OBLIGATION | 1 | R6 | - | DISCHARGED_BY DER-14401 |
| higher_simplicial_carrier_terms | IMG-01 | PLANNED_STAGE | 1 | - | B-GEO | OPEN |
| hinge_orientation_gluing_terms | OWE-10709 | SUPPLIED_HOST_TERMS | 2 | - | NONE | OPEN |
| holonomy_root_choice_terms | OWE-28 | DISCHARGED_PROOF_OBLIGATION | 1 | R6 | - | PRICED (WLEM / DER-14502) |
| infinite_completion_terms | OWE-10 | OPEN_PROOF_OBLIGATION | 1 | R5 | - | OPEN |
| inner_axis_exchange_terms | OWE-10310 | SUPPLIED_HOST_TERMS | 1 | - | B-PHYS | OPEN |
| inner_separability_terms | OWE-10304 | SUPPLIED_HOST_TERMS | 2 | - | B-PHYS | NEEDED DER-14600 |
| inner_slot_independence_terms | OWE-10310 | SUPPLIED_HOST_TERMS | 2 | - | B-PHYS | OPEN |
| integer_thread_discrete_topology_terms | OWE-47 | PRICED_PROOF_OBLIGATION | 2 | R5 | - | NEEDED DER-14703 |
| internal_syntax_encoding_terms | IMG-10 | PLANNED_STAGE | 1 | R7 | - | OPEN |
| karp_np_completeness | OWE-53 | DISCHARGED_PROOF_OBLIGATION | 1 | R7 | - | OPEN |
| located_relation_terms | OWE-44 | PRICED_PROOF_OBLIGATION | 1 | R2 | - | OPEN |
| lorentzian_interval_terms | OWE-10600 | OPEN_PROOF_OBLIGATION | 6 | - | B-PHYS, NONE | NEEDED DER-14700 |
| marked_neighbourhood_graph_behavioural_quotient | OWE-114 | DISCHARGED_PROOF_OBLIGATION | 1 | R6 | - | OPEN |
| marked_neighbourhood_graph_large_n_variety | OWE-115 | DISCHARGED_PROOF_OBLIGATION | 1 | R6 | - | OPEN |
| marked_neighbourhood_graph_not_connected | OWE-113 | DISCHARGED_PROOF_OBLIGATION | 1 | R6 | - | OPEN |
| marked_neighbourhood_graph_open_items | OWE-111 | DISCHARGED_PROOF_OBLIGATION | 0 | - | - | OPEN |
| marked_neighbourhood_graph_source_text | OWE-111 | DISCHARGED_PROOF_OBLIGATION | 1 | R6 | - | OPEN |
| marked_neighbourhood_graph_step_bound | OWE-112 | DISCHARGED_PROOF_OBLIGATION | 1 | R6 | - | OPEN |
| metric_simplex_edge_table_terms | OWE-10709 | SUPPLIED_HOST_TERMS | 2 | - | NONE | OPEN |
| mixing_weight_keeping_terms | OWE-10300 | OPEN_PROOF_OBLIGATION | 2 | - | B-PHYS | OPEN |
| multi_round_law_and_repair_persistence_terms | OWE-13 | PRICED_PROOF_OBLIGATION | 2 | R3 | - | OPEN |
| obstruction_witness_under_closure_terms | OWE-33 | DISCHARGED_PROOF_OBLIGATION | 1 | R6 | - | DISCHARGED_BY DER-14502 |
| operational_witness_acquisition_invocation_terms | OWE-07 | PRICED_PROOF_OBLIGATION | 2 | R3 | - | OPEN |
| ordered_pair_edge_cochain_translation_terms | OWE-37 | DISCHARGED_PROOF_OBLIGATION | 1 | - | B-GEO | OPEN |
| p_versus_np_open_question | OWE-51 | OPEN_PROOF_OBLIGATION | 1 | R7 | - | OPEN |
| parseval_l2_pairing_terms | IMG-03 | PLANNED_STAGE | 1 | - | B-PHYS | OPEN |
| partition_preserving_recoding_terms | OWE-10302 | DISCHARGED_PROOF_OBLIGATION | 1 | - | B-PHYS | OPEN |
| path_amplitude_carrier | OWE-118 | SUPPLIED_HOST_TERMS | 9 | R3, R4 | B-PHYS | OPEN |
| pg_r_gap_diamond_to_root_terms | OWE-05 | OPEN_PROOF_OBLIGATION | 1 | R1 | - | OPEN |
| pg_r_gap_genesis_to_window_terms | OWE-06 | PRICED_PROOF_OBLIGATION | 1 | R3 | - | OPEN |
| phi1_coefficient_dichotomy | OWE-58 | DISCHARGED_PROOF_OBLIGATION | 1 | - | B-GEO | OPEN |
| physical_unit_identification_terms | OWE-10309 | SUPPLIED_HOST_TERMS | 2 | - | B-PHYS | OPEN |
| presentation_family_search_hardness_open_question | OWE-119 | DISCHARGED_PROOF_OBLIGATION | 1 | R7 | - | OPEN |
| presentation_record_equality_terms | OWE-30 | DISCHARGED_PROOF_OBLIGATION | 1 | R6 | - | DISCHARGED_BY DER-14300 |
| primitive_dyadic_root_tower_terms | OWE-49 | DISCHARGED_PROOF_OBLIGATION | 1 | R5 | - | OPEN |
| pythagorean_normal_rotation_terms | OWE-10709 | SUPPLIED_HOST_TERMS | 2 | - | NONE | OPEN |
| quarter_turn_invariance_terms | OWE-10301 | SUPPLIED_HOST_TERMS | 3 | - | B-PHYS | OPEN |
| ratio_only_observation_terms | OWE-10308 | SUPPLIED_HOST_TERMS | 1 | - | B-PHYS | OPEN |
| real_analysis_host_terms | OWE-46 | OPEN_PROOF_OBLIGATION | 8 | R3, R4, R5 | B-PHYS, B-EXT | OPEN |
| reciprocity_terms | OWE-14 | PRICED_PROOF_OBLIGATION | 2 | R4 | - | NEEDED DER-14600 |
| record_totals_map_terms | OWE-35 | DISCHARGED_PROOF_OBLIGATION | 1 | R3 | - | DISCHARGED_BY DER-14202 |
| recovered_claim_intake_2026_11_16 | OWE-3000 | OPEN_PROOF_OBLIGATION | 2401 | - | B-INTAKE | OPEN |
| rule_label_map_capability_terms | OWE-25 | DISCHARGED_PROOF_OBLIGATION | 1 | R7 | - | OPEN |
| ruler_presentation_terms | OWE-10707 | OPEN_PROOF_OBLIGATION | 4 | - | B-GEO, NONE | NEEDED DER-14701 |
| short_certificate_length_for_reach | OWE-10900 | DISCHARGED_PROOF_OBLIGATION | 1 | R7 | - | OPEN |
| simplicial_metric_edge_terms | IMG-08 | PLANNED_STAGE | 1 | - | B-PHYS | OPEN |
| snf_retirement_intake_2026_11_17 | OWE-7999 | OPEN_PROOF_OBLIGATION | 72 | - | B-INTAKE | OPEN |
| split_colouring_domain_terms | OWE-38 | DISCHARGED_PROOF_OBLIGATION | 1 | R3 | - | OPEN |
| sqrt2_homogeneity_terms | OWE-17 | DISCHARGED_PROOF_OBLIGATION | 1 | R4 | - | OPEN |
| sqrt2_scalar_action_terms | OWE-16 | OPEN_PROOF_OBLIGATION | 2 | R4 | - | OPEN |
| stake_rule_readings_terms | OWE-23 | DISCHARGED_PROOF_OBLIGATION | 1 | R6 | - | OPEN |
| stake_weaker_than_uniform_terms | OWE-39 | DISCHARGED_PROOF_OBLIGATION | 1 | R6 | - | OPEN |
| standard_complexity_class_equivalence | OWE-62 | DISCHARGED_PROOF_OBLIGATION | 2 | R7 | - | OPEN |
| su2_ladder_terms | OWE-10702 | OPEN_PROOF_OBLIGATION | 1 | - | B-GEO | OPEN |
| su2_racah_terms | OWE-10703 | OPEN_PROOF_OBLIGATION | 1 | - | B-GEO | OPEN |
| ten_stick_carrier_and_period_four_necessity_terms | OWE-08 | OPEN_PROOF_OBLIGATION | 2 | R6 | - | OPEN |
| tm0_output_form_open | OWE-57 | DISCHARGED_PROOF_OBLIGATION | 1 | R7 | - | OPEN |
| tm_cost_model_laws | OWE-54 | DISCHARGED_PROOF_OBLIGATION | 4 | R7 | - | OPEN |
| transcript_evaluator_converse_terms | OWE-18 | DISCHARGED_PROOF_OBLIGATION | 1 | R4 | - | DISCHARGED_BY DER-14801 |
| translation_event_list_selection_terms | OWE-34 | PRICED_PROOF_OBLIGATION | 1 | R3 | - | NEEDED DER-14202 |
| unary_check_converse_terms | OWE-22 | DISCHARGED_PROOF_OBLIGATION | 1 | R7 | - | DISCHARGED_BY DER-14802 |
| unbounded_fresh_mark_supply | OWE-56 | SUPPLIED_HOST_TERMS | 1 | R7 | - | OPEN |
| undone_excluded_middle_terms | OWE-36 | DISCHARGED_PROOF_OBLIGATION | 1 | R3 | - | OPEN |
| univalent_identity_host_terms | OWE-350 | OPEN_PROOF_OBLIGATION | 1 | R6 | - | NEEDED DER-14302 |
| wdp_ch01_d03_full_represented_world_bridge_terms | OWE-12 | OPEN_PROOF_OBLIGATION | 2 | R6 | B-AUDIT | OPEN |
| weight_as_probability_terms | OWE-10305 | SUPPLIED_HOST_TERMS | 2 | - | B-PHYS | OPEN |
