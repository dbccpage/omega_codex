# Cognitive warfare M17 to M35 registration

Side branch for the milestones M17 to M35 of the cognitive warfare migration, bulk-copied on 2026-11-17. One node per milestone, DER-10568 for M17 through DER-10586 for M35, in milestone order. The DAG binds one Lean module to a node, so the further modules of M24, M27, M28, and M29 have their own nodes, DER-10587 through DER-10602. M16 is DER-10563 through DER-10567 with OWE-8031, see der_10563_synthetic_trials.md.

A node is derived only when a check that the DAG validator admits binds it: a Lean receipt, or a Rust check under code/rust or code/cognitive_warfare/tests (the second directory admitted on 2026-11-17, on the owner's decision). The crate tests that exercise the Rust twin of a registered Lean module are that node's Rust checks, so those nodes are LEAN4_AND_RUST_VERIFIED; DER-10601 (InstitutionsCore) has no such test and stays LEAN4_VERIFIED. Milestones with only prose, or fixtures that no test reads, are owed.

| node | milestone | bucket | status | what binds it |
|---|---|---|---|---|
| DER-10568 | M17 | OWED | OPEN_PROOF_OBLIGATION | nothing yet |
| DER-10569 | M18 | OWED | OPEN_PROOF_OBLIGATION | crate tests do not read the copied files |
| DER-10570 | M19 | OWED | OPEN_PROOF_OBLIGATION | crate tests do not read the copied files |
| DER-10571 | M20 | OWED | OPEN_PROOF_OBLIGATION | crate tests do not read the copied files |
| DER-10572 | M21 | OWED | OPEN_PROOF_OBLIGATION | crate tests do not read the copied files |
| DER-10573 | M22 | OWED | OPEN_PROOF_OBLIGATION | crate tests do not read the copied files |
| DER-10574 | M23 | OWED | OPEN_PROOF_OBLIGATION | nothing yet |
| DER-10575 | M24 | DERIVED | LEAN4_AND_RUST_VERIFIED | `CognitiveWarfare.Source.AdaptiveQueries`, 16 theorems; 2 crate test files |
| DER-10576 | M25 | DERIVED | LEAN4_AND_RUST_VERIFIED | `CognitiveWarfare.Source.BoundedLoss`, 135 theorems; 10 crate test files |
| DER-10577 | M26 | DERIVED | LEAN4_AND_RUST_VERIFIED | `CognitiveWarfare.Source.PairwiseGlobalObstruction`, 3 theorems; 1 crate test file |
| DER-10578 | M27 | DERIVED | LEAN4_AND_RUST_VERIFIED | `CognitiveWarfare.Source.ContextGraphBoundary`, 18 theorems; 1 crate test file |
| DER-10579 | M28 | DERIVED | LEAN4_AND_RUST_VERIFIED | `CognitiveWarfare.Source.JointReportStopping`, 8 theorems; 1 crate test file |
| DER-10580 | M29 | DERIVED | LEAN4_AND_RUST_VERIFIED | `CognitiveWarfare.Source.Divergence`, 16 theorems, code/rust/tests/cw_divergence.rs |
| DER-10581 | M30 | OWED | OPEN_PROOF_OBLIGATION | nothing yet |
| DER-10582 | M31 | OWED | OPEN_PROOF_OBLIGATION | nothing yet |
| DER-10583 | M32 | OWED | OPEN_PROOF_OBLIGATION | nothing yet |
| DER-10584 | M33 | OWED | OPEN_PROOF_OBLIGATION | nothing yet |
| DER-10585 | M34 | OWED | OPEN_PROOF_OBLIGATION | nothing yet |
| DER-10586 | M35 | OWED | OPEN_PROOF_OBLIGATION | nothing yet |
| DER-10587 | M24 | DERIVED | LEAN4_AND_RUST_VERIFIED | `CognitiveWarfare.Source.CapBoundedElimination`, 3 theorems; 1 crate test file |
| DER-10588 | M24 | DERIVED | LEAN4_AND_RUST_VERIFIED | `CognitiveWarfare.Source.CertifiedGuardedTransitionPlanner`, 5 theorems; 1 crate test file |
| DER-10589 | M24 | DERIVED | LEAN4_AND_RUST_VERIFIED | `CognitiveWarfare.Source.CheckedArchive`, 2 theorems; 1 crate test file |
| DER-10590 | M24 | DERIVED | LEAN4_AND_RUST_VERIFIED | `CognitiveWarfare.Source.FinitePrefixBudget`, 2 theorems; 1 crate test file |
| DER-10591 | M24 | DERIVED | LEAN4_AND_RUST_VERIFIED | `CognitiveWarfare.Source.InterventionPlanning`, 43 theorems; 1 crate test file |
| DER-10592 | M24 | DERIVED | LEAN4_AND_RUST_VERIFIED | `CognitiveWarfare.Source.MinimumRSI`, 5 theorems; 1 crate test file |
| DER-10593 | M27 | DERIVED | LEAN4_AND_RUST_VERIFIED | `CognitiveWarfare.Source.FiniteSupportGluing`, 18 theorems; 1 crate test file |
| DER-10594 | M28 | DERIVED | LEAN4_AND_RUST_VERIFIED | `CognitiveWarfare.Source.LatencyEndpoints`, 62 theorems; 1 crate test file |
| DER-10595 | M28 | DERIVED | LEAN4_AND_RUST_VERIFIED | `CognitiveWarfare.Source.ReportFibers`, 19 theorems; 6 crate test files |
| DER-10596 | M28 | DERIVED | LEAN4_AND_RUST_VERIFIED | `CognitiveWarfare.Source.ReportGroundedRanking`, 33 theorems; 1 crate test file |
| DER-10597 | M28 | DERIVED | LEAN4_AND_RUST_VERIFIED | `CognitiveWarfare.Source.SharedReportRanking`, 6 theorems; 1 crate test file |
| DER-10598 | M28 | DERIVED | LEAN4_AND_RUST_VERIFIED | `CognitiveWarfare.Source.WholeFiberAcceptance`, 3 theorems; 1 crate test file |
| DER-10599 | M29 | DERIVED | LEAN4_AND_RUST_VERIFIED | `CognitiveWarfare.Source.FiberMinimax`, 3 theorems; 1 crate test file |
| DER-10600 | M29 | DERIVED | LEAN4_AND_RUST_VERIFIED | `CognitiveWarfare.Source.InquiryBoundary`, 8 theorems; 1 crate test file |
| DER-10601 | M29 | DERIVED | LEAN4_VERIFIED | `CognitiveWarfare.Source.InstitutionsCore`, 8 theorems |
| DER-10602 | M29 | DERIVED | LEAN4_AND_RUST_VERIFIED | `CognitiveWarfare.Source.ProofKnowledgeObligations`, 5 theorems; 1 crate test file |
| OWE-8032 | M25..M27 | OWED | OPEN_PROOF_OBLIGATION | nothing yet |
| OWE-8033 | M18 | OWED | OPEN_PROOF_OBLIGATION | Rust port, Rust check tests/papers_009_011.rs; no Lean node to discharge it |
| OWE-8034 | M29 | OWED | OPEN_PROOF_OBLIGATION | nothing yet |

## Notes copied for M19 to M22

- DER-10570 (M19): binary_comparison_parity, checked_archive_memory, combined_admission_horizon, comparison_evidence, correction_window_enclosure, declared_comparison_entailment, distinguishing_update_words, finite_comparison_alphabet, finite_stream_seed_product, first_covered_change, future_equivalence_partition, future_memory_capacity, hold_sync_horizon, intervention_distinguishing_certificates, joint_comparison_defect, joint_report_stopping, latency_comparison_coverage, memory_update_correspondence, minimum_rsi, mixed_admission_budget, report_fibers_update_words, report_grounded_ranking, report_order_descent, report_sufficiency, shared_report_ranking, uniform_sync_horizon.
- DER-10571 (M20): action_dependent_query_planning, adaptive_query_depth, certified_guarded_transition_planner, coarsest_intervention_quotient, exact_intervention_quotient, finite_prefix_budget, guarded_update_invariant, intervention_abstraction, intervention_correction_window, intervention_cost_certificate, intervention_enclosure_deadline, intervention_enclosure_threshold, intervention_enclosure_updates, intervention_refusal_certificate, intervention_transition_support, latency_detection_deadline, latency_endpoints, query_obstruction_witness.
- DER-10572 (M21): balanced_erasure_recovery, binary_report_deficiency, bounded_loss_variation, cross_fiber_dual_bound, deficiency_composition, deficiency_decision, deficiency_event_certificates, deficiency_lp_certificates, deficiency_primal_certificate, deficiency_simplex, least_favorable_erasure, least_favorable_prior, minimax_erasure_layers, minimax_fiber_recovery, point_fiber_deficiency, priced_recovery_certificate, priced_recovery_columns, prior_erasure_marginals, prior_fiber_recovery, prior_point_fiber_deficiency, prior_support_erasure, prior_weighted_deficiency, recovery_directional_perturbation, recovery_optimal_segment, recovery_optimality_conditions, recovery_perturbation_bounds, recovery_prior_certificate, report_classification_deficiency, report_recovery_lower_bound, report_recovery_upper_bound, stochastic_risk_transfer, strongest_pair_recovery_bound, task_compression_deficiency, uniform_support_erasure, weighted_profile_defect.
- DER-10573 (M22): archived_born_support, archived_ray_parity, bag_decomposed_probabilistic_repair, biased_cycle_feasibility, biased_cycle_parity_reduction, binary_cycle_feasibility, cap_bounded_elimination, cochain_exactness, cochain_rewiring, common_separator_probabilistic_repair, complete_cycle_repair, componentwise_probabilistic_repair, context_graph_boundary, cycle_contextual_fraction, delayed_cochain_defect, elimination_bags_probabilistic_repair, fill_free_elimination, finite_support_gluing, fractional_separator_packing, odd_cycle_repair, one_click_matching, pairwise_global_obstruction, probabilistic_gluing, probabilistic_running_intersection, rational_chsh_gluing, running_intersection_gluing, running_intersection_local_repair, two_context_probabilistic_repair.

## Not carried

- OWE-8032: WeightedProfileDefect, RationalChshGluing, BinaryCycleFeasibility, OneClickGluing, and CochainExactness use core Rat and grind, which bring in Classical.choice.
- OWE-8033: the Python replays of the Bell next-20 receipt and of papers 009 to 011. They are ported to Rust in code/cognitive_warfare (2026-11-17); tests/papers_009_011.rs is its Rust check, but the validator records a discharge only through a DERIVED node with Lean theorems and none checks the port, so the node stays open.
- OWE-8034: CognitiveWarfare.Source.Institution builds, but it imports Std.Tactic, whose source the receipt checker cannot hash, and its bytes are pinned by the crate. The import was dropped from MinimumRSI, PairwiseGlobalObstruction, and ProofKnowledgeObligations, which build without it.

No new axiom is declared. Lean receipts are in dag/derivations/cw_migration/lean_receipts/.
