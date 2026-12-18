# Canonical Aleph references — 060_covering_edge_descent_to_functorial_presheaves (Wave 6 snippet, append to paper_claim_ledger.md; manuscript not overwritten)

AuthorityEffect: None. GenesisEffect: None. Base main `3deaf5d7118b78a2363fbbbf427c6af3741238d1`. Full rows: `fm/lean/Aleph/Discovery/projection_obstruction_crosswalk.tsv`. Discovery-declaration rows (807) are in the crosswalk, not repeated here.

| claim_id | verified | disposition | canonical_module | canonical_declaration | remaining_obligation |
|---|---|---|---|---|---|
| PO001-C01 | ASSUMED | CONDITIONAL |  | Aleph.Discovery.DiamondFunctor | canonical presheaf owner or keep Discovery; do not promote structure as theorem |
| PO001-C02 | PROVED | CONDITIONAL | fm/lean/Aleph/0.4.1.13.3.Gluing | Pfp.diamond_completion_exists_unique; CoveringHigher.flatness_is_the_triple_condition | general chain induction |
| PO001-C03 | PROVED | CONDITIONAL | fm/lean/Aleph/0.4.1.13.0.CoveringDescent | CoveringDescent.diamond_path_independence | typed presheaf form |
| PO001-C04 | ASSUMED | OPEN |  |  | Mathlib-side bridge if wanted |
| PO001-C05 | PROVED | EXISTING_OWNER | fm/lean/Aleph/0.4.1.13.0.CoveringDescent | CoveringDescent.curvature | operator-valued form priced |
| PO001-C06 | PROVED | EXISTING_OWNER | fm/lean/Aleph/0.4.1.13.0.CoveringDescent | CoveringDescent.d1_d0_eq_curvature | operator form |
| PO001-C07 | PROVED | CONDITIONAL | fm/lean/Aleph/0.4.1.13.0.CoveringDescent | CoveringDescent.flat_iff_d1_d0_zero | typed form |
| PO001-C08 | PROVED | EXISTING_OWNER | fm/lean/Aleph/0.4.1.13.0.CoveringDescent | CoveringDescent.scalar_diamond_curvature |  |
| PO001-C09 | PROVED | CONDITIONAL | fm/lean/Aleph/0.4.1.13.0.CoveringDescent | CoveringDescent.d2_curvature_boundary | operator form |
| PO001-C10 | PROVED | EXISTING_OWNER | fm/lean/Aleph/0.4.1.13.3.Gluing | Pfp.payload_factors; Pfp.curvature_not_factor_through_payload; CoveringHigher.payload_green_curvature_red |  |
| PO001-C11 | PROVED | CONDITIONAL | fm/lean/Aleph/0.4.1.13.0.CoveringDescent | CoveringDescent.delta2_curvature_zero; CoveringHigher.cech_cocycle_without_generic_h2 | operator-valued delta2 |
| PO001-C12 | REFUTED | COUNTERMODEL | fm/lean/Aleph/0.4.1.13.0.CoveringDescent | CoveringDescent.delta2_delta1_residual_six | flat-complex or curved cohomology (C15) |
| PO001-C13 | ASSUMED | OPEN |  |  | interpretive; no promotion |
| PO001-C14 | ASSUMED | OPEN |  |  | keep fence |
| PO001-C15 | CONJECTURE | OPEN | fm/lean/Aleph/0.4.1.13.11.CoveringHigherSynthesis | CoveringHigher.cech_cocycle_without_generic_h2 (fence) | construct curved cohomology or restrict to flat |
| PO001-C16 | PROVED | CONDITIONAL | fm/lean/Aleph/Discovery/CoveringClaimGaps.lean | Aleph.Discovery.po001_c16 | rewire M2 to Mat2 owner before promotion; all-degree algebra |
| PO001-C17 | PROVED | CONDITIONAL | fm/lean/Aleph/0.4.1.13.3.Gluing | Pfp.four_term_comparison | typed 2-categorical form |
| PO001-C18 | PROVED | CONDITIONAL | fm/lean/Aleph/Discovery/CoveringClaimGaps.lean | Aleph.Discovery.po001_c18 | finite LP duality at matrix scale |
| PO001-C19 | PROVED | CONDITIONAL | fm/lean/Aleph/Discovery/CoveringClaimGaps.lean | Aleph.Discovery.po001_c19 | general cover/gauge orbit |
| PO001-C20 | PROVED | CONDITIONAL | fm/lean/Aleph/Discovery/CoveringClaimGaps.lean | Aleph.Discovery.po001_c20 | routing model fidelity |
| PO001-C21 | PROVED | CONDITIONAL | fm/lean/Aleph/Discovery/CoveringClaimGaps.lean | Aleph.Discovery.po001_c21 | DDC typed semantics |
| PO001-C22 | PROVED | CONDITIONAL | fm/lean/Aleph/Discovery/CoveringClaimGaps.lean | Aleph.Discovery.po001_c22 | measured separation premises for floors |
| PO001-C23 | PROVED | DUPLICATE | fm/lean/Aleph/Discovery/CoveringClaimGaps.lean | Aleph.Discovery.po001_c23 | delete duplicate curv/faceCurv on promotion |
| PO001-C24 | PROVED | CONDITIONAL | fm/lean/Aleph/0.4.1.13.3.Gluing | Pfp.bell_local_contexts_exist; Pfp.bell_no_global_extension; Discovery.po001_c24 (CHSH finite) | LP Gamma criterion |
| PO001-C25 | CHECKED | CONDITIONAL | fm/lean/Aleph/Discovery/CoveringClaimGaps.lean | Aleph.Discovery.po001_c25 | real sqrt bridge Math-side |
| PO001-C26 | PROVED | CONDITIONAL | fm/lean/Aleph/Discovery/CoveringClaimGaps.lean | Aleph.Discovery.po001_c26 | cyclotomic/SU2 form |
| PO001-C27 | PROVED | CONDITIONAL | fm/lean/Aleph/Discovery/CoveringClaimGaps.lean | Aleph.Discovery.po001_c27 | multiplicative form |
| OWNER-13.0.CoveringDescent | PROVED | EXISTING_OWNER | fm/lean/Aleph/0.4.1.13.13.0.CoveringDescent.lean |  | weighted_* are trivial arithmetic fixtures not solver theorems |
| OWNER-13.1.HigherCellOnset | PROVED | EXISTING_OWNER | fm/lean/Aleph/0.4.1.13.13.1.HigherCellOnset.lean |  | cokernel_two_same_as_060 duplicate restatement |
| OWNER-13.2.CertifiedHolonomy | PROVED | EXISTING_OWNER | fm/lean/Aleph/0.4.1.13.13.2.CertifiedHolonomy.lean |  |  |
| OWNER-13.3.Gluing | PROVED | EXISTING_OWNER | fm/lean/Aleph/0.4.1.13.13.3.Gluing.lean |  | delta2_delta1_residual_six weaker duplicate of 13.0 |
| OWNER-13.4.FiniteObstruction | PROVED | EXISTING_OWNER | fm/lean/Aleph/0.4.1.13.13.4.FiniteObstruction.lean |  |  |
| OWNER-13.5.ResidualDistance | PROVED | EXISTING_OWNER | fm/lean/Aleph/0.4.1.13.13.5.ResidualDistance.lean |  |  |
| OWNER-13.6.FiniteSupportGluing | PROVED | EXISTING_OWNER | fm/lean/Aleph/0.4.1.13.13.6.FiniteSupportGluing.lean |  |  |
| OWNER-13.7.CapBoundedElimination | PROVED | EXISTING_OWNER | fm/lean/Aleph/0.4.1.13.13.7.CapBoundedElimination.lean |  | family-exact only |
| OWNER-13.8.ContextGraphBoundary | PROVED | EXISTING_OWNER | fm/lean/Aleph/0.4.1.13.13.8.ContextGraphBoundary.lean |  | private archivedVertices leaks into public statements; restate via List.ofFn id or make public |
| OWNER-13.9.PairwiseGlobalObstruction | PROVED | EXISTING_OWNER | fm/lean/Aleph/0.4.1.13.13.9.PairwiseGlobalObstruction.lean |  |  |
| OWNER-13.10.CochainBoundary | PROVED | EXISTING_OWNER | fm/lean/Aleph/0.4.1.13.13.10.CochainBoundary.lean |  | consistent_global/join_certificate/chain_global trivial numeral theorems; 31s compile; not used as evidence in synthesis |
| OWNER-13.11.CoveringHigherSynthesis | PROVED | PROMOTED | fm/lean/Aleph/0.4.1.13.13.11.CoveringHigherSynthesis.lean |  | register import in Aleph.lean after 13.10 |
| W3-pairwise_agree_glues | PROVED | PROMOTED | fm/lean/Aleph/0.4.1.13.11.CoveringHigherSynthesis.lean | Aleph.CoveringHigher.pairwise_agree_glues | Aleph.lean import registration |
| W3-finite_support_defect_criterion | PROVED | PROMOTED | fm/lean/Aleph/0.4.1.13.11.CoveringHigherSynthesis.lean | Aleph.CoveringHigher.finite_support_defect_criterion | Aleph.lean import registration |
| W3-pairwise_satisfiable_not_joint | PROVED | PROMOTED | fm/lean/Aleph/0.4.1.13.11.CoveringHigherSynthesis.lean | Aleph.CoveringHigher.pairwise_satisfiable_not_joint | Aleph.lean import registration |
| W3-cycle_family_local_green_global_red | PROVED | PROMOTED | fm/lean/Aleph/0.4.1.13.11.CoveringHigherSynthesis.lean | Aleph.CoveringHigher.cycle_family_local_green_global_red | Aleph.lean import registration |
| W3-bell_local_green_global_red | PROVED | PROMOTED | fm/lean/Aleph/0.4.1.13.11.CoveringHigherSynthesis.lean | Aleph.CoveringHigher.bell_local_green_global_red | Aleph.lean import registration |
| W3-payload_green_curvature_red | PROVED | PROMOTED | fm/lean/Aleph/0.4.1.13.11.CoveringHigherSynthesis.lean | Aleph.CoveringHigher.payload_green_curvature_red | Aleph.lean import registration |
| W3-flatness_is_the_triple_condition | PROVED | PROMOTED | fm/lean/Aleph/0.4.1.13.11.CoveringHigherSynthesis.lean | Aleph.CoveringHigher.flatness_is_the_triple_condition | Aleph.lean import registration |
| W3-cech_cocycle_without_generic_h2 | PROVED | PROMOTED | fm/lean/Aleph/0.4.1.13.11.CoveringHigherSynthesis.lean | Aleph.CoveringHigher.cech_cocycle_without_generic_h2 | Aleph.lean import registration |
| W3-holonomy_exactness | PROVED | PROMOTED | fm/lean/Aleph/0.4.1.13.11.CoveringHigherSynthesis.lean | Aleph.CoveringHigher.holonomy_exactness | Aleph.lean import registration |
| W3-hollow_vs_filled_triangle | PROVED | PROMOTED | fm/lean/Aleph/0.4.1.13.11.CoveringHigherSynthesis.lean | Aleph.CoveringHigher.hollow_vs_filled_triangle | Aleph.lean import registration |
| W3-coefficient_dependence_of_exactness | PROVED | PROMOTED | fm/lean/Aleph/0.4.1.13.11.CoveringHigherSynthesis.lean | Aleph.CoveringHigher.coefficient_dependence_of_exactness | Aleph.lean import registration |
| W3-context_graph_boundary_exactness | PROVED | PROMOTED | fm/lean/Aleph/0.4.1.13.11.CoveringHigherSynthesis.lean | Aleph.CoveringHigher.context_graph_boundary_exactness | Aleph.lean import registration |
| W3-cap_search_none_is_family_exact | PROVED | PROMOTED | fm/lean/Aleph/0.4.1.13.11.CoveringHigherSynthesis.lean | Aleph.CoveringHigher.cap_search_none_is_family_exact | Aleph.lean import registration |
| W3-complementary_projection_dynamics | PROVED | PROMOTED | fm/lean/Aleph/0.4.1.13.11.CoveringHigherSynthesis.lean | Aleph.CoveringHigher.complementary_projection_dynamics | Aleph.lean import registration |
| W3-noncommuting_idempotents | PROVED | PROMOTED | fm/lean/Aleph/0.4.1.13.11.CoveringHigherSynthesis.lean | Aleph.CoveringHigher.noncommuting_idempotents | Aleph.lean import registration |
| W3-retraction_defect_separation | PROVED | PROMOTED | fm/lean/Aleph/0.4.1.13.11.CoveringHigherSynthesis.lean | Aleph.CoveringHigher.retraction_defect_separation | Aleph.lean import registration |
| W3-product_projector_dynamics | PROVED | PROMOTED | fm/lean/Aleph/0.4.1.13.11.CoveringHigherSynthesis.lean | Aleph.CoveringHigher.product_projector_dynamics | Aleph.lean import registration |
| W3-zero_residual_is_not_demand_fidelity | PROVED | PROMOTED | fm/lean/Aleph/0.4.1.13.11.CoveringHigherSynthesis.lean | Aleph.CoveringHigher.zero_residual_is_not_demand_fidelity | Aleph.lean import registration |
| W3-graded_square_fence | PROVED | PROMOTED | fm/lean/Aleph/0.4.1.13.11.CoveringHigherSynthesis.lean | Aleph.CoveringHigher.graded_square_fence | Aleph.lean import registration |
