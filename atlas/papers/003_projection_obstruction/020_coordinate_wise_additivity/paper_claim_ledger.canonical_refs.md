# Canonical Aleph references — 020_coordinate_wise_additivity (Wave 6 snippet, append to paper_claim_ledger.md; manuscript not overwritten)

AuthorityEffect: None. GenesisEffect: None. Base main `3deaf5d7118b78a2363fbbbf427c6af3741238d1`. Full rows: `fm/lean/Aleph/Discovery/projection_obstruction_crosswalk.tsv`. Discovery-declaration rows (807) are in the crosswalk, not repeated here.

| claim_id | verified | disposition | canonical_module | canonical_declaration | remaining_obligation |
|---|---|---|---|---|---|
| C1 | ASSUMED | CONDITIONAL | 0.4.1.3.0.CoordinateWiseGauge;0.4.1.6.0.SignedCoordinateGauge;0.4.1.7.1.OrbitWeights | coord_nat_l1_weighted;coord_int_l1_weighted;orbit_weighted_total;transitivity_forces_uniform_total | model H2 permutation action and H4 graph orbits in Lean (Mathlib side) |
| C2 | ASSUMED | CONDITIONAL | 0.4.1.0.0.IntegerCochains | Cochain1;d0;d1 | real cochain carrier is Mathlib-side Term |
| C3 | ASSUMED | CONDITIONAL |  |  | none; priced Term |
| C4 | ASSUMED | CONDITIONAL | 0.4.1.3.0.CoordinateWiseGauge | CoordNatL1.basis_equal | derive basis_equal from permutation invariance (signed owner swap_weights_equal is finite analogue) |
| C5 | ASSUMED | EXISTING_OWNER | 0.4.1.3.0.CoordinateWiseGauge;0.4.1.4.0.ReplicaAdditivity | CoordNatL1.disjoint_add;ReplicaAdditive;replica_sum | none finite; real form Term |
| C6 | ASSUMED | CONDITIONAL | 0.4.1.7.0.GraphAutomorphisms;0.4.1.7.1.OrbitWeights | path_orbit_weights_equal;graph_invariance_eq_weights | general graph automorphism action |
| C7 | ASSUMED | EXISTING_OWNER | 0.4.1.6.0.SignedCoordinateGauge | CoordIntL1.abs_hom;RatGauge.hom0/hom1 | real form Mathlib-side |
| C8 | ASSUMED | CONDITIONAL | 0.4.1.3.0.CoordinateWiseGauge;0.4.1.6.0.SignedCoordinateGauge | coord_nat_l1_weighted;coord_int_l1_weighted;rat_weighted;coordWeighted_weights_unique (W2) | real Theorem 1 Mathlib-side; finite uniqueness discharged W2 |
| C9 | ASSUMED | CONDITIONAL | 0.4.1.7.1.OrbitWeights;0.4.1.11.0.MaximalGaugeEndpoint | orbit_weighted_total;uniform_weight_of_orbit | orbit derivation from Aut(G) |
| C10 | ASSUMED | CONDITIONAL | 0.4.1.7.1.OrbitWeights | transitivity_forces_uniform_total | real form; finite collapse proved |
| C11 | CHECKED | EXISTING_OWNER | 0.4.1.3.0.CoordinateWiseGauge | orbit_weighted_replay | none |
| C12a | ASSUMED | CONDITIONAL | 0.4.1.11.3.GaugeCountermodels (body unfetched 429; predecessor Discovery/GaugeCountermodels) | maxGauge_not_sepAdd;weightedGauge_not_sym;coupledGauge_not_edge_local;ce1..ce4 in 0.4.1.3.0 | formalize actual real witnesses Mathlib-side |
| C12b | CONJECTURE | OPEN | 0.4.1.11.3.GaugeCountermodels (unfetched) | indGauge_not_homog;cap_not_abs_homogeneous (finite analogues, p outside range) | match weakened premise and parameter range; do not promote |
| C13 | CONJECTURE | OPEN |  |  | formalize exact comparison; fixed-profile non-descent withdrawn |
| C14 | PROVED | EXISTING_OWNER | 0.4.1.3.0.CoordinateWiseGauge | fixed_profile_factors | none |
| C15 | CHECKED | EXISTING_OWNER | 0.4.1.3.0.CoordinateWiseGauge | unweighted_report_hides_orbit_weights;unweighted_report_does_not_decode_weights | no cross-graph promotion |
| C16 | ASSUMED | CONDITIONAL | 0.4.1.6.0.SignedCoordinateGauge | l1_and_l2sq_same_zero;equal_zero_kernel_different_geometry | EPK connection interpretive |
| C17 | CONJECTURE | OPEN |  |  | supply bridge; no implication established |
| GS-000 | BLOCKED | DUPLICATE |  |  | not a claim; no promotion |
