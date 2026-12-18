# Canonical Aleph references — 030_m_compatible_gauge_classification (Wave 6 snippet, append to paper_claim_ledger.md; manuscript not overwritten)

AuthorityEffect: None. GenesisEffect: None. Base main `3deaf5d7118b78a2363fbbbf427c6af3741238d1`. Full rows: `fm/lean/Aleph/Discovery/projection_obstruction_crosswalk.tsv`. Discovery-declaration rows (807) are in the crosswalk, not repeated here.

| claim_id | verified | disposition | canonical_module | canonical_declaration | remaining_obligation |
|---|---|---|---|---|---|
| 1 | ASSUMED | CONDITIONAL | 0.4.1.11.0.MaximalGaugeEndpoint;0.4.1.11.4.MCompatibleGauge (unfetched) | direction_independence;gauge_proportional_of_split;greatest_monoid_least_gauge_class (W2) | poset/presheaf wrapper Mathlib-side |
| 2 | ASSUMED | CONDITIONAL | 0.4.1.0.0.IntegerCochains | Cochain1 | Mathlib-side carrier |
| 2b | BLOCKED | DUPLICATE |  |  | not claimed |
| 3 | ASSUMED | CONDITIONAL | 0.4.1.11.4.MCompatibleGauge (unfetched; predecessor Compat) | Compat (predecessor);compat_comp;compat_scale (W2 in 11.0) | verify 11.4 body after 429; absorb compat closure there if absent |
| 4 | ASSUMED | CONDITIONAL |  |  | Mathlib-side imported Term |
| 5 | PROVED | EXISTING_OWNER | 0.4.1.11.4.MCompatibleGauge (unfetched; predecessor order_reversal);0.4.1.11.0.MaximalGaugeEndpoint | order_reversal (predecessor);greatest_monoid_least_gauge_class (W2) | verify 11.4 body |
| 6 | ASSUMED | CONDITIONAL | 0.4.1.11.0.MaximalGaugeEndpoint | direction_independence;gauge_proportional_of_split;second_axis_has_no_unit_split | Hahn-Banach Mathlib-side |
| 7 | ASSUMED | CONDITIONAL |  |  | imported Term |
| 8 | ASSUMED | CONDITIONAL | 0.4.1.12.1.PlanarRotationGauge | sphere_const_of_unit_transitive;gauge_of_unit_transitive | group action instantiation Mathlib-side |
| 9 | ASSUMED | CONDITIONAL | 0.4.1.12.1.PlanarRotationGauge | so2_circle_const;quarterTurn_invariance_not_select (W2 countermodel to finite subgroup) | SO(k) bridge Mathlib-side; finite rotations do not suffice |
| 10 | ASSUMED | CONDITIONAL | 0.4.1.11.4.MCompatibleGauge (unfetched);0.4.1.6.0.SignedCoordinateGauge | signedPerm_iff;signedPerm_not_select (predecessor k=2) | real body classification Mathlib-side |
| 11 | ASSUMED | CONDITIONAL | 0.4.1.11.4.MCompatibleGauge (unfetched) | diagCompat_of_mono;spike_diagCompat;spike_not_mono (predecessor) | Rat/real converse |
| 12 | ASSUMED | CONDITIONAL | 0.4.1.11.4.MCompatibleGauge (unfetched) | diagCompat_of_mono (predecessor, diagonal form) | positive vs signed diagonal distinction in real form |
| 13 | ASSUMED | CONDITIONAL |  |  | imported Term |
| 14 | ASSUMED | CONDITIONAL | 0.4.1.11.3.GaugeCountermodels (unfetched) | cptp_monotone_not_select_finite;monotone_scale (predecessor) | PCC quotient bridge; P3 parenthetical in 030 contradicts Ex3.6 (correction recorded) |
| 15 | PROVED | EXISTING_OWNER | 0.4.1.11.4.MCompatibleGauge (unfetched) | trivial_admits_all (predecessor) | verify 11.4 body |
| 16 | ASSUMED | CONDITIONAL | 0.4.1.11.0.MaximalGaugeEndpoint | direction_independence | Mathlib-side norming |
| 17 | ASSUMED | CONDITIONAL | 0.4.1.11.0.MaximalGaugeEndpoint;0.4.1.12.3.EdgeDecomposition | gauge_proportional_of_split;separable_of_prefix_split | wrapper Mathlib-side |
| 18 | CHECKED | CONDITIONAL | 0.4.1.3.0.CoordinateWiseGauge | orbit_weighted_replay (13 vs 10 variant) | ledger fixture not replayed; values differ by fixture |
| 19 | ASSUMED | CONDITIONAL | 0.4.1.11.1.GaugeIndependenceWitnesses;0.4.1.11.4.MCompatibleGauge (unfetched) | p1_necessity..p4_necessity (predecessor);max_not_additive;zero_not_faithful;weighted_not_one_scalar | real necessity form |
| 20 | ASSUMED | CONDITIONAL | 0.4.1.11.0.MaximalGaugeEndpoint;0.4.1.6.0.SignedCoordinateGauge | uniform_weight_of_orbit;coordWeighted_weights_unique (W2);compat_not_literal_unique (W2) | normalization must be stated; literal uniqueness refuted |
| 21 | ASSUMED | CONDITIONAL | 0.4.1.11.4.MCompatibleGauge (unfetched) | prop71_two_edge (predecessor) | general form |
| 22 | ASSUMED | CONDITIONAL | 0.4.1.12.3.EdgeDecomposition | separable_of_prefix_split | weak decomposability needs extra hypotheses |
| 23 | CONJECTURE | OPEN |  |  | open |
| 24 | ASSUMED | CONDITIONAL |  |  | priced Term |
| 25 | ASSUMED | CONDITIONAL |  |  | priced Term |
| GS-001 | BLOCKED | DUPLICATE |  |  | not a claim |
