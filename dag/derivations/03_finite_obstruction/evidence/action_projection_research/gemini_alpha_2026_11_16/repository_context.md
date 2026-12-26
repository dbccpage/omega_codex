# Current repository evidence, not a new derivation

Base commit: 00bf1c089ed52576bce8cdb9d73acad1b8951fc0; uncommitted DER-9161 slice is explicitly marked below.

{
  "id": "OWE-05",
  "code": "PG-R-GAP-DIAMOND-TO-ROOT",
  "title": "Pre-Genesis Diamond-to-Root Bridge Obligation",
  "bucket": "OWED",
  "status_detail": "OPEN_PROOF_OBLIGATION",
  "layer": "6_OWED_BRIDGES",
  "research_map_refs": [
    "N00",
    "N01",
    "N02"
  ],
  "statement": "OWED: In fm/lean/WitnessedDifference/BridgeObligationReductions.lean (DER-56), across all 16 binary relations rel2FromBits on a 2-endpoint carrier Bool, irreflexivity and off-diagonal inhabitedness hold iff rFF = false, rTT = false, and (rFT = true or rTF = true) (leaving only D2, D2rev, and S2Bool), with directed unmarked-to-marked root orientation (rTF = false) uniquely selecting D2 and symmetric apartness (rFT = rTF) uniquely selecting S2Bool (bipartite_mark_admission_uniquely_forces_root_cut_vs_singleton_obstruction). Conversely, on the supplied singleton comparison carrier Unit, no single binary relation rUU or indexed multi-channel family R : I -> Unit -> Unit -> Bool is simultaneously irreflexive and inhabited, every pure map f : Unit -> Bool collapses any irreflexive relation on Bool to false, and every observable difference channel obs i u1 != obs i u2 on Unit is false (indexed_unit_relation_and_profile_irrefl_obstruction), keeping the bipartite endpoint split S1 an explicit owed admission. This directed root-cut comparison belongs to the oriented route. The Unpointed floor in DER-800 uses a supplied free orbit. Directed normalization still requires selection. The mark is received at the presentation boundary. Receipt supplies no exterior object or authority. DER-9143 checks conditional denotation when the occurrence is supplied. The semantic license to supply the occurrence remains open.",
  "artifacts": {
    "doc_refs": [
      "dag/derivations/01_pregenesis/foundation_notes_research_map.md",
      "dag/derivations/01_pregenesis/der_19_evidence_minimal_chain_1_admission_ledger.md"
    ],
    "rust_checks": []
  },
  "unpriced_inputs_or_admissions": [
    "pg_r_gap_diamond_to_root_admission"
  ],
  "defines_admissions": [
    "pg_r_gap_diamond_to_root_admission"
  ]
}

{
  "id": "IMG-03",
  "code": "STAGE-06-L1-TO-L2-COMPLEX-AMPLITUDE-LIFT",
  "title": "L1-to-L2 Parseval Phase Bridge and Complex Hilbert Amplitude Emergence",
  "bucket": "IMAGINED",
  "status_detail": "PLANNED_STAGE",
  "layer": "7_IMAGINED_COSMOS_EXTENSION",
  "research_map_refs": [
    "N29",
    "N30",
    "N31"
  ],
  "statement": "Bridge discrete L1 cochain transport defects and cyclic C2/C4 phase holonomies to L2 inner-product amplitudes via discrete Fourier/Parseval duality on finite groupoids. Remains IMAGINED: integer polarization uniqueness (DER-82) requires pricing reciprocity (OWE-14), capacity conservation (OWE-15), and a fixed real-embedded sqrt(2) scalar action (OWE-16) to cross the Z[sqrt(2)] Galois plurality boundary (DER-80). OmegaCodex carrier: the pairing exists under capacity conservation (DER-84, DER-85: pairing_from_law); capacity conservation is a priced admission (OWE-15) refuted by the counting capacity (DER-85: countCapacity_violates_law); this node stays IMAGINED.",
  "artifacts": {
    "doc_refs": [
      "dag/derivations/01_pregenesis/foundation_notes_research_map.md"
    ],
    "rust_checks": []
  },
  "unpriced_inputs_or_admissions": [
    "parseval_l2_pairing_admission"
  ],
  "defines_admissions": [
    "parseval_l2_pairing_admission"
  ]
}

{
  "id": "DER-84",
  "code": "OWS-RECOVERY-CAPACITY-BOUND-AND-TWO-MOVES",
  "title": "Capacity Bound as an Integer Inequality and the Two Recovery Moves over Abstract Comparison Data: Upper Half to Law, Law to Bit Clause and S^2 <= 8, Law to Reciprocity, Polarized Pairing without Continuity",
  "bucket": "DERIVED",
  "status_detail": "LEAN4_AND_RUST_VERIFIED",
  "layer": "8_ONE_WAY_OF_SEEING_SEAM",
  "research_map_refs": [
    "N29",
    "N30",
    "N31"
  ],
  "statement": "In lean/OmegaCodex/Recovery.lean, over stagings S -> Int with pointwise operations and a capacity map cap : Staging S -> Int (ordered target Int, declared): (p + q)^2 <= 2 (p^2 + q^2) and the bit clause (e00 + e10)^2 + (e01 - e11)^2 <= 4 gives (e00 + e01 + e10 - e11)^2 <= 8 (sq_sum_le_twice, chsh_sq_le_eight_of_bitClause); the counting table (1, 1, 1, -1) violates the clause with value 8 while the all-agree table meets it with 4, and the correlators of the two-sector counting account violate it (counting_table_violates_bitClause, all_agree_table_meets_bitClause, counting_table_capacity_eight, counting_account_violates_bitClause); the upper half of the law with doubling gives the full law (law_of_upper_half); from the law: cap vzero = 0, evenness, doubling (cap_vzero, cap_vneg, cap_double), the polarized pairing pol u v = cap (u + v) - cap (u - v) is symmetric, additive in each argument, integer-homogeneous, and satisfies pol u u = 4 cap u (pol_symm, pol_double_right, pol_add_left, pol_add_right, pol_vzero_left, pol_vneg_left, pol_smul_nat, pol_smul_left, pol_smul_right, pol_self, cap_smul_sq, cap_expand); under the law and nonnegativity, independence with cleared denominators holds iff the polarized pairing vanishes, hence reciprocity (le_mul_of_nonneg_of_one_le, mul_le_neg_of_nonneg_of_le_neg_one, pol_eq_zero_of_independent, independent_of_pol_zero, independent_iff_pol_zero, reciprocity_of_law); for additive probes bounded by the capacity and stagings of capacity at most 1, the law gives the bit clause and S^2 <= 8 (bit_clause_of_law, chsh_sq_le_eight_of_law). No continuity and no ordering beyond Int is used. The law and reciprocity themselves are Props, not derived here (OWE-14, OWE-15).",
  "artifacts": {
    "lean_file": "fm/lean/Math/OmegaCodex/Recovery.lean",
    "lean_module": "OmegaCodex.Recovery",
    "receipt_json": "dag/derivations/06_wdp/evidence/lean_receipts/omega_codex_recovery_verification.json",
    "lean_theorems": [
      "int_sq_nonneg",
      "sq_sum_le_twice",
      "chsh_sq_le_eight_of_bitClause",
      "counting_table_violates_bitClause",
      "all_agree_table_meets_bitClause",
      "counting_table_capacity_eight",
      "counting_account_violates_bitClause",
      "law_of_upper_half",
      "cap_vzero",
      "cap_vneg",
      "cap_double",
      "pol_symm",
      "pol_double_right",
      "pol_add_left",
      "pol_add_right",
      "pol_vzero_left",
      "pol_vneg_left",
      "pol_smul_nat",
      "pol_smul_left",
      "pol_smul_right",
      "pol_self",
      "cap_smul_sq",
      "cap_expand",
      "le_mul_of_nonneg_of_one_le",
      "mul_le_neg_of_nonneg_of_le_neg_one",
      "pol_eq_zero_of_independent",
      "independent_of_pol_zero",
      "independent_iff_pol_zero",
      "reciprocity_of_law",
      "bit_clause_of_law",
      "chsh_sq_le_eight_of_law",
      "chsh_sq_le_eight_scaled_of_bitClause",
      "bit_clause_scaled_of_law",
      "chsh_sq_le_eight_scaled_of_law"
    ],
    "rust_checks": [
      "code/rust/checks/checks_g06/bin/check_omega_codex_seam.rs",
      "code/rust/checks/checks_g08/tests/test_one_way_of_seeing.rs",
      "code/rust/checks/checks_g02/bin/check_primitive_difference.rs",
      "code/rust/tests/spine/information.rs"
    ],
    "doc_refs": [
      "dag/derivations/08_spine/one_way_of_seeing/02_glossary.md",
      "dag/derivations/08_spine/one_way_of_seeing/seam_slices.md",
      "dag/derivations/08_spine/one_way_of_seeing/03_master_chain.md",
      "dag/derivations/06_wdp/der_84_ows_recovery_capacity_bound_and_two_moves.md"
    ],
    "rust_modules": [
      "code/rust/math/information_theory/information/recovery_two_moves.rs"
    ]
  },
  "unpriced_inputs_or_admissions": [
    "S0_lean_core_host",
    "S5_additive_cost_target"
  ],
  "defines_admissions": []
}

{
  "id": "DER-85",
  "code": "OWS-BRIDGE-PAIR-SCALARS-READOUT-NONSELECTION-AND-ONE-MECHANISM",
  "title": "Pair Scalars a + b sqrt 2, Readout Non-Selection (Quartic and Conjugate Rivals, 625-Pair Grid), the Quadratic Capacity Law from the Two-Point Identity, the Gram Pairing as Polarization, the 2-Adic Normalizer Obstruction, and Finite Forms of Three Negative Boundaries",
  "bucket": "DERIVED",
  "status_detail": "LEAN4_AND_RUST_VERIFIED",
  "layer": "8_ONE_WAY_OF_SEEING_SEAM",
  "research_map_refs": [
    "N20",
    "N29",
    "N30",
    "N31"
  ],
  "statement": "In lean/OmegaCodex/Bridge.lean, with the pair type Rt2 for a + b sqrt 2 (product, conjugation, decidable positivity; sqrt2_squares_to_two, conj_involutive, sqrt2_times, rt2double_add): on (3, 4, 0)/5 the quartic total moves from 337/625 = 1348/2500 to 9608/10000 = 2402/2500 under the two-sector comparison while the quadratic total stays 1 (quartic_rival_not_conserved); on the conjugate state (-(3 + 8 sqrt 2)/17, (12 - 2 sqrt 2)/17) the quadratic, conjugate, and midpoint readouts sum to 1 with sector weights (137 +- 48 sqrt 2)/289 and (152 -+ 48 sqrt 2)/289, the midpoint reads 1 + sqrt 2 to 3 and 3 + 2 sqrt 2 to 17 (conjugate_state_divergence), and the conjugate readout reverses the order declared by the cost on (sqrt 2 - 1, 1) (conjugate_readout_reverses_order); the quadratic readout conserves the comparison total on all pair scalars and is sqrt 2-homogeneous (cross_identity, quadratic_readout_conserves, quadratic_readout_sqrt2_homogeneous, quadratic_readout_conserves_normalized, quadratic_readout_is_sqrt2_homogeneous), and all three readouts conserve on the 625-pair grid (conservation_on_grid, conjugate_sqrt2_homogeneous_on_grid); the two-sector quadratic capacity satisfies the law as DER-62's two-point identity per sector, is nonnegative, and is reciprocal (quadCapacity_conserves, quadCapacity_nonneg, quadCapacity_reciprocity) while the counting capacity violates the law at (e1, e2) (countCapacity_violates_law); DER-61's pairing is the polarization of its own self-pairing and that self-pairing satisfies the law (polarization_identity, sum_sq_identity, gram_pairing_is_polarization, gram_capacity_conserves); no integer scalar squares to 2 and none normalizes the shared part of e1, e2 (no_integer_scalar_squares_to_two via DER-62's int_two_mul_sq_ne_sq, shared_part_has_no_integer_normalizer); under the law the polarized pairing exists with symmetry, additivity, integer homogeneity and pol u u = 4 cap u (pairing_from_law). Finite boundaries: the third-order sum of the counting cost vanishes on nonnegative stagings while the same cost reaches 4 (counting_third_order_sum_zero with DER-83's pr_account_reaches_four); an indefinite capacity satisfies the law and is nonnegative on e1, e2, e1 + e2 but negative on e1 - e2 (indefinite_capacity_conserves, weak_positivity_does_not_give_pairing); no cost-preserving symmetry of the counting account sends e1 to (1, 1) (no_counting_symmetry_mixes_sectors). Declared: the fixed embedding of pair scalars; the continuous statements of the boundaries stay Supplied.",
  "artifacts": {
    "lean_file": "fm/lean/Math/OmegaCodex/Bridge.lean",
    "lean_module": "OmegaCodex.Bridge",
    "receipt_json": "dag/derivations/06_wdp/evidence/lean_receipts/omega_codex_bridge_verification.json",
    "lean_theorems": [
      "sqrt2_squares_to_two",
      "conj_involutive",
      "sqrt2_times",
      "rt2double_add",
      "quartic_rival_not_conserved",
      "conjugate_state_divergence",
      "conjugate_readout_reverses_order",
      "cross_identity",
      "quadratic_readout_conserves",
      "quadratic_readout_sqrt2_homogeneous",
      "quadratic_readout_conserves_normalized",
      "quadratic_readout_is_sqrt2_homogeneous",
      "conservation_on_grid",
      "conjugate_sqrt2_homogeneous_on_grid",
      "quadCapacity_conserves",
      "quadCapacity_nonneg",
      "quadCapacity_reciprocity",
      "countCapacity_violates_law",
      "polarization_identity",
      "sum_sq_identity",
      "gram_pairing_is_polarization",
      "gram_capacity_conserves",
      "no_integer_scalar_squares_to_two",
      "shared_part_has_no_integer_normalizer",
      "pairing_from_law",
      "counting_third_order_sum_zero",
      "indefinite_capacity_conserves",
      "weak_positivity_does_not_give_pairing",
      "no_counting_symmetry_mixes_sectors",
      "rt2mul_comm",
      "rt2conj_mul",
      "rt2mul_assoc",
      "gConj_mul",
      "gMid_not_multiplicative",
      "ratCap_conserves",
      "sq_scale",
      "ratProbe_bound",
      "ratF_bound",
      "ratG_bound",
      "rational_chsh_example_scaled"
    ],
    "rust_checks": [
      "code/rust/checks/checks_g06/bin/check_omega_codex_seam.rs",
      "code/rust/checks/checks_g08/tests/test_one_way_of_seeing.rs",
      "code/rust/checks/checks_g02/bin/check_primitive_difference.rs",
      "code/rust/tests/spine/information.rs"
    ],
    "doc_refs": [
      "dag/derivations/08_spine/one_way_of_seeing/02_glossary.md",
      "dag/derivations/08_spine/one_way_of_seeing/seam_slices.md",
      "dag/derivations/08_spine/one_way_of_seeing/03_master_chain.md",
      "dag/derivations/06_wdp/der_85/evidence/06_upstream_map.md",
      "dag/derivations/06_wdp/der_85_ows_bridge_pair_scalars_readout_nonselection_and_one_mechanism.md"
    ],
    "rust_modules": [
      "code/rust/math/information_theory/information/pair_scalars.rs"
    ]
  },
  "unpriced_inputs_or_admissions": [
    "S0_lean_core_host",
    "S5_additive_cost_target",
    "M1_carrier_multiplicity"
  ],
  "defines_admissions": []
}

{
  "id": "OWE-15",
  "code": "WDP-CAPACITY-CONSERVATION-ADMISSION-BRIDGE",
  "bucket": "OWED",
  "status_detail": "OPEN_PROOF_OBLIGATION",
  "layer": "6_OWED_BRIDGES",
  "title": "Witness Capacity Conservation Admission Bridge (Move 2)",
  "statement": "OWED: Bare counting cost exhibits a +4 two-sector quadratic capacity defect (DER-77: counting_defect_two_sector) and allows a four-probe table reaching score 4 that violates quadratic capacity 8 > 4 (DER-79: ceiling_table_violates_capacity). Admitting witness capacity conservation under two-sector re-presentation (CapacityConservation and UpperCapacity in WitnessedDifference.TwoMoves) prices the quadratic conservation law.",
  "research_map_refs": [
    "N20",
    "RT-11"
  ],
  "unpriced_inputs_or_admissions": [
    "capacity_conservation_admission"
  ],
  "defines_admissions": [
    "capacity_conservation_admission"
  ],
  "artifacts": {
    "lean_file": null,
    "lean_module": null,
    "receipt_json": null,
    "lean_theorems": [],
    "rust_checks": [
      "code/rust/checks/checks_g08/bin/check_one_way_of_seeing.rs"
    ],
    "doc_refs": [
      "dag/derivations/01_pregenesis/foundation_notes_research_map.md"
    ]
  }
}

{
  "id": "TFQ-0600",
  "code": "PGW-PO-000-MASTER-ANCHOR",
  "uuid": "fe3dd9fd-544b-50d3-9ce9-1bb8703fc783",
  "parents": [
    "TFQ-0003",
    "TFQ-0326"
  ],
  "children": [
    "TFQ-0606",
    "TFQ-0607",
    "TFQ-0609",
    "TFQ-0610",
    "TFQ-0611",
    "TFQ-0612",
    "TFQ-0613"
  ],
  "stage": "03_finite_obstruction",
  "claim_type": "PROVED_LEAN",
  "bucket": "DERIVED",
  "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
  "status_detail": "LEAN4_AND_RUST_VERIFIED",
  "title": "Po000 Projection Obstruction For Factorized States",
  "statement": "For the supplied Boolean two-field state, retraction clears the leftover and is idempotent. From a state without leftover, the supplied ambient step creates a leftover while its retraction returns the original state. This finite model does not establish a product-state derivative or normal velocity.",
  "research_map_refs": [
    "N08",
    "RT-03"
  ],
  "unpriced_inputs_or_admissions": [
    "S0_lean_core_host"
  ],
  "defines_admissions": [],
  "lean_module": "ProjectionObstruction.Factorization.ProjectionFactor",
  "lean_theorems": [
    "retract_idempotent",
    "retract_lands_on_slice",
    "orbit_leaves",
    "projected_identity",
    "leftover_with_still_picture",
    "residual_does_not_entail_authorization",
    "collapse_disagrees_with_legal_engine",
    "residual_not_coboundary_without_adapter"
  ],
  "rust_module": "code/rust/checks/checks_g09/tests/test_projection_factor_boolean.rs",
  "artifacts": {
    "lean_file": "../../../../../../fm/lean/Math/ProjectionObstruction/Factorization/ProjectionFactor.lean",
    "lean_module": "ProjectionObstruction.Factorization.ProjectionFactor",
    "receipt_json": "dag/derivations/03_finite_obstruction/evidence/lean_receipts/po_factorization_projection_factor_verification.json",
    "lean_theorems": [
      "retract_idempotent",
      "retract_lands_on_slice",
      "orbit_leaves",
      "projected_identity",
      "leftover_with_still_picture",
      "residual_does_not_entail_authorization",
      "collapse_disagrees_with_legal_engine",
      "residual_not_coboundary_without_adapter"
    ],
    "rust_checks": [
      "code/rust/checks/checks_g02/bin/check_primitive_difference.rs",
      "code/rust/checks/checks_g10/src/bin/check_wave2_and_po.rs",
      "code/rust/checks/checks_g09/tests/test_projection_factor_boolean.rs"
    ],
    "doc_refs": [
      "dag/derivations/01_pregenesis/foundation_notes_research_map.md",
      "dag/derivations/03_finite_obstruction/tfq_0600_po000_projection_obstruction_for_factorized_states.md",
      "dag/derivations/03_finite_obstruction/evidence/action_projection_research/research_brief.md",
      "atlas/archive/060_projection_obstruction/010_projection_obstruction/projection_obstruction.md",
      "atlas/archive/060_projection_obstruction/010_projection_obstruction/projection_obstruction_claim_ledger.yaml",
      "atlas/ANA-008-PROJ-OBS/000_projection_obstruction/docs/physical_review_a/manuscript.md",
      "atlas/ANA-008-PROJ-OBS/000_projection_obstruction/docs/republication_evidence/README.md",
      "atlas/ANA-008-PROJ-OBS/000_projection_obstruction/docs/republication_evidence/qpu_protocol.md",
      "atlas/ANA-008-PROJ-OBS/000_projection_obstruction/code/rust/README.md",
      "atlas/ANA-008-PROJ-OBS/000_projection_obstruction/docs/release_review.md",
      "atlas/ANA-008-PROJ-OBS/000_projection_obstruction/release_identity.json"
    ]
  }
}

{
  "id": "DER-173",
  "code": "TAW-RELATIVE-PHASE-WITNESS-READOUTS-AND-L1-COST",
  "bucket": "DERIVED",
  "status_detail": "LEAN4_AND_RUST_VERIFIED",
  "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
  "title": "Three Integer Readouts Decode Relative Phase Data; the Two-Edge L1 Repair Cost Is |x1-x2| and Equal Three-Edge Costs Carry Different Intensities",
  "statement": "In fm/lean/Math/WitnessedDifference/RelativePhaseWitness.lean (new statements for slice P1 of the study 'Three action principles, one witness?' of 2026-11-11; nothing copied from a legacy repository; prior statements cited and not imported: theory_of_finite_quantum_mechanics@fdf9bbd:fm/lean/DerivationDagQMClosure.lean, ds_qm063_holonomy_coherent_intensity_and_gauge_invariance and ds_qm060_061_phase_fiber_and_interference_non_descent; the two-alternative statements are formal distinctions and the three-edge bounds are a structural obstruction; none is an operational specification or a performed witnessing, and none is a statement about a physical system, a continuum equation or an experiment). Two alternatives with Gaussian-integer amplitudes z1, z2 and integer readouts weights = (|z1|^2, |z2|^2) and mix = |z1+z2|^2 (both existing in PhaseMultiplicity) and quad = |z1 + i z2|^2 (new). States that no decoder exists from weights to mix (weights_do_not_determine_mix, data: the existing sign_pair) or from (weights, mix) to quad (weights_and_mix_do_not_determine_quad, data: (3+4i, 5) and (3-4i, 5) with weights (25, 25), mix 80, quad 90 and 10); that mix = w1 + w2 + 2 relCos and quad = w1 + w2 - 2 relSin for every pair, with relCos and relSin the two components of conj(z1) z2 (interference_law, quadrature_law); and that a decoder from (weights, mix, quad) to (2 relCos, 2 relSin) exists (three_readouts_decode_relative_phase). One cycle: two parallel edges with claims x1, x2, read as the 2-cycle with claims x1, -x2, have holonomy x1 - x2 (two_cycle_hol) and unit-weight repair cost minimum |x1 - x2| (two_edge_minimum, the k = 2 instance of CycleL1Minimum.cycle_unit_minimum). Two independent cycles: task: minimise the sum of the absolute residuals of three parallel edges over the admitted repairs and lifts (the residuals all reach zero only when the three phases are equal modulo 6); comparison class: every Int potential difference a and every lift of each phase by a multiple of 6, phases in sixths of a turn; cost measure: the unweighted sum of absolute residuals. For the triples (0, 0, 2) and (0, 1, 2) every repair of every lift costs at least 2 and 2 is attained (three_edge_phi_A, three_edge_phi_B); the intensities |u1+u2+u3|^2 over sixth roots of unity in the Eisenstein basis are 3 and 4 (three_path_intensities; the table is checked by sixthRoot_table: period 6, powers of its entry 1, entry 3 equal to -1, all norms 1); so the two triples have equal minimum cost 2, the minimum taken over all whole-turn lifts and all repairs together, and different intensity (equal_cost_different_intensity); this is not a lift-by-lift comparison: with the first phase lifted by one turn the labels are (6, 0, 2) and (6, 1, 2) and the minima over the repair alone are 6 and 5 (finite check). Finite computation with exact integers in code/rust/checks/checks_g05/bin/check_relative_phase_witness.rs: both laws on the 2401 pairs of the Gaussian box -3..3, fibre counts of the three report maps (575 fibres of the three readouts, relative data constant on each), the counts 1, 7, 7, 7, 12, 12 of distinct values over twelve relative phases for two paths, and for three paths at orders 6 and 12 the searched cost against the closed form N minus the largest cyclic gap (9 cost values and 16 intensities at order 12), and two reading controls: the fixed-lift minima 6 and 5, and equal readouts on (5, 5) and (3+4i, 3+4i), which are not related by a Gaussian unit. Admissions: S0_lean_core_host, S5_additive_cost_target; chosen carriers (Gaussian-integer pairs, Eisenstein integers as Int pairs), chosen readouts and supplied data as listed in the module docstring; imported reading, not derived: amplitudes of alternatives add and a readout is a squared modulus. OPEN/OWED, not carried: angles outside the finite grids; that rational or real potentials do no better than Int potentials; that the cost with one orientation bit determines the class on one cycle; graphs other than two or three parallel edges; any statement about a relational variety functional; a map between the amplitude carrier and the integer claims, and a common relative-holonomy space through which readouts and cost both factor (the study's reading of cycle holonomy as the common datum is not a statement of this module); the closed form N minus the largest cyclic gap as a Lean statement; a decoder to (relCos, relSin) without the factor 2; what the three readouts leave open about the pair.",
  "research_map_refs": [
    "N30",
    "N31"
  ],
  "unpriced_inputs_or_admissions": [
    "S0_lean_core_host",
    "S5_additive_cost_target"
  ],
  "defines_admissions": [],
  "artifacts": {
    "lean_file": "fm/lean/Math/WitnessedDifference/RelativePhaseWitness.lean",
    "lean_module": "WitnessedDifference.RelativePhaseWitness",
    "receipt_json": "dag/derivations/integration/evidence/lean_receipts/wdp_relative_phase_witness_verification.json",
    "lean_theorems": [
      "weights_do_not_determine_mix",
      "weights_and_mix_do_not_determine_quad",
      "interference_law",
      "quadrature_law",
      "three_readouts_decode_relative_phase",
      "two_cycle_hol",
      "two_edge_minimum",
      "three_edge_phi_A",
      "three_edge_phi_B",
      "sixthRoot_table",
      "three_path_intensities",
      "equal_cost_different_intensity"
    ],
    "rust_checks": [
      "code/rust/checks/checks_g02/bin/check_primitive_difference.rs",
      "code/rust/checks/checks_g05/bin/check_relative_phase_witness.rs",
      "code/rust/checks/checks_g05/tests/test_check_relative_phase_witness.rs",
      "code/rust/checks/checks_g09/tests/test_relative_phase_witness_mutations.rs"
    ],
    "doc_refs": [
      "dag/derivations/01_pregenesis/foundation_notes_research_map.md",
      "dag/derivations/06_wdp/notes/wdp_relative_phase_witness.md"
    ]
  }
}

{
  "id": "DER-195",
  "code": "TAW-RELATIVE-HOLONOMY-BRIDGE-COST-AND-INTENSITY",
  "bucket": "DERIVED",
  "status_detail": "LEAN4_AND_RUST_VERIFIED",
  "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
  "title": "Relative Holonomy of Three Parallel Edges: Minimum L1 Repair Cost and Intensity Both Factor Through It; the Cost Does Not Carry the Intensity",
  "statement": "In fm/lean/Math/WitnessedDifference/RelativeHolonomyBridge.lean (new statements for the second slice of the study 'Three action principles, one witness?' of 2026-11-11; nothing copied from a legacy repository; built on RelativePhaseWitness, DER-173, which states cost bounds and intensities for two phase triples and constructs no common space; the factorisation statements, the missing decoder, the table and the readout identities are formal distinctions and the minimum statements are a structural obstruction; none is an operational specification or a performed witnessing, and none is a statement about a physical system, a continuum equation or an experiment). Three parallel edges with integer phases; task: minimise the sum of the absolute residuals over the admitted repairs and lifts (the residuals all reach zero only when the three phases are equal modulo N); comparison class: every Int potential difference a and every lift of each phase by an integer multiple of N; cost measure: the unweighted sum of absolute residuals. Every order N > 0: with gapCostN N d1 d2 equal to N minus the largest cyclic gap of the points 0, d1, d2, every repair of every lift of the phases (0, d1, d2) costs at least gapCostN N d1 d2, with no range assumed for d1, d2 (gapCostN_lower, using mul_trichotomy), and for 0 <= d1, d2 < N the value is attained (gapCostN_attained); for every integer phase triple the minimum over all lifts and repairs is gapCostN of the two differences to the first phase reduced modulo N (min_cost_is_gapCostN, using cost_shift); for 0 <= d1, d2 < N the value is not negative (gapCostN_nonneg), and outside that range it can be (gapCostN 6 7 7 = -1). Order 6: the classes form the typed carrier RelativeHolonomy6 = Fin 6 x Fin 6, so the class functions accept no pair outside the 36 classes; relHol6 sends a phase triple in sixths of a turn to the two differences modulo 6; its components are the holonomies of the 2-cycles of edge 2 against edge 1 and edge 3 against edge 1 reduced modulo 6 (relHol6_cast, relHol6_is_cycle_holonomy_mod_six), every class is relHol6 of its representative (0, d1, d2), so the image is the 36 pairs with both entries below 6 (relHol6_image), and two triples have the same relative holonomy exactly when they differ by one common shift of the three phases and whole turns on single edges (relHol6_eq_iff). The minimum repair cost of a triple is hCost of its relative holonomy and one function on the image returns it (min_cost_is_hCost_of_relHol6, min_cost_factors_through_relHol6), and it is not negative (hCost_nonneg); the intensity |u1+u2+u3|^2 over sixth roots of unity is invariant under a common phase shift, because the shifted sum is sixthRoot s times the sum, the Eisenstein norm is multiplicative and every sixth root has norm 1 (intensity3_shift, from eNorm_mul, eMul_assoc, eMul_eAdd, sixthRoot_succ, sixthRoot_add, sixthRoot_norm, eNorm_unit_mul), so it is hIntensity of the relative holonomy (intensity_is_hIntensity_of_relHol6, intensity_factors_through_relHol6, with sixthRoot_mod, intensity3_residues, relHol6_residues; intensity_on_residues on the 216 residue triples is a corollary, not an evaluation). No decoder exists from the minimum cost to the intensity, on triples and on classes (intensity_does_not_factor_through_min_cost, hIntensity_does_not_factor_through_hCost; data: the triples (0, 0, 2) and (0, 1, 2), cost 2 both, intensities 3 and 4). Every triple lies in one row of the table cost 0, 1, 2, 3, 4 against intensity 9, 7, 3 or 4, 1, 0 (cost_intensity_table_order6, from cost_intensity_table_on_classes), so at order 6 the minimum cost is a function of the intensity (min_cost_factors_through_intensity_order6) and the cost loses one distinction, between the intensities 3 and 4. Order 24: on the chosen carrier Z[x]/(x^8 - x^4 + 1), in which the class of x has order exactly 24 (root24_order), the intensity of a triple is the element sum over i, j of x^(k_i - k_j) (intensity24), which on the representatives (0, 4 d1, 4 d2) is the integer hIntensity (d1, d2) (intensity24_order6); the triples (0, 0, 8) and (0, 3, 9) have intensity 3 both (intensity24_pair) and minimum costs 8 and 9 over all lifts by multiples of 24 and all repairs (minCost24_is_min, minCost24_pair), so at order 24 the minimum cost is not a function of the intensity (min_cost_does_not_factor_through_intensity_order24). The lift-by-lift reading of DER-173 is refused as a Lean statement: with the first phase lifted by one turn the minima over the repair alone are 6 and 5 (fixed_lift_minima_differ). Readouts of Gaussian-integer pairs: a decoder from (weights, mix, quad) to (relCos, relSin) exists and halves an even integer (three_readouts_decode_relative_phase_exact); relCos^2 + relSin^2 = w1 w2 (relative_data_norm); (mix - w1 - w2)^2 + (w1 + w2 - quad)^2 = 4 w1 w2 (readout_coherence); no pair has weights (1, 1), mix 2 and quad 3 (readout_tuple_refused). Finite computation with exact integers in code/rust/checks/checks_g05/bin/check_relative_holonomy_bridge.rs: the gap formula against exhaustive search on the 650 classes of orders 1 to 12; constancy of cost and intensity on the 36 fibres of relHol6 over 1728 triples; fibres against shift orbits on 46656 pairs of residue triples; the table rows with 1, 6, 6, 6, 15 and 2 classes; in exact cyclotomic arithmetic the minimum cost is a function of the intensity at every order below 24 and not at order 24, where the classes (0, 8) and (3, 9) have equal intensity 3 and costs 8 and 9; the halved decoder and both identities on the 2401 pairs of the Gaussian box -3..3; eleven refused claims. Admissions: S0_lean_core_host, S5_additive_cost_target; chosen carriers and readouts of DER-173, chosen class representative (0, d1, d2) and supplied data as listed in the module docstring; imported reading, not derived: amplitudes of alternatives add and a readout is a squared modulus. OPEN/OWED, not carried: the intensity factorisation statements at orders other than 6; the comparison of cost and intensity at orders other than 6 and 24, and at order 24 beyond the named pair; that x^8 - x^4 + 1 is the 24th cyclotomic polynomial (chosen carrier, not derived); a map between Gaussian-integer pairs and integer claims on two paths; that rational or real potentials do no better than Int potentials; the converse of the coherence identity, which fails at the tuple (3, 3, 12, 6); graphs other than three parallel edges; any statement about a continuum or a relational variety functional.",
  "research_map_refs": [
    "N30",
    "N31"
  ],
  "unpriced_inputs_or_admissions": [
    "S0_lean_core_host",
    "S5_additive_cost_target"
  ],
  "defines_admissions": [],
  "artifacts": {
    "lean_file": "fm/lean/Math/WitnessedDifference/RelativeHolonomyBridge.lean",
    "lean_module": "WitnessedDifference.RelativeHolonomyBridge",
    "receipt_json": "dag/derivations/integration/evidence/lean_receipts/wdp_relative_holonomy_bridge_verification.json",
    "lean_theorems": [
      "fixed_lift_minima_differ",
      "mul_trichotomy",
      "gapCostN_lower",
      "gapCostN_attained",
      "cost_shift",
      "min_cost_is_gapCostN",
      "gapCostN_nonneg",
      "relHol6_cast",
      "relHol6_is_cycle_holonomy_mod_six",
      "relHol6_image",
      "relHol6_eq_iff",
      "hCost_nonneg",
      "min_cost_is_hCost_of_relHol6",
      "min_cost_factors_through_relHol6",
      "sixthRoot_mod",
      "intensity3_residues",
      "eNorm_mul",
      "eMul_assoc",
      "eMul_eAdd",
      "sixthRoot_succ",
      "sixthRoot_add",
      "sixthRoot_norm",
      "eNorm_unit_mul",
      "intensity3_shift",
      "relHol6_residues",
      "intensity_is_hIntensity_of_relHol6",
      "intensity_on_residues",
      "intensity_factors_through_relHol6",
      "intensity_does_not_factor_through_min_cost",
      "hIntensity_does_not_factor_through_hCost",
      "cost_intensity_table_on_classes",
      "cost_intensity_table_order6",
      "min_cost_factors_through_intensity_order6",
      "root24_order",
      "intensity24_order6",
      "intensity24_pair",
      "minCost24_is_min",
      "minCost24_pair",
      "min_cost_does_not_factor_through_intensity_order24",
      "three_readouts_decode_relative_phase_exact",
      "relative_data_norm",
      "readout_coherence",
      "readout_tuple_refused"
    ],
    "rust_checks": [
      "code/rust/checks/checks_g02/bin/check_primitive_difference.rs",
      "code/rust/checks/checks_g05/bin/check_relative_holonomy_bridge.rs",
      "code/rust/checks/checks_g05/tests/test_check_relative_holonomy_bridge.rs",
      "code/rust/checks/checks_g08/tests/test_relative_holonomy_bridge_mutations.rs"
    ],
    "doc_refs": [
      "dag/derivations/01_pregenesis/foundation_notes_research_map.md",
      "dag/derivations/06_wdp/notes/wdp_relative_holonomy_bridge.md"
    ]
  }
}

{
  "id": "DER-9201",
  "code": "RELATIVE-PHASE-PAIRING-BOUNDARY",
  "bucket": "DERIVED",
  "status_detail": "LEAN4_AND_RUST_VERIFIED",
  "layer": "6_WDP_CANONICAL_CHAPTER",
  "title": "Separate sector readouts and relative quarter turns in a two-coordinate pairing",
  "statement": "For supplied Hermitian two-coordinate forms over Gaussian rationals, the separate axis readouts and common quarter turn admit every off-diagonal coefficient c. The two antipodal joint comparisons with second coordinates ±1 and ±i detect the real and imaginary parts of c separately; both equalities hold exactly when c is zero. Invariance under turning just the second coordinate by i is equivalent to c = 0. A sum-of-squares rival with nonzero c agrees on the axes and disagrees on a joint state. On aligned DER-9200 blocks the diagonal and coupled joint readouts are 1 and 13/9, with the latter becoming 10/9 under a turn of the second block alone. The Hermitian class and phase operation are supplied.",
  "research_map_refs": [
    "N29"
  ],
  "unpriced_inputs_or_admissions": [
    "S0_lean_core_host"
  ],
  "defines_admissions": [],
  "artifacts": {
    "lean_file": "fm/lean/Math/WitnessedDifference/RelativePhasePairing.lean",
    "lean_module": "WitnessedDifference.RelativePhasePairing",
    "receipt_json": "dag/derivations/06_wdp/relative_phase_pairing/evidence/lean.json",
    "lean_theorems": [
      "WitnessedDifference.RelativePhasePairing.axis_readouts",
      "WitnessedDifference.RelativePhasePairing.common_quarter_turn",
      "WitnessedDifference.RelativePhasePairing.two_comparisons_determine_cross_term",
      "WitnessedDifference.RelativePhasePairing.relative_quarter_turn_iff_diagonal",
      "WitnessedDifference.RelativePhasePairing.neither_comparison_alone_suffices",
      "WitnessedDifference.RelativePhasePairing.coupled_rival_is_sum_of_squares",
      "WitnessedDifference.RelativePhasePairing.coupled_rival_disagrees_on_joint_state",
      "WitnessedDifference.RelativePhasePairing.normalized_thirds_allow_distinct_couplings"
    ],
    "rust_checks": [
      "code/rust/checks/checks_g09/tests/test_relative_phase_pairing.rs"
    ],
    "doc_refs": [
      "dag/derivations/06_wdp/relative_phase_pairing/README.md"
    ]
  }
}

{
  "id": "DER-9202",
  "code": "FINITE-SECTOR-CAPACITY-CALIBRATION",
  "bucket": "DERIVED",
  "status_detail": "LEAN4_AND_RUST_VERIFIED",
  "layer": "6_WDP_CANONICAL_CHAPTER",
  "title": "Finite sector calibration and the squared repair-cost obstruction",
  "statement": "For any integer-valued capacity C on a finite list of integer staging coordinates, the parallelogram law and invariance under a sign flip in any one coordinate are equivalent to C(u) being the sum of C(e_i) times u_i squared. Its polarized difference is four times the corresponding weighted dot product. On two supplied unit-price two-edge cycles sharing one root, the jointly attained minimum is 1, 1, 2, 2 at the two axis stagings, their sum, and their difference. The squared minima give 8 versus 4 in the parallelogram law. Sector choices, capacity laws and calibrations are inputs to the recovery, and this repair cost cannot supply the law by squaring.",
  "research_map_refs": [
    "N29"
  ],
  "unpriced_inputs_or_admissions": [
    "S0_lean_core_host"
  ],
  "defines_admissions": [],
  "artifacts": {
    "lean_file": "fm/lean/Math/WitnessedDifference/SectorCapacity.lean",
    "lean_module": "WitnessedDifference.SectorCapacity",
    "receipt_json": "dag/derivations/06_wdp/sector_capacity/evidence/lean.json",
    "lean_theorems": [
      "WitnessedDifference.SectorCapacity.sector_calibration_determines_capacity",
      "WitnessedDifference.SectorCapacity.diagonal_respects_signs",
      "WitnessedDifference.SectorCapacity.diagonal_conserves_capacity",
      "WitnessedDifference.SectorCapacity.finite_sign_invariant_capacity_iff_diagonal",
      "WitnessedDifference.SectorCapacity.polarized_capacity_is_weighted_dot",
      "WitnessedDifference.SectorCapacity.repair_cost_is_minimum",
      "WitnessedDifference.SectorCapacity.repair_cost_squared_fails_capacity_conservation"
    ],
    "rust_checks": [
      "code/rust/checks/checks_g09/tests/test_sector_capacity.rs"
    ],
    "doc_refs": [
      "dag/derivations/06_wdp/sector_capacity/README.md"
    ]
  }
}

{
  "id": "DER-9203",
  "code": "RESOLVED-REPAIR-MINIMA-AND-REAL-PAIRING",
  "bucket": "DERIVED",
  "status_detail": "LEAN4_AND_RUST_VERIFIED",
  "layer": "6_WDP_CANONICAL_CHAPTER",
  "title": "Real pairing from separate repair minima and collapse through their total",
  "statement": "For a supplied weighted shared-root cycle family, multiply the claims of each sector by its integer staging coordinate. Squaring each separately attained minimum before summing gives the diagonal capacity with weights equal to the squares of the base weighted signed circulations. This capacity satisfies the parallelogram law and independent sign invariance. Polarization is four times the real dot product of the signed charge vectors. In the unit-price two-cycle model, every integer parallelogram capacity factoring through the scalar total minimum vanishes. The stages (2,0) and (1,1) share that minimum and their separate minima produce squared sums 4 and 2. The readout rule, fixed cycles and prices are supplied; complex phase and selection remain open.",
  "research_map_refs": [
    "N29"
  ],
  "unpriced_inputs_or_admissions": [
    "S0_lean_core_host"
  ],
  "defines_admissions": [],
  "artifacts": {
    "lean_file": "fm/lean/Math/WitnessedDifference/ResolvedRepairCapacity.lean",
    "lean_module": "WitnessedDifference.ResolvedRepairCapacity",
    "receipt_json": "dag/derivations/06_wdp/resolved_repair_capacity/evidence/lean.json",
    "lean_theorems": [
      "WitnessedDifference.ResolvedRepairCapacity.resolved_capacity_is_diagonal",
      "WitnessedDifference.ResolvedRepairCapacity.resolved_capacity_conserves",
      "WitnessedDifference.ResolvedRepairCapacity.resolved_pairing_is_dot_of_signed_charges",
      "WitnessedDifference.ResolvedRepairCapacity.capacity_factoring_through_shared_root_total_is_zero",
      "WitnessedDifference.ResolvedRepairCapacity.resolved_capacity_distinguishes_equal_totals"
    ],
    "rust_checks": [
      "code/rust/checks/checks_g09/tests/test_resolved_repair_capacity.rs"
    ],
    "doc_refs": [
      "dag/derivations/06_wdp/resolved_repair_capacity/README.md"
    ]
  }
}

{
  "id": "DER-9159",
  "code": "SIGNED-MARGINAL-RECONSTRUCTION-POSITIVITY",
  "title": "Signed reconstruction and positive joint feasibility",
  "bucket": "DERIVED",
  "status_detail": "LEAN4_AND_RUST_VERIFIED",
  "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
  "research_map_refs": [
    "N08",
    "RT-03"
  ],
  "statement": "For a supplied binary two-setting report, a signed section reproduces all reported moments after the declared scaling. On the supplied isotropic CHSH family with visibility p/d between zero and one and d positive, the minimum negative mass of normalized signed extensions is max(0,p/d-1/2), attained by the signed section, and a nonnegative joint exists exactly when 2p is at most d. For an all-correlations-one report the canonical signed section has negative mass 3/8 but the same report has a nonnegative joint. The scope is finite signed weights at a common integer scale.",
  "unpriced_inputs_or_admissions": [
    "S0_lean_core_host"
  ],
  "defines_admissions": [],
  "artifacts": {
    "lean_file": "fm/lean/Math/WitnessedDifference/SignedBellReconstruction.lean",
    "lean_module": "WitnessedDifference.SignedBellReconstruction",
    "receipt_json": "dag/derivations/03_finite_obstruction/signed_bell_reconstruction/evidence/lean.json",
    "lean_theorems": [
      "deterministic_chsh",
      "binary_cell_from_moments",
      "report_section",
      "chsh_from_report",
      "isotropic_minimum",
      "isotropic_positive_iff",
      "section_negativity_need_not_be_minimal"
    ],
    "rust_checks": [
      "code/rust/checks/checks_g09/tests/test_signed_bell_reconstruction.rs",
      "code/rust/checks/checks_g03/tests/test_cf_negative_mass.rs"
    ],
    "doc_refs": [
      "dag/derivations/03_finite_obstruction/signed_bell_reconstruction/README.md"
    ],
    "rust_correspondence": "The first Rust test sums all binary context cells over 560 numerator-and-denominator cases and checks the positive alternative control. The independently certified LP check already compares the isotropic negative mass and contextual fraction on its declared fixtures."
  }
}

{
  "id": "DER-9160",
  "code": "NOISY-TRIANGLE-POSITIVE-JOINT",
  "title": "Positive joint feasibility for noisy triangle marginals",
  "bucket": "DERIVED",
  "status_detail": "LEAN4_AND_RUST_VERIFIED",
  "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
  "research_map_refs": [
    "N08",
    "RT-03"
  ],
  "statement": "For three supplied binary edge tables with uniform single marginals and disagreement probabilities p/d, q/d and r/d, with d positive, one nonnegative joint exists exactly when the three triangle inequalities hold and p+q+r is at most 2d. The common scale is 4d. The full-support report p=q=r=3 and d=4 is infeasible. Rust compares the criterion with direct complementary-assignment enumeration on 783 bounded triples.",
  "unpriced_inputs_or_admissions": [
    "S0_lean_core_host"
  ],
  "defines_admissions": [],
  "artifacts": {
    "lean_file": "fm/lean/Math/WitnessedDifference/NoisyTriangleMarginals.lean",
    "lean_module": "WitnessedDifference.NoisyTriangleMarginals",
    "receipt_json": "dag/derivations/03_finite_obstruction/noisy_triangle_marginals/evidence/lean.json",
    "lean_theorems": [
      "triangle_glues_iff",
      "even_vertex_parity",
      "positive_joint_iff",
      "full_support_does_not_imply_positive_lift"
    ],
    "rust_checks": [
      "code/rust/checks/checks_g09/tests/test_noisy_triangle_marginals.rs"
    ],
    "doc_refs": [
      "dag/derivations/03_finite_obstruction/noisy_triangle_marginals/README.md"
    ],
    "rust_correspondence": "The Rust replay compares feasibility over 783 rational triples to direct aggregation and checks normalization, uniform single marginals, and all mismatch counts of constructed joints. A full-support control violates the perimeter inequality."
  }
}

{
  "id": "DER-9161",
  "code": "BELL-FRAGMENT-BOUNDARY",
  "title": "Shared-boundary feasibility for isotropic Bell fragments",
  "bucket": "DERIVED",
  "status_detail": "LEAN4_AND_RUST_VERIFIED",
  "layer": "3_FINITE_OBSTRUCTION_AND_GAUGE",
  "research_map_refs": [
    "N08",
    "RT-03"
  ],
  "statement": "For supplied isotropic binary Bell reports of visibility p/d, with d positive and 0 <= p <= d, the two uniform-single triple reconstructions have shared-correlation intervals [2p-d,d] and [-d,d-2p] at numerator t. A common boundary exists exactly when 2p <= d, equivalently some nonnegative four-bit joint realizes the original reports. At p/d=3/5 each fragment is separately feasible with full-support pair tables, but the intervals are disjoint. Rust checks 502 fragment comparisons and 27 exact primal/dual LP baselines.",
  "unpriced_inputs_or_admissions": [
    "S0_lean_core_host"
  ],
  "defines_admissions": [],
  "artifacts": {
    "lean_file": "fm/lean/Math/WitnessedDifference/BellFragmentBoundary.lean",
    "lean_module": "WitnessedDifference.BellFragmentBoundary",
    "receipt_json": "dag/derivations/03_finite_obstruction/bell_fragment_boundary/evidence/lean.json",
    "lean_theorems": [
      "first_fragment_interval",
      "second_fragment_interval",
      "common_boundary_iff",
      "common_boundary_iff_positive_joint",
      "separate_feasibility_loses_compatibility"
    ],
    "rust_checks": [
      "code/rust/checks/checks_g09/tests/test_bell_fragment_boundary.rs",
      "code/rust/checks/checks_g03/tests/test_bell_fragment_boundary_lp.rs"
    ],
    "doc_refs": [
      "dag/derivations/03_finite_obstruction/bell_fragment_boundary/README.md"
    ],
    "rust_modules": [
      "code/rust/checks/checks_g03/cf_negative_mass.rs"
    ],
    "rust_correspondence": "The first Rust target compares both interval formulas with direct complementary three-bit assignment enumeration on 502 cases and verifies all pair cells of accepted constructed joints. The second uses the independent exact signed-joint LP over all sixteen assignments on 27 isotropic tables, verifying primal and dual certificates and comparing zero negative mass with interval overlap."
  }
}

Important live checks: DER-9161 is the authorized in-progress slice, with five Lean declarations, axioms propext and Quot.sound, 502 fragment comparisons and 27 exact LP checks passed. This is new relative to Gemini, not an already merged theorem. OWE-05 and IMG-03 remain open. DER-9203 already constructs quadratic capacity from separately resolved cycle minima followed by a supplied sum-of-squares aggregation; it does not derive the choice to square. Recovery.law_of_upper_half derives CapacityConservation from UpperHalf and Doubling, so saying there is no derivation inside Recovery is overly broad. Bridge constructs a concrete quadratic model; it does not select it uniquely. A 76-character Bridge hash in the document is malformed; actual current source SHA-256 is supplied below.



## C:\Users\a343o\.codex\worktrees\omega-architecture-review\omega_codex/lean4/OmegaCodex/Recovery.lean
SHA256 b8a5d83d66b31b76c718564b572f16885d066bd9ccae2c78d82f1a2f6de615af

import OmegaCodex.Core

/-!
# One Way of Seeing — recovery: the two moves over abstract comparison data

Comparison data: stagings `Staging S` (sectors `S`, scalars `Int`) with the
addition `vadd`, the two-sector comparison, and a capacity map
`cap : Staging S → Int`; the ordered target `Int` is declared. The two moves are
Props over this data. Everything derived here from the law uses the ordering of
`Int` only; no continuity enters.

Slices: S4 (the capacity bound as integer inequalities), S7 (upper half implies the
law; the law implies the bit clause and `S² ≤ 8`; the law implies reciprocity; the
polarized pairing is additive and integer-homogeneous).
-/

namespace OmegaCodex.Recovery

open OmegaCodex.Core

/-! ## S4: integer inequalities of the capacity bound -/

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  if h : 0 ≤ x then
    exact Int.mul_nonneg h h
  else
    have hn : 0 ≤ -x := by omega
    have hp : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hp
    exact hp

theorem sq_sum_le_twice (a b : Int) : (a + b) * (a + b) ≤ 2 * (a * a + b * b) := by
  have h := int_sq_nonneg (a - b)
  have h1 : (a + b) * (a + b) = a * a + a * b + b * a + b * b := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have h2 : (a - b) * (a - b) = a * a - a * b - b * a + b * b := by
    have hsub : a - b = a + -b := Int.sub_eq_add_neg
    rw [hsub, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_neg, Int.neg_mul,
      Int.mul_neg, Int.neg_mul, Int.neg_neg]
    omega
  omega

/-- One witnessed bit is never read as two: `(2 E_I)² + (2 E_II)² ≤ 4` with
`2 E_I = e00 + e10` and `2 E_II = e01 − e11`. -/
def BitClause (e00 e01 e10 e11 : Int) : Prop :=
  (e00 + e10) * (e00 + e10) + (e01 - e11) * (e01 - e11) ≤ 4

instance (e00 e01 e10 e11 : Int) : Decidable (BitClause e00 e01 e10 e11) :=
  inferInstanceAs (Decidable ((e00 + e10) * (e00 + e10) + (e01 - e11) * (e01 - e11) ≤ 4))

/-- S4. The bit clause gives `S² ≤ 8`. -/
theorem chsh_sq_le_eight_of_bitClause (e00 e01 e10 e11 : Int)
    (h : BitClause e00 e01 e10 e11) :
    (e00 + e01 + e10 - e11) * (e00 + e01 + e10 - e11) ≤ 8 := by
  have hs := sq_sum_le_twice (e00 + e10) (e01 - e11)
  have heq : e00 + e01 + e10 - e11 = (e00 + e10) + (e01 - e11) := by omega
  rw [heq]
  unfold BitClause at h
  omega

theorem counting_table_violates_bitClause : ¬ BitClause 1 1 1 (-1) := by decide

theorem all_agree_table_meets_bitClause : BitClause 1 1 1 1 := by decide

theorem counting_table_capacity_eight :
    ((1 + 1) * (1 + 1) + (1 - (-1)) * (1 - (-1)) : Int) = 8 ∧
      (1 + 1 + 1 - (-1) : Int) = 4 := by
  decide

/-- S4. The correlators of the counting account (S2) violate the bit clause. -/
theorem counting_account_violates_bitClause :
    ¬ BitClause (pairing fplus e1) (pairing fminus e1) (pairing fplus e2) (pairing fminus e2) := by
  decide

/-! ## S7: the two moves over abstract comparison data -/

def CapacityConservation {S : Type} (cap : Staging S → Int) : Prop :=
  ∀ u v, cap (vadd u v) + cap (vsub u v) = 2 * (cap u + cap v)

def UpperHalf {S : Type} (cap : Staging S → Int) : Prop :=
  ∀ u v, cap (vadd u v) + cap (vsub u v) ≤ 2 * (cap u + cap v)

def Doubling {S : Type} (cap : Staging S → Int) : Prop := ∀ u, cap (vsmul 2 u) = 4 * cap u

def Nonneg {S : Type} (cap : Staging S → Int) : Prop := ∀ u, 0 ≤ cap u

/-- Independence with cleared denominators: no rational multiple `a / b` of `v` lowers
the capacity of `u`; the factor 4 is carried on both sides. -/
def Independent {S : Type} (cap : Staging S → Int) (u v : Staging S) : Prop :=
  ∀ a b : Int, 0 < b → b * (b * (4 * cap u)) ≤ 4 * cap (vadd (vsmul b u) (vsmul a v))

def Reciprocity {S : Type} (cap : Staging S → Int) : Prop :=
  ∀ u v, Independent cap u v → Independent cap v u

/-- Four times the polarized pairing. -/
def pol {S : Type} (cap : Staging S → Int) (u v : Staging S) : Int :=
  cap (vadd u v) - cap (vsub u v)

/-- S7. The upper half of the law and doubling give the full law. -/
theorem law_of_upper_half {S : Type} {cap : Staging S → Int}
    (hU : UpperHalf cap) (hD : Doubling cap) : CapacityConservation cap := by
  intro u v
  have h1 := hU u v
  have h2 := hU (vadd u v) (vsub u v)
  rw [vadd_vsub_self, vsub_vadd_vsub, hD u, hD v] at h2
  omega

theorem cap_vzero {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap) :
    cap vzero = 0 := by
  have h := hL vzero vzero
  rw [vadd_vzero, vsub_vzero] at h
  omega

theorem cap_vneg {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (v : Staging S) : cap (vneg v) = cap v := by
  have h := hL vzero v
  rw [vzero_vadd, vzero_vsub, cap_vzero hL] at h
  omega

theorem cap_double {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (w : Staging S) : cap (vsmul 2 w) = 4 * cap w := by
  have h := hL w w
  rw [vadd_self, vsub_self, cap_vzero hL] at h
  omega

theorem pol_symm {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (u v : Staging S) : pol cap u v = pol cap v u := by
  unfold pol
  rw [vadd_comm u v, vsub_eq_neg_vsub u v, cap_vneg hL]

theorem pol_double_right {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (w z : Staging S) : pol cap w (vsmul 2 z) = 2 * pol cap w z := by
  have h1 := hL (vadd w z) z
  have h2 := hL (vsub w z) z
  rw [vadd_vadd_right, vsub_vadd_right] at h1
  rw [vadd_vsub_right, vsub_vsub_right] at h2
  unfold pol
  omega

theorem pol_add_left {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (x y z : Staging S) : pol cap (vadd x y) z = pol cap x z + pol cap y z := by
  have h1 := hL (vadd x z) (vadd y z)
  have h2 := hL (vsub x z) (vsub y z)
  rw [vadd_vadd_vadd, vsub_vadd_vadd] at h1
  rw [vadd_vsub_vsub, vsub_vsub_vsub] at h2
  have h3 := pol_double_right hL (vadd x y) z
  unfold pol at h3 ⊢
  omega

theorem pol_add_right {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (x y z : Staging S) : pol cap x (vadd y z) = pol cap x y + pol cap x z := by
  rw [pol_symm hL x (vadd y z), pol_add_left hL y z x, pol_symm hL y x, pol_symm hL z x]

theorem pol_vzero_left {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (z : Staging S) : pol cap vzero z = 0 := by
  unfold pol
  rw [vzero_vadd, vzero_vsub, cap_vneg hL]
  omega

theorem pol_vneg_left {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (x z : Staging S) : pol cap (vneg x) z = - pol cap x z := by
  have h := pol_add_left hL x (vneg x) z
  rw [vadd_vneg_self, pol_vzero_left hL] at h
  omega

theorem pol_smul_nat {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (x z : Staging S) :
    ∀ n : Nat, pol cap (vsmul (n : Int) x) z = (n : Int) * pol cap x z
  | 0 => by
      rw [vsmul_zero_cast, pol_vzero_left hL]
      have h0 : ((0 : Nat) : Int) = 0 := by omega
      rw [h0, Int.zero_mul]
  | n + 1 => by
      rw [vsmul_succ, pol_add_left hL, pol_smul_nat hL x z n]
      have hc : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
      rw [hc, Int.add_mul, Int.one_mul]

/-- S7. Integer homogeneity of the polarized pairing, without continuity. -/
theorem pol_smul_left {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (t : Int) (x z : Staging S) : pol cap (vsmul t x) z = t * pol cap x z := by
  rcases Int.natAbs_eq t with h | h
  · rw [h, pol_smul_nat hL]
  · rw [h, vsmul_neg, pol_vneg_left hL, pol_smul_nat hL, Int.neg_mul]

theorem pol_smul_right {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (t : Int) (x z : Staging S) : pol cap x (vsmul t z) = t * pol cap x z := by
  rw [pol_symm hL x (vsmul t z), pol_smul_left hL t z x, pol_symm hL z x]

theorem pol_self {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (w : Staging S) : pol cap w w = 4 * cap w := by
  unfold pol
  rw [vadd_self, vsub_self, cap_double hL, cap_vzero hL]
  omega

theorem cap_smul_sq {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (t : Int) (u : Staging S) : 4 * cap (vsmul t u) = t * (t * (4 * cap u)) := by
  have h := pol_self hL (vsmul t u)
  rw [pol_smul_left hL, pol_smul_right hL, pol_self hL] at h
  exact h.symm

/-- S7. Expansion of the capacity of a rational combination. -/
theorem cap_expand {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (a b : Int) (u v : Staging S) :
    4 * cap (vadd (vsmul b u) (vsmul a v)) =
      b * (b * (4 * cap u)) + b * (a * pol cap u v) +
        (a * (b * pol cap u v) + a * (a * (4 * cap v))) := by
  have h := pol_self hL (vadd (vsmul b u) (vsmul a v))
  rw [pol_add_left hL, pol_add_right hL, pol_add_right hL,
    pol_smul_left hL, pol_smul_left hL, pol_smul_left hL, pol_smul_left hL,
    pol_smul_right hL, pol_smul_right hL, pol_smul_right hL, pol_smul_right hL,
    pol_self hL, pol_self hL, pol_symm hL v u] at h
  exact h.symm

theorem le_mul_of_nonneg_of_one_le (m p : Int) (hm : 0 ≤ m) (hp : 1 ≤ p) : m ≤ m * p := by
  have h := Int.mul_nonneg hm (show 0 ≤ p - 1 by omega)
  rw [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.mul_one] at h
  omega

theorem mul_le_neg_of_nonneg_of_le_neg_one (m p : Int) (hm : 0 ≤ m) (hp : p ≤ -1) :
    m * p ≤ -m := by
  have h := Int.mul_nonneg hm (show 0 ≤ -p - 1 by omega)
  rw [Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg, Int.mul_neg, Int.mul_one] at h
  omega

/-- S7. Under the law and nonnegativity, independence forces a zero polarized pairing. -/
theorem pol_eq_zero_of_independent {S : Type} {cap : Staging S → Int}
    (hL : CapacityConservation cap) (hN : Nonneg cap) (u v : Staging S)
    (h : Independent cap u v) : pol cap u v = 0 := by
  have hc : 0 ≤ cap v := hN v
  have hm : 0 ≤ 2 * cap v + 1 := by omega
  have hb : 0 < 2 * cap v + 1 := by omega
  have e1 := cap_expand hL 1 (2 * cap v + 1) u v
  have e2 := cap_expand hL (-1) (2 * cap v + 1) u v
  have h1 := h 1 (2 * cap v + 1) hb
  have h2 := h (-1) (2 * cap v + 1) hb
  simp only [Int.one_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg] at e1 e2
  if hp1 : 1 ≤ pol cap u v then
    have hk := le_mul_of_nonneg_of_one_le (2 * cap v + 1) (pol cap u v) hm hp1
    omega
  else if hp2 : pol cap u v ≤ -1 then
    have hk := mul_le_neg_of_nonneg_of_le_neg_one (2 * cap v + 1) (pol cap u v) hm hp2
    omega
  else
    omega

theorem independent_of_pol_zero {S : Type} {cap : Staging S → Int}
    (hL : CapacityConservation cap) (hN : Nonneg cap) (u v : Staging S)
    (hp : pol cap u v = 0) : Independent cap u v := by
  intro a b hb
  have e := cap_expand hL a b u v
  rw [hp] at e
  simp only [Int.mul_zero, Int.add_zero, Int.zero_add] at e
  have hv : 0 ≤ a * (a * (4 * cap v)) := by
    rw [← Int.mul_assoc]
    exact Int.mul_nonneg (int_sq_nonneg a) (by have := hN v; omega)
  omega

theorem independent_iff_pol_zero {S : Type} {cap : Staging S → Int}
    (hL : CapacityConservation cap) (hN : Nonneg cap) (u v : Staging S) :
    Independent cap u v ↔ pol cap u v = 0 :=
  ⟨pol_eq_zero_of_independent hL hN u v, independent_of_pol_zero hL hN u v⟩

/-- S7. The law implies reciprocity. -/
theorem reciprocity_of_law {S : Type} {cap : Staging S → Int}
    (hL : CapacityConservation cap) (hN : Nonneg cap) : Reciprocity cap := by
  intro u v h
  apply independent_of_pol_zero hL hN
  rw [pol_symm hL]
  exact pol_eq_zero_of_independent hL hN u v h

/-- S7. The law implies the bit clause for additive probes bounded by the capacity. -/
theorem bit_clause_of_law {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (f g : Staging S → Int)
    (hf : ∀ u v, f (vadd u v) = f u + f v) (hg : ∀ u v, g (vsub u v) = g u - g v)
    (hfb : ∀ w, f w * f w ≤ cap w) (hgb : ∀ w, g w * g w ≤ cap w)
    (u v : Staging S) (hu : cap u ≤ 1) (hv : cap v ≤ 1) :
    BitClause (f u) (g u) (f v) (g v) := by
  unfold BitClause
  have h1 := hfb (vadd u v)
  have h2 := hgb (vsub u v)
  rw [hf] at h1
  rw [hg] at h2
  have h3 := hL u v
  omega

/-- S7. The law implies `S² ≤ 8` for additive probes bounded by the capacity. -/
theorem chsh_sq_le_eight_of_law {S : Type} {cap : Staging S → Int}
    (hL : CapacityConservation cap) (f g : Staging S → Int)
    (hf : ∀ u v, f (vadd u v) = f u + f v) (hg : ∀ u v, g (vsub u v) = g u - g v)
    (hfb : ∀ w, f w * f w ≤ cap w) (hgb : ∀ w, g w * g w ≤ cap w)
    (u v : Staging S) (hu : cap u ≤ 1) (hv : cap v ≤ 1) :
    (f u + g u + f v - g v) * (f u + g u + f v - g v) ≤ 8 :=
  chsh_sq_le_eight_of_bitClause (f u) (g u) (f v) (g v)
    (bit_clause_of_law hL f g hf hg hfb hgb u v hu hv)

/-! ### Cleared denominators: the scalar transfer of `S² ≤ 8`

`chsh_sq_le_eight_of_law` takes integer probes and capacities, so on its domain
`S² ≤ 8` already forces `|S| ≤ 2`. For rational probes `f/d` and capacities `cap/d²`
the bound is the scaled statement below: bit numerator `≤ 4 d²` gives
`S_num² ≤ 8 d²`. -/

/-- S4, scaled. A bit-clause numerator bounded by `4 D` gives `S_num² ≤ 8 D`. -/
theorem chsh_sq_le_eight_scaled_of_bitClause (e00 e01 e10 e11 D : Int)
    (h : (e00 + e10) * (e00 + e10) + (e01 - e11) * (e01 - e11) ≤ 4 * D) :
    (e00 + e01 + e10 - e11) * (e00 + e01 + e10 - e11) ≤ 8 * D := by
  have hs := sq_sum_le_twice (e00 + e10) (e01 - e11)
  have heq : e00 + e01 + e10 - e11 = (e00 + e10) + (e01 - e11) := by omega
  rw [heq]
  omega

/-- S7, scaled. For probe numerators `f, g` over denominator `d` and capacity
numerators over `d²`, the law gives the bit-clause numerator `≤ 4 d²`. -/
theorem bit_clause_scaled_of_law {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap)
    (f g : Staging S → Int)
    (hf : ∀ u v, f (vadd u v) = f u + f v) (hg : ∀ u v, g (vsub u v) = g u - g v)
    (hfb : ∀ w, f w * f w ≤ cap w) (hgb : ∀ w, g w * g w ≤ cap w)
    (d : Int) (u v : Staging S) (hu : cap u ≤ d * d) (hv : cap v ≤ d * d) :
    (f u + f v) * (f u + f v) + (g u - g v) * (g u - g v) ≤ 4 * (d * d) := by
  have h1 := hfb (vadd u v)
  have h2 := hgb (vsub u v)
  rw [hf] at h1
  rw [hg] at h2
  have h3 := hL u v
  omega

/-- S7, scaled. The law implies `S_num² ≤ 8 d²` for probe numerators over `d`. -/
theorem chsh_sq_le_eight_scaled_of_law {S : Type} {cap : Staging S → Int}
    (hL : CapacityConservation cap) (f g : Staging S → Int)
    (hf : ∀ u v, f (vadd u v) = f u + f v) (hg : ∀ u v, g (vsub u v) = g u - g v)
    (hfb : ∀ w, f w * f w ≤ cap w) (hgb : ∀ w, g w * g w ≤ cap w)
    (d : Int) (u v : Staging S) (hu : cap u ≤ d * d) (hv : cap v ≤ d * d) :
    (f u + g u + f v - g v) * (f u + g u + f v - g v) ≤ 8 * (d * d) :=
  chsh_sq_le_eight_scaled_of_bitClause (f u) (g u) (f v) (g v) (d * d)
    (bit_clause_scaled_of_law hL f g hf hg hfb hgb d u v hu hv)

end OmegaCodex.Recovery




## C:\Users\a343o\.codex\worktrees\omega-architecture-review\omega_codex/lean4/OmegaCodex/Bridge.lean
SHA256 845086c9417948e890d2eafa5f60cd3ac2131daeec5ec7fa229a9ac71b7d195f

import OmegaCodex.Recovery
import WitnessedDifference.GaussianIntQuantumReadout
import WitnessedDifference.DaggerObserverPairing

/-!
# One Way of Seeing — bridge: pair scalars, readouts, and one mechanism

The pair type for `a + b√2`, the readout non-uniqueness (S5), the bridge between the
two-sector capacity, DER-61's pairing, DER-62's identities and the moves (S8), and
the finite forms of the three negative boundaries.
-/

namespace OmegaCodex.Bridge

open OmegaCodex.Core OmegaCodex.Recovery

/-! ## The pair type for `a + b√2` -/

structure Rt2 where
  a : Int
  b : Int
  deriving DecidableEq, Repr

def rt2zero : Rt2 := ⟨0, 0⟩
def rt2one : Rt2 := ⟨1, 0⟩
def sqrt2 : Rt2 := ⟨0, 1⟩
def rt2add (x y : Rt2) : Rt2 := ⟨x.a + y.a, x.b + y.b⟩
def rt2sub (x y : Rt2) : Rt2 := ⟨x.a - y.a, x.b - y.b⟩
def rt2mul (x y : Rt2) : Rt2 := ⟨x.a * y.a + 2 * (x.b * y.b), x.a * y.b + x.b * y.a⟩
def rt2conj (x : Rt2) : Rt2 := ⟨x.a, - x.b⟩
def rt2double (x : Rt2) : Rt2 := ⟨2 * x.a, 2 * x.b⟩

/-- Positivity of `a + b√2`, decided by integer comparisons only. -/
def rt2pos (x : Rt2) : Prop :=
  (0 < x.a ∧ (0 ≤ x.b ∨ 2 * (x.b * x.b) < x.a * x.a)) ∨
  (0 < x.b ∧ (0 ≤ x.a ∨ x.a * x.a < 2 * (x.b * x.b)))

instance (x : Rt2) : Decidable (rt2pos x) :=
  inferInstanceAs (Decidable ((0 < x.a ∧ (0 ≤ x.b ∨ 2 * (x.b * x.b) < x.a * x.a)) ∨
    (0 < x.b ∧ (0 ≤ x.a ∨ x.a * x.a < 2 * (x.b * x.b)))))

def rt2lt (x y : Rt2) : Prop := rt2pos (rt2sub y x)

instance (x y : Rt2) : Decidable (rt2lt x y) := inferInstanceAs (Decidable (rt2pos (rt2sub y x)))

theorem sqrt2_squares_to_two : rt2mul sqrt2 sqrt2 = ⟨2, 0⟩ := by decide

theorem conj_involutive (x : Rt2) : rt2conj (rt2conj x) = x := by
  cases x
  simp only [rt2conj, Int.neg_neg]

theorem sqrt2_times (x : Rt2) : rt2mul sqrt2 x = ⟨2 * x.b, x.a⟩ := by
  cases x with
  | mk p q =>
    simp only [rt2mul, sqrt2, Rt2.mk.injEq]
    constructor <;> omega

theorem rt2double_add (x y : Rt2) :
    rt2add (rt2double x) (rt2double y) = rt2double (rt2add x y) := by
  cases x
  cases y
  simp only [rt2add, rt2double, Rt2.mk.injEq]
  constructor <;> omega

/-! ## S5: readouts on pair scalars -/

/-- The quadratic readout on a pair scalar. -/
def gQuad (x : Rt2) : Rt2 := rt2mul x x
/-- The conjugate readout: the square of the conjugate. -/
def gConj (x : Rt2) : Rt2 := rt2mul (rt2conj x) (rt2conj x)
/-- Twice the midpoint mixture of the quadratic and the conjugate readouts. -/
def gMid2 (x : Rt2) : Rt2 := rt2add (gQuad x) (gConj x)

/-- The two-sector comparison on pair scalars, scaled by `√2` instead of divided. -/
def cmpPlus (x y : Rt2) : Rt2 := rt2mul sqrt2 (rt2add x y)
def cmpMinus (x y : Rt2) : Rt2 := rt2mul sqrt2 (rt2sub x y)

/-- S5 (quartic). On `(3, 4, 0)/5` the quartic total goes from `337/625 = 1348/2500` to
`9608/10000 = 2402/2500` under the comparison `(7√2/10, −√2/10, 0)`, while the quadratic
total stays `1`. Denominators: `5` before, `10` after. -/
theorem quartic_rival_not_conserved :
    (3 * 3 + 4 * 4 + 0 * 0 : Int) = 25 ∧
    (3 * 3 * (3 * 3) + 4 * 4 * (4 * 4) + 0 * 0 * (0 * 0) : Int) = 337 ∧
    rt2add (gQuad ⟨0, 7⟩) (gQuad ⟨0, -1⟩) = ⟨100, 0⟩ ∧
    rt2add (gQuad (gQuad ⟨0, 7⟩)) (gQuad (gQuad ⟨0, -1⟩)) = ⟨9608, 0⟩ ∧
    (25 * (10 * 10) : Int) = 100 * (5 * 5) ∧
    (337 * (10 * 10 * (10 * 10)) : Int) ≠ 9608 * (5 * 5 * (5 * 5)) ∧
    (337 * 4 : Int) = 1348 ∧ (9608 : Int) = 2402 * 4 := by
  decide

/-- The conjugate state `c = ((−3 − 8√2)/17, (12 − 2√2)/17)`, numerators over 17. -/
def c1 : Rt2 := ⟨-3, -8⟩
def c2 : Rt2 := ⟨12, -2⟩

/-- S5 (conjugate). All three readouts sum to `289/289 = 1`, with distinct sector weights;
the midpoint rule reads `1 + √2 ↦ 3` and `3 + 2√2 ↦ 17` (`gMid2` is twice the midpoint). -/
theorem conjugate_state_divergence :
    gQuad c1 = ⟨137, 48⟩ ∧ gQuad c2 = ⟨152, -48⟩ ∧
    gConj c1 = ⟨137, -48⟩ ∧ gConj c2 = ⟨152, 48⟩ ∧
    rt2add (gQuad c1) (gQuad c2) = ⟨289, 0⟩ ∧ rt2add (gConj c1) (gConj c2) = ⟨289, 0⟩ ∧
    gConj c1 ≠ gQuad c1 ∧
    gMid2 c1 = ⟨274, 0⟩ ∧ gMid2 c2 = ⟨304, 0⟩ ∧ rt2add (gMid2 c1) (gMid2 c2) = ⟨578, 0⟩ ∧
    gMid2 ⟨1, 1⟩ = ⟨6, 0⟩ ∧ gMid2 ⟨3, 2⟩ = ⟨34, 0⟩ ∧ (6 * 6 : Int) ≠ 2 * 34 := by
  decide

/-- S5 (order). `0 < √2 − 1 < 1` while the conjugate readout gives `3 + 2√2 > 1` and the
midpoint gives `3 > 1`. -/
theorem conjugate_readout_reverses_order :
    rt2pos ⟨-1, 1⟩ ∧ rt2lt ⟨-1, 1⟩ ⟨1, 0⟩ ∧
    gConj ⟨-1, 1⟩ = ⟨3, 2⟩ ∧ gConj ⟨1, 0⟩ = ⟨1, 0⟩ ∧ rt2lt ⟨1, 0⟩ ⟨3, 2⟩ ∧
    gMid2 ⟨-1, 1⟩ = ⟨6, 0⟩ ∧ rt2lt ⟨2, 0⟩ ⟨6, 0⟩ := by
  decide

theorem cross_identity (x y z w : Int) :
    (x + y) * (z + w) + (x - y) * (z - w) = 2 * (x * z + y * w) := by
  have h1 : (x + y) * (z + w) = x * z + x * w + y * z + y * w := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have h2 : (x - y) * (z - w) = x * z - x * w - y * z + y * w := by
    have hx : x - y = x + -y := Int.sub_eq_add_neg
    have hz : z - w = z + -w := Int.sub_eq_add_neg
    rw [hx, hz, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_neg, Int.neg_mul,
      Int.mul_neg, Int.neg_mul, Int.neg_neg]
    omega
  omega

/-- S5. The quadratic readout conserves the comparison total on all pair scalars
(componentwise: DER-62's two-point identity and the cross identity). -/
theorem quadratic_readout_conserves (x y : Rt2) :
    rt2add (gQuad (rt2add x y)) (gQuad (rt2sub x y)) =
      rt2double (rt2add (gQuad x) (gQuad y)) := by
  cases x with
  | mk p q =>
    cases y with
    | mk r s =>
      simp only [gQuad, rt2mul, rt2add, rt2sub, rt2double, Rt2.mk.injEq]
      have h1 := WitnessedDifference.GaussianIntQuantumReadout.parseval_two_point_identity p r
      have h2 := WitnessedDifference.GaussianIntQuantumReadout.parseval_two_point_identity q s
      have h3 := cross_identity p r q s
      have h4 := cross_identity q s p r
      constructor
      · omega
      · omega

/-- S5, S7. The quadratic readout is `√2`-homogeneous. -/
theorem quadratic_readout_sqrt2_homogeneous (x : Rt2) :
    gQuad (rt2mul sqrt2 x) = rt2double (gQuad x) := by
  rw [sqrt2_times]
  cases x with
  | mk p q =>
    simp only [gQuad, rt2mul, rt2double, Rt2.mk.injEq]
    constructor
    · rw [four_sq q]
      omega
    · rw [Int.mul_assoc 2 q p, Int.mul_comm p (2 * q), Int.mul_assoc 2 q p]
      have hc : p * q = q * p := Int.mul_comm p q
      omega

theorem quadratic_readout_conserves_normalized (x y : Rt2) :
    rt2add (gQuad (cmpPlus x y)) (gQuad (cmpMinus x y)) =
      rt2double (rt2double (rt2add (gQuad x) (gQuad y))) := by
  unfold cmpPlus cmpMinus
  rw [quadratic_readout_sqrt2_homogeneous, quadratic_readout_sqrt2_homogeneous,
    rt2double_add, quadratic_readout_conserves]

/-- The `√2`-homogeneity clause for a readout on pair scalars (row 4.3, S7). -/
def Sqrt2Homogeneous (g : Rt2 → Rt2) : Prop := ∀ x, g (rt2mul sqrt2 x) = rt2double (g x)

theorem quadratic_readout_is_sqrt2_homogeneous : Sqrt2Homogeneous gQuad :=
  quadratic_readout_sqrt2_homogeneous

def grid : List Int := [-2, -1, 0, 1, 2]

def conservesOn (g : Rt2 → Rt2) (x y : Rt2) : Bool :=
  decide (rt2add (g (cmpPlus x y)) (g (cmpMinus x y)) =
    rt2double (rt2double (rt2add (g x) (g y))))

/-- S5. The 625-pair grid: the quadratic, conjugate, and midpoint readouts all conserve
the comparison total. -/
theorem conservation_on_grid :
    (grid.all fun p => grid.all fun q => grid.all fun r => grid.all fun s =>
      conservesOn gQuad ⟨p, q⟩ ⟨r, s⟩ && conservesOn gConj ⟨p, q⟩ ⟨r, s⟩ &&
        conservesOn gMid2 ⟨p, q⟩ ⟨r, s⟩) = true := by
  decide

theorem conjugate_sqrt2_homogeneous_on_grid :
    (grid.all fun p => grid.all fun q =>
      decide (gConj (rt2mul sqrt2 ⟨p, q⟩) = rt2double (gConj ⟨p, q⟩))) = true := by
  decide

/-! ### S5: the conjugate rule is multiplicative; the midpoint mixture is not

The two obstructions are separate. The conjugate rule `gConj x = σ(x)²` preserves
multiplication (conjugation is a ring map), so multiplicativity alone cannot
eliminate it; it is eliminated by reversing the declared order
(`conjugate_reverses_order` above). The midpoint mixture fails multiplicativity. -/

theorem rt2mul_comm (x y : Rt2) : rt2mul x y = rt2mul y x := by
  cases x
  cases y
  simp only [rt2mul, Rt2.mk.injEq, Int.mul_comm]
  constructor <;> first | trivial | omega

theorem rt2conj_mul (x y : Rt2) : rt2conj (rt2mul x y) = rt2mul (rt2conj x) (rt2conj y) := by
  cases x
  cases y
  simp only [rt2mul, rt2conj, Rt2.mk.injEq, Int.neg_mul, Int.mul_neg, Int.neg_neg]
  constructor <;> first | trivial | omega

theorem rt2mul_assoc (x y z : Rt2) : rt2mul (rt2mul x y) z = rt2mul x (rt2mul y z) := by
  cases x
  cases y
  cases z
  simp only [rt2mul, Rt2.mk.injEq, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_comm,
    Int.mul_left_comm]
  constructor <;> first | trivial | omega

/-- S5. The conjugate readout is multiplicative on every pair scalar. -/
theorem gConj_mul (x y : Rt2) : gConj (rt2mul x y) = rt2mul (gConj x) (gConj y) := by
  unfold gConj
  rw [rt2conj_mul]
  -- (cx·cy)(cx·cy) = (cx·cx)(cy·cy)
  rw [rt2mul_assoc, ← rt2mul_assoc (rt2conj y), rt2mul_comm (rt2conj y) (rt2conj x),
    rt2mul_assoc, ← rt2mul_assoc]

/-- S5. The midpoint mixture is not multiplicative: `gMid2` is twice the midpoint, so
multiplicativity of the midpoint reads `gMid2 (x y) · 2 = gMid2 x · gMid2 y`, which fails
at `x = y = 1 + √2` (`(1 + √2)² = 3 + 2√2`). -/
theorem gMid_not_multiplicative :
    rt2mul ⟨1, 1⟩ ⟨1, 1⟩ = ⟨3, 2⟩ ∧
      rt2double (gMid2 (rt2mul ⟨1, 1⟩ ⟨1, 1⟩)) ≠ rt2mul (gMid2 ⟨1, 1⟩) (gMid2 ⟨1, 1⟩) := by
  decide

/-! ## S8: one mechanism -/

/-- The two-sector quadratic capacity. -/
def quadCapacity (u : Staging Bool) : Int := u false * u false + u true * u true

/-- S8. The quadratic capacity satisfies the law: it is DER-62's two-point identity
on each sector. -/
theorem quadCapacity_conserves : CapacityConservation quadCapacity := by
  intro u v
  have hx :=
    WitnessedDifference.GaussianIntQuantumReadout.parseval_two_point_identity (u false) (v false)
  have hy :=
    WitnessedDifference.GaussianIntQuantumReadout.parseval_two_point_identity (u true) (v true)
  show (u false + v false) * (u false + v false) + (u true + v true) * (u true + v true) +
      ((u false - v false) * (u false - v false) + (u true - v true) * (u true - v true)) =
    2 * (u false * u false + u true * u true + (v false * v false + v true * v true))
  omega

theorem quadCapacity_nonneg : Nonneg quadCapacity := fun u =>
  Int.add_nonneg (int_sq_nonneg (u false)) (int_sq_nonneg (u true))

theorem quadCapacity_reciprocity : Reciprocity quadCapacity :=
  reciprocity_of_law quadCapacity_conserves quadCapacity_nonneg

/-- S8. The counting capacity of the two-sector account fails the law. -/
theorem countCapacity_violates_law : ¬ CapacityConservation countCapacity := by
  intro h
  exact absurd (h e1 e2) (by decide)

theorem polarization_identity (p q : Int) :
    (p + q) * (p + q) - (p + -q) * (p + -q) = 4 * (p * q) := by
  have h1 : (p + q) * (p + q) = p * p + p * q + q * p + q * q := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have h2 : (p + -q) * (p + -q) = p * p - p * q - q * p + q * q := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_neg, Int.neg_mul, Int.mul_neg,
      Int.neg_mul, Int.neg_neg]
    omega
  have h3 : q * p = p * q := Int.mul_comm q p
  omega

theorem sum_sq_identity (p q : Int) :
    (p + q) * (p + q) + (p + -q) * (p + -q) = 2 * (p * p + q * q) := by
  have h1 : (p + q) * (p + q) = p * p + p * q + q * p + q * q := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have h2 : (p + -q) * (p + -q) = p * p - p * q - q * p + q * q := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_neg, Int.neg_mul, Int.mul_neg,
      Int.neg_mul, Int.neg_neg]
    omega
  omega

open WitnessedDifference.AdditiveTensorCompletion WitnessedDifference.DaggerObserverPairing in
/-- S8. DER-61's pairing is the polarization of its own self-pairing. -/
theorem gram_pairing_is_polarization {X : Type} (L : Observation X) (a b : Signed X) :
    4 * observerPairing L a b =
      observerPairing L (signedAdd a b) (signedAdd a b) -
        observerPairing L (signedSub a b) (signedSub a b) := by
  unfold observerPairing signedSub
  rw [L.map_add, L.map_add, L.map_neg]
  cases hp : L.toFun a with
  | mk p1 p2 =>
    cases hq : L.toFun b with
    | mk q1 q2 =>
      simp only [dot, vecAdd, vecNeg]
      have h1 := polarization_identity p1 q1
      have h2 := polarization_identity p2 q2
      omega

open WitnessedDifference.AdditiveTensorCompletion WitnessedDifference.DaggerObserverPairing in
/-- S8. DER-61's self-pairing satisfies the law. -/
theorem gram_capacity_conserves {X : Type} (L : Observation X) (a b : Signed X) :
    observerPairing L (signedAdd a b) (signedAdd a b) +
        observerPairing L (signedSub a b) (signedSub a b) =
      2 * (observerPairing L a a + observerPairing L b b) := by
  unfold observerPairing signedSub
  rw [L.map_add, L.map_add, L.map_neg]
  cases hp : L.toFun a with
  | mk p1 p2 =>
    cases hq : L.toFun b with
    | mk q1 q2 =>
      simp only [dot, vecAdd, vecNeg]
      have h1 := sum_sq_identity p1 q1
      have h2 := sum_sq_identity p2 q2
      omega

/-- S8. No integer scalar squares to 2 (DER-62's 2-adic obstruction, imported). -/
theorem no_integer_scalar_squares_to_two : ¬ ∃ s : Int, s * s = 2 := by
  rintro ⟨s, hs⟩
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs
    omega
  have h := WitnessedDifference.GaussianIntQuantumReadout.int_two_mul_sq_ne_sq 1 s hs0
  apply h
  rw [hs]
  decide

/-- S8. No integer scalar brings the shared part of `e1, e2` to unit capacity. -/
theorem shared_part_has_no_integer_normalizer : ¬ ∃ s : Int, s * s * 2 = 1 := by
  rintro ⟨s, hs⟩
  omega

/-- S8. What the law yields without continuity: the polarized pairing with symmetry,
additivity, integer homogeneity, and the self-pairing identity. This is the pairing
IMG-03 asks for; what IMG-03 lacks is the law itself, which the counting capacity
fails (`countCapacity_violates_law`). -/
theorem pairing_from_law {S : Type} {cap : Staging S → Int} (hL : CapacityConservation cap) :
    (∀ u v, pol cap u v = pol cap v u) ∧
    (∀ x y z, pol cap (vadd x y) z = pol cap x z + pol cap y z) ∧
    (∀ (t : Int) x z, pol cap (vsmul t x) z = t * pol cap x z) ∧
    (∀ u, pol cap u u = 4 * cap u) :=
  ⟨pol_symm hL, pol_add_left hL, pol_smul_left hL, pol_self hL⟩

/-! ## Negative boundaries: finite forms -/

/-- B1. The third-order sum of the counting cost vanishes on nonnegative stagings; the
same cost reaches the readout sum 4 (`pr_account_reaches_four`). -/
theorem counting_third_order_sum_zero (u v w : Staging Bool)
    (hu : NonnegPair u) (hv : NonnegPair v) (hw : NonnegPair w) :
    countCost (vadd (vadd u v) w) - countCost (vadd u v) - countCost (vadd u w) -
        countCost (vadd v w) + countCost u + countCost v + countCost w = 0 := by
  obtain ⟨hu1, hu2⟩ := hu
  obtain ⟨hv1, hv2⟩ := hv
  obtain ⟨hw1, hw2⟩ := hw
  have hf := iabs_third_order_sum_zero (u false) (v false) (w false) hu1 hv1 hw1
  have ht := iabs_third_order_sum_zero (u true) (v true) (w true) hu2 hv2 hw2
  show iabs (u false + v false + w false) + iabs (u true + v true + w true) -
      (iabs (u false + v false) + iabs (u true + v true)) -
      (iabs (u false + w false) + iabs (u true + w true)) -
      (iabs (v false + w false) + iabs (v true + w true)) +
      (iabs (u false) + iabs (u true)) + (iabs (v false) + iabs (v true)) +
      (iabs (w false) + iabs (w true)) = 0
  omega

/-- B2. An indefinite capacity that satisfies the law. -/
def indefiniteCapacity (u : Staging Bool) : Int :=
  u false * u false + 4 * (u false * u true) + u true * u true

theorem indefinite_capacity_conserves : CapacityConservation indefiniteCapacity := by
  intro u v
  have h1 :=
    WitnessedDifference.GaussianIntQuantumReadout.parseval_two_point_identity (u false) (v false)
  have h2 :=
    WitnessedDifference.GaussianIntQuantumReadout.parseval_two_point_identity (u true) (v true)
  have h3 := cross_identity (u false) (v false) (u true) (v true)
  show (u false + v false) * (u false + v false) + 4 * ((u false + v false) * (u true + v true)) +
        (u true + v true) * (u true + v true) +
      ((u false - v false) * (u false - v false) + 4 * ((u false - v false) * (u true - v true)) +
        (u true - v true) * (u true - v true)) =
    2 * (u false * u false + 4 * (u false * u true) + u true * u true +
      (v false * v false + 4 * (v false * v true) + v true * v true))
  omega

/-- B2. Nonnegativity on `e1`, `e2`, `e1 + e2` does not give a positive pairing: the
capacity of `e1 − e2` is `−2`. -/
theorem weak_positivity_does_not_give_pairing :
    0 ≤ indefiniteCapacity e1 ∧ 0 ≤ indefiniteCapacity e2 ∧
    0 ≤ indefiniteCapacity (vadd e1 e2) ∧ indefiniteCapacity (vsub e1 e2) < 0 := by
  decide

/-- B3. No cost-preserving symmetry of the counting account sends `e1` to `(1, 1)`. -/
theorem no_counting_symmetry_mixes_sectors :
    ¬ ∃ T : Staging Bool → Staging Bool,
      (∀ u v, T (vadd u v) = vadd (T u) (T v)) ∧ (∀ u, T (vneg u) = vneg (T u)) ∧
      (∀ u, countCost (T u) = countCost u) ∧ T e1 = fplus := by
  rintro ⟨T, _, _, hc, hT⟩
  have h := hc e1
  rw [hT] at h
  exact absurd h (by decide)

/-! ### The rational CHSH example through the scaled law

Capacity `x² + y²`, probes `f = (7/10)(x + y)`, `g = (7/10)(x − y)`, denominator
`d = 10`: numerators `7(x + y)`, `7(x − y)` over `d`, capacity numerator `100 (x² + y²)`
over `d²`. On the coordinate unit vectors the bit numerator is `392 ≤ 400` and
`S_num = 28` with `784 ≤ 800`, while `784 > 4 · 100`: `S = 14/5 > 2`. The integer
specialization `chsh_sq_le_eight_of_law` cannot instantiate this example; the scaled
law does. -/

def ratCap (u : Staging Bool) : Int := 100 * quadCapacity u
def ratF (u : Staging Bool) : Int := 7 * (u false + u true)
def ratG (u : Staging Bool) : Int := 7 * (u false - u true)

theorem ratCap_conserves : CapacityConservation ratCap := by
  intro u v
  have h := quadCapacity_conserves u v
  unfold ratCap
  omega

theorem sq_scale (k t : Int) : (k * t) * (k * t) = (k * k) * (t * t) := by
  rw [Int.mul_assoc, Int.mul_left_comm t k t, ← Int.mul_assoc]

theorem ratProbe_bound (s : Int) (a b : Int) (hs : s * s ≤ 2 * (a * a + b * b)) :
    (7 * s) * (7 * s) ≤ 100 * (a * a + b * b) := by
  rw [sq_scale]
  have ha := int_sq_nonneg a
  have hb := int_sq_nonneg b
  omega

theorem ratF_bound (w : Staging Bool) : ratF w * ratF w ≤ ratCap w :=
  ratProbe_bound _ _ _ (sq_sum_le_twice (w false) (w true))

theorem ratG_bound (w : Staging Bool) : ratG w * ratG w ≤ ratCap w := by
  have h := sq_sum_le_twice (w false) (-(w true))
  have hn : (-(w true)) * (-(w true)) = w true * w true := by
    rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
  rw [hn, ← Int.sub_eq_add_neg] at h
  exact ratProbe_bound _ _ _ h

/-- The rational example satisfies every hypothesis of the scaled law at `d = 10`,
reaches `S_num = 28`, and exceeds the classical `|S| ≤ 2` (`28² > 4 · 10²`). -/
theorem rational_chsh_example_scaled :
    (ratF e1 + ratG e1 + ratF e2 - ratG e2) * (ratF e1 + ratG e1 + ratF e2 - ratG e2) ≤
      8 * (10 * 10) ∧
    (ratF e1, ratG e1, ratF e2, ratG e2) = (7, 7, 7, -7) ∧
    (ratF e1 + ratF e2) * (ratF e1 + ratF e2) + (ratG e1 - ratG e2) * (ratG e1 - ratG e2) = 392 ∧
    (28 * 28 : Int) = 784 ∧ (4 * (10 * 10) : Int) < 784 := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  exact chsh_sq_le_eight_scaled_of_law ratCap_conserves ratF ratG
    (fun u v => by simp only [ratF, vadd]; omega) (fun u v => by simp only [ratG, vsub]; omega)
    ratF_bound ratG_bound 10 e1 e2 (by decide) (by decide)

end OmegaCodex.Bridge




## C:\Users\a343o\.codex\worktrees\omega-architecture-review\omega_codex/lean4/ProjectionObstruction/Factorization/ProjectionFactor.lean
SHA256 68ee97b010d12238235d2467ac5195a930dd8af65078ea9a10ddbc57ba486aa6

/-!
  # Factorization.ProjectionFactor
  Retraction leftover vs projected stillness and authorization non-entailment.
  AuthorityEffect: None.
-/

namespace ProjectionObstruction.Factorization

structure State where
  chart : Bool
  leftover : Bool
deriving DecidableEq, Repr

def onSlice (s : State) : Prop := s.leftover = false

def retract (s : State) : State := ⟨s.chart, false⟩

theorem retract_idempotent (s : State) : retract (retract s) = retract s := rfl

theorem retract_lands_on_slice (s : State) : onSlice (retract s) := rfl

/-- Ambient step that writes the leftover. -/
def ambientStep (s : State) : State := ⟨s.chart, true⟩

/-- Prop 3.B shape: the orbit leaves the slice. -/
theorem orbit_leaves (s : State) (_h : onSlice s) :
    ¬ onSlice (ambientStep s) := by
  intro h
  exact Bool.noConfusion h

/-- The projected family is the identity on the slice. -/
theorem projected_identity (s : State) (h : onSlice s) :
    retract (ambientStep s) = s := by
  cases s with
  | mk _ leftover =>
      simp [onSlice] at h
      subst leftover
      rfl

/-- Instantaneous leftover versus projected stillness are different facts. -/
theorem leftover_with_still_picture (s : State) (h : onSlice s) :
    ¬ onSlice (ambientStep s) ∧ retract (ambientStep s) = s :=
  ⟨orbit_leaves s h, projected_identity s h⟩

structure Engine where
  residualPositive : Bool
  authorized : Bool
deriving DecidableEq

/-- A legal engine may see a leftover and still not authorize. -/
def legalUnopened : Engine := ⟨true, false⟩

theorem residual_does_not_entail_authorization :
    ∃ e : Engine, e.residualPositive = true ∧ e.authorized = false :=
  ⟨legalUnopened, rfl, rfl⟩

/-- The illegal collapse: read a leftover as an act. -/
def collapse (residualPositive : Bool) : Bool := residualPositive

theorem collapse_disagrees_with_legal_engine :
    collapse legalUnopened.residualPositive ≠ legalUnopened.authorized := by
  decide

/-- A residual is a coboundary only after an exactness witness. -/
structure Residual where
  value : Bool

structure Adapter where
  witness : Bool

def isCoboundary (_r : Residual) : Option Adapter → Prop
  | none => False
  | some a => a.witness = true

theorem residual_not_coboundary_without_adapter (r : Residual) :
    ¬ isCoboundary r none := fun h => h

end ProjectionObstruction.Factorization




## C:\Users\a343o\.codex\worktrees\omega-architecture-review\omega_codex/lean4/WitnessedDifference/RelativePhaseWitness.lean
SHA256 c7816aab7bf8b387e0a11416264aa94bfde5dbf9662d048c1ea97bb510b5dbb8

import WitnessedDifference.ProposalAdmissionBridge
import WitnessedDifference.PhaseMultiplicity
import WitnessedDifference.CycleL1Minimum

/-!
# Relative phase as a witness: three readouts decode it, one L1 quotient cost does not

Source: new statements, written for the slice "P1" of the research package
"Three action principles, one witness?" (2026-11-11). Nothing is copied from a legacy
repository. The statements are built on existing declarations of this repository:
`ProposalAdmissionBridge.FactorsOnImage` and
`ProposalAdmissionBridge.equal_report_opposite_decision_no_decoder`,
`PhaseMultiplicity.weights`, `PhaseMultiplicity.mix`, `PhaseMultiplicity.sign_pair`,
the carrier `GaussianIntQuantumReadout.GaussianInt` with `gmul`, `gconj`, `gi`, and
`CycleL1Minimum.hol`, `cost`, `pot`, `cycle_unit_minimum` with `Obstruction.qabs`.
Prior statements of two of the facts, cited and not imported:
theory_of_finite_quantum_mechanics at revision
fdf9bbd6e793378f2fb11b0fc715c0a7fa3e1b4d, file `fm/lean/Sciences/Physics/Quantum/DerivationDagQMClosure.lean`,
`ds_qm063_holonomy_coherent_intensity_and_gauge_invariance` (an interference law) and
`ds_qm060_061_phase_fiber_and_interference_non_descent` (two-path non-descent).

Layer: the two-path statements are formal distinctions (identities over `Int` and missing
or existing decoders). The three-edge bounds are a structural obstruction over a stated
comparison class. Nothing here is an operational specification or a performed witnessing,
and nothing is a statement about a physical system, a continuum equation or an experiment.
The quotient cost is not called an action.

Content.

Two alternatives with Gaussian-integer amplitudes `z1`, `z2` (a pair `p`). Three integer
readouts: the existing sector `weights p = (|z1|^2, |z2|^2)`, the existing
`mix p = |z1 + z2|^2`, and the new `quad p = |z1 + i z2|^2` (`mix` after a quarter turn of
the second amplitude). The relative phase data are the two components of `conj z1 * z2`,
`relCos` and `relSin`.
* `weights_do_not_determine_mix`: no decoder from the weights to `mix` (data: the existing
  `sign_pair`).
* `weights_and_mix_do_not_determine_quad`: no decoder from weights and `mix` to `quad`
  (data: `(3 + 4i, 5)` and `(3 - 4i, 5)`, equal weights `(25, 25)`, equal `mix` `80`,
  `quad` `90` and `10`).
* `interference_law`, `quadrature_law`: `mix = w1 + w2 + 2 relCos` and
  `quad = w1 + w2 - 2 relSin`, for every pair.
* `three_readouts_decode_relative_phase`: a decoder from `(weights, mix, quad)` to
  `(2 relCos, 2 relSin)` exists. It returns twice each component and uses no division.
  With the two laws, `(weights, mix, quad)` and `(weights, 2 relCos, 2 relSin)` determine
  each other. Nothing is stated about what the three readouts leave open about the pair
  itself.

One cycle. Two parallel edges with claims `x1`, `x2` are the 2-cycle with claims
`x1`, `-x2` (the second edge is traversed backwards).
* `two_cycle_hol`: its holonomy is `x1 - x2`.
* `two_edge_minimum`: the unit-weight repair cost has minimum `|x1 - x2|`, an instance of
  the existing `cycle_unit_minimum` at `k = 2`. The minimum is even in `x1 - x2`. Read
  with `x1 - x2` as a relative phase, an even function does not carry the sign that
  `relSin` carries; that comparison is a reading, because the module has no map from
  claims to amplitudes.

Two independent cycles. Three parallel edges between two vertices, with phases in units
of a sixth of a turn. A repair is one integer `a` (the potential difference of the two
vertices); a lift adds a whole number of turns (`6 * n`) to an edge.
* `three_edge_phi_A`, `three_edge_phi_B`: for the phase triples `(0, 0, 2)` and
  `(0, 1, 2)`, every repair of every lift costs at least `2`, and `2` is attained.
* `sixthRoot_table`: the table `sixthRoot` has period `6`, is the list of powers of its
  entry `1` under `eMul`, has `sixthRoot 3 = -1`, and every entry has norm `1`. So the
  intensity below depends on a phase only through its residue modulo a whole turn, which
  is why lifts do not enter it.
* `three_path_intensities`: the unnormalised intensities `|u1 + u2 + u3|^2` of the two
  triples are `3` and `4`.
* `equal_cost_different_intensity`: the two triples have the same minimum cost `2` and
  different intensities. The minimum is taken over all whole-turn lifts and all repairs
  together. The statement does not compare the triples lift by lift, and lift by lift
  the minima over `a` can differ: with the first phase lifted by one turn the labels are
  `(6, 0, 2)` and `(6, 1, 2)`, with minima `6` and `5` (finite check, not a theorem
  here).

Task, comparison class and cost measure of the lower bounds. Task: minimise the sum of
the absolute edge residuals over the admitted repairs and lifts. The residuals all reach
zero only when the claims agree (equal labels on two edges, equal phases modulo `6` on
three); otherwise the minimum is positive. Comparison class: every `Int` potential
difference `a` and every lift of each phase by a multiple of `6` (three parallel edges),
or every `Int` potential on the 2-cycle (two parallel edges). Cost measure: the
unweighted sum of the absolute residuals.

Admissions, by name:
* `S0_lean_core_host`: Lean 4.33 core as host logic.
* `S5_additive_cost_target`: the cost measure is the additive sum of absolute residuals.
* Chosen carriers: `GaussianInt` pairs for two alternatives; Eisenstein integers
  `a + b w` with `w` a primitive cube root of unity, as pairs `Int × Int` with norm
  `a^2 - a b + b^2`, for three alternatives at sixth roots of unity.
* Chosen readouts: `weights` and `mix` (existing), `quad` (defined here).
* Supplied data: the pairs `(1, 1)`, `(1, -1)` (existing `sign_pair`), `(3 + 4i, 5)`,
  `(3 - 4i, 5)`, and the phase triples `(0, 0, 2)`, `(0, 1, 2)`. They are given, not
  derived.
* Imported reading, not derived here: that amplitudes of alternatives add and that a
  readout is a squared modulus. The module states integer identities; the reading is in
  `../../../../06_wdp/notes/wdp_relative_phase_witness.md`.

Not carried: any statement for angles outside the finite grids; that rational or real
potentials do no better than `Int` potentials (the minimum of a sum of absolute values of
integers is attained at an integer median; stated here, not formalised); that the cost
together with one orientation bit determines the class on one cycle (a written argument
in the research package); graphs other than two or three parallel edges; a map between
the amplitude carriers and the integer claims of the cycle statements, and a common
relative-holonomy space through which the readouts and the cost both factor (the study
reads cycle holonomy as that common datum; this module does not construct it); the closed
form `N` minus the largest cyclic gap for the three-edge minimum (finite check at orders
6 and 12 only); a decoder to `(relCos, relSin)` without the factor 2; what the three
readouts leave open about the pair.
-/

namespace WitnessedDifference.RelativePhaseWitness

open WitnessedDifference.ProposalAdmissionBridge
open WitnessedDifference.GaussianIntQuantumReadout
open WitnessedDifference.PhaseMultiplicity
open WitnessedDifference.Obstruction
open WitnessedDifference.CycleL1Minimum

/-! ## Two alternatives on the existing Gaussian-integer carrier -/

/-- The existing pair `sign_pair` read as a missing decoder: equal sector weights,
different `mix`. -/
theorem weights_do_not_determine_mix : ¬ FactorsOnImage weights mix :=
  equal_report_opposite_decision_no_decoder weights mix (gone, gone) (gone, gneg gone)
    sign_pair.1 (by decide)

/-- Quadrature readout: the existing `mix` after a quarter turn of the second amplitude. -/
def quad (p : GaussianInt × GaussianInt) : Int := mix (p.1, gmul gi p.2)

/-- Sector weights together with `mix` do not determine the quadrature readout. -/
theorem weights_and_mix_do_not_determine_quad :
    ¬ FactorsOnImage (fun p => (weights p, mix p)) quad :=
  equal_report_opposite_decision_no_decoder _ quad
    (⟨3, 4⟩, ⟨5, 0⟩) (⟨3, -4⟩, ⟨5, 0⟩) (by decide) (by decide)

/-- Integer polynomial normalisation used by the two laws below. -/
macro "rpw_poly" : tactic =>
  `(tactic| ((try simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.sub_eq_add_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero,
    Int.add_zero, Int.zero_add]); try omega))

/-- First component of `conj z1 * z2`. -/
def relCos (p : GaussianInt × GaussianInt) : Int := (gmul (gconj p.1) p.2).re

/-- Second component of `conj z1 * z2`. -/
def relSin (p : GaussianInt × GaussianInt) : Int := (gmul (gconj p.1) p.2).im

/-- `|z1 + z2|^2 = |z1|^2 + |z2|^2 + 2 Re(conj z1 * z2)`. -/
theorem interference_law (p : GaussianInt × GaussianInt) :
    mix p = (weights p).1 + (weights p).2 + 2 * relCos p := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := p
  simp only [mix, weights, relCos, gnorm, gadd, gmul, gconj]
  have h1 : (a + c) * (a + c) = a * a + (a * c + a * c) + c * c := by rpw_poly
  have h2 : (b + d) * (b + d) = b * b + (b * d + b * d) + d * d := by rpw_poly
  have h3 : -b * d = -(b * d) := Int.neg_mul b d
  omega

/-- `|z1 + i z2|^2 = |z1|^2 + |z2|^2 - 2 Im(conj z1 * z2)`. -/
theorem quadrature_law (p : GaussianInt × GaussianInt) :
    quad p = (weights p).1 + (weights p).2 - 2 * relSin p := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := p
  simp only [quad, mix, weights, relSin, gnorm, gadd, gmul, gconj, gi,
    Int.zero_mul, Int.one_mul, Int.zero_sub, Int.zero_add]
  have h1 : (a + -d) * (a + -d) = a * a - (a * d + a * d) + d * d := by rpw_poly
  have h2 : (b + c) * (b + c) = b * b + (b * c + b * c) + c * c := by rpw_poly
  have h3 : -b * c = -(b * c) := Int.neg_mul b c
  omega

/-- Sector weights, `mix` and `quad` together decode twice each relative phase component
(the decoder uses no division). -/
theorem three_readouts_decode_relative_phase :
    FactorsOnImage (fun p => (weights p, mix p, quad p))
      (fun p => (2 * relCos p, 2 * relSin p)) := by
  refine ⟨fun r => (r.val.2.1 - r.val.1.1 - r.val.1.2, r.val.1.1 + r.val.1.2 - r.val.2.2), ?_⟩
  intro p
  have h1 := interference_law p
  have h2 := quadrature_law p
  show ((mix p - (weights p).1 - (weights p).2,
         (weights p).1 + (weights p).2 - quad p) : Int × Int) =
       (2 * relCos p, 2 * relSin p)
  apply Prod.ext <;> simp only <;> omega

/-! ## One cycle: two parallel edges as the 2-cycle of `CycleL1Minimum` -/

/-- Holonomy of the 2-cycle with claims `x1`, `-x2`. -/
theorem two_cycle_hol (x1 x2 : Int) : hol 2 (pot [x1, -x2]) = x1 - x2 := by
  show x1 + (-x2 + 0) = x1 - x2
  omega

/-- The unit-weight repair cost of two parallel edges with claims `x1`, `x2` has minimum
`|x1 - x2|` over all `Int` potentials: the existing `cycle_unit_minimum` at `k = 2`. -/
theorem two_edge_minimum (x1 x2 : Int) :
    (∀ u, qabs (x1 - x2) ≤ cost 2 (fun _ => 1) (pot [x1, -x2]) u) ∧
      ∃ u, cost 2 (fun _ => 1) (pot [x1, -x2]) u = qabs (x1 - x2) :=
  two_cycle_hol x1 x2 ▸ cycle_unit_minimum 2 (pot [x1, -x2])

/-! ## Two independent cycles: three parallel edges -/

/-- Unweighted repair cost of three parallel edges with claims `x1`, `x2`, `x3` under the
potential difference `a`. -/
def threeEdgeCost (x1 x2 x3 a : Int) : Int := qabs (x1 - a) + qabs (x2 - a) + qabs (x3 - a)

/-- Phases `(0, 0, 2)` in sixths of a turn: every repair of every lift costs at least `2`,
and `2` is attained. -/
theorem three_edge_phi_A :
    (∀ n1 n2 n3 a : Int, 2 ≤ threeEdgeCost (0 + 6 * n1) (0 + 6 * n2) (2 + 6 * n3) a) ∧
    threeEdgeCost 0 0 2 0 = 2 := by
  refine ⟨?_, by decide⟩
  intro n1 n2 n3 a
  unfold threeEdgeCost qabs
  split <;> split <;> split <;> omega

/-- Phases `(0, 1, 2)` in sixths of a turn: every repair of every lift costs at least `2`,
and `2` is attained. -/
theorem three_edge_phi_B :
    (∀ n1 n2 n3 a : Int, 2 ≤ threeEdgeCost (0 + 6 * n1) (1 + 6 * n2) (2 + 6 * n3) a) ∧
    threeEdgeCost 0 1 2 1 = 2 := by
  refine ⟨?_, by decide⟩
  intro n1 n2 n3 a
  unfold threeEdgeCost qabs
  split <;> split <;> split <;> omega

/-- Eisenstein integers `a + b w`, `w` a primitive cube root of unity, as integer pairs. -/
abbrev Eis := Int × Int

/-- Norm `a^2 - a b + b^2`. -/
def eNorm (z : Eis) : Int := z.1 * z.1 - z.1 * z.2 + z.2 * z.2

/-- Sum. -/
def eAdd (z w : Eis) : Eis := (z.1 + w.1, z.2 + w.2)

/-- Product, with `w^2 = -1 - w`. -/
def eMul (z w : Eis) : Eis := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1 - z.2 * w.2)

/-- The sixth roots of unity, indexed by sixths of a turn. -/
def sixthRoot (k : Nat) : Eis :=
  match k % 6 with
  | 0 => (1, 0)
  | 1 => (1, 1)
  | 2 => (0, 1)
  | 3 => (-1, 0)
  | 4 => (-1, -1)
  | _ => (0, -1)

/-- The table has period `6`, lists the powers of its entry `1`, reaches `-1` at `3`, and
every entry has norm `1`. -/
theorem sixthRoot_table :
    (∀ k, sixthRoot (k + 6) = sixthRoot k) ∧
    (∀ k, k < 6 → sixthRoot (k + 1) = eMul (sixthRoot 1) (sixthRoot k)) ∧
    sixthRoot 3 = (-1, 0) ∧
    (∀ k, k < 6 → eNorm (sixthRoot k) = 1) := by
  refine ⟨?_, by decide, by decide, by decide⟩
  intro k
  unfold sixthRoot
  rw [Nat.add_mod_right]

/-- Unnormalised intensity of three unit amplitudes with phases `k` sixths of a turn. -/
def intensity3 (k : Nat × Nat × Nat) : Int :=
  eNorm (eAdd (eAdd (sixthRoot k.1) (sixthRoot k.2.1)) (sixthRoot k.2.2))

/-- The two phase triples have intensities `3` and `4`. -/
theorem three_path_intensities : intensity3 (0, 0, 2) = 3 ∧ intensity3 (0, 1, 2) = 4 := by
  decide

/-- Two phase triples on three parallel edges with the same minimum repair cost and
different intensities. The minimum is over all lifts by whole turns and all repairs
together (`2` for both); the statement does not compare the triples lift by lift. -/
theorem equal_cost_different_intensity :
    (∀ n1 n2 n3 a : Int,
        2 ≤ threeEdgeCost (0 + 6 * n1) (0 + 6 * n2) (2 + 6 * n3) a ∧
        2 ≤ threeEdgeCost (0 + 6 * n1) (1 + 6 * n2) (2 + 6 * n3) a) ∧
    threeEdgeCost 0 0 2 0 = 2 ∧ threeEdgeCost 0 1 2 1 = 2 ∧
    intensity3 (0, 0, 2) ≠ intensity3 (0, 1, 2) :=
  ⟨fun n1 n2 n3 a => ⟨three_edge_phi_A.1 n1 n2 n3 a, three_edge_phi_B.1 n1 n2 n3 a⟩,
   three_edge_phi_A.2, three_edge_phi_B.2, by decide⟩

end WitnessedDifference.RelativePhaseWitness




## C:\Users\a343o\.codex\worktrees\omega-architecture-review\omega_codex/lean4/WitnessedDifference/RelativeHolonomyBridge.lean
SHA256 fbf9fb3649e99e28c925f60ec0c8f44893b5b1fd4b9426915e027e3086e6a1e2

import WitnessedDifference.RelativePhaseWitness

/-!
# Relative holonomy of three parallel edges: minimum repair cost and intensity both factor through it, and the cost does not carry the intensity

Source: new statements, written for the second slice of the research package
"Three action principles, one witness?" (2026-11-11). The slice was proposed in the
response to the adversarial review of `RelativePhaseWitness` and agreed on 2026-11-11.
Nothing is copied from a legacy repository. The statements are built on existing
declarations of this repository: `RelativePhaseWitness.threeEdgeCost`, `sixthRoot`,
`intensity3`, `quad`, `relCos`, `relSin`, `interference_law`, `quadrature_law`,
`two_cycle_hol`; `ProposalAdmissionBridge.FactorsOnImage`, `ReportImage`, `imageReport`,
`equal_report_opposite_decision_no_decoder`; `PhaseMultiplicity.weights`, `mix`;
`CycleL1Minimum.hol`, `pot`; `Obstruction.qabs`.

Layer: the factorisation statements, the missing decoder, the table and the readout
identities are formal distinctions. The minimum statements are a structural obstruction
over a stated comparison class. Nothing here is an operational specification or a
performed witnessing, and nothing is a statement about a physical system, a continuum
equation or an experiment. The quotient cost is not called an action.

What the module adds to `RelativePhaseWitness`. That module states cost bounds and
intensities for two phase triples and constructs no common space. Here the common space
is constructed for three parallel edges with phases in sixths of a turn: the pair of
differences to the first phase, modulo a whole turn (`relHol6`). The minimum repair cost
and the intensity are both functions of it, and the intensity is not a function of the
minimum cost.

Content.

The lift-by-lift reading.
* `fixed_lift_minima_differ`: with the first phase lifted by one turn the labels of the
  triples `(0, 0, 2)` and `(0, 1, 2)` are `(6, 0, 2)` and `(6, 1, 2)`, and the minima
  over the repair `a` alone are `6` and `5`. So the equal minimum `2` of
  `RelativePhaseWitness.equal_cost_different_intensity` is an equality of minima over
  lifts and repairs together, and not lift by lift.

Minimum repair cost, every order `N`. Three parallel edges with integer phases; a lift
adds an integer multiple of `N` to an edge; a repair is one integer `a`.
* `largestGap N d1 d2`: the largest of the three cyclic gaps of the points `0`, `d1`,
  `d2` on a cycle of length `N`, for `0 ≤ d1, d2 < N`. `gapCostN N d1 d2` is `N` minus
  that gap.
* `mul_trichotomy`: a multiple of a positive `N` is `0`, or at least `N`, or at most
  `-N`. This is the only fact about multiples the proofs use.
* `gapCostN_lower`: for phases `(0, d1, d2)` and `N > 0`, every repair of every lift
  costs at least `gapCostN N d1 d2`. The bound needs no range for `d1`, `d2`.
* `gapCostN_attained`: for `0 ≤ d1, d2 < N` that value is attained. Each of the four
  range bounds is needed here.
* `cost_shift`: a common shift of the three phases, and whole multiples of `N` in the
  two differences, move into the repair and the lifts.
* `min_cost_is_gapCostN`: for every `N > 0` and every integer phase triple, the minimum
  over all lifts and repairs exists and equals `gapCostN` of the two differences modulo
  `N`.
* `gapCostN_nonneg`: for `0 ≤ d1, d2 < N` the value is not negative, because it is
  attained by a sum of absolute values. Outside that range it can be negative
  (`gapCostN 6 7 7 = -1`), which is why the order 6 class functions take a typed carrier.

The common space at order 6.
* `RelativeHolonomy6 := Fin 6 × Fin 6`: the carrier of the classes. The bound below `6`
  is part of the type, so `hCost` and `hIntensity` accept no pair outside the 36 classes.
* `relHol6 k`: the two differences `k2 - k1`, `k3 - k1` modulo `6`, in the carrier.
* `relHol6_cast`, `relHol6_is_cycle_holonomy_mod_six`: its components are the holonomies
  (existing `hol`) of the two 2-cycles formed by edge 2 against edge 1 and edge 3 against
  edge 1, reduced modulo `6`.
* `relHol6_image`: every class `h` of the carrier is `relHol6` of its representative
  `(0, h.1, h.2)`; with the bound in the type, the image of `relHol6` is exactly the `36`
  pairs with both entries below `6`.
* `relHol6_eq_iff`: two triples have the same relative holonomy exactly when they differ
  by one common shift of the three phases and whole turns on single edges. So the
  projection discards that and nothing else.
* `hCost`, `hIntensity`: the cost `gapCostN 6` and the intensity of the representative
  `(0, d1, d2)` of a class. `hCost_nonneg`: the cost of every class is at least `0`.
* `min_cost_is_hCost_of_relHol6`, `min_cost_factors_through_relHol6`: the minimum repair
  cost of a triple, over all lifts and repairs, is `hCost` of its relative holonomy; so
  there is a function on the image of `relHol6` that returns the minimum.
* `intensity_is_hIntensity_of_relHol6`, `intensity_factors_through_relHol6`: the
  intensity is `hIntensity` of the relative holonomy. Support: `sixthRoot_mod`,
  `intensity3_residues`, `relHol6_residues`, and the phase-shift invariance below.
  `intensity_on_residues` (the `216` residue triples) is now a corollary; no case is
  evaluated.

Phase-shift invariance of the intensity.
* `eNorm_mul`: the Eisenstein norm is multiplicative, `N(z w) = N(z) N(w)`.
* `eMul_assoc`, `eMul_eAdd`: multiplication is associative and distributes over the sum.
* `sixthRoot_succ`, `sixthRoot_add`: adding `s` sixths of a turn multiplies by
  `sixthRoot s`, for every index (from the table of `RelativePhaseWitness.sixthRoot_table`
  and induction, not from a product table).
* `sixthRoot_norm`, `eNorm_unit_mul`: every sixth root has norm `1`, and multiplication by
  an element of norm `1` keeps the norm.
* `intensity3_shift`: `I(k1 + s, k2 + s, k3 + s) = I(k1, k2, k3)`. The shifted sum is
  `sixthRoot s` times the sum. The argument uses only that the common factor has norm `1`
  and that the norm is multiplicative; the six roots enter through their table and norms.
* `intensity_does_not_factor_through_min_cost`, `hIntensity_does_not_factor_through_hCost`:
  no decoder from the minimum cost to the intensity, on triples and on classes (data:
  the triples `(0, 0, 2)`, `(0, 1, 2)`; the classes `(0, 2)`, `(1, 2)`).
* `cost_intensity_table_on_classes`, `cost_intensity_table_order6`: every triple lies in
  one row of the table cost `0, 1, 2, 3, 4` against intensity `9, 7, 3 or 4, 1, 0`. So
  at order 6 the minimum cost loses exactly the distinction between the intensities `3`
  and `4`.
* `min_cost_factors_through_intensity_order6`: at order 6 the minimum cost is a function
  of the intensity (`costOfIntensity6`). This is a fact about order 6. The finite check
  finds the same for every order below `24` and a failure at order `24`; the failure at
  order 24 is stated below for one named pair.

Order 24 (added 2026-11-11 after the review of #49).
* `Cyc24`, `root24`: the carrier `Z[x]/(x^8 - x^4 + 1)` with the class of `x` as the chosen
  primitive 24th root. `root24_order`: that class has order exactly 24.
* `intensity24 k`: `∑_{i,j} x^(k_i - k_j)` in the carrier. `intensity24_order6`: on the
  representatives `(0, 4 d1, 4 d2)` it is the integer `hIntensity (d1, d2)`, so the new
  carrier computes the same observable as the order 6 carrier.
* `minCost24`, `minCost24_is_min`: the minimum repair cost at order 24, an instance of
  `min_cost_is_gapCostN`.
* `intensity24_pair`, `minCost24_pair`: `(0, 0, 8)` and `(0, 3, 9)` have intensity 3
  both and minimum costs 8 and 9.
* `min_cost_does_not_factor_through_intensity_order24`: at order 24 the minimum cost is not
  a function of the intensity. With `intensity_does_not_factor_through_min_cost`, neither
  functional determines the other in general; the order 6 converse is a fact of order 6.

Readouts of Gaussian-integer pairs.
* `three_readouts_decode_relative_phase_exact`: a decoder from `(weights, mix, quad)` to
  `(relCos, relSin)` exists. It halves an even integer.
* `relative_data_norm`: `relCos^2 + relSin^2 = w1 * w2`.
* `readout_coherence`: `(mix - w1 - w2)^2 + (w1 + w2 - quad)^2 = 4 * w1 * w2` for every
  pair.
* `readout_tuple_refused`: no pair has weights `(1, 1)`, `mix = 2` and `quad = 3`. The
  identity is a necessary condition on a tuple of readouts. It is not shown to be
  sufficient, and it is not: `(3, 3, 12, 6)` satisfies it and `3` is not a norm of a
  Gaussian integer (finite check, not a theorem here).

Task, comparison class and cost measure of the minimum statements. Task: minimise the sum
of the absolute residuals of three parallel edges over the admitted repairs and lifts.
The residuals all reach zero only when the three phases are equal modulo `N`; otherwise
the minimum is positive. Comparison class: every `Int` potential difference `a` and every
lift of each phase by an integer multiple of `N` (`N = 6` in the order 6 statements).
Cost measure: the unweighted sum of the absolute residuals.

Admissions, by name:
* `S0_lean_core_host`: Lean 4.33 core as host logic.
* `S5_additive_cost_target`: the cost measure is the additive sum of absolute residuals.
* Chosen carriers and readouts: those of `RelativePhaseWitness` (Eisenstein integers for
  sixth roots of unity, `GaussianInt` pairs, `weights`, `mix`, `quad`), and
  `Z[x]/(x^8 - x^4 + 1)` for 24th roots. That this polynomial is the 24th cyclotomic
  polynomial is not proved here; `root24_order` shows only that `x` has order 24 in it.
* Chosen representative of a class: `(0, d1, d2)`.
* Supplied data: the triples `(0, 0, 2)`, `(0, 1, 2)`, `(0, 0, 8)`, `(0, 3, 9)`; the lifted labels `(6, 0, 2)`,
  `(6, 1, 2)`; the tuple `(1, 1, 2, 3)`. They are given, not derived.
* Imported reading, not derived here: that amplitudes of alternatives add and that a
  readout is a squared modulus.

Not carried: the intensity at orders other than `6` and `24` (the cost side is for every
order; the intensity factorisation statements are at order 6 only, and at order 24 only
the named pair is stated); the comparison of cost and intensity for every order; a map between `GaussianInt` pairs and integer claims on
two paths; that rational or real potentials do no better than `Int` potentials; the
converse of the coherence identity; graphs other than three parallel edges; any
statement about a continuum or a relational variety functional.
-/

namespace WitnessedDifference.RelativeHolonomyBridge

open WitnessedDifference.ProposalAdmissionBridge
open WitnessedDifference.GaussianIntQuantumReadout
open WitnessedDifference.PhaseMultiplicity
open WitnessedDifference.Obstruction
open WitnessedDifference.CycleL1Minimum
open WitnessedDifference.RelativePhaseWitness

/-! ## The lift-by-lift reading of `equal_cost_different_intensity` is false -/

/-- With the first phase lifted by one turn, the minima over the repair alone are `6` for
the triple `(0, 0, 2)` and `5` for the triple `(0, 1, 2)`. -/
theorem fixed_lift_minima_differ :
    (∀ a : Int, 6 ≤ threeEdgeCost (0 + 6 * 1) (0 + 6 * 0) (2 + 6 * 0) a) ∧
    threeEdgeCost (0 + 6 * 1) (0 + 6 * 0) (2 + 6 * 0) 2 = 6 ∧
    (∀ a : Int, 5 ≤ threeEdgeCost (0 + 6 * 1) (1 + 6 * 0) (2 + 6 * 0) a) ∧
    threeEdgeCost (0 + 6 * 1) (1 + 6 * 0) (2 + 6 * 0) 2 = 5 := by
  refine ⟨?_, by decide, ?_, by decide⟩ <;>
  · intro a
    unfold threeEdgeCost qabs
    split <;> split <;> split <;> omega

/-! ## Minimum repair cost of three parallel edges, every order -/

/-- A multiple of a positive integer `N` is `0`, or at least `N`, or at most `-N`. -/
theorem mul_trichotomy (N m : Int) (hN : 0 < N) : N * m = 0 ∨ N ≤ N * m ∨ N * m ≤ -N := by
  rcases Int.lt_trichotomy m 0 with h | h | h
  · right; right
    have h1 : m ≤ -1 := by omega
    have h2 := Int.mul_le_mul_of_nonneg_left h1 (Int.le_of_lt hN)
    rw [Int.mul_neg, Int.mul_one] at h2
    exact h2
  · left
    rw [h, Int.mul_zero]
  · right; left
    have h1 : 1 ≤ m := by omega
    have h2 := Int.mul_le_mul_of_nonneg_left h1 (Int.le_of_lt hN)
    rw [Int.mul_one] at h2
    exact h2

/-- Largest cyclic gap of the points `0`, `d1`, `d2` on a cycle of length `N`, for
`0 ≤ d1, d2 < N`: the gaps are `min d1 d2`, `max d1 d2 - min d1 d2` and `N - max d1 d2`. -/
def largestGap (N d1 d2 : Int) : Int :=
  max (max (min d1 d2) (max d1 d2 - min d1 d2)) (N - max d1 d2)

/-- `N` minus the largest cyclic gap. -/
def gapCostN (N d1 d2 : Int) : Int := N - largestGap N d1 d2

/-- Phases `(0, d1, d2)` in `N`-ths of a turn: every repair of every lift costs at least
`gapCostN N d1 d2`. No range is assumed for `d1` and `d2`: outside `0 ≤ d1, d2 < N` the
value is still a lower bound, and it need not be attained there. -/
theorem gapCostN_lower (N d1 d2 n1 n2 n3 a : Int) (hN : 0 < N) :
    gapCostN N d1 d2 ≤ threeEdgeCost (0 + N * n1) (d1 + N * n2) (d2 + N * n3) a := by
  have t21 := mul_trichotomy N (n2 - n1) hN
  have t31 := mul_trichotomy N (n3 - n1) hN
  have t32 := mul_trichotomy N (n3 - n2) hN
  rw [Int.mul_sub] at t21 t31 t32
  unfold gapCostN largestGap threeEdgeCost qabs
  generalize N * n1 = P1 at *
  generalize N * n2 = P2 at *
  generalize N * n3 = P3 at *
  split <;> split <;> split <;> omega

/-- Phases `(0, d1, d2)` in `N`-ths of a turn: some lift and repair cost exactly `N` minus
the largest cyclic gap. -/
theorem gapCostN_attained (N d1 d2 : Int)
    (h1 : 0 ≤ d1) (h1' : d1 < N) (h2 : 0 ≤ d2) (h2' : d2 < N) :
    ∃ n1 n2 n3 a : Int,
      threeEdgeCost (0 + N * n1) (d1 + N * n2) (d2 + N * n3) a = gapCostN N d1 d2 := by
  unfold gapCostN largestGap threeEdgeCost qabs
  by_cases h12 : d1 ≤ d2
  · by_cases hAB : d2 ≤ N - d1
    · by_cases hAC : d2 ≤ N - d2 + d1
      · refine ⟨0, 0, 0, d1, ?_⟩
        simp only [Int.mul_zero]
        split <;> split <;> split <;> omega
      · refine ⟨1, 1, 0, N, ?_⟩
        simp only [Int.mul_zero, Int.mul_one]
        split <;> split <;> split <;> omega
    · by_cases hBC : N - d1 ≤ N - d2 + d1
      · refine ⟨1, 0, 0, d2, ?_⟩
        simp only [Int.mul_zero, Int.mul_one]
        split <;> split <;> split <;> omega
      · refine ⟨1, 1, 0, N, ?_⟩
        simp only [Int.mul_zero, Int.mul_one]
        split <;> split <;> split <;> omega
  · by_cases hAB : d1 ≤ N - d2
    · by_cases hAC : d1 ≤ N - d1 + d2
      · refine ⟨0, 0, 0, d2, ?_⟩
        simp only [Int.mul_zero]
        split <;> split <;> split <;> omega
      · refine ⟨1, 0, 1, N, ?_⟩
        simp only [Int.mul_zero, Int.mul_one]
        split <;> split <;> split <;> omega
    · by_cases hBC : N - d2 ≤ N - d1 + d2
      · refine ⟨1, 0, 0, d1, ?_⟩
        simp only [Int.mul_zero, Int.mul_one]
        split <;> split <;> split <;> omega
      · refine ⟨1, 0, 1, N, ?_⟩
        simp only [Int.mul_zero, Int.mul_one]
        split <;> split <;> split <;> omega

/-- A common shift of the three phases, and whole multiples of `N` in the two differences,
move into the repair and the lifts. -/
theorem cost_shift (N k1 k2 k3 n1 n2 n3 a : Int) :
    threeEdgeCost (k1 + N * n1) (k2 + N * n2) (k3 + N * n3) a =
      threeEdgeCost (0 + N * n1) ((k2 - k1) % N + N * (n2 + (k2 - k1) / N))
        ((k3 - k1) % N + N * (n3 + (k3 - k1) / N)) (a - k1) := by
  unfold threeEdgeCost
  have q2 := Int.emod_add_mul_ediv (k2 - k1) N
  have q3 := Int.emod_add_mul_ediv (k3 - k1) N
  rw [Int.mul_add N n2, Int.mul_add N n3]
  generalize (k2 - k1) % N = R2 at *
  generalize (k3 - k1) % N = R3 at *
  generalize N * ((k2 - k1) / N) = Q2 at *
  generalize N * ((k3 - k1) / N) = Q3 at *
  generalize N * n1 = P1
  generalize N * n2 = P2
  generalize N * n3 = P3
  have e1 : k1 + P1 - a = 0 + P1 - (a - k1) := by omega
  have e2 : k2 + P2 - a = R2 + (P2 + Q2) - (a - k1) := by omega
  have e3 : k3 + P3 - a = R3 + (P3 + Q3) - (a - k1) := by omega
  rw [e1, e2, e3]

/-- For every order `N > 0` and every integer phase triple, the minimum repair cost over
all lifts by multiples of `N` and all repairs is `N` minus the largest cyclic gap of the
two differences to the first phase, reduced modulo `N`: a lower bound for every lift and
repair, and attained. -/
theorem min_cost_is_gapCostN (N k1 k2 k3 : Int) (hN : 0 < N) :
    (∀ n1 n2 n3 a : Int,
        gapCostN N ((k2 - k1) % N) ((k3 - k1) % N) ≤
          threeEdgeCost (k1 + N * n1) (k2 + N * n2) (k3 + N * n3) a) ∧
    ∃ n1 n2 n3 a : Int,
        threeEdgeCost (k1 + N * n1) (k2 + N * n2) (k3 + N * n3) a =
          gapCostN N ((k2 - k1) % N) ((k3 - k1) % N) := by
  have hne : N ≠ 0 := by omega
  have b1l : 0 ≤ (k2 - k1) % N := Int.emod_nonneg _ hne
  have b1u : (k2 - k1) % N < N := Int.emod_lt_of_pos _ hN
  have b2l : 0 ≤ (k3 - k1) % N := Int.emod_nonneg _ hne
  have b2u : (k3 - k1) % N < N := Int.emod_lt_of_pos _ hN
  constructor
  · intro n1 n2 n3 a
    rw [cost_shift]
    exact gapCostN_lower N _ _ _ _ _ _ hN
  · obtain ⟨n1, n2, n3, a, h⟩ := gapCostN_attained N _ _ b1l b1u b2l b2u
    refine ⟨n1, n2 - (k2 - k1) / N, n3 - (k3 - k1) / N, a + k1, ?_⟩
    rw [cost_shift, Int.sub_add_cancel, Int.sub_add_cancel, Int.add_sub_cancel]
    exact h

/-- The minimum is never negative: for `0 ≤ d1, d2 < N`, `gapCostN N d1 d2` is attained by
a sum of absolute values. -/
theorem gapCostN_nonneg (N d1 d2 : Int)
    (h1 : 0 ≤ d1) (h1' : d1 < N) (h2 : 0 ≤ d2) (h2' : d2 < N) : 0 ≤ gapCostN N d1 d2 := by
  obtain ⟨n1, n2, n3, a, h⟩ := gapCostN_attained N d1 d2 h1 h1' h2 h2'
  rw [← h]
  unfold threeEdgeCost qabs
  split <;> split <;> split <;> omega

/-! ## The relative holonomy space at order 6 -/

/-- The carrier of relative holonomy classes at order 6: two residues modulo a whole turn.
The bound is in the type, so no pair outside the 36 classes can be passed to `hCost` or
`hIntensity`. A numeral at `Fin 6` is read modulo `6` by Lean's `OfNat` instance, so
`((7 : Fin 6), (7 : Fin 6))` names the class `(1, 1)`; a pair of naturals needs a proof of
both bounds to enter. -/
abbrev RelativeHolonomy6 := Fin 6 × Fin 6

/-- Relative holonomy of a phase triple in sixths of a turn: the differences of the second
and third phase to the first, modulo a whole turn. -/
def relHol6 (k : Nat × Nat × Nat) : RelativeHolonomy6 :=
  (⟨(k.2.1 + 6 - k.1 % 6) % 6, Nat.mod_lt _ (by decide)⟩,
   ⟨(k.2.2 + 6 - k.1 % 6) % 6, Nat.mod_lt _ (by decide)⟩)

/-- The components of `relHol6` as integer differences modulo `6`. -/
theorem relHol6_cast (k : Nat × Nat × Nat) :
    ((relHol6 k).1.val : Int) = ((k.2.1 : Int) - k.1) % 6 ∧
    ((relHol6 k).2.val : Int) = ((k.2.2 : Int) - k.1) % 6 := by
  unfold relHol6
  constructor <;> simp only <;> omega

/-- The components of `relHol6` are the holonomies of the two 2-cycles formed by edge 2
against edge 1 and by edge 3 against edge 1, reduced modulo `6`. -/
theorem relHol6_is_cycle_holonomy_mod_six (k : Nat × Nat × Nat) :
    ((relHol6 k).1.val : Int) = hol 2 (pot [(k.2.1 : Int), -(k.1 : Int)]) % 6 ∧
    ((relHol6 k).2.val : Int) = hol 2 (pot [(k.2.2 : Int), -(k.1 : Int)]) % 6 := by
  rw [two_cycle_hol, two_cycle_hol]
  exact relHol6_cast k

/-- Every class of the carrier is the relative holonomy of a phase triple, namely of its
representative `(0, d1, d2)`. With the bound in the type this is the statement that the
image of `relHol6` is the 36 pairs with both entries below `6`. -/
theorem relHol6_image (h : RelativeHolonomy6) : relHol6 (0, h.1.val, h.2.val) = h := by
  obtain ⟨⟨d1, h1⟩, ⟨d2, h2⟩⟩ := h
  unfold relHol6
  apply Prod.ext <;> apply Fin.ext <;> simp only <;> omega

/-- Two phase triples have the same relative holonomy exactly when they differ by one
common shift of the three phases and whole turns on single edges. -/
theorem relHol6_eq_iff (k k' : Nat × Nat × Nat) :
    relHol6 k = relHol6 k' ↔
      ∃ s : Int, ((k'.1 : Int) - k.1 - s) % 6 = 0 ∧ ((k'.2.1 : Int) - k.2.1 - s) % 6 = 0 ∧
        ((k'.2.2 : Int) - k.2.2 - s) % 6 = 0 := by
  obtain ⟨a1, a2⟩ := relHol6_cast k
  obtain ⟨b1, b2⟩ := relHol6_cast k'
  constructor
  · intro h
    rw [h] at a1 a2
    refine ⟨(k'.1 : Int) - k.1, ?_, ?_, ?_⟩ <;> omega
  · rintro ⟨s, h1, h2, h3⟩
    apply Prod.ext <;> apply Fin.ext <;> omega

/-- Minimum repair cost of a class: `6` minus the largest cyclic gap. -/
def hCost (h : RelativeHolonomy6) : Int := gapCostN 6 h.1.val h.2.val

/-- Intensity of the class representative `(0, d1, d2)`. -/
def hIntensity (h : RelativeHolonomy6) : Int := intensity3 (0, h.1.val, h.2.val)

/-- The minimum repair cost of a class is not negative. -/
theorem hCost_nonneg (h : RelativeHolonomy6) : 0 ≤ hCost h := by
  unfold hCost
  exact gapCostN_nonneg 6 _ _ (Int.natCast_nonneg _) (by have := h.1.isLt; omega)
    (Int.natCast_nonneg _) (by have := h.2.isLt; omega)

/-- The minimum repair cost of a phase triple, over every lift by whole turns and every
repair, is `hCost` of its relative holonomy: a lower bound for every lift and repair, and
attained. -/
theorem min_cost_is_hCost_of_relHol6 (k : Nat × Nat × Nat) :
    (∀ n1 n2 n3 a : Int,
        hCost (relHol6 k) ≤
          threeEdgeCost (k.1 + 6 * n1) (k.2.1 + 6 * n2) (k.2.2 + 6 * n3) a) ∧
    ∃ n1 n2 n3 a : Int,
        threeEdgeCost (k.1 + 6 * n1) (k.2.1 + 6 * n2) (k.2.2 + 6 * n3) a =
          hCost (relHol6 k) := by
  obtain ⟨hc1, hc2⟩ := relHol6_cast k
  unfold hCost
  rw [hc1, hc2]
  exact min_cost_is_gapCostN 6 k.1 k.2.1 k.2.2 (by decide)

/-- The minimum repair cost is a function of the relative holonomy: one function on the
image of `relHol6` returns, for every triple, a lower bound of every lift and repair that
is attained. -/
theorem min_cost_factors_through_relHol6 :
    ∃ F : ReportImage relHol6 → Int, ∀ k : Nat × Nat × Nat,
      (∀ n1 n2 n3 a : Int,
          F (imageReport relHol6 k) ≤
            threeEdgeCost (k.1 + 6 * n1) (k.2.1 + 6 * n2) (k.2.2 + 6 * n3) a) ∧
      ∃ n1 n2 n3 a : Int,
          threeEdgeCost (k.1 + 6 * n1) (k.2.1 + 6 * n2) (k.2.2 + 6 * n3) a =
            F (imageReport relHol6 k) :=
  ⟨fun r => hCost r.val, min_cost_is_hCost_of_relHol6⟩

/-- `sixthRoot` depends on its index modulo `6`. -/
theorem sixthRoot_mod (k : Nat) : sixthRoot (k % 6) = sixthRoot k := by
  unfold sixthRoot
  rw [Nat.mod_mod]

/-- The intensity depends on the three phases modulo `6`. -/
theorem intensity3_residues (k : Nat × Nat × Nat) :
    intensity3 (k.1 % 6, k.2.1 % 6, k.2.2 % 6) = intensity3 k := by
  unfold intensity3
  simp only [sixthRoot_mod]

/-! ## Phase-shift invariance of the intensity, from multiplicativity of the norm -/

/-- The Eisenstein norm is multiplicative: `N(z w) = N(z) N(w)`. -/
theorem eNorm_mul (z w : Eis) : eNorm (eMul z w) = eNorm z * eNorm w := by
  obtain ⟨a, b⟩ := z
  obtain ⟨c, d⟩ := w
  simp only [eNorm, eMul]
  simp only [Int.mul_add, Int.sub_eq_add_neg, Int.mul_neg, Int.neg_add, Int.neg_neg,
    Int.mul_comm, Int.mul_left_comm]
  omega

/-- Multiplication of Eisenstein integers is associative. -/
theorem eMul_assoc (x y z : Eis) : eMul (eMul x y) z = eMul x (eMul y z) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  obtain ⟨e, f⟩ := z
  simp only [eMul]
  apply Prod.ext
  · simp only [Int.mul_add, Int.sub_eq_add_neg, Int.mul_neg, Int.neg_add, Int.neg_neg,
      Int.mul_comm, Int.mul_left_comm]
    omega
  · simp only [Int.mul_add, Int.sub_eq_add_neg, Int.mul_neg, Int.neg_add, Int.neg_neg,
      Int.mul_comm, Int.mul_left_comm]
    omega

/-- Multiplication distributes over the sum. -/
theorem eMul_eAdd (u z w : Eis) : eMul u (eAdd z w) = eAdd (eMul u z) (eMul u w) := by
  obtain ⟨a, b⟩ := u
  obtain ⟨c, d⟩ := z
  obtain ⟨e, f⟩ := w
  simp only [eMul, eAdd]
  apply Prod.ext <;> simp only [Int.mul_add] <;> omega

/-- One more sixth of a turn is multiplication by `sixthRoot 1`, for every index. -/
theorem sixthRoot_succ (k : Nat) : sixthRoot (k + 1) = eMul (sixthRoot 1) (sixthRoot k) := by
  have hk : k % 6 < 6 := Nat.mod_lt _ (by decide)
  have step := sixthRoot_table.2.1 (k % 6) hk
  have e : (k % 6 + 1) % 6 = (k + 1) % 6 := by omega
  rw [← sixthRoot_mod (k % 6 + 1), e, sixthRoot_mod, sixthRoot_mod] at step
  exact step

/-- Adding `s` sixths of a turn is multiplication by `sixthRoot s`. -/
theorem sixthRoot_add (k s : Nat) : sixthRoot (k + s) = eMul (sixthRoot s) (sixthRoot k) := by
  induction s with
  | zero =>
    obtain ⟨a, b⟩ := sixthRoot k
    show (a, b) = ((1 : Int) * a - 0 * b, 1 * b + 0 * a - 0 * b)
    apply Prod.ext <;> simp only <;> omega
  | succ s ih =>
    rw [← Nat.add_assoc, sixthRoot_succ, ih, ← eMul_assoc, ← sixthRoot_succ]

/-- Every sixth root has norm `1`. -/
theorem sixthRoot_norm (k : Nat) : eNorm (sixthRoot k) = 1 := by
  rw [← sixthRoot_mod]
  exact sixthRoot_table.2.2.2 (k % 6) (Nat.mod_lt _ (by decide))

/-- Multiplication by an element of norm `1` keeps the norm. -/
theorem eNorm_unit_mul (u z : Eis) (hu : eNorm u = 1) : eNorm (eMul u z) = eNorm z := by
  rw [eNorm_mul, hu, Int.one_mul]

/-- A common phase shift leaves the intensity unchanged:
`I(k1 + s, k2 + s, k3 + s) = I(k1, k2, k3)`. The sum of the shifted amplitudes is
`sixthRoot s` times the sum, and `sixthRoot s` has norm `1`. -/
theorem intensity3_shift (k : Nat × Nat × Nat) (s : Nat) :
    intensity3 (k.1 + s, k.2.1 + s, k.2.2 + s) = intensity3 k := by
  unfold intensity3
  simp only [sixthRoot_add _ s]
  rw [← eMul_eAdd, ← eMul_eAdd]
  exact eNorm_unit_mul _ _ (sixthRoot_norm s)

/-- `relHol6` depends on the three phases modulo `6`. -/
theorem relHol6_residues (k : Nat × Nat × Nat) :
    relHol6 (k.1 % 6, k.2.1 % 6, k.2.2 % 6) = relHol6 k := by
  unfold relHol6
  apply Prod.ext <;> apply Fin.ext <;> simp only <;> omega

/-- The intensity of a phase triple is `hIntensity` of its relative holonomy. Proof: the
triple and the representative `(0, d1, d2)` of its class, shifted by `k1 mod 6`, agree
modulo `6`, and the shift does not change the intensity (`intensity3_shift`). -/
theorem intensity_is_hIntensity_of_relHol6 (k : Nat × Nat × Nat) :
    intensity3 k = hIntensity (relHol6 k) := by
  have e1 : (0 + k.1 % 6) % 6 = k.1 % 6 := by omega
  have e2 : ((relHol6 k).1.val + k.1 % 6) % 6 = k.2.1 % 6 := by
    unfold relHol6; simp only; omega
  have e3 : ((relHol6 k).2.val + k.1 % 6) % 6 = k.2.2 % 6 := by
    unfold relHol6; simp only; omega
  calc intensity3 k = intensity3 (k.1 % 6, k.2.1 % 6, k.2.2 % 6) := (intensity3_residues k).symm
    _ = intensity3 ((0 + k.1 % 6) % 6, ((relHol6 k).1.val + k.1 % 6) % 6,
          ((relHol6 k).2.val + k.1 % 6) % 6) := by rw [e1, e2, e3]
    _ = intensity3 (0 + k.1 % 6, (relHol6 k).1.val + k.1 % 6, (relHol6 k).2.val + k.1 % 6) :=
          intensity3_residues (0 + k.1 % 6, (relHol6 k).1.val + k.1 % 6,
            (relHol6 k).2.val + k.1 % 6)
    _ = hIntensity (relHol6 k) :=
          intensity3_shift (0, (relHol6 k).1.val, (relHol6 k).2.val) (k.1 % 6)

/-- On all `216` residue triples the intensity is `hIntensity` of the relative holonomy. A
corollary of `intensity_is_hIntensity_of_relHol6`; no case is evaluated. -/
theorem intensity_on_residues : ∀ r1 r2 r3 : Fin 6,
    intensity3 (r1.val, r2.val, r3.val) = hIntensity (relHol6 (r1.val, r2.val, r3.val)) :=
  fun r1 r2 r3 => intensity_is_hIntensity_of_relHol6 (r1.val, r2.val, r3.val)

/-- The intensity is a function of the relative holonomy. -/
theorem intensity_factors_through_relHol6 : FactorsOnImage relHol6 intensity3 :=
  ⟨fun r => hIntensity r.val, fun k => (intensity_is_hIntensity_of_relHol6 k).symm⟩

/-- The intensity is not a function of the minimum repair cost. -/
theorem intensity_does_not_factor_through_min_cost :
    ¬ FactorsOnImage (fun k => hCost (relHol6 k)) intensity3 :=
  equal_report_opposite_decision_no_decoder _ intensity3 (0, 0, 2) (0, 1, 2)
    (by decide) (by decide)

/-- The same on the classes: `hIntensity` is not a function of `hCost`. -/
theorem hIntensity_does_not_factor_through_hCost : ¬ FactorsOnImage hCost hIntensity :=
  equal_report_opposite_decision_no_decoder hCost hIntensity (0, 2) (1, 2)
    (by decide) (by decide)

set_option maxRecDepth 20000 in
/-- Every class lies in one row of the table of cost against intensity. -/
theorem cost_intensity_table_on_classes : ∀ d1 d2 : Fin 6,
    (hCost (d1, d2) = 0 ∧ hIntensity (d1, d2) = 9) ∨
    (hCost (d1, d2) = 1 ∧ hIntensity (d1, d2) = 7) ∨
    (hCost (d1, d2) = 2 ∧ (hIntensity (d1, d2) = 3 ∨ hIntensity (d1, d2) = 4)) ∨
    (hCost (d1, d2) = 3 ∧ hIntensity (d1, d2) = 1) ∨
    (hCost (d1, d2) = 4 ∧ hIntensity (d1, d2) = 0) := by
  decide

/-- Every phase triple lies in one row of the table: minimum cost `0, 1, 2, 3, 4` against
intensity `9, 7, 3 or 4, 1, 0`. The minimum cost fixes the intensity except at cost `2`. -/
theorem cost_intensity_table_order6 (k : Nat × Nat × Nat) :
    (hCost (relHol6 k) = 0 ∧ intensity3 k = 9) ∨
    (hCost (relHol6 k) = 1 ∧ intensity3 k = 7) ∨
    (hCost (relHol6 k) = 2 ∧ (intensity3 k = 3 ∨ intensity3 k = 4)) ∨
    (hCost (relHol6 k) = 3 ∧ intensity3 k = 1) ∨
    (hCost (relHol6 k) = 4 ∧ intensity3 k = 0) := by
  have h := cost_intensity_table_on_classes (relHol6 k).1 (relHol6 k).2
  rw [intensity_is_hIntensity_of_relHol6 k]
  exact h

/-- Table from intensity to minimum cost at order 6. -/
def costOfIntensity6 (i : Int) : Int :=
  if i = 9 then 0 else if i = 7 then 1 else if i = 4 then 2 else if i = 3 then 2
  else if i = 1 then 3 else 4

/-- At order 6 the minimum repair cost is a function of the intensity. -/
theorem min_cost_factors_through_intensity_order6 :
    FactorsOnImage intensity3 (fun k => hCost (relHol6 k)) := by
  refine ⟨fun r => costOfIntensity6 r.val, ?_⟩
  intro k
  show costOfIntensity6 (intensity3 k) = hCost (relHol6 k)
  rcases cost_intensity_table_order6 k with ⟨hc, hi⟩ | ⟨hc, hi⟩ | ⟨hc, hi | hi⟩ | ⟨hc, hi⟩ |
    ⟨hc, hi⟩ <;> rw [hc, hi] <;> rfl

/-! ## Order 24: the minimum cost is not a function of the intensity -/

/-- Elements `c0 + c1 x + ... + c7 x^7` of `Z[x]/(x^8 - x^4 + 1)`, the 24th cyclotomic
polynomial. The class of `x` is the chosen primitive 24th root of unity. -/
structure Cyc24 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
  c6 : Int
  c7 : Int
deriving DecidableEq

/-- Sum. -/
def cyc24Add (z w : Cyc24) : Cyc24 :=
  ⟨z.c0 + w.c0, z.c1 + w.c1, z.c2 + w.c2, z.c3 + w.c3, z.c4 + w.c4, z.c5 + w.c5,
   z.c6 + w.c6, z.c7 + w.c7⟩

/-- Multiplication by `x`, with `x^8 = x^4 - 1`. -/
def cyc24MulX (z : Cyc24) : Cyc24 :=
  ⟨-z.c7, z.c0, z.c1, z.c2, z.c3 + z.c7, z.c4, z.c5, z.c6⟩

/-- The integer `n` in the carrier. -/
def cyc24Const (n : Int) : Cyc24 := ⟨n, 0, 0, 0, 0, 0, 0, 0⟩

/-- `x^k`. -/
def root24Pow : Nat → Cyc24
  | 0 => cyc24Const 1
  | k + 1 => cyc24MulX (root24Pow k)

/-- The root for a phase of `k` 24ths of a turn. -/
def root24 (k : Nat) : Cyc24 := root24Pow (k % 24)

/-- The class of `x` has order exactly `24`: `x^24 = 1` and no smaller positive power is
`1`. -/
theorem root24_order :
    root24Pow 24 = cyc24Const 1 ∧
    ∀ k : Fin 24, k.val ≠ 0 → root24Pow k.val ≠ cyc24Const 1 := by
  decide

/-- Intensity of three unit amplitudes with phases in 24ths of a turn, as the element
`∑_{i,j} x^(k_i - k_j)` of the carrier (`x^(-k)` is written `x^(24 - k mod 24)`). Under the
imported reading this is `|x^k1 + x^k2 + x^k3|^2`, with the conjugate of a root its
inverse. -/
def intensity24 (k : Nat × Nat × Nat) : Cyc24 :=
  let ks := [k.1, k.2.1, k.2.2]
  ks.foldr (fun i acc => ks.foldr (fun j acc' => cyc24Add (root24 (i + (24 - j % 24))) acc')
    acc) (cyc24Const 0)

set_option maxRecDepth 20000 in
/-- The carrier agrees with the order 6 intensity: `x^4` is a primitive sixth root, and on
the representatives `(0, 4 d1, 4 d2)` of the 36 classes `intensity24` is the integer
`hIntensity (d1, d2)`. -/
theorem intensity24_order6 : ∀ d1 d2 : Fin 6,
    intensity24 (0, 4 * d1.val, 4 * d2.val) = cyc24Const (hIntensity (d1, d2)) := by
  decide

/-- The triples `(0, 0, 8)` and `(0, 3, 9)` have the same intensity, the integer `3`. -/
theorem intensity24_pair :
    intensity24 (0, 0, 8) = cyc24Const 3 ∧ intensity24 (0, 3, 9) = cyc24Const 3 := by
  decide

/-- Minimum repair cost at order 24: `24` minus the largest cyclic gap of the differences. -/
def minCost24 (k : Nat × Nat × Nat) : Int :=
  gapCostN 24 (((k.2.1 : Int) - k.1) % 24) (((k.2.2 : Int) - k.1) % 24)

/-- `minCost24` is the minimum over every lift by whole turns and every repair. -/
theorem minCost24_is_min (k : Nat × Nat × Nat) :
    (∀ n1 n2 n3 a : Int,
        minCost24 k ≤ threeEdgeCost (k.1 + 24 * n1) (k.2.1 + 24 * n2) (k.2.2 + 24 * n3) a) ∧
    ∃ n1 n2 n3 a : Int,
        threeEdgeCost (k.1 + 24 * n1) (k.2.1 + 24 * n2) (k.2.2 + 24 * n3) a = minCost24 k :=
  min_cost_is_gapCostN 24 k.1 k.2.1 k.2.2 (by decide)

/-- The minimum costs of the two triples are `8` and `9`. -/
theorem minCost24_pair : minCost24 (0, 0, 8) = 8 ∧ minCost24 (0, 3, 9) = 9 := by
  decide

/-- At order 24 the minimum repair cost is not a function of the intensity. Compare
`min_cost_factors_through_intensity_order6`: at order 6 it is. -/
theorem min_cost_does_not_factor_through_intensity_order24 :
    ¬ FactorsOnImage intensity24 minCost24 :=
  equal_report_opposite_decision_no_decoder intensity24 minCost24 (0, 0, 8) (0, 3, 9)
    (intensity24_pair.1.trans intensity24_pair.2.symm) (by decide)

/-! ## Readouts of Gaussian-integer pairs: exact decoder and coherence identity -/

/-- Sector weights, `mix` and `quad` together decode both relative phase components. The
decoder halves an even integer. -/
theorem three_readouts_decode_relative_phase_exact :
    FactorsOnImage (fun p => (weights p, mix p, quad p)) (fun p => (relCos p, relSin p)) := by
  refine ⟨fun r => ((r.val.2.1 - r.val.1.1 - r.val.1.2) / 2,
    (r.val.1.1 + r.val.1.2 - r.val.2.2) / 2), ?_⟩
  intro p
  have h1 := interference_law p
  have h2 := quadrature_law p
  show (((mix p - (weights p).1 - (weights p).2) / 2,
         ((weights p).1 + (weights p).2 - quad p) / 2) : Int × Int) = (relCos p, relSin p)
  apply Prod.ext <;> simp only <;> omega

/-- `|conj z1 * z2|^2 = |z1|^2 * |z2|^2`. -/
theorem relative_data_norm (p : GaussianInt × GaussianInt) :
    relCos p * relCos p + relSin p * relSin p = (weights p).1 * (weights p).2 := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := p
  simp only [weights, relCos, relSin, gnorm, gmul, gconj]
  simp only [Int.mul_add, Int.mul_neg, Int.neg_neg, Int.sub_eq_add_neg,
    Int.mul_comm, Int.mul_left_comm]
  omega

/-- Coherence identity of the three readouts:
`(mix - w1 - w2)^2 + (w1 + w2 - quad)^2 = 4 * w1 * w2`. -/
theorem readout_coherence (p : GaussianInt × GaussianInt) :
    (mix p - (weights p).1 - (weights p).2) * (mix p - (weights p).1 - (weights p).2) +
      ((weights p).1 + (weights p).2 - quad p) * ((weights p).1 + (weights p).2 - quad p) =
      4 * ((weights p).1 * (weights p).2) := by
  have h1 : mix p - (weights p).1 - (weights p).2 = 2 * relCos p := by
    have := interference_law p; omega
  have h2 : (weights p).1 + (weights p).2 - quad p = 2 * relSin p := by
    have := quadrature_law p; omega
  rw [h1, h2, ← relative_data_norm p]
  have e1 : 2 * relCos p * (2 * relCos p) = 4 * (relCos p * relCos p) := by
    rw [Int.mul_assoc, Int.mul_left_comm (relCos p) 2 (relCos p), ← Int.mul_assoc]; rfl
  have e2 : 2 * relSin p * (2 * relSin p) = 4 * (relSin p * relSin p) := by
    rw [Int.mul_assoc, Int.mul_left_comm (relSin p) 2 (relSin p), ← Int.mul_assoc]; rfl
  rw [e1, e2, Int.mul_add]

/-- No pair has sector weights `(1, 1)`, `mix = 2` and `quad = 3`: the coherence identity
refuses the tuple. -/
theorem readout_tuple_refused :
    ¬ ∃ p : GaussianInt × GaussianInt, weights p = (1, 1) ∧ mix p = 2 ∧ quad p = 3 := by
  rintro ⟨p, hw, hm, hq⟩
  have h := readout_coherence p
  rw [hw, hm, hq] at h
  exact absurd h (by decide)

end WitnessedDifference.RelativeHolonomyBridge




## C:\Users\a343o\.codex\worktrees\omega-architecture-review\omega_codex/lean4/WitnessedDifference/RelativePhasePairing.lean
SHA256 fa1fa05cd5bf9dff23a727c60f311035d020e2333b5f9184563d5c0a6b6b3393

import WitnessedDifference.GaussianWeightWidth

namespace WitnessedDifference.RelativePhasePairing
open FiniteHermitianization

/-- Diagonal of the Hermitian matrix with diagonal entries a,b
    and conjugate off-diagonal entries c and conj(c). -/
def energy (a b : Q) (c x y : GaussianRat) : Q :=
  a * gnorm x + b * gnorm y + 2 * (gmul (gconj x) (gmul c y)).re

theorem axis_readouts (a b : Q) (c x y : GaussianRat) :
    energy a b c x gzero = a * gnorm x ∧ energy a b c gzero y = b * gnorm y := by
  constructor <;> simp only [energy, gnorm, gmul, gconj, gzero] <;> rat_ring

theorem common_quarter_turn (a b : Q) (c x y : GaussianRat) :
    energy a b c (gmul gi x) (gmul gi y) = energy a b c x y := by
  have unit : gnorm gi = 1 := by decide +kernel
  simp only [energy, gnorm_mul, unit, Q.one_mul]
  simp only [gmul, gconj, gi]
  rat_ring

private theorem first_comparison (a b : Q) (c : GaussianRat) :
    energy a b c gone gone = energy a b c gone (gneg gone) ↔ c.re = 0 := by
  have delta : energy a b c gone gone - energy a b c gone (gneg gone) = c.re * 4 := by
    simp only [energy, gnorm, gmul, gconj, gone, gneg]
    rw [show (4 : Q) = 2 + 2 by decide]
    rat_ring
  constructor
  · intro same
    rw [same, Q.sub_eq_add_neg, Q.add_neg_cancel] at delta
    exact (Q.eq_div_iff (by decide : (4 : Q) ≠ 0)).mpr delta.symm |>.trans (Q.zero_div 4)
  · intro h
    simp only [energy, gnorm, gmul, gconj, gone, gneg, h]
    rat_ring

private theorem second_comparison (a b : Q) (c : GaussianRat) :
    energy a b c gone gi = energy a b c gone (gneg gi) ↔ c.im = 0 := by
  have delta : energy a b c gone (gneg gi) - energy a b c gone gi = c.im * 4 := by
    simp only [energy, gnorm, gmul, gconj, gone, gi, gneg]
    rw [show (4 : Q) = 2 + 2 by decide]
    rat_ring
  constructor
  · intro same
    rw [same, Q.sub_eq_add_neg, Q.add_neg_cancel] at delta
    exact (Q.eq_div_iff (by decide : (4 : Q) ≠ 0)).mpr delta.symm |>.trans (Q.zero_div 4)
  · intro h
    simp only [energy, gnorm, gmul, gconj, gone, gi, gneg, h]
    rat_ring

theorem two_comparisons_determine_cross_term (a b : Q) (c : GaussianRat) :
    (energy a b c gone gone = energy a b c gone (gneg gone) ∧
      energy a b c gone gi = energy a b c gone (gneg gi)) ↔ c = gzero := by
  rw [first_comparison, second_comparison]
  constructor
  · rintro ⟨re, im⟩
    exact gaussian_ext re im
  · rintro rfl
    exact ⟨rfl, rfl⟩

theorem relative_quarter_turn_iff_diagonal (a b : Q) (c : GaussianRat) :
    (∀ x y, energy a b c x (gmul gi y) = energy a b c x y) ↔ c = gzero := by
  constructor
  · intro invariant
    have flip (x y : GaussianRat) : energy a b c x (gneg y) = energy a b c x y := by
      have negated : gmul gi (gmul gi y) = gneg y := by
        rw [← gmul_assoc, gi_square]
        apply gaussian_ext <;> simp only [gmul, gneg, gone] <;> rat_ring
      rw [← negated, invariant, invariant]
    exact (two_comparisons_determine_cross_term a b c).mp
      ⟨(flip gone gone).symm, (flip gone gi).symm⟩
  · rintro rfl x y
    have unit : gnorm gi = 1 := by decide +kernel
    simp only [energy, gnorm_mul, unit, Q.one_mul]
    simp only [gmul, gzero]
    rat_ring

theorem neither_comparison_alone_suffices :
    gi ≠ gzero ∧ gone ≠ gzero ∧
      energy 2 2 gi gone gone = energy 2 2 gi gone (gneg gone) ∧
      energy 2 2 gone gone gi = energy 2 2 gone gone (gneg gi) := by
  decide +kernel

theorem coupled_rival_is_sum_of_squares (x y : GaussianRat) :
    energy 2 2 gone x y = gnorm x + gnorm y + gnorm (gadd x y) := by
  simp only [energy, gnorm, gmul, gconj, gone, gadd]
  rat_ring

theorem coupled_rival_disagrees_on_joint_state :
    energy 2 2 gone gone gone = 6 ∧ energy 2 2 gzero gone gone = 4 := by
  decide +kernel

open GaussianWeightWidth (blockMass thirds)

private def thirdPair (re im : Int) : GaussianRat := ⟨thirds re, thirds im⟩

theorem normalized_thirds_allow_distinct_couplings :
    let x := thirdPair 1 1
    let y := thirdPair 2 1
    let tail := thirdPair 1 0
    let half : GaussianRat := ⟨(1 : Q) / 2, 0⟩
    blockMass [x, tail] = thirds 1 ∧ blockMass [y, tail] = thirds 2 ∧
      energy 1 1 gzero x y + energy 1 1 gzero tail tail = 1 ∧
      energy 1 1 half x y + energy 1 1 half tail tail = (13 : Q) / 9 ∧
      energy 1 1 half x (gmul gi y) + energy 1 1 half tail (gmul gi tail) = (10 : Q) / 9 := by
  decide +kernel

#print axioms axis_readouts
#print axioms common_quarter_turn
#print axioms two_comparisons_determine_cross_term
#print axioms relative_quarter_turn_iff_diagonal
#print axioms neither_comparison_alone_suffices
#print axioms coupled_rival_is_sum_of_squares
#print axioms coupled_rival_disagrees_on_joint_state
#print axioms normalized_thirds_allow_distinct_couplings
end WitnessedDifference.RelativePhasePairing




## C:\Users\a343o\.codex\worktrees\omega-architecture-review\omega_codex/lean4/WitnessedDifference/SectorCapacity.lean
SHA256 14ad581876f1203a60b3a775557951842ffc000030a01bf35a783f88bd961934

import OmegaCodex.Recovery
import WitnessedDifference.CycleRepairWeightBlocks

namespace WitnessedDifference.SectorCapacity
open OmegaCodex.Core OmegaCodex.Recovery

def axis {n : Nat} (i : Fin n) : Staging (Fin n) :=
  fun j => if j = i then 1 else 0

def flip {n : Nat} (i : Fin n) (u : Staging (Fin n)) : Staging (Fin n) :=
  fun j => if j = i then -u j else u j

def IndependentSigns {n : Nat} (cap : Staging (Fin n) → Int) : Prop :=
  ∀ i u, cap (flip i u) = cap u

def diagonal {n : Nat} (d : Fin n → Int) (u : Staging (Fin n)) : Int :=
  (List.ofFn fun i => d i * (u i * u i)).sum

private def dropFirst {n : Nat} (u : Staging (Fin n)) : Staging (Fin (n+1)) :=
  Fin.cases 0 u

private def tailOf {n : Nat} (u : Staging (Fin (n+1))) : Staging (Fin n) := fun i => u i.succ

private theorem first_split {n : Nat} {cap : Staging (Fin (n+1)) → Int}
    (law : CapacityConservation cap) (signs : IndependentSigns cap) (u : Staging (Fin (n+1))) :
    cap u = cap (dropFirst (tailOf u)) + u 0 * (u 0 * cap (axis 0)) := by
  let tail := dropFirst (tailOf u)
  let head := vsmul (u 0) (axis (0 : Fin (n+1)))
  have sum : vadd tail head = u := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [vadd, tail, dropFirst, head, vsmul, axis]
    · simp [vadd, tail, dropFirst, head, vsmul, axis, tailOf, Fin.succ_ne_zero]
  have diff : vsub tail head = flip 0 u := by
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [vsub, tail, dropFirst, head, vsmul, axis, flip]
    · simp [vsub, tail, dropFirst, head, vsmul, axis, flip, tailOf, Fin.succ_ne_zero]
  have both := law tail head
  rw [sum, diff, signs] at both
  have split : cap u = cap tail + cap head := by omega
  have scaled := cap_smul_sq law (u 0) (axis (0 : Fin (n+1)))
  change 4 * cap head = u 0 * (u 0 * (4 * cap (axis 0))) at scaled
  have reordered : u 0 * (u 0 * (4 * cap (axis 0))) = 4 * (u 0 * (u 0 * cap (axis 0))) := by
    ac_rfl
  rw [reordered] at scaled
  have headValue : cap head = u 0 * (u 0 * cap (axis 0)) := by omega
  rw [split, headValue]

theorem sector_calibration_determines_capacity {n : Nat} (cap : Staging (Fin n) → Int)
    (law : CapacityConservation cap) (signs : IndependentSigns cap) (u : Staging (Fin n)) :
    cap u = diagonal (fun i => cap (axis i)) u := by
  induction n with
  | zero =>
    have zero : u = vzero := by funext i; exact Fin.elim0 i
    rw [zero, cap_vzero law]
    rfl
  | succ n ih =>
    let rest := cap ∘ dropFirst
    have add (a b : Staging (Fin n)) : dropFirst (vadd a b) = vadd (dropFirst a) (dropFirst b) := by
      funext j
      refine Fin.cases ?_ (fun i => ?_) j <;> simp [dropFirst, vadd]
    have sub (a b : Staging (Fin n)) : dropFirst (vsub a b) = vsub (dropFirst a) (dropFirst b) := by
      funext j
      refine Fin.cases ?_ (fun i => ?_) j <;> simp [dropFirst, vsub]
    have restLaw : CapacityConservation rest := by
      intro a b
      simpa only [rest, Function.comp_apply, add, sub] using law (dropFirst a) (dropFirst b)
    have restSigns : IndependentSigns rest := by
      intro i a
      have lifted : dropFirst (flip i a) = flip i.succ (dropFirst a) := by
        funext j
        refine Fin.cases ?_ (fun k => ?_) j <;> simp [dropFirst, flip]
      simpa only [rest, Function.comp_apply, lifted] using signs i.succ (dropFirst a)
    have liftedAxis (i : Fin n) : dropFirst (axis i) = axis i.succ := by
      funext j
      refine Fin.cases ?_ (fun k => ?_) j
      · simp [dropFirst, axis, Ne.symm (Fin.succ_ne_zero i)]
      · simp [dropFirst, axis]
    rw [first_split law signs u]
    change rest (tailOf u) + _ = _
    rw [ih rest restLaw restSigns]
    simp only [diagonal, List.ofFn_succ, List.sum_cons, rest, Function.comp_apply, liftedAxis, tailOf]
    ac_rfl

theorem diagonal_respects_signs {n : Nat} (d : Fin n → Int) : IndependentSigns (diagonal d) := by
  intro i u
  unfold diagonal
  congr 2
  funext j
  by_cases h : j = i <;> simp [flip, h, Int.neg_mul, Int.mul_neg]

theorem diagonal_conserves_capacity {n : Nat} (d : Fin n → Int) :
    CapacityConservation (diagonal d) := by
  intro u v
  induction n with
  | zero => rfl
  | succ n ih =>
    have rest := ih (fun i => d i.succ) (tailOf u) (tailOf v)
    simp only [diagonal, List.ofFn_succ, List.sum_cons, vadd, vsub, tailOf] at rest ⊢
    have head (a b w : Int) :
        w * ((a+b)*(a+b)) + w * ((a-b)*(a-b)) = 2 * (w*(a*a) + w*(b*b)) := by
      simp only [show (2 : Int) = 1 + 1 by decide, Int.mul_add, Int.add_mul, Int.one_mul]
      int_ring
    have h := head (u 0) (v 0) (d 0)
    omega

theorem finite_sign_invariant_capacity_iff_diagonal {n : Nat} (cap : Staging (Fin n) → Int) :
    (CapacityConservation cap ∧ IndependentSigns cap) ↔
      ∀ u, cap u = diagonal (fun i => cap (axis i)) u := by
  constructor
  · rintro ⟨law, signs⟩
    exact sector_calibration_determines_capacity cap law signs
  · intro formula
    have same : cap = diagonal (fun i => cap (axis i)) := funext formula
    have diagonalLaws := And.intro
      (diagonal_conserves_capacity (fun i => cap (axis i)))
      (diagonal_respects_signs (fun i => cap (axis i)))
    rw [← same] at diagonalLaws
    exact diagonalLaws

def weightedDot {n : Nat} (d : Fin n → Int) (u v : Staging (Fin n)) : Int :=
  (List.ofFn fun i => d i * (u i * v i)).sum

theorem polarized_capacity_is_weighted_dot {n : Nat} (cap : Staging (Fin n) → Int)
    (law : CapacityConservation cap) (signs : IndependentSigns cap) (u v : Staging (Fin n)) :
    pol cap u v = 4 * weightedDot (fun i => cap (axis i)) u v := by
  have formula := sector_calibration_determines_capacity cap law signs
  unfold pol
  rw [formula (vadd u v), formula (vsub u v)]
  generalize (fun i => cap (axis i)) = d
  clear formula signs law cap
  induction n with
  | zero => rfl
  | succ n ih =>
    have rest := ih (tailOf u) (tailOf v) (fun i => d i.succ)
    simp only [diagonal, weightedDot, List.ofFn_succ, List.sum_cons, vadd, vsub, tailOf] at rest ⊢
    have head (a b w : Int) :
        w * ((a+b)*(a+b)) - w * ((a-b)*(a-b)) = 4 * (w*(a*b)) := by
      simp only [show (4 : Int) = 1 + 1 + 1 + 1 by decide, Int.add_mul, Int.one_mul]
      int_ring
    have h := head (u 0) (v 0) (d 0)
    omega

open CycleRepairWeightBlocks (Sector totalCost commonPotential simultaneous_minimum)

private def cycle (charge : Int) : Sector where
  size := 2
  claims e := if e = 0 then charge else 0
  price _ := 1
  light := ⟨0, by decide⟩
  lightest _ := Nat.le_refl 1

def repairCost (u : Staging (Fin 2)) : Int :=
  totalCost (cycle ∘ u) (commonPotential (cycle ∘ u))

theorem repair_cost_is_minimum (u : Staging (Fin 2)) :
    ∀ p, repairCost u ≤ totalCost (cycle ∘ u) p := by
  intro p
  unfold repairCost
  rw [(simultaneous_minimum (cycle ∘ u)).2]
  exact (simultaneous_minimum (cycle ∘ u)).1 p

theorem repair_cost_squared_fails_capacity_conservation :
    ¬ CapacityConservation (fun u => repairCost u * repairCost u) := by
  intro law
  have h := law (axis 0) (axis 1)
  have a : repairCost (axis 0) = 1 := by decide +kernel
  have b : repairCost (axis 1) = 1 := by decide +kernel
  have plus : repairCost (vadd (axis 0) (axis 1)) = 2 := by decide +kernel
  have minus : repairCost (vsub (axis 0) (axis 1)) = 2 := by decide +kernel
  dsimp only at h
  rw [a, b, plus, minus] at h
  omega

#print axioms sector_calibration_determines_capacity
#print axioms diagonal_respects_signs
#print axioms diagonal_conserves_capacity
#print axioms finite_sign_invariant_capacity_iff_diagonal
#print axioms polarized_capacity_is_weighted_dot
#print axioms repair_cost_is_minimum
#print axioms repair_cost_squared_fails_capacity_conservation
end WitnessedDifference.SectorCapacity




## C:\Users\a343o\.codex\worktrees\omega-architecture-review\omega_codex/lean4/WitnessedDifference/ResolvedRepairCapacity.lean
SHA256 58e3d860055bcc19abab4f669f3c1133d806f61a2e30d8d278f15390db57adac

import WitnessedDifference.SectorCapacity
import WitnessedDifference.SignedCycleWeightBlocks

namespace WitnessedDifference.ResolvedRepairCapacity
open OmegaCodex.Core OmegaCodex.Recovery
open CycleRepairWeightBlocks
open SectorCapacity
open SignedCycleWeightBlocks (cycleCharge cycleCharges magnitude_recovers_cycle_weights)

def scaleClaims (sector : Sector) (k : Int) : Sector :=
  { sector with claims := fun e => k * sector.claims e }

private theorem scaled_charge (sector : Sector) (k : Int) :
    cycleCharge (scaleClaims sector k) = k * cycleCharge sector := by
  unfold cycleCharge scaleClaims CycleL1Minimum.hol
  rw [CycleL1Minimum.sumOver_const_mul, Int.mul_left_comm]

/-- Measure every local minimum at the common attaining potential, then square and sum. -/
def resolvedCapacity {n : Nat} (sectors : Fin n → Sector) : Int :=
  (List.ofFn fun i =>
    let cost := localCost (sectors i) (restrict (commonPotential sectors) i)
    cost * cost).sum

private theorem resolved_eq_charge_squares {n : Nat} (sectors : Fin n → Sector) :
    resolvedCapacity sectors = (cycleCharges sectors |>.map fun c => c * c).sum := by
  unfold resolvedCapacity
  simp only [common_potential_attains_each]
  have pointwise (i : Fin n) : weight (sectors i) = (cycleCharge (sectors i)).natAbs := by
    have same := magnitude_recovers_cycle_weights sectors
    simpa only [cycleCharges, weights, List.map_ofFn, List.getElem?_ofFn, i.isLt,
      dite_true, Function.comp_apply, Option.some.injEq] using
      (congrArg (fun list : List Nat => list[i.val]?) same).symm
  simp only [cycleCharges, List.map_ofFn]
  congr 2
  funext i
  simp only [Function.comp_apply, pointwise, Int.natAbs_mul_self']

theorem resolved_capacity_is_diagonal {n : Nat} (sectors : Fin n → Sector) (u : Staging (Fin n)) :
    resolvedCapacity (fun i => scaleClaims (sectors i) (u i)) =
      diagonal (fun i => cycleCharge (sectors i) * cycleCharge (sectors i)) u := by
  rw [resolved_eq_charge_squares]
  simp only [cycleCharges, List.map_ofFn, diagonal]
  congr 2
  funext i
  simp only [Function.comp_apply, scaled_charge]
  ac_rfl

theorem resolved_capacity_conserves {n : Nat} (sectors : Fin n → Sector) :
    CapacityConservation (fun u => resolvedCapacity (fun i => scaleClaims (sectors i) (u i))) ∧
      IndependentSigns (fun u => resolvedCapacity (fun i => scaleClaims (sectors i) (u i))) := by
  have formula := funext (resolved_capacity_is_diagonal sectors)
  rw [formula]
  exact ⟨diagonal_conserves_capacity _, diagonal_respects_signs _⟩

theorem resolved_pairing_is_dot_of_signed_charges {n : Nat} (sectors : Fin n → Sector)
    (u v : Staging (Fin n)) :
    pol (fun w => resolvedCapacity (fun i => scaleClaims (sectors i) (w i))) u v =
      4 * weightedDot (fun _ => 1)
        (fun i => u i * cycleCharge (sectors i)) (fun i => v i * cycleCharge (sectors i)) := by
  have formula := funext (resolved_capacity_is_diagonal sectors)
  rw [formula]
  rw [polarized_capacity_is_weighted_dot _ (diagonal_conserves_capacity _) (diagonal_respects_signs _)]
  congr 1
  unfold weightedDot
  congr 2
  funext i
  have axisValue {n : Nat} (d : Fin n → Int) (i : Fin n) : diagonal d (axis i) = d i := by
    induction n with
    | zero => exact Fin.elim0 i
    | succ n ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · have zeros (m : Nat) : (List.ofFn fun _ : Fin m => (0 : Int)).sum = 0 := by
          induction m with
          | zero => rfl
          | succ m ih => simp [List.ofFn_succ, ih]
        simp [diagonal, List.ofFn_succ, axis, Fin.succ_ne_zero, zeros]
      · have tailValue := ih (fun k => d k.succ) j
        simpa [diagonal, List.ofFn_succ, List.sum_cons, axis, Ne.symm (Fin.succ_ne_zero j)] using tailValue
  dsimp only
  rw [axisValue, Int.one_mul]
  ac_rfl

theorem capacity_factoring_through_shared_root_total_is_zero
    (cap : Staging (Fin 2) → Int) (law : CapacityConservation cap)
    (decode : Int → Int) (factors : ∀ u, cap u = decode (repairCost u)) :
    ∀ u, cap u = 0 := by
  let first := axis (0 : Fin 2)
  let second := axis (1 : Fin 2)
  have oneA : repairCost first = 1 := by decide +kernel
  have oneB : repairCost second = 1 := by decide +kernel
  have twoA : repairCost (vsmul 2 first) = 2 := by decide +kernel
  have plus : repairCost (vadd first second) = 2 := by decide +kernel
  have minus : repairCost (vsub first second) = 2 := by decide +kernel
  have comparison := law first second
  rw [factors (vadd first second), factors (vsub first second), factors first, factors second,
    plus, minus, oneA, oneB] at comparison
  have doubled : cap (vsmul 2 first) = 4 * cap first := by
    have h := cap_smul_sq law 2 first
    omega
  rw [factors (vsmul 2 first), factors first, twoA, oneA] at doubled
  have firstZero : cap first = 0 := by rw [factors first, oneA]; omega
  have allAxis (t : Int) : cap (vsmul t first) = 0 := by
    have h := cap_smul_sq law t first
    rw [firstZero, Int.mul_zero, Int.mul_zero, Int.mul_zero] at h
    omega
  intro u
  have axisTotal (k : Int) (nonnegative : 0 ≤ k) : repairCost (vsmul k first) = k := by
    unfold repairCost
    rw [(simultaneous_minimum _).2]
    change (((1 * (Obstruction.qabs (k * 1 + (0 + 0))).toNat +
      (1 * (Obstruction.qabs (k * 0 + (0 + 0))).toNat + 0) : Nat) : Int)) = k
    simp [Obstruction.qabs, Int.not_lt.mpr nonnegative, Int.toNat_of_nonneg nonnegative]
  have nonnegative : 0 ≤ repairCost u := by
    unfold repairCost
    rw [(simultaneous_minimum _).2]
    exact Int.natCast_nonneg _
  have zero := allAxis (repairCost u)
  rw [factors (vsmul (repairCost u) first), axisTotal _ nonnegative] at zero
  exact (factors u).trans zero

private def unitCycle : Sector where
  size := 2
  claims e := if e = 0 then 1 else 0
  price _ := 1
  light := ⟨0, by decide⟩
  lightest _ := Nat.le_refl 1

theorem resolved_capacity_distinguishes_equal_totals :
    let axisStage := vsmul 2 (axis (0 : Fin 2))
    let splitStage := vadd (axis (0 : Fin 2)) (axis 1)
    repairCost axisStage = repairCost splitStage ∧
      resolvedCapacity (fun i => scaleClaims unitCycle (axisStage i)) = 4 ∧
      resolvedCapacity (fun i => scaleClaims unitCycle (splitStage i)) = 2 := by
  decide +kernel

#print axioms resolved_capacity_is_diagonal
#print axioms resolved_capacity_conserves
#print axioms resolved_pairing_is_dot_of_signed_charges
#print axioms capacity_factoring_through_shared_root_total_is_zero
#print axioms resolved_capacity_distinguishes_equal_totals
end WitnessedDifference.ResolvedRepairCapacity




## C:\Users\a343o\.codex\worktrees\omega-architecture-review\omega_codex/lean4/WitnessedDifference/SignedBellReconstruction.lean
SHA256 6b1d61521d653d9dfcb20a8f662a2215456c498b2a8c7596459645a58dd8d826

/- Integer-scaled witness for proposal B4. The common scale is 16*d.
   The ambient comparison class consists of signed joint weights. -/
namespace WitnessedDifference.SignedBellReconstruction

structure Assignment where
  a0 : Bool
  a1 : Bool
  b0 : Bool
  b1 : Bool
  deriving DecidableEq

def sign (b : Bool) : Int := if b then 1 else -1

def chsh (z : Assignment) : Int :=
  sign z.a0 * sign z.b0 + sign z.a0 * sign z.b1 +
  sign z.a1 * sign z.b0 - sign z.a1 * sign z.b1

def assignments : List Assignment :=
  [false, true].flatMap fun a0 =>
    [false, true].flatMap fun a1 =>
      [false, true].flatMap fun b0 =>
        [false, true].map fun b1 => ⟨a0, a1, b0, b1⟩

theorem deterministic_chsh (z : Assignment) : chsh z = 2 ∨ chsh z = -2 := by
  cases z with
  | mk a b c d => cases a <;> cases b <;> cases c <;> cases d <;> decide

def neg (w : Int) : Int := max 0 (-w)
def total (ws : List (Assignment × Int)) : Int := (ws.map Prod.snd).sum
def cost (ws : List (Assignment × Int)) : Int := (ws.map fun t => neg t.2).sum
def moment (f : Assignment → Int) (ws : List (Assignment × Int)) : Int :=
  (ws.map fun t => f t.1 * t.2).sum

def cell (f g : Assignment → Bool) (a b : Bool) (ws : List (Assignment × Int)) : Int :=
  (ws.map fun (z,w) => if f z = a ∧ g z = b then w else 0).sum

/-- The total, two means and pair moment determine every binary context cell. -/
theorem binary_cell_from_moments (f g : Assignment → Bool) (a b : Bool)
    (ws : List (Assignment × Int)) :
    4 * cell f g a b ws =
      total ws + sign a * moment (fun z => sign (f z)) ws +
        sign b * moment (fun z => sign (g z)) ws +
        sign a * sign b * moment (fun z => sign (f z) * sign (g z)) ws := by
  induction ws with
  | nil => simp [cell, total, moment]
  | cons pair rest ih =>
    rcases pair with ⟨z,w⟩
    simp only [cell, total, moment, List.map_cons, List.sum_cons] at *
    cases a <;> cases b <;> cases hf : f z <;> cases hg : g z <;>
      simp [sign, hf, hg, Int.mul_add] at * <;> omega

/-- The constant coefficient and eight reported moments in numerator units. -/
structure Report where
  scale : Int
  alpha0 : Int
  alpha1 : Int
  beta0 : Int
  beta1 : Int
  gamma00 : Int
  gamma01 : Int
  gamma10 : Int
  gamma11 : Int
  deriving DecidableEq

def report (ws : List (Assignment × Int)) : Report :=
  ⟨total ws,
    moment (fun z => sign z.a0) ws, moment (fun z => sign z.a1) ws,
    moment (fun z => sign z.b0) ws, moment (fun z => sign z.b1) ws,
    moment (fun z => sign z.a0 * sign z.b0) ws, moment (fun z => sign z.a0 * sign z.b1) ws,
    moment (fun z => sign z.a1 * sign z.b0) ws, moment (fun z => sign z.a1 * sign z.b1) ws⟩

def reconstruct (r : Report) : List (Assignment × Int) :=
  assignments.map fun z =>
    let a := sign z.a0
    let b := sign z.a1
    let c := sign z.b0
    let d := sign z.b1
    (z, r.scale + a*r.alpha0 + b*r.alpha1 + c*r.beta0 + d*r.beta1 +
      a*c*r.gamma00 + a*d*r.gamma01 + b*c*r.gamma10 + b*d*r.gamma11)

def scaleReport (n : Int) (r : Report) : Report :=
  ⟨n*r.scale, n*r.alpha0, n*r.alpha1, n*r.beta0, n*r.beta1,
    n*r.gamma00, n*r.gamma01, n*r.gamma10, n*r.gamma11⟩

theorem report_section (r : Report) : report (reconstruct r) = scaleReport 16 r := by
  unfold report scaleReport
  congr <;> simp [reconstruct, assignments, sign, total, moment] <;> omega

theorem chsh_from_report (ws : List (Assignment × Int)) :
    moment chsh ws =
      (report ws).gamma00 + (report ws).gamma01 + (report ws).gamma10 -
        (report ws).gamma11 := by
  induction ws with
  | nil => rfl
  | cons head tail ih =>
    simp only [report, moment, List.map_cons, List.sum_cons] at *
    simp only [chsh, Int.sub_mul, Int.add_mul] at ih ⊢
    omega

private theorem bound (ws : List (Assignment × Int)) :
    moment chsh ws ≤ 2 * total ws + 4 * cost ws := by
  induction ws with
  | nil => decide
  | cons pair rest ih =>
    rcases pair with ⟨z,w⟩
    have pointwise : chsh z * w ≤ 2*w+4*neg w := by
      rcases deterministic_chsh z with h | h <;> rw [h] <;> simp [neg] <;> omega
    unfold moment total cost at *
    simp only [List.map_cons, List.sum_cons]
    omega

def signedSection (d p : Int) : List (Assignment × Int) :=
  assignments.map fun z => (z, d + chsh z * p)

private theorem section_reports (d p : Int) :
    total (signedSection d p) = 16*d ∧
    moment (fun z => sign z.a0) (signedSection d p) = 0 ∧
    moment (fun z => sign z.a1) (signedSection d p) = 0 ∧
    moment (fun z => sign z.b0) (signedSection d p) = 0 ∧
    moment (fun z => sign z.b1) (signedSection d p) = 0 ∧
    moment (fun z => sign z.a0 * sign z.b0) (signedSection d p) = 16*p ∧
    moment (fun z => sign z.a0 * sign z.b1) (signedSection d p) = 16*p ∧
    moment (fun z => sign z.a1 * sign z.b0) (signedSection d p) = 16*p ∧
    moment (fun z => sign z.a1 * sign z.b1) (signedSection d p) = -16*p := by
  repeat' apply And.intro
  all_goals simp [total, moment, signedSection, assignments, chsh, sign] <;> omega

private theorem section_cost (d p : Int) (dp : 0 ≤ d + 2*p) :
    cost (signedSection d p) = 8 * max 0 (2*p-d) := by
  have np : neg (d + 2*p) = 0 := by unfold neg; omega
  have nm : neg (d + -2*p) = max 0 (2*p-d) := by unfold neg; omega
  simp [cost, signedSection, assignments, chsh, sign, np, nm]
  omega

private theorem cost_nonneg (ws : List (Assignment × Int)) : 0 ≤ cost ws := by
  induction ws with
  | nil => decide
  | cons pair rest ih =>
    simp only [cost, List.map_cons, List.sum_cons] at *
    have h : 0 ≤ neg pair.2 := by unfold neg; omega
    omega

def Nonnegative (ws : List (Assignment × Int)) : Prop := ∀ e ∈ ws, 0 ≤ e.2

private theorem cost_zero_iff (ws : List (Assignment × Int)) :
    cost ws = 0 ↔ Nonnegative ws := by
  induction ws with
  | nil => simp [cost, Nonnegative]
  | cons e tail ih =>
    have n := cost_nonneg tail
    constructor
    · intro h f hf
      have equation : neg e.2 + cost tail = 0 := h
      have n' : 0 ≤ neg e.2 := by unfold neg; omega
      have eCost : neg e.2 = 0 := by omega
      have tCost : cost tail = 0 := by omega
      rcases List.mem_cons.mp hf with rfl | hm
      · unfold neg at eCost
        omega
      · exact (ih.mp tCost) f hm
    · intro h
      have en : 0 ≤ e.2 := h e List.mem_cons_self
      have et : neg e.2 = 0 := by unfold neg; omega
      have tt := ih.mpr (fun f hf => h f (List.mem_cons_of_mem _ hf))
      change neg e.2 + cost tail = 0
      omega

private theorem optimal_negative_mass (d p : Int) (dp : 0 ≤ d + 2*p)
    (ws : List (Assignment × Int)) (h1 : total ws = 16*d)
    (h2 : moment chsh ws = 64*p) :
    cost (signedSection d p) ≤ cost ws := by
  have h := bound ws
  rw [h1, h2] at h
  have hn := cost_nonneg ws
  rw [section_cost d p dp]
  omega

def isotropicReport (d p : Int) : Report :=
  ⟨16*d,0,0,0,0,16*p,16*p,16*p,-16*p⟩

private theorem isotropic_section_exact (d p : Int) :
    report (signedSection d p) = isotropicReport d p := by
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := section_reports d p
  unfold report isotropicReport
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8]

theorem isotropic_minimum (d p : Int) (dp : 0 ≤ d + 2*p) :
    report (signedSection d p) = isotropicReport d p ∧
    cost (signedSection d p) = 8 * max 0 (2*p-d) ∧
    ∀ ws, report ws = isotropicReport d p → 8 * max 0 (2*p-d) ≤ cost ws := by
  refine ⟨isotropic_section_exact d p, section_cost d p dp, ?_⟩
  intro ws h
  have ht := congrArg Report.scale h
  have hc := chsh_from_report ws
  rw [h] at hc
  change total ws = 16*d at ht
  simp [isotropicReport] at hc
  have hq : moment chsh ws = 64*p := by omega
  have hm := optimal_negative_mass d p dp ws ht hq
  rwa [section_cost d p dp] at hm

theorem isotropic_positive_iff (d p : Int) (dp : 0 ≤ d + 2*p) :
    (∃ ws, report ws = isotropicReport d p ∧ Nonnegative ws) ↔ 2*p ≤ d := by
  obtain ⟨hr,hc,hm⟩ := isotropic_minimum d p dp
  constructor
  · rintro ⟨ws,h,hn⟩
    have bound := hm ws h
    rw [(cost_zero_iff ws).mpr hn] at bound
    omega
  · intro h
    refine ⟨signedSection d p, hr, (cost_zero_iff _).mp ?_⟩
    omega

def perfectSection : List (Assignment × Int) :=
  reconstruct ⟨1,0,0,0,0,1,1,1,1⟩

def perfectPositive : List (Assignment × Int) :=
  [(⟨false, false, false, false⟩, 8), (⟨true, true, true, true⟩, 8)]

theorem section_negativity_need_not_be_minimal :
    total perfectSection = total perfectPositive ∧
    moment (fun z => sign z.a0) perfectSection = moment (fun z => sign z.a0) perfectPositive ∧
    moment (fun z => sign z.a1) perfectSection = moment (fun z => sign z.a1) perfectPositive ∧
    moment (fun z => sign z.b0) perfectSection = moment (fun z => sign z.b0) perfectPositive ∧
    moment (fun z => sign z.b1) perfectSection = moment (fun z => sign z.b1) perfectPositive ∧
    moment (fun z => sign z.a0 * sign z.b0) perfectSection =
      moment (fun z => sign z.a0 * sign z.b0) perfectPositive ∧
    moment (fun z => sign z.a0 * sign z.b1) perfectSection =
      moment (fun z => sign z.a0 * sign z.b1) perfectPositive ∧
    moment (fun z => sign z.a1 * sign z.b0) perfectSection =
      moment (fun z => sign z.a1 * sign z.b0) perfectPositive ∧
    moment (fun z => sign z.a1 * sign z.b1) perfectSection =
      moment (fun z => sign z.a1 * sign z.b1) perfectPositive ∧
    cost perfectSection = 6 ∧ cost perfectPositive = 0 := by decide

#print axioms deterministic_chsh
#print axioms binary_cell_from_moments
#print axioms report_section
#print axioms chsh_from_report
#print axioms isotropic_minimum
#print axioms isotropic_positive_iff
#print axioms section_negativity_need_not_be_minimal

end WitnessedDifference.SignedBellReconstruction




## C:\Users\a343o\.codex\worktrees\omega-architecture-review\omega_codex/lean4/WitnessedDifference/NoisyTriangleMarginals.lean
SHA256 11a25756c9fd23a239b8e16a2fb6e72222e39e4875e99df3d07a91b5cf241e84

namespace WitnessedDifference.NoisyTriangleMarginals

-- Each atom describes one difference pattern around the three-edge cycle.
-- It comprises two complementary vertex assignments of equal weight.
structure Atoms where
  none : Int
  firstSecond : Int
  firstThird : Int
  secondThird : Int

def Admissible (a : Atoms) : Prop :=
  0 ≤ a.none ∧ 0 ≤ a.firstSecond ∧ 0 ≤ a.firstThird ∧ 0 ≤ a.secondThird

def Reports (a : Atoms) (d p q r : Int) : Prop :=
  a.none + a.firstSecond + a.firstThird + a.secondThird = 2*d ∧
  a.firstSecond + a.firstThird = 2*p ∧
  a.firstSecond + a.secondThird = 2*q ∧
  a.firstThird + a.secondThird = 2*r

def canonical (d p q r : Int) : Atoms :=
  ⟨2*d-p-q-r, p+q-r, p+r-q, q+r-p⟩

private theorem canonical_reports (d p q r : Int) : Reports (canonical d p q r) d p q r := by
  unfold Reports canonical
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp <;> omega

private theorem reports_determine_atoms (a : Atoms) (d p q r : Int)
    (h : Reports a d p q r) : a = canonical d p q r := by
  cases a with
  | mk a b c e =>
    rcases h with ⟨ht, hp, hq, hr⟩
    unfold canonical
    dsimp at ht hp hq hr
    congr <;> omega

theorem triangle_glues_iff (d p q r : Int) :
    (∃ a, Admissible a ∧ Reports a d p q r) ↔
      p ≤ q+r ∧ q ≤ p+r ∧ r ≤ p+q ∧ p+q+r ≤ 2*d := by
  constructor
  · rintro ⟨a, h, hr⟩
    have eq := reports_determine_atoms a d p q r hr
    rw [eq] at h
    rcases h with ⟨h0,h1,h2,h3⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp [canonical] at * <;> omega
  · rintro ⟨h0,h1,h2,h3⟩
    refine ⟨canonical d p q r, ?_, canonical_reports d p q r⟩
    unfold Admissible canonical
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp <;> omega

theorem even_vertex_parity (x y z : Bool) :
    ((x != y) != (y != z)) = (x != z) := by
  cases x <;> cases y <;> cases z <;> decide

abbrev State := Bool × Bool × Bool
abbrev Weighted := List (State × Int)

def weight (condition : Bool) (n : Int) : Int := if condition then n else 0
def total (ws : Weighted) : Int := (ws.map Prod.snd).sum
def count (event : State → Bool) (ws : Weighted) : Int :=
  (ws.map fun a => weight (event a.1) a.2).sum
def m01 (s : State) : Bool := s.1 != s.2.1
def m12 (s : State) : Bool := s.2.1 != s.2.2
def m02 (s : State) : Bool := s.1 != s.2.2
def Positive (ws : Weighted) : Prop := ∀ e ∈ ws, 0 ≤ e.2

private theorem distribution_facets (ws : Weighted) (nonneg : Positive ws) :
    count m01 ws ≤ count m12 ws + count m02 ws ∧
    count m12 ws ≤ count m01 ws + count m02 ws ∧
    count m02 ws ≤ count m01 ws + count m12 ws ∧
    count m01 ws + count m12 ws + count m02 ws ≤ 2 * total ws := by
  induction ws with
  | nil => decide
  | cons e rest ih =>
    have he := nonneg e List.mem_cons_self
    have htail := ih (fun t ht => nonneg t (List.mem_cons_of_mem _ ht))
    rcases e with ⟨⟨a,b,c⟩,w⟩
    rcases htail with ⟨h0,h1,h2,h3⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [count, total, List.map_cons, List.sum_cons] at * <;>
      cases a <;> cases b <;> cases c <;>
      simp [m01, m12, m02, weight] at h0 h1 h2 h3 he ⊢ <;> omega

def expand (a : Atoms) : Weighted :=
  [((false,false,false),a.none), ((true,true,true),a.none),
   ((false,true,false),a.firstSecond), ((true,false,true),a.firstSecond),
   ((false,true,true),a.firstThird), ((true,false,false),a.firstThird),
   ((false,false,true),a.secondThird), ((true,true,false),a.secondThird)]

def FullReports (ws : Weighted) (d p q r : Int) : Prop :=
  total ws = 4*d ∧ count (fun x => x.1) ws = 2*d ∧
  count (fun x => x.2.1) ws = 2*d ∧ count (fun x => x.2.2) ws = 2*d ∧
  count m01 ws = 4*p ∧ count m12 ws = 4*q ∧ count m02 ws = 4*r

private theorem expanded_reports (a : Atoms) (d p q r : Int) (h : Reports a d p q r) :
    FullReports (expand a) d p q r := by
  rcases h with ⟨h0,h1,h2,h3⟩
  unfold FullReports
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [expand, total, count, m01, m12, m02, weight] <;> omega

private theorem expanded_positive (a : Atoms) (h : Admissible a) : Positive (expand a) := by
  rcases h with ⟨h0,h1,h2,h3⟩
  rintro e he
  simp [expand] at he
  rcases he with h | h | h | h | h | h | h | h <;> subst e <;> assumption

/-- Exact eligibility for true joint assignments with uniform one-bit margins,
    in integer numerator units over the shared denominator 4*d. -/
theorem positive_joint_iff (d p q r : Int) :
    (∃ ws, Positive ws ∧ FullReports ws d p q r) ↔
      p ≤ q+r ∧ q ≤ p+r ∧ r ≤ p+q ∧ p+q+r ≤ 2*d := by
  constructor
  · rintro ⟨ws,hp,hr⟩
    obtain ⟨a,b,c,e⟩ := distribution_facets ws hp
    obtain ⟨ht,_,_,_,h0,h1,h2⟩ := hr
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega
  · intro h
    obtain ⟨a,hp,hr⟩ := (triangle_glues_iff d p q r).mpr h
    exact ⟨expand a, expanded_positive a hp, expanded_reports a d p q r hr⟩

theorem full_support_does_not_imply_positive_lift :
    0 < (3 : Int) ∧ (3 : Int) < 4 ∧ ¬ ∃ ws, Positive ws ∧ FullReports ws 4 3 3 3 := by
  rw [positive_joint_iff]
  decide

#print axioms triangle_glues_iff
#print axioms even_vertex_parity
#print axioms full_support_does_not_imply_positive_lift
#print axioms positive_joint_iff

end WitnessedDifference.NoisyTriangleMarginals




## C:\Users\a343o\.codex\worktrees\omega-architecture-review\omega_codex/lean4/WitnessedDifference/BellFragmentBoundary.lean
SHA256 ece58c4dcf81d44656a291e7cea864adec62aae01d48a6041204378e812c84b0

import WitnessedDifference.NoisyTriangleMarginals
import WitnessedDifference.SignedBellReconstruction

/-!
DER-9161. The two Alice fragments of an isotropic binary Bell report are
completed over the supplied shared B0/B1 correlation t/d. The carrier,
uniform single marginals, rational scaling, and common reconstruction
interface are supplied. This proves positive-assignment feasibility.
-/

namespace WitnessedDifference.BellFragmentBoundary

open NoisyTriangleMarginals

/-- The order of the triple is (A0, B0, B1). Mismatch probabilities use
    denominator 2*d, so the integer joint has total 8*d. -/
def FirstFragment (d p t : Int) : Prop :=
  ∃ ws, Positive ws ∧ FullReports ws (2*d) (d-p) (d-t) (d-p)

/-- The order is (A1, B0, B1), with correlation -p/d on the last edge. -/
def SecondFragment (d p t : Int) : Prop :=
  ∃ ws, Positive ws ∧ FullReports ws (2*d) (d-p) (d-t) (d+p)

theorem first_fragment_interval (d p t : Int) (hp : 0 ≤ p) :
    FirstFragment d p t ↔ 2*p-d ≤ t ∧ t ≤ d := by
  unfold FirstFragment
  refine (positive_joint_iff (2*d) (d-p) (d-t) (d-p)).trans ?_
  constructor
  · rintro ⟨h0,h1,h2,h3⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨h0,h1⟩
    exact ⟨by omega, by omega, by omega, by omega⟩

theorem second_fragment_interval (d p t : Int) (hp : 0 ≤ p) :
    SecondFragment d p t ↔ -d ≤ t ∧ t ≤ d-2*p := by
  unfold SecondFragment
  refine (positive_joint_iff (2*d) (d-p) (d-t) (d+p)).trans ?_
  constructor
  · rintro ⟨h0,h1,h2,h3⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨h0,h1⟩
    exact ⟨by omega, by omega, by omega, by omega⟩

/-- The same interface value must complete both fragments. -/
theorem common_boundary_iff (d p : Int) (hp : 0 ≤ p) :
    (∃ t, FirstFragment d p t ∧ SecondFragment d p t) ↔ 2*p ≤ d := by
  constructor
  · rintro ⟨t, hf, hs⟩
    obtain ⟨hf, _⟩ := (first_fragment_interval d p t hp).mp hf
    obtain ⟨_, hs⟩ := (second_fragment_interval d p t hp).mp hs
    omega
  · intro h
    exact ⟨0, (first_fragment_interval d p 0 hp).mpr ⟨by omega, by omega⟩,
      (second_fragment_interval d p 0 hp).mpr ⟨by omega, by omega⟩⟩

/-- Relate the two triangle completion problems to the existing four-bit
    Bell report, whose integer weights have total 16*d. -/
theorem common_boundary_iff_positive_joint (d p : Int)
    (hd : 0 < d) (hp : 0 ≤ p) :
    (∃ t, FirstFragment d p t ∧ SecondFragment d p t) ↔
      (∃ ws, SignedBellReconstruction.report ws =
        SignedBellReconstruction.isotropicReport d p ∧
        SignedBellReconstruction.Nonnegative ws) := by
  rw [common_boundary_iff d p hp,
    SignedBellReconstruction.isotropic_positive_iff d p (by omega)]

/-- At visibility 3/5 both fragments have positive completions separately,
    but every choice of a shared boundary correlation fails. -/
theorem separate_feasibility_loses_compatibility :
    FirstFragment 5 3 5 ∧ SecondFragment 5 3 (-5) ∧
      ¬ ∃ t, FirstFragment 5 3 t ∧ SecondFragment 5 3 t := by
  rw [first_fragment_interval 5 3 5 (by decide),
    second_fragment_interval 5 3 (-5) (by decide),
    common_boundary_iff 5 3 (by decide)]
  decide

#print axioms first_fragment_interval
#print axioms second_fragment_interval
#print axioms common_boundary_iff
#print axioms common_boundary_iff_positive_joint
#print axioms separate_feasibility_loses_compatibility

end WitnessedDifference.BellFragmentBoundary


TFQM current HEAD e45ed2e133920aa3790af8c5e072ee9829898490. These are working-tree byte snapshots; the read is not a build or claim that all bytes match HEAD.


## C:/Users/a343o/source/repos/theory_of_finite_quantum_mechanics/lean4/CHSHNormAdmission.lean
SHA256 3e0df03c41166afe952ff5770d9ec72d6a0353fe3d9709a07c34cb0494b9d9fd

import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Tactic

/-!
CHSH through a declared real norm and its dual unit ball.
AuthorityEffect: None. Real scalars, linear carrier, norm, full dual ball and
the unbiased binary probability rule are supplied. No composition theory is selected.
The sum/difference argument credits Bell/Quantum.lean in the external Bell package.
The reconstruction is Mathlib's Jordan-von Neumann theorem, not a new theorem.
-/
noncomputable section
open scoped ENNReal
namespace CHSHNormAdmission

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Exactly the contractivity condition for a linear functional in the dual unit ball. -/
def UnitEffect (f : X →ₗ[ℝ] ℝ) : Prop := ∀ x, |f x| ≤ ‖x‖

theorem unitEffect_iff_dual_bound (f : X →L[ℝ] ℝ) :
    UnitEffect f.toLinearMap ↔ ‖f‖ ≤ 1 := by
  constructor
  · intro h
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simpa [Real.norm_eq_abs] using h x
  · intro h x
    have hb := f.le_opNorm x
    have hm := mul_le_mul_of_nonneg_right h (norm_nonneg x)
    simpa [Real.norm_eq_abs] using hb.trans hm

def continuousEffect (f : X →ₗ[ℝ] ℝ) (hf : UnitEffect f) : X →L[ℝ] ℝ :=
  f.mkContinuous 1 (fun x => by simpa [Real.norm_eq_abs] using hf x)

def chsh (f g : X →ₗ[ℝ] ℝ) (u v : X) : ℝ :=
  f u + f v + g u - g v

theorem correlator_bound (f : X →ₗ[ℝ] ℝ) (hf : UnitEffect f)
    (u : X) (hu : ‖u‖ ≤ 1) : |f u| ≤ 1 := (hf u).trans hu

theorem dual_sum_difference_bound (f g : X →ₗ[ℝ] ℝ)
    (hf : UnitEffect f) (hg : UnitEffect g) (u v : X) :
    |chsh f g u v| ≤ ‖u + v‖ + ‖u - v‖ := by
  have h : chsh f g u v = f (u + v) + g (u - v) := by
    simp only [chsh, map_add, map_sub]; ring
  rw [h]
  exact (abs_add_le _ _).trans (add_le_add (hf _) (hg _))

theorem algebraic_bound (f g : X →ₗ[ℝ] ℝ)
    (hf : UnitEffect f) (hg : UnitEffect g) (u v : X)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) : |chsh f g u v| ≤ 4 := by
  have h := dual_sum_difference_bound f g hf hg u v
  have h1 := norm_add_le u v
  have h2 := norm_sub_le u v
  linarith

/-- This law is an explicit additional premise, not a property of arbitrary norms. -/
def Parallelogram (X : Type*) [NormedAddCommGroup X] : Prop :=
  ∀ u v : X, ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)

theorem chsh_sq_le_eight (hP : Parallelogram X)
    (f g : X →ₗ[ℝ] ℝ) (hf : UnitEffect f) (hg : UnitEffect g)
    (u v : X) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    |chsh f g u v| ^ 2 ≤ 8 := by
  have hb := dual_sum_difference_bound f g hf hg u v
  have hs := sq_le_sq₀ (abs_nonneg (chsh f g u v))
    (add_nonneg (norm_nonneg (u+v)) (norm_nonneg (u-v)))
  have hu2 : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
  have hv2 : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
  have hp := hP u v
  have ht := hs.mpr hb
  nlinarith [sq_nonneg (‖u+v‖ - ‖u-v‖)]

theorem chsh_le_two_sqrt_two (hP : Parallelogram X)
    (f g : X →ₗ[ℝ] ℝ) (hf : UnitEffect f) (hg : UnitEffect g)
    (u v : X) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    |chsh f g u v| ≤ 2 * Real.sqrt 2 := by
  have h := chsh_sq_le_eight hP f g hf hg u v hu hv
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg (2:ℝ)]

@[instance_reducible]
def reconstructedInnerProduct (hP : Parallelogram X) : InnerProductSpace ℝ X :=
  InnerProductSpace.ofNorm (𝕜 := ℝ) (fun u v => by simpa [pow_two] using hP u v)

theorem reconstructed_polarization (hP : Parallelogram X) (u v : X) :
    letI := reconstructedInnerProduct hP
    inner ℝ u v = (‖u+v‖^2 - ‖u-v‖^2) / 4 := by
  let := reconstructedInnerProduct hP
  have ha := norm_add_sq_real u v
  have hs := norm_sub_sq_real u v
  nlinarith

omit [NormedSpace ℝ X] in
theorem inner_product_implies_parallelogram [InnerProductSpace ℝ X] :
    Parallelogram X := by
  intro u v
  exact parallelogram_law_with_norm ℝ u v

/-- The binary probability prescription is an admission. -/
def probability (e a b : ℝ) : ℝ := (1 + a*b*e)/4
def Sign (a : ℝ) : Prop := a = 1 ∨ a = -1

theorem probability_nonnegative (e a b : ℝ) (he : |e| ≤ 1)
    (ha : Sign a) (hb : Sign b) : 0 ≤ probability e a b := by
  have he' := abs_le.mp he
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    dsimp [probability] <;> linarith

theorem probability_normalized (e : ℝ) :
    probability e 1 1 + probability e 1 (-1) +
    probability e (-1) 1 + probability e (-1) (-1) = 1 := by
  unfold probability; ring

theorem marginal_alice (e a : ℝ) :
    probability e a 1 + probability e a (-1) = 1/2 := by
  unfold probability; ring

theorem marginal_bob (e b : ℝ) :
    probability e 1 b + probability e (-1) b = 1/2 := by
  unfold probability; ring

theorem probability_recovers_correlator (e : ℝ) :
    probability e 1 1 - probability e 1 (-1) -
    probability e (-1) 1 + probability e (-1) (-1) = e := by
  unfold probability; ring

theorem deterministic_local_bound (a b c d : ℝ)
    (ha : Sign a) (hb : Sign b) (hc : Sign c) (hd : Sign d) :
    |a*c+a*d+b*c-b*d| ≤ 2 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> norm_num

theorem positive_mixture_bound {I : Type*} [Fintype I] (w s : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) (hs : ∀ i, |s i| ≤ 2) :
    |∑ i, w i * s i| ≤ 2 := by
  calc
    _ ≤ ∑ i, |w i * s i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, w i * |s i| := by simp_rw [abs_mul, abs_of_nonneg (hw _)]
    _ ≤ ∑ i, w i * 2 := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs i) (hw i)
    _ = 2 := by rw [← Finset.sum_mul, ht]; ring

abbrev Plane (p : ENNReal) := WithLp p (ℝ × ℝ)
def effect (p : ENNReal) (a b : ℝ) : Plane p →ₗ[ℝ] ℝ where
  toFun x := a*x.fst+b*x.snd
  map_add' x y := by simp; ring
  map_smul' c x := by simp; ring

theorem l1_effect_plus : UnitEffect (effect 1 1 1) := by
  intro x
  simpa [effect, WithLp.prod_norm_eq_of_L1, Real.norm_eq_abs] using abs_add_le x.fst x.snd

theorem l1_effect_minus : UnitEffect (effect 1 1 (-1)) := by
  intro x
  simpa [effect, WithLp.prod_norm_eq_of_L1, Real.norm_eq_abs, sub_eq_add_neg] using abs_sub x.fst x.snd

theorem l1_pr_witness :
    ‖(WithLp.toLp 1 (1,0) : Plane 1)‖ = 1 ∧
    ‖(WithLp.toLp 1 (0,1) : Plane 1)‖ = 1 ∧
    chsh (effect 1 1 1) (effect 1 1 (-1))
      (WithLp.toLp 1 (1,0)) (WithLp.toLp 1 (0,1)) = 4 := by
  norm_num [WithLp.prod_norm_eq_of_L1, effect, chsh]

theorem l1_fails_parallelogram : ¬ Parallelogram (Plane 1) := by
  intro hp
  have h := hp (WithLp.toLp 1 (1,0)) (WithLp.toLp 1 (0,1))
  norm_num [WithLp.prod_norm_eq_of_L1] at h

theorem linfty_effect_first : UnitEffect (effect ∞ 1 0) := by
  intro x
  simp [effect, WithLp.prod_norm_eq_sup, Real.norm_eq_abs]

theorem linfty_effect_second : UnitEffect (effect ∞ 0 1) := by
  intro x
  simp [effect, WithLp.prod_norm_eq_sup, Real.norm_eq_abs]

theorem linfty_pr_witness :
    ‖(WithLp.toLp ∞ (1,1) : Plane ∞)‖ = 1 ∧
    ‖(WithLp.toLp ∞ (1,-1) : Plane ∞)‖ = 1 ∧
    chsh (effect ∞ 1 0) (effect ∞ 0 1)
      (WithLp.toLp ∞ (1,1)) (WithLp.toLp ∞ (1,-1)) = 4 := by
  norm_num [WithLp.prod_norm_eq_sup, effect, chsh]

theorem l2_effect (a b : ℝ) (hab : a^2+b^2 ≤ 1) : UnitEffect (effect 2 a b) := by
  intro x
  have hcs : (a*x.fst+b*x.snd)^2 ≤ (a^2+b^2)*(x.fst^2+x.snd^2) := by
    nlinarith [sq_nonneg (a*x.snd-b*x.fst)]
  have hn : ‖x‖^2 = x.fst^2+x.snd^2 := by
    rw [WithLp.prod_norm_eq_of_L2, Real.sq_sqrt]
    · simp [Real.norm_eq_abs, sq_abs]
    · positivity
  have hm := mul_le_mul_of_nonneg_right hab (add_nonneg (sq_nonneg x.fst) (sq_nonneg x.snd))
  change |a*x.fst+b*x.snd| ≤ ‖x‖
  nlinarith [sq_abs (a*x.fst+b*x.snd), norm_nonneg x]

theorem l2_norm_sq (x : Plane 2) : ‖x‖^2 = x.fst^2+x.snd^2 := by
  rw [WithLp.prod_norm_eq_of_L2, Real.sq_sqrt]
  · simp [Real.norm_eq_abs, sq_abs]
  · positivity

theorem l2_parallelogram : Parallelogram (Plane 2) := by
  intro u v
  simp only [l2_norm_sq, WithLp.add_fst, WithLp.add_snd, WithLp.sub_fst, WithLp.sub_snd]
  ring

theorem l2_upper_bound (f g : Plane 2 →ₗ[ℝ] ℝ)
    (hf : UnitEffect f) (hg : UnitEffect g) (u v : Plane 2)
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) : |chsh f g u v| ≤ 2 * Real.sqrt 2 :=
  chsh_le_two_sqrt_two l2_parallelogram f g hf hg u v hu hv

theorem l2_witness_effects :
    UnitEffect (effect 2 (Real.sqrt 2/2) (Real.sqrt 2/2)) ∧
    UnitEffect (effect 2 (Real.sqrt 2/2) (-Real.sqrt 2/2)) := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  constructor <;> apply l2_effect <;> nlinarith

theorem l2_attainment :
    ‖(WithLp.toLp 2 (1,0) : Plane 2)‖ = 1 ∧
    ‖(WithLp.toLp 2 (0,1) : Plane 2)‖ = 1 ∧
    chsh (effect 2 (Real.sqrt 2/2) (Real.sqrt 2/2))
      (effect 2 (Real.sqrt 2/2) (-Real.sqrt 2/2))
      (WithLp.toLp 2 (1,0)) (WithLp.toLp 2 (0,1)) = 2 * Real.sqrt 2 := by
  norm_num [WithLp.prod_norm_eq_of_L2, effect, chsh]
  ring

#print axioms unitEffect_iff_dual_bound
#print axioms correlator_bound
#print axioms dual_sum_difference_bound
#print axioms algebraic_bound
#print axioms chsh_sq_le_eight
#print axioms chsh_le_two_sqrt_two
#print axioms reconstructed_polarization
#print axioms inner_product_implies_parallelogram
#print axioms probability_nonnegative
#print axioms probability_normalized
#print axioms marginal_alice
#print axioms marginal_bob
#print axioms probability_recovers_correlator
#print axioms deterministic_local_bound
#print axioms positive_mixture_bound
#print axioms l1_effect_plus
#print axioms l1_effect_minus
#print axioms l1_pr_witness
#print axioms l1_fails_parallelogram
#print axioms linfty_effect_first
#print axioms linfty_effect_second
#print axioms linfty_pr_witness
#print axioms l2_effect
#print axioms l2_norm_sq
#print axioms l2_parallelogram
#print axioms l2_upper_bound
#print axioms l2_witness_effects
#print axioms l2_attainment

end CHSHNormAdmission



## C:/Users/a343o/source/repos/theory_of_finite_quantum_mechanics/dag/derivations/10_finite_qm_core/tfq_2621_chsh_norm_admission_comparison.md
SHA256 efec2c75972c82a97c83092db50fb658dc0f7963089a32155bcf8b4260475f8a

# [TFQ-2621] CHSH as a test of the admitted norm geometry

> **Stage**: `FINITE_QM_CORE` | **Status**: `PROVED_LEAN`  
> **DAG node**: `FQ-CHSH-NORM-ADMISSION-COMPARISON`  
> **Parent record**: `TFQ-0260` (comparison context, not a derivation prerequisite)

**AuthorityEffect:** None. This slice compares explicitly supplied mathematical models. It does not derive the geometric premises from primitive difference or close the Genesis-to-Hilbert gap.

## 1. The common task and its price

Let $V$ be a real normed vector space, let $y_0,y_1\in V$ satisfy $\|y_j\|\le1$, and let $f_0,f_1:V\to\mathbb R$ be linear effects satisfying $|f_i(v)|\le\|v\|$ for every $v$. Define

\[
 E_{ij}=f_i(y_j),\qquad
 S=E_{00}+E_{01}+E_{10}-E_{11}.
\]

This interface supplies the vector space, norm, effects, and response rule. It does not obtain them from an inscription. It also does not assume a common positive distribution of all four counterfactual outcomes. The intended examples are two-dimensional; the following upper bounds do not require finite dimension. The real scalar field and normed carrier are admissions. Even the two-dimensional real example has an infinite underlying set; finite dimension does not make this a finite-carrier reconstruction.

Linearity and the effect bounds give

\[
 |S|\le\|y_0+y_1\|+\|y_0-y_1\|\le4.
\]

This is a general upper bound. No claim that every normed space attains it is made. In the examples below the effects and vectors are explicitly exhibited.

For outcomes $a,b\in\{-1,1\}$, the shared readout is

\[
 p(a,b\mid i,j)=\frac{1+abE_{ij}}4.
\]

Since $|E_{ij}|\le1$, these tables are nonnegative and normalized, with both marginals $1/2$. They therefore provide a precise no-signalling comparison. Table validity does not construct sequential instruments or arbitrary composites.

## 2. Where the square root enters

Assume the parallelogram law for the norm. Then

\[
 \|y_0+y_1\|^2+\|y_0-y_1\|^2
 =2\|y_0\|^2+2\|y_1\|^2\le4.
\]

The scalar inequality $(r+s)^2\le2(r^2+s^2)$ therefore yields $S^2\le8$, hence $|S|\le2\sqrt2$. This exposes the quadratic geometric premise used at the bound.

The real polarization formula

\[
 \langle u,v\rangle=\frac{\|u+v\|^2-\|u-v\|^2}{4}
\]

reconstructs a compatible inner product from a norm satisfying the parallelogram law, through Mathlib's existing norm-to-inner-product construction. Conversely an inner-product norm satisfies that law. Replacing the word “inner product” by the parallelogram premise is thus an equivalent geometric formulation; it does not eliminate the admission. This equivalence concerns norms and inner products, not an assertion that a CHSH ceiling alone characterizes Hilbert spaces.

## 3. Exact controls in the same interface

| Geometry | Vectors $y_0,y_1$ | Effects $f_0,f_1$ | CHSH value |
|---|---|---|---|
| $\ell_1^2$ | $(1,0),(0,1)$ | $v_1+v_2,\ v_1-v_2$ | $4$ |
| $\ell_\infty^2$ | $(1,1),(1,-1)$ | $v_1,\ v_2$ | $4$ |
| $\ell_2^2$ | $(1,0),(0,1)$ | $(v_1+v_2)/\sqrt2,\ (v_1-v_2)/\sqrt2$ | $2\sqrt2$ |

The first two rows yield the same PR correlators $(1,1,1,-1)$. The Euclidean row yields $(1,1,1,-1)/\sqrt2$. The $\ell_1$ example violates the parallelogram identity, so the quadratic proof cannot be reused there.

A separate classical control assumes a single nonnegative mixture of deterministic four-sign assignments. Every assignment has CHSH value $\pm2$, and every such mixture obeys $|S|\le2$. This local bound is a positive-global-joint property, not a theorem that every model labelled $\ell_1$ has CHSH bound $2$.

Different positive Gram matrices on the same coordinate module do not by themselves defeat the quantum bound. They remain inner-product geometries when states and effects are transported consistently. An operational distinction requires specifying what is held fixed under that change.

## 4. Evidence and unfinished questions

The formal interface and inequalities live in `fm/lean/Sciences/Physics/Quantum/CHSHNormAdmission.lean`, namespace `CHSHNormAdmission`. Independent exact arithmetic controls live in `code/python/src/qm/chsh_norm_admission.py`. Fresh compilation, theorem/axiom results, hashes and negative controls are recorded in `../../../../evidence/chsh_norm_admission/verification.json`; the DAG-validation comparison is separate. The new Lean module compiled successfully without warnings. Its 28 theorem anchors report only `propext`, `Classical.choice` and `Quot.sound`; the general inequalities need no finite-dimension hypothesis. The replay driver is `evidence/chsh_norm_admission/verify.py`. `PROVED_LEAN` refers to its explicitly conditional statements and coordinate witnesses; the admitted premises remain visible.

The existing sector-form uniqueness theorem remains conditional on quadratic readout shape, sector additivity and transitive sector symmetry. The new comparison does not derive these premises, tensor composition or the Born readout from upstream assumptions. It also leaves `L1-R-INNER-PRODUCT-GAP` and `DS-QM073-BELL-THEOREM-OBSTRUCTED` open.

The incoming `RECORD_PARENT` route records the shared Bell comparison question. It is not an implication from a classical positive joint distribution to the PR or Euclidean examples. The remaining question is which additional, explicitly supplied upstream assumptions imply the geometric premises, and which alternatives remain when each assumption is removed.

## 5. Sources and credit

- The existing [Bell.Quantum.sum_difference_bound](C:/Users/a343o/source/repos/cognitive_warfare_and_institutional_and_actor_governance/papers/003_bell_positive_extensions_and_projection_residuals/lean4/Bell/Quantum.lean:37) uses the sum/difference argument and calls the parallelogram law. It is a read-only source for this slice, not a newly compiled dependency.
- Mathlib `Analysis.InnerProductSpace.OfNorm` supplies `InnerProductSpace.ofNorm`; the local reconstruction theorem applies this existing result and records the real polarization formula.
- Craig, Dowker, Henson, Major, Rideout and Sorkin, [A Bell Inequality Analog in Quantum Measure Theory](https://arxiv.org/abs/quant-ph/0605008), derive the corresponding bound through a Hilbert-space construction from a strongly positive quantal measure. Strong positivity is an alternative structural premise to audit; this slice does not formalize that paper or derive that premise.



## C:/Users/a343o/source/repos/theory_of_finite_quantum_mechanics/dag/derivations/08_l1_to_l2/tfq_0306_born_uniqueness_stays_an_imported_boundary.md
SHA256 cb5372ff39859e84f4b44fabf257bcf7f7aa28e390c21347623a4b0e3116e220

# [TFQ-0306] Born uniqueness stays an imported boundary

> **Stage**: `L1_TO_L2` | **Status**: `GAP`  
> **UUID**: `fdc62c63-4fc3-575d-97a0-b3c5dc64ecf4`  
> **Parent Derivation**: [TFQ-0305](tfq_0305_sector_weights_do_not_force_the_quadratic_form.md)

---

## 1. Abstract & Formal Statement

Born uniqueness is an import. qm_020_born_normalization_and_conditional_hilbert_lift.md says the quadratic form is selected only after the listed representation assumptions, and that l1 additivity alone does not force it. qm_204_born_uniqueness_import_boundary.md repeats the boundary in its title and, in the status box, says the draft does not derive continuum quantum mechanics. The finite obligation is to price uniqueness separately from the redundant normalization identity.

### Governing Obligation
Import Born uniqueness and do not read it off redundant normalization.

---

## 2. Derivation Context & Mathematical Grounding

In accordance with strict constructive principles:
- **Zero Floating-Point Cheating**: All quantities must be evaluated using exact integer combinatorial logic, discrete fractions, or exact field extensions (e.g. cyclotomic / Gaussian integer arithmetic).
- **Explicit Valuation**: No continuum limits, Hilbert topologies, or measure spaces may be assumed prior to their explicit constructive descent.

### Admitted Structural Imports
- **Admitted**: `Gleason: assumption`

### Epistemic Bottlenecks & Falsification Fences
> [!WARNING]
> The file's own header says candidate only; the status PROVED_LEAN follows the ledger and the existence of named theorems, not a rebuild by me.

---

## 3. Multi-Tier Code & Proof Witnesses

### Lean 4 Theorems
- [`lean4/quantum_mechanics/DerivationDagQMClosure.lean::QuantumMechanics.DerivationDagQMClosure.l1_to_l2_and_cross_fragment_route_composition`](../../code/lean4/)
- [`lean4/quantum_mechanics/FiniteQM.lean`](../../code/lean4/)
- [`lean4/quantum_mechanics/H013BornPairingBoundary.lean::born_nonuniqueness_open`](../../code/lean4/)
- [`lean4/quantum_mechanics/H013BornPairingBoundary.lean::pairing_exists`](../../code/lean4/)
- [`lean4/quantum_mechanics/H013BornPairingBoundary.lean::quartic_rival`](../../code/lean4/)
- [`lean4/quantum_mechanics/H013BornPairingBoundary.lean::uniqueness_not_discharged`](../../code/lean4/)
- [`lean4/quantum_mechanics/H017Finish.lean::two_label_host_not_gleason_dimension`](../../code/lean4/)

### Sovereign Rust Certifiers (Exact Rational Arithmetic)
- [`external:sha256:c8f020f9abf33d6d86e8630fd8f9d3da0bb1db91835d6dfcbe56cfa4709cad7e`](../../code/rust/src/)
- [`external:sha256:d58eb2c1f4ae2ac65cc7145554cd2a5c955e096776c1f6d9daafb2065b14450e`](../../code/rust/src/)
- [`external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche12_pg_l1_fq_gp_second_witness_certificates_witness`](../../code/rust/src/)
- [`external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche14_cross_stage_route_composition_and_sorkin_hierarchy_witness`](../../code/rust/src/)

---

## 4. Downstream Derivations (Outgoing DAG Links)

- [TFQ-0307](../../../../09_finite_hilbert/tfq_0307_gleason_route_for_dimension_at_least_three.md)

---

## 5. Audit Trail & Primary Source Lineage

- **Atlas Lineage**: `F001`, `F001.S000`, `F001.S000:001_from_primitive_difference_to_quantum_mechanics`
- **Primary Source Paths**:
  - `external:sha256:ddbf8bad986fa5587b534c0f96f2c4ff370f95cb696c6245df0526d4bad32351`
  - `external:sha256:3429888abb5e68b4f86f2bd9efe085b8dcdc981179166df315b7b6acf23de0b6`
  - `external:sha256:aa96a8bb76ae8bc4e83571f57783f369b645332421db0e1fdd8a7d9cf333aac9`

---

## 6. Multi-Stage PFP & 4-Mission Operad Verification Receipt (`DS-QM204-BORN-UNIQUENESS-IMPORT-BOUNDARY`)

- **AuthorityEffect**: `None` (`SPK-001`, `pfp-staged.0.3`, `COPP-v2-COMPACT`)
- **DAG Node & Stage**: `DS-QM204-BORN-UNIQUENESS-IMPORT-BOUNDARY` (`FINITE_QM_STRUCTURE` / `IMPORTED_ASSUMPTION`)
- **Mined Operad Family (`M2`)**: `OP-DS-BORN-LP-RIVAL-BOUNDARY`
- **`P*` Cochain Syndrome (`M1`, $C_4$ with $d_1 d_0 = 0$)**: `tree_potentials = [190, -380, 285]`, `chord_potential = 285`, `holonomy_gamma2 = 380`
- **Finite Shadow Exact Witness (`M4`)**: `born_l2_pairing_3_4: 3^2 + 4^2 == 25` ($\text{value} = 25$)
- **Finite Countermodel / Obstruction Witness (`M3/M4`)**: `quartic_rival_minus_born_l2: (3^4 + 4^4) - (3^2 + 4^2) = 337 - 25 == 312 (valid L^4 measure pairing differs by 312)` ($\text{value} = 312$)
- **Unpaid External Imports Refused from Unconditional Promotion**: `1` (`unconditional_promotion_refused = true`)
- **Lean 4 Theorem Anchor**: `lean4/quantum_mechanics/DerivationDagQMClosure.lean::QuantumMechanics.DerivationDagQMClosure.ds_and_fq_cptp_partial_transpose_born_lp_and_f64_diagnostic_firewall`
- **Sovereign Rust Witness Anchor**: `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche11_admitted_primitives_definitions_and_imported_assumptions_witness`
- **Verified Model & Gate Receipt**: `deepseek/deepseek-v4.1-flash` | `status = PASS` | `receipt_sha256 = 99a067b813765b36860b763b2b0dff609434c74d277c0bcdef05a2edc2ab18e8`

---

## 6. Multi-Stage PFP & 4-Mission Operad Verification Receipt (`GP-IMPORT-GLEASON`)

- **AuthorityEffect**: `None` (`SPK-001`, `pfp-staged.0.3`, `COPP-v2-COMPACT`)
- **DAG Node & Stage**: `GP-IMPORT-GLEASON` (`L1_TO_L2` / `IMPORTED_ASSUMPTION`)
- **Mined Operad Family (`M2`)**: `OP-GP-GLEASON-FRAME-IMPORT`
- **`P*` Cochain Syndrome (`M1`, $C_4$ with $d_1 d_0 = 0$)**: `tree_potentials = [250, -500, 375]`, `chord_potential = 375`, `holonomy_gamma2 = 500`
- **Finite Shadow Exact Witness (`M4`)**: `sorkin_i3_quadratic_vanishing: I_3^(2)(1,1,1) = 3^2 - (2^2+2^2+2^2) + (1^2+1^2+1^2) == 0` ($\text{value} = 0$)
- **Finite Countermodel / Obstruction Witness (`M3/M4`)**: `sorkin_i3_cubic_rival_nonzero: I_3^(3)(1,1,1) = 3^3 - 3*(2^3) + 3*(1^3) = 27 - 24 + 3 == 6` ($\text{value} = 6$)
- **Unpaid External Imports Refused from Unconditional Promotion**: `2` (`unconditional_promotion_refused = true`)
- **Lean 4 Theorem Anchor**: `lean4/quantum_mechanics/DerivationDagQMClosure.lean::QuantumMechanics.DerivationDagQMClosure.l1_gap_u1_inner_product_orthogonal_additivity_and_isometric_dynamics_countermodels`
- **Sovereign Rust Witness Anchor**: `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche15_gap_nonderivation_countermodels_and_conditional_route_bridges_witness`
- **Verified Model & Gate Receipt**: `deepseek/deepseek-v4.1-flash` | `status = PASS` | `receipt_sha256 = 340be3c3eed8b31920e6de8dde740d023fe82c7ea5d952f59c5c7bf02573d0d3`

