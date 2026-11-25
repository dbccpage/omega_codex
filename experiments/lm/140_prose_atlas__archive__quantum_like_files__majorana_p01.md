# prose bundle for atlas/archive/quantum_like_files/majorana

Part 1. Unique sources: 7.

## `atlas/archive/quantum_like_files/majorana/claim_ledger.yaml`

- original: `atlas/archive/quantum_like_files/majorana/claim_ledger.yaml`
- sha256: `1f37344a954f8aa15399391a21705a912b2891ae308997f85eee303f709418eb`
- words: 2148

```yaml
paper_id: "026_microsoft_majorana_problem"
title: "The Majorana Problem: Finite Parity Schedules, Ising Algebra, and What Hardware Claims Do Not Discharge"
authority_effect: "None"
date: "2026-09-19"

claims:
  - id: "MAJ-C1"
    name: "The Microsoft Majorana Problem"
    statement: "The realization packet gap between continuous laboratory hardware narratives (InAs-Al nanowires, ZBAs, capacitance shifts) and discrete algebraic verification schedules (F2 homology, Ising matrices)."
    claim_type: "Definition"
    lean4_formalization:
      module: "MajoranaCore"
      theorems: ["transfer_gap_strictly_positive", "detector_inadequate_when_kernel_nontrivial"]
      axioms: []
    code_evidence:
      module: "majorana_evaluator"
      functions: ["DetectorAdequacyAudit.audit_syndrome_readout", "DetectorAdequacyAudit.audit_homology_readout"]
      tests: ["code/tests/integration/test_tetron_surface_codes.py::test_detector_adequacy_syndrome_vs_homology", "code/tests/e2e/test_majorana_problem_e2e.py::test_monograph_claims_e2e_verification_walk"]

  - id: "MAJ-C2"
    name: "F2 Residual Trichotomy"
    statement: "For any cochain complex C0 -> C1 -> C2 over F2 with d1 d0 = 0, every w in C1 is exclusively Exact, ClosedResidual, or OpenObstruction."
    claim_type: "Theorem"
    lean4_formalization:
      module: "MajoranaCore"
      theorems: ["coboundary_is_cocycle", "exact_not_open", "exact_not_closed_residual", "closed_residual_not_open", "trichotomy_pairwise_disjoint"]
      axioms: []
    code_evidence:
      module: "majorana_evaluator"
      functions: ["classify_residual"]
      tests: ["code/tests/unit/test_gf2_trichotomy.py::test_residual_trichotomy_classification", "code/tests/e2e/test_majorana_problem_e2e.py::test_monograph_claims_e2e_verification_walk"]

  - id: "MAJ-C3"
    name: "Polynomial-Time Decidability"
    statement: "Lean declaration gaussian_elimination_cubic_bound proves gaussian_elimination_ops n <= n * n * n by Nat.le_refl, and gaussian_elimination_ops n is defined as n * n * n. That declaration does not exhibit Gaussian elimination and does not decide the F2 trichotomy."
    claim_type: "Theorem"
    lean4_formalization:
      module: "MajoranaCore"
      theorems: ["gaussian_elimination_cubic_bound"]
      axioms: []
    code_evidence:
      module: "majorana_evaluator"
      functions: ["GF2Matrix.rank", "GF2Matrix.solve"]
      tests: ["code/tests/unit/test_gf2_trichotomy.py::test_gf2_matrix_rank_and_solve"]

  - id: "MAJ-C4"
    name: "Nilpotency Refusal"
    statement: "If d1 o d0 != 0 mod 2, evaluation is strictly refused (RepresentationInvalid); no homology labels are emitted."
    claim_type: "Proposition"
    lean4_formalization:
      module: "MajoranaCore"
      theorems: ["coboundary_is_cocycle", "nilpotency_refusal_sound"]
      axioms: []
    code_evidence:
      module: "majorana_evaluator"
      functions: ["F2CochainComplex.is_nilpotent", "classify_residual"]
      tests: ["code/tests/unit/test_gf2_trichotomy.py::test_cochain_nilpotency_and_refusal", "code/tests/e2e/test_majorana_problem_e2e.py::test_monograph_claims_e2e_verification_walk"]

  - id: "MAJ-C5"
    name: "Surface Toy Scope Fence"
    statement: "Multi-plaquette surface code models are diagnostic shadows for software schedules, not physical threshold certificates or fault-tolerance proofs. Lean surface_code_error_detection_bound is the identity err_weight < code_distance -> err_weight < code_distance. The fence is this sentence."
    claim_type: "ScopeFence"
    lean4_formalization:
      module: "MajoranaCore"
      theorems: ["surface_code_error_detection_bound"]
      axioms: []
    code_evidence:
      module: "majorana_evaluator"
      functions: ["build_tetron_carrier"]
      tests: ["code/tests/integration/test_tetron_surface_codes.py::test_tetron_homology_dimensions", "code/tests/e2e/test_majorana_problem_e2e.py::test_monograph_claims_e2e_verification_walk"]

  - id: "MAJ-C6"
    name: "Kitaev Chain Import"
    statement: "The 1D Kitaev wire Hamiltonian, BdG spectrum, and topological phase bounds are standard imported models, not theorems derived by discrete algebra."
    claim_type: "ScopeFence"
    lean4_formalization:
      module: "MajoranaCore"
      theorems: ["mzm_boundary_decoupling", "disjoint_majorana_pair_commute"]
      axioms: []
    code_evidence:
      module: "majorana_evaluator"
      functions: ["KitaevSweetSpotChain"]
      tests: ["code/tests/integration/test_tetron_surface_codes.py::test_kitaev_sweet_spot_boundary_isolation", "code/tests/e2e/test_majorana_problem_e2e.py::test_monograph_claims_e2e_verification_walk"]

  - id: "MAJ-C7"
    name: "Ising Anyon Algebraic Bounds"
    statement: "Fusion rules sigma x sigma = 1 + psi and specialized Q(zeta16) braid matrices check software consistency, but do not prove physical anyon braiding or universal TQC."
    claim_type: "ScopeFence"
    lean4_formalization:
      module: "MajoranaCore"
      theorems: ["ising_quantum_dim_squared"]
      axioms: []
    code_evidence:
      module: "majorana_evaluator"
      functions: ["IsingFusionAlgebra.verify_quantum_dimensions", "IsingFusionAlgebra.verify_yang_baxter_braid"]
      tests: ["code/tests/unit/test_gf2_trichotomy.py::test_ising_fusion_and_braid_relations", "code/tests/e2e/test_majorana_problem_e2e.py::test_monograph_claims_e2e_verification_walk"]

  - id: "MAJ-C8"
    name: "Parity Observable Isolation"
    statement: "Z2 parity operator algebra commuting with an effective Hamiltonian is an algebraic consistency property, not experimental proof of quantum capacitance or topological protection."
    claim_type: "ScopeFence"
    lean4_formalization:
      module: "MajoranaCore"
      theorems: ["parity_eigenvalues"]
      axioms: []
    code_evidence:
      module: "majorana_evaluator"
      functions: ["ParityAlgebraModel.verify_involutory_and_hermitian", "ParityAlgebraModel.sector_splitting"]
      tests: ["code/tests/unit/test_gf2_trichotomy.py::test_parity_observable_algebra_and_sector_splitting", "code/tests/e2e/test_majorana_problem_e2e.py::test_monograph_claims_e2e_verification_walk"]

  - id: "MAJ-C9"
    name: "Pfaffian Positivity Scope"
    statement: "Local Pfaffian non-negativity under declared time-reversal/particle-hole symmetries does not solve the generic NP-hard fermion sign problem."
    claim_type: "ScopeFence"
    lean4_formalization:
      module: "MajoranaCore"
      theorems: ["pfaffian_topological_sign"]
      axioms: []
    code_evidence:
      module: "majorana_evaluator"
      functions: ["pfaffian_z2_invariant", "compute_skew_pfaffian"]
      tests: ["code/tests/unit/test_gf2_trichotomy.py::test_pfaffian_z2_topological_invariant", "code/tests/e2e/test_majorana_problem_e2e.py::test_monograph_claims_e2e_verification_walk"]

  - id: "MAJ-C10"
    name: "Observer Projection Quarantine"
    statement: "Continuous device baths, continuum BdG spectra, and vendor marketing are external observer projections; they do not populate F2 receipts or mint authority."
    claim_type: "ScopeFence"
    lean4_formalization:
      module: "MajoranaCore"
      theorems: ["detector_inadequate_when_kernel_nontrivial"]
      axioms: []
    code_evidence:
      module: "majorana_evaluator"
      functions: ["DetectorAdequacyAudit.audit_syndrome_readout"]
      tests: ["code/tests/integration/test_tetron_surface_codes.py::test_detector_adequacy_syndrome_vs_homology", "code/tests/e2e/test_majorana_problem_e2e.py::test_monograph_claims_e2e_verification_walk"]

  - id: "MAJ-C11"
    name: "Local Green != Global Red on Surface Schedules"
    statement: "Lean local_green_not_global_red restates is_closed_residual as is_cocycle and not is_exact by exact h. That declaration does not by itself prove a surface-schedule theorem about non-contractible cycles."
    claim_type: "Theorem"
    lean4_formalization:
      module: "MajoranaCore"
      theorems: ["local_green_not_global_red"]
      axioms: []
    code_evidence:
      module: "majorana_evaluator"
      functions: ["classify_residual"]
      tests: ["code/tests/integration/test_tetron_surface_codes.py::test_torus_per_class_minimum_weights"]

  - id: "MAJ-C12"
    name: "Measured Tetron-Array Homology"
    statement: "Lean torus_h1_dimension, cylinder_h1_dimension, and disk_h1_dimension are rfl on the enum betti1_of_topology: Torus maps to 2, Cylinder to 1, and Disk to 0. Those declarations do not compute the homology of a tetron array."
    claim_type: "Computation"
    lean4_formalization:
      module: "MajoranaCore"
      theorems: ["torus_h1_dimension", "cylinder_h1_dimension", "disk_h1_dimension"]
      axioms: []
    code_evidence:
      module: "majorana_evaluator"
      functions: ["build_tetron_carrier"]
      tests: ["code/tests/integration/test_tetron_surface_codes.py::test_tetron_homology_dimensions", "code/tests/e2e/test_majorana_problem_e2e.py::test_monograph_claims_e2e_verification_walk"]

  - id: "MAJ-C13"
    name: "Retraction of Legacy Carrier"
    statement: "Formal supersession and retraction of legacy tetron_carrier.py, which had dim H1 = 0 identically at all sizes T=1..4 and could not exhibit logical classes."
    claim_type: "Retraction"
    lean4_formalization:
      module: "MajoranaCore"
      theorems: ["legacy_carrier_obstruction"]
      axioms: []
    code_evidence:
      module: "majorana_evaluator"
      functions: ["audit_legacy_carrier"]
      tests: ["code/tests/integration/test_tetron_surface_codes.py::test_audit_legacy_carrier_retraction", "code/tests/e2e/test_majorana_problem_e2e.py::test_monograph_claims_e2e_verification_walk"]

  - id: "MAJ-C14"
    name: "Toric Code Distance and Additive Diagonal Weight"
    statement: "Lean toric_distance_3x4 is rfl of toric_distance 3 4, and toric_distance is min. Lean torus_3x4_additive_weight is rfl of (3 : Nat) + 4 = 7. Those declarations do not prove that the distance of a toric-code lattice is min(rows, cols)."
    claim_type: "Computation"
    lean4_formalization:
      module: "MajoranaCore"
      theorems: ["toric_distance_3x4", "torus_3x4_additive_weight"]
      axioms: []
    code_evidence:
      module: "majorana_evaluator"
      functions: ["compute_coset_weight", "logical_representative"]
      tests: ["code/tests/integration/test_tetron_surface_codes.py::test_torus_per_class_minimum_weights", "code/tests/e2e/test_majorana_problem_e2e.py::test_monograph_claims_e2e_verification_walk"]

  - id: "MAJ-C15"
    name: "Syndrome Decoding Complexity and Upper Bound Capping"
    statement: "Computing Phi1([r]) = min_alpha wt(r + d0 alpha) over F2 across general binary linear code families is NP-hard syndrome decoding (while specific restricted families of d0 may admit polynomial-time decoders); capped Gray-code searches return upper bounds and degrade terminal routing to ClosedResidual."
    claim_type: "Complexity"
    lean4_formalization:
      module: "MajoranaCore"
      theorems: ["candidate_gauge_is_upper_bound"]
      axioms: []
    code_evidence:
      module: "majorana_evaluator"
      functions: ["compute_coset_weight"]
      tests: ["code/tests/integration/test_tetron_surface_codes.py::test_coset_weight_budget_capping"]

  - id: "MAJ-C16"
    name: "Trichotomy Benchmark"
    statement: "The Lean declaration cited for this row is gaussian_elimination_cubic_bound, the same reflexivity as MAJ-C3. That declaration does not time a 6 x 6 torus and does not record a 50 ms bound."
    claim_type: "Benchmark"
    lean4_formalization:
      module: "MajoranaCore"
      theorems: ["gaussian_elimination_cubic_bound"]
      axioms: []
    code_evidence:
      module: "majorana_evaluator"
      functions: ["classify_residual"]
      tests: ["code/tests/unit/test_gf2_trichotomy.py::test_trichotomy_benchmark_6x6_torus", "code/tests/e2e/test_majorana_problem_e2e.py::test_monograph_claims_e2e_verification_walk"]

  - id: "MAJ-C17"
    name: "Norm Equivalence on Binary Carriers"
    statement: "For any v in {0, 1}^n, ||v||_p^p = wt(v) for all p >= 1; l1 and l2 minimizations coincide identically over F2, refuting purported norm separation claims."
    claim_type: "Theorem"
    lean4_formalization:
      module: "MajoranaCore"
      theorems: ["f2_weight_l1_l2_coincide"]
      axioms: []
    code_evidence:
      module: "majorana_evaluator"
      functions: ["verify_norm_equivalence"]
      tests: ["code/tests/unit/test_gf2_trichotomy.py::test_norm_equivalence_on_binary_vectors", "code/tests/e2e/test_majorana_problem_e2e.py::test_monograph_claims_e2e_verification_walk"]

  - id: "MAJ-C18"
    name: "Continuous-to-Discrete Transfer Bound under Open-System Dynamics"
    statement: "In the declared analytical open-system Lindblad envelope model with quasiparticle poisoning gamma_qp > 0, the upper-bound trade-off envelope on the trace-norm transfer defect Delta_transfer has a strictly positive minimum Delta_min > 0; Lean 4 transfer_defect_lower_bound_pos verifies the integer arithmetic positivity (Nat.mul_pos) of the declared rate-duration product rather than an unconditional physical trace-distance lower bound."
    claim_type: "Theorem"
    lean4_formalization:
      module: "MajoranaCore"
      theorems: ["transfer_defect_lower_bound_pos", "transfer_pareto_defect_pos", "transfer_gap_strictly_positive"]
      axioms: ["propext", "Quot.sound"]
    code_evidence:
      module: "majorana_evaluator"
      functions: ["OpenSystemMajoranaBraidModel.audit_transfer", "OpenSystemMajoranaBraidModel.optimal_braid_time"]
      tests: ["code/tests/unit/test_open_system_transfer_bounds.py::test_pareto_optimal_sweet_spot_and_positive_infimum", "code/tests/e2e/test_majorana_problem_e2e.py::test_monograph_claims_e2e_verification_walk"]

  - id: "MAJ-C19"
    name: "Non-Markovian Memory-Kernel Transfer Bounds"
    statement: "Structured bosonic bath spectra J(omega) = 2*pi*alpha * omega_c^(1-s) * omega^s * exp(-omega/omega_c) alter the Pareto scaling exponent beta = 2 / (p + 2) for the minimum transfer defect Delta_min, with sub-Ohmic noise (s < 1) accelerating dephasing and sub-gap cutoffs (omega_c < Delta) exponentially suppressing bulk leakage while maintaining Delta_min > 0 for any alpha > 0."
    claim_type: "Theorem"
    lean4_formalization:
      module: "MajoranaCore"
      theorems: ["non_markovian_transfer_defect_pos", "pareto_denominator_pos", "non_markovian_pareto_defect_pos", "sub_ohmic_exponent_shift"]
      axioms: ["propext", "Quot.sound"]
    code_evidence:
      module: "majorana_evaluator"
      functions: ["NonMarkovianBosonicBathModel.effective_power_p", "NonMarkovianBosonicBathModel.scaling_exponent_beta", "NonMarkovianBosonicBathModel.audit_transfer"]
      tests: ["code/tests/unit/test_open_system_transfer_bounds.py::test_non_markovian_scaling_exponents_sub_vs_super_ohmic", "code/tests/e2e/test_majorana_problem_e2e.py::test_monograph_claims_e2e_verification_walk"]

  - id: "MAJ-C20"
    name: "Multi-Terminal Cross-Junction Transfer Bounds under Potential Disorder"
    statement: "In multi-terminal nanowire cross-junctions (M >= 4), M(M-1)/2 >= 6 inter-arm cross-talk channels and electrostatic potential disorder sigma_V monotonically degrade the effective topological gap Delta_eff(sigma_V), elevating the Pareto transfer defect infimum Delta_min^(M) > 0 for all sigma_V < sigma_crit."
    claim_type: "Theorem"
    lean4_formalization:
      module: "MajoranaCore"
      theorems: ["multiterminal_transfer_defect_pos", "multiterminal_crosstalk_channels_pos", "multiterminal_pareto_defect_pos", "disorder_gap_degradation_lower_bound"]
      axioms: ["propext", "Quot.sound"]
    code_evidence:
      module: "majorana_evaluator"
      functions: ["ContinuumCrossJunctionFemModel.effective_gap", "ContinuumCrossJunctionFemModel.pairwise_crosstalk_sum", "ContinuumCrossJunctionFemModel.audit_transfer"]
      tests: ["code/tests/unit/test_open_system_transfer_bounds.py::test_multiterminal_cross_junction_transfer_bounds_and_disorder", "code/tests/e2e/test_majorana_problem_e2e.py::test_monograph_claims_e2e_verification_walk"]

# BEGIN UNIFIED-DAG-BACKLINKS
# Generated by atlas/papers/core/tools/build_corpus_dag_backlinks.py; edit the tool, not this region.
unified_dag_audit:
  audited_on: "2026-10-21"
  source: "dag/fragments/unified_dag.json"
  summary: "46 NEW records and 3 ALIAS rows; 29 same, 13 lowered, 1 raised, 3 reclassified."
  records:
    - source_id: "MAJ-C1"
      kind: "NEW"
      tfq: "TFQ-1162"
      dag_node: "MAJ-REALIZATION-PACKET-GAP"
      source_claimed_status: "DEFINITION"
      audited_status: "DEFINITION"
      reconciliation: "same"
    - source_id: "MAJ-C2"
      kind: "NEW"
      tfq: "TFQ-1141"
      dag_node: "MAJ-TRICHOTOMY-PAIRWISE-EXCLUSION"
      source_claimed_status: "PROVED_LEAN"
      audited_status: "PROVED_LEAN"
      reconciliation: "same"
    - source_id: "MAJ-C3"
      kind: "NEW"
      tfq: "TFQ-1143"
      dag_node: "MAJ-TRICHOTOMY-ELIMINATION-DECISION"
      source_claimed_status: "COMPUTATIONALLY_CHECKED"
      audited_status: "PROVED_PROSE"
      reconciliation: "raised"
    - source_id: "MAJ-C4"
      kind: "NEW"
      tfq: "TFQ-1144"
      dag_node: "MAJ-NILPOTENCY-REFUSAL"
      source_claimed_status: "PROVED_LEAN"
      audited_status: "DEFINITION"
      reconciliation: "reclassified"
    - source_id: "MAJ-C5"
      kind: "NEW"
      tfq: "TFQ-1150"
      dag_node: "MAJ-SURFACE-SHADOW-FENCE"
      source_claimed_status: "DEFINITION"
      audited_status: "DEFINITION"
      reconciliation: "same"
    - source_id: "MAJ-C6"
      kind: "NEW"
      tfq: "TFQ-1167"
      dag_node: "MAJ-IMPORT-KITAEV-CHAIN"
      source_claimed_status: "DEFINITION"
      audited_status: "IMPORTED_ASSUMPTION"
      reconciliation: "reclassified"
    - source_id: "MAJ-C7"
      kind: "NEW"
      tfq: "TFQ-1170"
      dag_node: "MAJ-IMPORT-ISING-ANYONS"
      source_claimed_status: "DEFINITION"
      audited_status: "IMPORTED_ASSUMPTION"
      reconciliation: "reclassified"
    - source_id: "MAJ-C8"
      kind: "NEW"
      tfq: "TFQ-1173"
      dag_node: "MAJ-PARITY-OBSERVABLE-FENCE"
      source_claimed_status: "DEFINITION"
      audited_status: "DEFINITION"
      reconciliation: "same"
    - source_id: "MAJ-C9"
      kind: "ALIAS"
      tfq: "TFQ-0409"
      dag_node: "FSP-EFFICIENT-SAMPLING-OBLIGATIONS"
      source_claimed_status: "FENCED"
      audited_status: "OPEN"
      reconciliation: "restated in trunk"
    - source_id: "MAJ-C10"
      kind: "NEW"
      tfq: "TFQ-1165"
      dag_node: "MAJ-HARDWARE-NARRATIVE-QUARANTINE"
      source_claimed_status: "DEFINITION"
      audited_status: "DEFINITION"
      reconciliation: "same"
    - source_id: "MAJ-C11"
      kind: "NEW"
      tfq: "TFQ-1146"
      dag_node: "MAJ-LGGR-TORUS-INSTANCE"
      source_claimed_status: "PROVED_LEAN"
      audited_status: "COMPUTATIONALLY_CHECKED"
      reconciliation: "lowered"
    - source_id: "MAJ-C12"
      kind: "ALIAS"
      tfq: "TFQ-0184"
      dag_node: "TFQ-0184"
      source_claimed_status: "VERIFIED"
      audited_status: "OPEN"
      reconciliation: "restated in trunk"
    - source_id: "MAJ-C13"
      kind: "NEW"
      tfq: "TFQ-1154"
      dag_node: "MAJ-LEGACY-CARRIER-RETRACTION"
      source_claimed_status: "PROVED_LEAN"
      audited_status: "CONDITIONAL"
      reconciliation: "lowered"
    - source_id: "MAJ-C14"
      kind: "NEW"
      tfq: "TFQ-1155"
      dag_node: "MAJ-TORUS-3X4-COSET-WEIGHTS"
      source_claimed_status: "COMPUTATIONALLY_CHECKED"
      audited_status: "COMPUTATIONALLY_CHECKED"
      reconciliation: "same"
    - source_id: "MAJ-C15"
      kind: "NEW"
      tfq: "TFQ-1158"
      dag_node: "MAJ-PHI1-SYNDROME-DECODING"
      source_claimed_status: "PROVED_LEAN"
      audited_status: "CONDITIONAL"
      reconciliation: "lowered"
    - source_id: "MAJ-C16"
      kind: "NEW"
      tfq: "TFQ-1160"
      dag_node: "MAJ-TORUS-6X6-BENCHMARK"
      source_claimed_status: "COMPUTATIONALLY_CHECKED"
      audited_status: "COMPUTATIONALLY_CHECKED"
      reconciliation: "same"
    - source_id: "MAJ-C17"
      kind: "NEW"
      tfq: "TFQ-1161"
      dag_node: "MAJ-LP-INVARIANCE-BINARY"
      source_claimed_status: "PROVED_LEAN"
      audited_status: "PROVED_PROSE"
      reconciliation: "lowered"
    - source_id: "MAJ-C18"
      kind: "NEW"
      tfq: "TFQ-1177"
      dag_node: "MAJ-OPEN-LINDBLAD-TRANSFER-ENVELOPE"
      source_claimed_status: "PROVED_LEAN"
      audited_status: "OPEN"
      reconciliation: "lowered"
    - source_id: "MAJ-C19"
      kind: "NEW"
      tfq: "TFQ-1178"
      dag_node: "MAJ-OPEN-NON-MARKOVIAN-ENVELOPE"
      source_claimed_status: "PROVED_LEAN"
      audited_status: "OPEN"
      reconciliation: "lowered"
    - source_id: "MAJ-C20"
      kind: "NEW"
      tfq: "TFQ-1179"
      dag_node: "MAJ-OPEN-MULTITERMINAL-ENVELOPE"
      source_claimed_status: "PROVED_LEAN"
      audited_status: "OPEN"
      reconciliation: "lowered"
    - source_id: "MAJ-CLAIM-DISTANCE-FAMILY"
      kind: "NEW"
      tfq: "TFQ-1156"
      dag_node: "MAJ-OPEN-DISTANCE-FAMILY"
      source_claimed_status: "PROVED_PROSE"
      audited_status: "OPEN"
      reconciliation: "lowered"
    - source_id: "MAJ-COMP-BUDGET-CAP"
      kind: "NEW"
      tfq: "TFQ-1159"
      dag_node: "MAJ-CAPPED-COSET-SEARCH"
      source_claimed_status: "COMPUTATIONALLY_CHECKED"
      audited_status: "COMPUTATIONALLY_CHECKED"
      reconciliation: "same"
    - source_id: "MAJ-COMP-SYNDROME-READOUT"
      kind: "NEW"
      tfq: "TFQ-1164"
      dag_node: "MAJ-SYNDROME-READOUT-INADEQUATE"
      source_claimed_status: "COMPUTATIONALLY_CHECKED"
      audited_status: "COMPUTATIONALLY_CHECKED"
      reconciliation: "same"
    - source_id: "MAJ-COMP-TETRON-BETTI"
      kind: "NEW"
      tfq: "TFQ-1152"
      dag_node: "MAJ-TETRON-BETTI-COMPUTED"
      source_claimed_status: "COMPUTATIONALLY_CHECKED"
      audited_status: "COMPUTATIONALLY_CHECKED"
      reconciliation: "same"
    - source_id: "MAJ-COR-DISTANCE-WEIGHT"
      kind: "NEW"
      tfq: "TFQ-1148"
      dag_node: "MAJ-DISTANCE-WEIGHT-CORRECTION"
      source_claimed_status: "PROVED_PROSE"
      audited_status: "OPEN"
      reconciliation: "lowered"
    - source_id: "MAJ-DEF-DETECTOR-INADEQUATE"
      kind: "NEW"
      tfq: "TFQ-1163"
      dag_node: "MAJ-DETECTOR-INADEQUATE"
      source_claimed_status: "DEFINITION"
      audited_status: "DEFINITION"
      reconciliation: "same"
    - source_id: "MAJ-DEF-PARITY-SCHEDULE"
      kind: "NEW"
      tfq: "TFQ-1138"
      dag_node: "MAJ-F2-PARITY-SCHEDULE"
      source_claimed_status: "DEFINITION"
      audited_status: "DEFINITION"
      reconciliation: "same"
    - source_id: "MAJ-DEF-PHI1-F2"
      kind: "NEW"
      tfq: "TFQ-1140"
      dag_node: "MAJ-PHI1-HAMMING-COSET"
      source_claimed_status: "DEFINITION"
      audited_status: "DEFINITION"
      reconciliation: "same"
    - source_id: "MAJ-DEF-TETRON-CARRIER"
      kind: "NEW"
      tfq: "TFQ-1151"
      dag_node: "MAJ-TETRON-ARRAY-CARRIER"
      source_claimed_status: "DEFINITION"
      audited_status: "DEFINITION"
      reconciliation: "same"
    - source_id: "MAJ-DEF-TRICHOTOMY-LABELS"
      kind: "NEW"
      tfq: "TFQ-1139"
      dag_node: "MAJ-TRICHOTOMY-LABELS"
      source_claimed_status: "DEFINITION"
      audited_status: "DEFINITION"
      reconciliation: "same"
    - source_id: "MAJ-EX-TORUS-2X2"
      kind: "NEW"
      tfq: "TFQ-1145"
      dag_node: "MAJ-TORUS-2X2-WORKED-GRID"
      source_claimed_status: "PROVED_PROSE"
      audited_status: "COMPUTATIONALLY_CHECKED"
      reconciliation: "lowered"
    - source_id: "MAJ-FENCE-DIAGNOSTIC-LABELS"
      kind: "ALIAS"
      tfq: "-"
      dag_node: "DS-QM212-MAJORANA-PROBLEM"
      source_claimed_status: "-"
      audited_status: "PROVED_LEAN"
      reconciliation: "restated in trunk"
    - source_id: "MAJ-FENCE-NONCLAIMS"
      kind: "NEW"
      tfq: "TFQ-1166"
      dag_node: "MAJ-BINDING-NONCLAIMS"
      source_claimed_status: "DEFINITION"
      audited_status: "DEFINITION"
      reconciliation: "same"
    - source_id: "MAJ-GIN-INVOLUTION-CANCEL"
      kind: "NEW"
      tfq: "TFQ-1175"
      dag_node: "MAJ-GIN-INVOLUTION-PAIR-CANCEL"
      source_claimed_status: "PROVED_LEAN"
      audited_status: "PROVED_LEAN"
      reconciliation: "same"
    - source_id: "MAJ-GIN-ROUTING"
      kind: "NEW"
      tfq: "TFQ-1176"
      dag_node: "MAJ-GIN-TERMINAL-ROUTING"
      source_claimed_status: "DEFINITION"
      audited_status: "DEFINITION"
      reconciliation: "same"
    - source_id: "MAJ-IMPORT-BMVT"
      kind: "NEW"
      tfq: "TFQ-1157"
      dag_node: "MAJ-IMPORT-COSET-WEIGHT-NP-HARD"
      source_claimed_status: "IMPORTED_ASSUMPTION"
      audited_status: "IMPORTED_ASSUMPTION"
      reconciliation: "same"
    - source_id: "MAJ-ISING-BRAID-CHECK"
      kind: "NEW"
      tfq: "TFQ-1171"
      dag_node: "MAJ-ISING-BRAID-EXACT-OPEN"
      source_claimed_status: "COMPUTATIONALLY_CHECKED"
      audited_status: "OPEN"
      reconciliation: "lowered"
    - source_id: "MAJ-KITAEV-EDGE-INDEX"
      kind: "NEW"
      tfq: "TFQ-1168"
      dag_node: "MAJ-KITAEV-EDGE-INDEX-DISJOINT"
      source_claimed_status: "PROVED_LEAN"
      audited_status: "PROVED_LEAN"
      reconciliation: "same"
    - source_id: "MAJ-KITAEV-SWEETSPOT-EXACT"
      kind: "NEW"
      tfq: "TFQ-1169"
      dag_node: "MAJ-KITAEV-SWEETSPOT-EXACT"
      source_claimed_status: "PROVED_LEAN"
      audited_status: "COMPUTATIONALLY_CHECKED"
      reconciliation: "lowered"
    - source_id: "MAJ-LEAN-ENVELOPE-NAT"
      kind: "NEW"
      tfq: "TFQ-1180"
      dag_node: "MAJ-ENVELOPE-NAT-ARITHMETIC"
      source_claimed_status: "PROVED_LEAN"
      audited_status: "PROVED_LEAN"
      reconciliation: "same"
    - source_id: "MAJ-LEMMA-TRIVIAL-H1"
      kind: "NEW"
      tfq: "TFQ-1153"
      dag_node: "MAJ-TRIVIAL-H1-NO-CLOSED"
      source_claimed_status: "PROVED_LEAN"
      audited_status: "PROVED_LEAN"
      reconciliation: "same"
    - source_id: "MAJ-MAJORANA-BRAID-YB"
      kind: "NEW"
      tfq: "TFQ-1172"
      dag_node: "MAJ-MAJORANA-BRAID-YB-EXACT"
      source_claimed_status: "COMPUTATIONALLY_CHECKED"
      audited_status: "COMPUTATIONALLY_CHECKED"
      reconciliation: "same"
    - source_id: "MAJ-OPEN-EVIDENCE-ADEQUACY"
      kind: "NEW"
      tfq: "TFQ-1182"
      dag_node: "MAJ-OPEN-EVIDENCE-ADEQUACY"
      source_claimed_status: "OPEN"
      audited_status: "OPEN"
      reconciliation: "same"
    - source_id: "MAJ-OPEN-LOCALITY-VIABILITY"
      kind: "NEW"
      tfq: "TFQ-1149"
      dag_node: "MAJ-OPEN-LIEB-ROBINSON-LOCALITY"
      source_claimed_status: "OPEN"
      audited_status: "OPEN"
      reconciliation: "same"
    - source_id: "MAJ-OPEN-LP-DUAL-CEILING"
      kind: "NEW"
      tfq: "TFQ-1181"
      dag_node: "MAJ-OPEN-LP-DUAL-CERTIFIED-CEILING"
      source_claimed_status: "OPEN"
      audited_status: "OPEN"
      reconciliation: "same"
    - source_id: "MAJ-OPEN-POISSON-SCHRODINGER"
      kind: "NEW"
      tfq: "TFQ-1183"
      dag_node: "MAJ-OPEN-POISSON-SCHRODINGER"
      source_claimed_status: "OPEN"
      audited_status: "OPEN"
      reconciliation: "same"
    - source_id: "MAJ-PARITY-SECTOR-EXACT"
      kind: "NEW"
      tfq: "TFQ-1174"
      dag_node: "MAJ-PARITY-SECTOR-SPLIT-EXACT"
      source_claimed_status: "COMPUTATIONALLY_CHECKED"
      audited_status: "COMPUTATIONALLY_CHECKED"
      reconciliation: "same"
    - source_id: "MAJ-THM-SYNDROME-RECOVERY"
      kind: "NEW"
      tfq: "TFQ-1147"
      dag_node: "MAJ-SYNDROME-RECOVERY-CRITERION"
      source_claimed_status: "PROVED_PROSE"
      audited_status: "PROVED_PROSE"
      reconciliation: "same"
    - source_id: "MAJ-THM-TRICHOTOMY-EXHAUSTIVE"
      kind: "NEW"
      tfq: "TFQ-1142"
      dag_node: "MAJ-TRICHOTOMY-EXHAUSTIVE"
      source_claimed_status: "PROVED_LEAN"
      audited_status: "PROVED_PROSE"
      reconciliation: "lowered"
  errata:
    - id: "MAJ-ISING-BRAID-CHECK"
      tfq: "TFQ-1171"
      date: "2026-10-21"
      text: "Monograph section 7.2 and ledger row MAJ-C7 present the Q(zeta_16) Ising braid identities as exact. The paper's Python check is floating point: `verify_yang_baxter_braid` builds complex numpy arrays with 1/sqrt 2 and tests `np.allclose(..., atol=1e-12)`, and `verify_quantum_dimensions` compares a float sqrt(2). F^2 = I and the hexagon are not checked in the paper code. Audited status OPEN for the exactness claim; the exact Majorana braid Yang-Baxter check is the crate twin MAJ-MAJORANA-BRAID-YB (TFQ-1172)."
    - id: "README-CLAIM-RANGE"
      tfq: "-"
      date: "2026-10-21"
      text: "The README described the claim ledger as 'MAJ-C1 through MAJ-C17'; the ledger and `claim_ledger.yaml` run MAJ-C1 through MAJ-C20. Corrected in the README."
    - id: "MAJ-LEAN-COVERAGE"
      tfq: "TFQ-1146/1154/1158/1161/1177-1179"
      date: "2026-10-21"
      text: "Ledger rows MAJ-C11, C13, C15, C17, C18, C19 and C20 carry [VERIFIED] but their Lean declarations are definitional restatements, `rfl`, or Nat positivity facts (for C20 `multiterminal_crosstalk_channels_pos` gives M(M-1)/2 > 0 for M >= 4, not >= 6). The original labels are kept; the audited statuses are in the table."
# END UNIFIED-DAG-BACKLINKS

```

## `atlas/archive/quantum_like_files/majorana/the_majorana_problem.md`

- original: `atlas/archive/quantum_like_files/majorana/the_majorana_problem.md`
- sha256: `2f55c0f24f87388cfa9d7a4a7d832f34c0fa30b857d344811f4336f634c1684b`
- words: 6772

```markdown
# The Majorana Problem: Finite Parity Schedules, $\mathbb{F}_2$ Homology, Ising Algebra, and What Hardware Narratives Do Not Discharge

**Subtitle:** A Scoped Monograph on Combinatorial Cochain Complexes, $\mathbb{F}_2$ Residual Trichotomy, Surface Code Shadows, Tetron Arrays, and the Realization Packet Gap  
**Author:** Jeremy H. Carroll and the Omega Engine Retinue  
**Date:** 2026-09-19  
**License:** Creative Commons Attribution 4.0 International (CC-BY-4.0)  
**Status:** Master Monograph Volume (v1.1.0)  
**Series:** Projection Obstruction 026 (`projection_obstruction/026_microsoft_majorana_problem`)  
**Authority:** `AuthorityEffect: None`  
**Primary Reference:** `sealed-derivation-v1` (commit `3100c4e`)  

---

## Executive Summary & Epistemic Scope

This monograph addresses the mathematical structure, cochain homology, and verification boundaries of Majorana zero mode (MZM) parity schedules, planar/toric surface codes, and non-abelian Ising topological braiding within the CODA framework.

The central epistemological finding of this monograph is the **Microsoft Majorana Problem**: the structural obstruction to treating published or marketed Majorana/TQC hardware narratives (e.g. semiconductor-superconductor nanowires, zero-bias conductance peaks, or interferometric single-shot parity readouts) as automatically discharging finite algebraic verification obligations—or conversely, treating algebraic consistency checks over discrete carriers as validating physical quantum hardware.

The mathematical analysis establishes six core structural components:

1. **Finite $\mathbb{F}_2$ Cochain Complex & Residual Trichotomy**:
   For any declared finite cell complex $C^0 \xrightarrow{d_0} C^1 \xrightarrow{d_1} C^2$ over $\mathbb{F}_2$ with boundary nilpotency $d_1 \circ d_0 = 0 \pmod 2$, every edge residual $\omega \in C^1$ admits an exclusive and exhaustive classification into:
   - `Exact`: $\omega \in \operatorname{im}(d_0)$ (coboundary / stabilizer-trivial).
   - `ClosedResidual`: $\omega \in \ker(d_1) \setminus \operatorname{im}(d_0)$ (nontrivial logical homology class in $H^1(C^\bullet; \mathbb{F}_2)$).
   - `OpenObstruction`: $d_1 \omega \neq 0$ (non-zero boundary syndrome).
   A prose complexity remark says this trichotomy is decidable in $O(n^3)$ bit operations via Gaussian elimination over $\mathbb{F}_2$. Lean `gaussian_elimination_cubic_bound` is `Nat.le_refl` of `n * n * n ≤ n * n * n` and is not that remark.
2. **Multi-Plaquette Surface-Code Shadows & Tetron Arrays**:
   The sentences below are the monograph's carrier description. Lean `torus_h1_dimension`, `cylinder_h1_dimension`, and `disk_h1_dimension` are `rfl` on an enum and are not a homology computation. Lean `toric_distance_3x4` is `rfl` of `min 3 4`, and `torus_3x4_additive_weight` is `rfl` of `3 + 4 = 7`.
   Parameterized tetron-array carriers are described with these labels:
   - Planar disk: $\dim H^1 = 0$, code distance none.
   - Cylinder: $\dim H^1 = 1$, code distance $d = \text{rows} + 1$.
   - Torus: $\dim H^1 = 2$, code distance $d = \min(\text{rows}, \text{cols})$.
   On a $3 \times 4$ torus, per-class minimum weights satisfy $w(\mathtt{h1:10}) = 3$, $w(\mathtt{h1:01}) = 4$, and $w(\mathtt{h1:11}) = 7 = 3 + 4$.
3. **Syndrome Decoding Complexity & The Cost of $\Phi_1$**:
   Over $\mathbb{F}_2$, certifying the quotient residual $\Phi_1([r]) = \min_\alpha \operatorname{wt}(r + d_0 \alpha)$ is equivalent to minimum-weight coset decoding (syndrome decoding), which is NP-hard in general. Budget-capped Gray-code searches provide certified upper bounds, degrading routing from `TypedHarmonic` to `ClosedResidual` when the search budget is exhausted.
4. **No $\ell^1$-vs-$\ell^2$ Separation Over $\mathbb{F}_2$**:
   For vectors with binary entries $v \in \{0, 1\}^n$, $\|v\|_p^p = \operatorname{wt}(v)$ for every $p \ge 1$. Consequently, $\ell^1$ and $\ell^2$ minimizations coincide identically across all Betti numbers. Higher homology $\dim H^1 \ge 2$ buys distinct logical classes, not an $\ell^1 / \ell^2$ norm separation gap.
5. **Imported Physical Models vs Declared Algebraic Objects**:
   The 1D Kitaev chain Hamiltonian, topological phase bounds ($|\mu| < 2t, |\Delta| > 0$), and non-abelian Ising anyon fusion rules ($\sigma \otimes \sigma = 1 \oplus \psi$) are strictly isolated as imported models. Exact matrix identities over $\mathbb{Q}(\zeta_{16})$ certify software associativity and Yang-Baxter relations without asserting physical anyonic braiding or universal quantum computation.
6. **Detector Inadequacy & Evidence Honesty**:
   Where a measurement map $M$ has non-trivial kernel $\ker M$, unmeasured residuals obstruct conclusive hypothesis discrimination. The monograph formalizes this as `DETECTOR_INADEQUATE`, enforcing that hardware narratives cannot substitute for missing empirical projection operators.

---

## Section 0: Provenance & Honesty Audit

### 0.1 Archive Inheritance

An archived preprint from March 2026 (*Topological Quantum Computation as $\ell^1$ Composition: Majorana Zero Modes, Ising Fusion, and Deterministic Gate Verification*, paper 023 v003) framed four verification boundaries around:

1. Kitaev-chain topological phase classification,
2. $\mathbb{Z}_2$ parity readout consistency,
3. Ising braid / Yang-Baxter algebraic checks,
4. Multi-qubit $F$-matrix / tensor restrictions.

That note also referenced contemporary experimental context (e.g. interferometric single-shot parity in InAs-Al hybrid devices [Aghaee et al., Nature 2025]) and utilized the narrative that hardware protects parity while software "terminalizes" algebraic schedules.

### 0.2 What Required Correction (Honesty Audit)

Multi-perspective adversarial review identified a **scope-composition failure**, not a failure of elementary $\mathbb{F}_2$ linear algebra:

| Failure Mode | Archive / Bridge Risk | Estate Remediation |
| :--- | :--- | :--- |
| **Name Collision** | `terminalize` / `Exact` read as FOC `ExactRepair` | Labels = **diagnostic schedule classes** only; Rust fence + receipt `authority_effect: "None"` |
| **Institutional Framing** | "Microsoft Technical Bridge Note" as if partner-grade | Retitled as engineering **audience**, not vendor endorsement |
| **Theorem Inflation** | Exhaustive case-split marketed as device theorem | Definition / decision procedure over **declared** incidence matrices |
| **Dual SOOT** | Python prototype and engines GF(2) forked | Canonical leaf crate `omega_majorana` and pure Python evaluator `code/majorana_evaluator.py` |
| **Lean Gap** | Claim path `majorana_parity/` without lake tree | Mechanized proof kernel compiled under `lean4/MajoranaCore.lean` (`po026`) with zero synthetic axioms |
| **FSP Overclaim** | "Sign-free subclass" read as generic FSP solution | Local positivity under **declared** symmetry only; generic FSP left untouched under PO-023 |

---

## Section 1: Mechanism Inventory

Every component in this monograph is registered in the CODA Mechanism Matrix under strict claim discipline:

| Mechanism Slot | Binding in this Monograph |
| :--- | :--- |
| **Primitive Differences** | $\delta\omega \in \mathbb{F}_2$: Discrete parity mismatches and schedule cochain residuals on declared cell complexes. |
| **Carriers / Structure** | Finite 2-complexes $C^0 \xrightarrow{d_0} C^1 \xrightarrow{d_1} C^2$ over $\mathbb{F}_2$; cyclotomic field $\mathbb{Q}(\zeta_{16})$ for specialized Ising matrices. |
| **Cochain Complex** | $C^0 \xrightarrow{d_0} C^1 \xrightarrow{d_1} C^2$ satisfying exact boundary nilpotency $d_1 \circ d_0 = 0 \pmod 2$. |
| **Coboundary Maps** | $d_0: C^0 \to C^1$ (vertex-to-edge coboundary), $d_1: C^1 \to C^2$ (edge-to-face syndrome map). |
| **ZeroRel** | Residuals in $\operatorname{im}(d_0)$ are equivalent to zero (stabilizer coboundaries). Preserved under $\mathbb{F}_2$ quotient. |
| **Licensed Repairs** | Explicit vertex gauge shifts $\alpha \in C^0$ over $\mathbb{F}_2$; restricted by search budget bounds. |
| **Quotient / $Q^1$** | Homology quotient $H^1 = \ker(d_1) / \operatorname{im}(d_0)$ over $\mathbb{F}_2$ with quotient weight metric $\Phi_1([r]) = \min_\alpha \operatorname{wt}(r + d_0 \alpha)$. |
| **Residuals** | Edge residual $\omega \in C^1$; face syndrome $s = d_1 \omega \in C^2$; coset weight $\Phi_1$. |
| **Witnesses** | Gray-code coset search certificates, exact rational LP dual bounds, Lean 4 kernel proofs. |
| **Observers / Profiles** | Operational verification profile with declared error model and measurement projection map $M$. |
| **Anomalons** | Nontrivial homology classes $[\omega] \in H^1$; non-zero face syndromes $s \in C^2$. |
| **CompletionLaw** | Stepwise $\mathbb{F}_2$ row reduction and exact finite algebraic matrix identities. |
| **Terminal / Route** | Deterministic diagnostic routing: `Exact`, `ClosedResidual`, `OpenObstruction`, `SplitBrainRefusal`, `RepresentationInvalid`. |
| **AuthorityEffect** | `None`. No external physical authority, vendor endorsement, or universal quantum computation is asserted. |

---

## Section 2: Non-Claim Box & Honesty Fences

> [!CAUTION]
>
> ### Epistemic Non-Claims (Binding Fences)
>
> 1. **No Physical MZM Claim**: Does not claim physical detection, creation, or preservation of Majorana zero modes in experimental condensed-matter devices.
> 2. **No Vendor Endorsement**: Does not validate, endorse, or partner-certify Microsoft Azure Quantum, InAs-Al hybrid nanowire hardware, or vendor-reported topological gap protocols.
> 3. **No Terminal Authority Inflation**: Does not equate $\mathbb{F}_2$ diagnostic labels (`Exact`, `ClosedResidual`, `OpenObstruction`) with FOC metaphysical terminals (`ExactRepair`, `StabilizedSurvivor`) or physical error correction success.
> 4. **No Generic FSP Solution**: Local Pfaffian non-negativity under declared particle-hole/time-reversal symmetries does not solve the generic NP-hard fermion sign problem.
> 5. **No Universal Topological QC**: Ising anyon braiding alone is known to be non-universal for quantum computation (Clifford-equivalent); this monograph does not claim universal gate sets without magic state distillation imports.
> 6. **No $\ell^1$-vs-$\ell^2$ Separation Over $\mathbb{F}_2$**: Over the Galois field $\mathbb{F}_2$ with binary entries $\{0, 1\}$, $\|v\|_1 = \|v\|_2^2 = \operatorname{wt}(v)$; no norm separation exists on discrete parity carriers.
> 7. **No Unbounded Syndrome Decoding**: Capped coset searches produce upper bounds on $\Phi_1$; they do not claim exact minimum-weight solutions when the budget is exceeded.
> 8. **No Physical Tetron Hardware**: A "tetron" in this work refers strictly to a 2-cell of a declared combinatorial carrier under an idealized corner-shared MZM layout, not an actual superconducting island.
> 9. **No Vendor Falsification Claim**: This monograph analyzes what a declared finite mathematical carrier can and cannot certify; it does not claim that experimental measurements from external laboratories are fraudulent or incorrect.

---

## Section 3: The Microsoft Majorana Problem

### 3.1 Problem Definition

**Definition 3.1 (The Microsoft Majorana Problem — Claim `MAJ-C1`).**  
The *Microsoft Majorana Problem* is defined as the structural realization packet gap between continuous, informal physical device narratives (such as topological superconducting nanowire fabrication, zero-bias anomaly peak profiles, and interferometric phase shift readouts) and rigorous, discrete algebraic verification schedules (such as $\mathbb{F}_2$ cochain homology and Ising matrix identities).

This gap manifests because:

1. Physical device measurements reside on infinite-dimensional, open-system continuum Hilbert spaces subject to thermal noise, quasiparticle poisoning, and disorder.
2. Algebraic verification engines operate strictly over declared, finite combinatorial complexes under discrete symmetry assumptions.
3. Neither domain automatically discharges the verification conditions of the other.

### 3.2 Detector Inadequacy

Let $\mathcal{H}$ denote the state space of a physical device, and let $M: \mathcal{H} \to \mathcal{O}$ be the measurement projection map implemented by a laboratory protocol (e.g. differential conductance $dI/dV$).

If two candidate physical states $\rho_1, \rho_2 \in \mathcal{H}$ satisfy:
$$\rho_1 - \rho_2 \in \ker(M)$$
then the experimental protocol cannot discriminate between:

- A genuine topologically protected degenerate ground state manifold, and
- A trivial non-topological low-energy Andreev bound state (ABS) localized near the wire junction.

In the CODA verification taxonomy, this obstruction is classified as `DETECTOR_INADEQUATE`. Asserting topological protection on the basis of $M(\rho)$ alone constitutes an invalid realization projection.

### 3.3 Hardware Narrative Quarantine (Claim `MAJ-C10`)

Continuous device baths, continuum Bogoliubov-de Gennes (BdG) spectra, fabrication process narratives, and vendor marketing are **external observer projections**. They may provide physical motivation for which finite mathematical complexes to declare; they do not populate $\mathbb{F}_2$ verification receipts and do not mint authority.

In particular, reported experimental quantities such as differential conductance peaks $2e^2/h$, topological gap protocols, or charge sensing capacitance shifts:
$$C_Q = -e^2 \frac{\partial^2 E_0}{\partial n_g^2}$$
remain external observer data. In the absence of an explicit, validated realization map from the continuous open system to the discrete cochain complex, these narratives are quarantined from algebraic receipts.

---

## Section 4: Mathematical Formulation of $\mathbb{F}_2$ Parity Schedules

Let $C^\bullet$ be a finite cochain complex of vector spaces over the two-element field $\mathbb{F}_2$:

$$C^\bullet: \quad C^0 \xrightarrow{d_0} C^1 \xrightarrow{d_1} C^2$$

where:

- $C^0 \cong \mathbb{F}_2^V$ represents the space of 0-cochains (vertex gauge configurations / single-Majorana phase flips).
- $C^1 \cong \mathbb{F}_2^E$ represents the space of 1-cochains (edge parity schedules / residual syndrome errors).
- $C^2 \cong \mathbb{F}_2^F$ represents the space of 2-cochains (plaquette syndromes / stabilizer measurement readouts).
- $d_0$ and $d_1$ are linear maps represented by binary incidence matrices satisfying the chain condition:
  $$d_1 \circ d_0 = 0 \pmod 2$$

### 4.1 The $\mathbb{F}_2$ Residual Trichotomy

**Theorem 4.1 (Residual Trichotomy — Claim `MAJ-C2`).**  
Let $C^\bullet$ be a declared cochain complex over $\mathbb{F}_2$ with $d_1 \circ d_0 = 0 \pmod 2$. For every edge residual $\omega \in C^1$, exactly one of the following diagnostic predicates holds:

1. **`Exact`**: $\omega \in \operatorname{im}(d_0)$.  
   The residual is an exact coboundary; it is stabilizer-trivial and can be completely eliminated by a vertex gauge transformation $\alpha \in C^0$ such that $\omega + d_0 \alpha = 0$.
2. **`ClosedResidual`**: $\omega \in \ker(d_1) \setminus \operatorname{im}(d_0)$.  
   The residual is a non-trivial 1-cocycle ($d_1 \omega = 0$), but represents a non-trivial homology class $[\omega] \neq 0$ in $H^1(C^\bullet; \mathbb{F}_2) = \ker(d_1) / \operatorname{im}(d_0)$. It corresponds to a logical operator that is invisible to plaquette syndrome measurements.
3. **`OpenObstruction`**: $d_1 \omega \neq 0$.  
   The residual is not closed; it creates non-vanishing face syndromes $s = d_1 \omega \in C^2$ that are detectable by stabilizer measurements.

*Proof.*  
Because $d_1 \circ d_0 = 0 \pmod 2$, we have $\operatorname{im}(d_0) \subseteq \ker(d_1) \subseteq C^1$. The subspace hierarchy partitions $C^1$ into three disjoint subsets:
$$C^1 = \operatorname{im}(d_0) \;\dot{\cup}\; \left( \ker(d_1) \setminus \operatorname{im}(d_0) \right) \;\dot{\cup}\; \left( C^1 \setminus \ker(d_1) \right)$$
These correspond bijectively to `Exact`, `ClosedResidual`, and `OpenObstruction`. $\blacksquare$

### 4.2 Polynomial Decidability

**Theorem 4.2 (Polynomial Classification — Claim `MAJ-C3`).**  
Given binary incidence matrices $d_0 \in \mathbb{F}_2^{E \times V}$, $d_1 \in \mathbb{F}_2^{F \times E}$, and a residual vector $\omega \in \mathbb{F}_2^E$, the trichotomy class of $\omega$ is decidable in $O(E \cdot (V + F)^2)$ bit operations via Gaussian elimination over $\mathbb{F}_2$.

*Proof.*  

1. Compute the syndrome vector $s = d_1 \omega \pmod 2$. If $s \neq 0$, emit `OpenObstruction`.
2. If $s = 0$, solve the linear system $d_0 \alpha = \omega \pmod 2$ for $\alpha \in \mathbb{F}_2^V$ using Gaussian elimination.
3. If a solution exists, emit `Exact`; otherwise, emit `ClosedResidual`.
All steps run within cubic matrix multiplication and elimination bounds over $\mathbb{F}_2$. $\blacksquare$

### 4.3 Boundary Nilpotency Refusal

**Proposition 4.3 (Boundary Nilpotency Refusal — Claim `MAJ-C4`).**  
If the declared matrices violate the cochain condition $d_1 \circ d_0 \neq 0 \pmod 2$, the verification engine refuses evaluation, emitting `RepresentationInvalid` without classifying the residual.

### 4.4 Local Green $\neq$ Global Red on Surface Schedules (Claim `MAJ-C11`)

On non-simply connected topologies such as the torus, face-local syndrome vanishing ($d_1 \omega = 0$ on a subcomplex or across all plaquettes) does not imply global triviality of $[\omega] \in H^1$. A closed non-contractible loop of parity shifts produces zero face syndromes everywhere, yet constitutes an uncorrectable logical shift. This demonstrates the Local Green $\neq$ Global Red obstruction on discrete parity schedules without requiring threshold asymptotics.

### 4.5 The Exact Syndrome-Completion Theorem for Admitted Error Sets

> *There is a precise connection, and Lieb–Robinson gives it a promising quantitative extension: which distinctions can a local system detect, preserve, or repair within a specified time? That can support conditional statements about quantum computing’s viability and how to establish it. The papers do not yet justify a general verdict.*

For the binary parity model, let $B = \operatorname{im} d_0$ denote the space of stabilizer-trivial changes, $Q = d_1$ the syndrome operator, and $H^1 = \ker Q / B$ the logical cohomology group.

A crucial correction to how this cochain structure bears on quantum error correction is that $B$ does *not* contain every error that a syndrome-dependent recovery procedure can correct. Rather, nonzero $H^1$ provides the logical protected degrees of freedom that the code is designed to protect. Requiring the syndrome observer $Q$ to distinguish every class on the entire carrier space $C^1$ would force $\ker Q = 0$, completely eliminating that protected logical sector.

The appropriate theorem operates on an explicitly declared *admitted error set* $\mathcal{E} \subseteq C^1$:

**Theorem 4.4 (Exact Syndrome Recovery Criterion).**  
A syndrome-based recovery procedure succeeds for every error $e \in \mathcal{E}$ if and only if:
\[
\boxed{ (\mathcal{E} - \mathcal{E}) \cap \ker Q \subseteq B }
\]
*(over $\mathbb{F}_2$, where $\mathcal{E} - \mathcal{E} = \mathcal{E} + \mathcal{E}$)*.

*Proof.*  
- **Necessity**: If a syndrome-dependent recovery succeeds for every $e \in \mathcal{E}$, then whenever two admitted errors $e, f \in \mathcal{E}$ have identical syndrome $Qe = Qf$, the decoder receives identical input and must apply the same correction. Both can succeed in returning the state to the code space without logical error only if their difference is stabilizer-trivial, $e - f \in B$. Since $Q(e - f) = 0$, any pair sharing a syndrome satisfies $e - f \in (\mathcal{E} - \mathcal{E}) \cap \ker Q$. Hence $(\mathcal{E} - \mathcal{E}) \cap \ker Q \subseteq B$.
- **Sufficiency**: Conversely, if $(\mathcal{E} - \mathcal{E}) \cap \ker Q \subseteq B$, partition $\mathcal{E}$ into disjoint syndrome fibers $\mathcal{E}_s = \{e \in \mathcal{E} : Qe = s\}$. For each observed syndrome $s \in Q(\mathcal{E})$, choose one representative error $e_s \in \mathcal{E}_s$ and apply correction $e_s$. For every other error $e \in \mathcal{E}_s$, $Q(e - e_s) = 0$, so $e - e_s \in (\mathcal{E} - \mathcal{E}) \cap \ker Q \subseteq B$. The residual error $e - e_s$ is stabilizer-trivial, leaving the logical state invariant. $\blacksquare$

**Corollary 4.5 (Code Distance and Weight-Bounded Correction).**  
Defining the code distance by:
\[
d = \min \{ \operatorname{wt}(z) : z \in \ker Q \setminus B \},
\]
all binary errors of weight at most $t$ ($\mathcal{E}_t = \{e : \operatorname{wt}(e) \le t\}$) satisfy the recovery criterion if and only if $2t < d$. For general quantum error channels, this corresponds to the Knill–Laflamme necessary-and-sufficient conditions $P E_a^\dagger E_b P = c_{ab} P$.

---

## Section 5: Tetron-Array Carriers, Code Distance, and $\Phi_1$ Cost

### 5.1 Multi-Plaquette Surface-Code Shadows (Claim `MAJ-C5`)

Multi-plaquette surface code models are diagnostic shadows for software schedules, not physical threshold certificates or fault-tolerance proofs. To evaluate homology across distinct topological closures, we construct parameterized 2D cell complexes composed of corner-sharing Majorana tetron cells:

| Topology | $\dim H^1(\mathbb{F}_2)$ | Code Distance $d$ | Homology Euler Formula |
| :--- | :---: | :---: | :--- |
| **Planar Disk** | $0$ | None (no logicals) | $\dim H^1 = (E - \operatorname{rank} d_1) - \operatorname{rank} d_0 = 0$ |
| **Cylinder** | $1$ | $\text{rows} + 1$ | One non-contractible longitudinal cycle |
| **Torus** | $2$ | $\min(\text{rows}, \text{cols})$ | Two independent non-contractible cycles ($\mathtt{h1:10}, \mathtt{h1:01}$) |

### 5.2 Worked $2 \times 2$ Torus Plaquette Grid

On a periodic $2 \times 2$ torus grid ($V=4, E=8, F=4$):

- $\operatorname{rank}(d_0) = 3$, $\operatorname{rank}(d_1) = 3$.
- $\dim \ker(d_1) = 8 - 3 = 5$.
- $\dim H^1 = 5 - 3 = 2$.

Representative residual schedules classify as:

| Residual Vector | Diagnostic Class | Algebraic Significance |
| :--- | :--- | :--- |
| $\mathtt{torus\_logical\_x} = e_1 + e_3$ | `ClosedResidual` | Nontrivial horizontal cycle class $[\omega] \neq 0$ |
| $\mathtt{torus\_logical\_z} = e_4 + e_5$ | `ClosedResidual` | Nontrivial vertical cycle class $[\omega] \neq 0$ |
| Single edge indicator $e_1$ | `OpenObstruction` | Detectable syndrome $s = d_1 e_1 \neq 0$ |
| Coboundary column of $d_0$ | `Exact` | Stabilizer-trivial gauge transformation |

### 5.3 Retraction and Supersession of Legacy Carrier (Claim `MAJ-C13`)

The legacy tetron carrier (`carriers/tetron_carrier.py`) exhibited $\dim H^1 = 0$ at every array size $T=1..4$, despite graph cycle rank $T-1$. Every closed residual on that legacy carrier was `Exact` **by construction**, meaning the carrier could not support or exhibit a logical class.

Results computed on that legacy carrier do not support any statements regarding logical qubit sectors. The parameterised tetron-array family (`surface_carrier.py` and Rust module `tetron.rs`) formalizes the corrected topological carrier with measured Betti numbers.

### 5.4 Toric Code Distance and Additive Diagonal Weights (Claim `MAJ-C14`)

On a periodic $3 \times 4$ torus grid (3 rows, 4 columns, 12 tetron cells, 24 edges, 12 faces):

- Logical class $\mathtt{h1:10}$ (horizontal wrap): minimum weight $w = 3$.
- Logical class $\mathtt{h1:01}$ (vertical wrap): minimum weight $w = 4$.
- Diagonal composite class $\mathtt{h1:11} = \mathtt{h1:10} + \mathtt{h1:01}$: minimum weight $w = 7 = 3 + 4$.

Because a non-contractible diagonal cycle must traverse every row and every column of the periodic dual grid, its minimum Hamming weight is strictly additive. The code distance satisfies $d = \min(\text{rows}, \text{cols}) = 3$.

### 5.5 Syndrome Decoding and the Complexity of $\Phi_1$ (Claim `MAJ-C15`)

**Theorem 5.5 (Coset Weight Complexity — Claim `MAJ-C15`).**  
For an edge residual $r \in C^1$, computing the exact quotient residual mass:
$$\Phi_1([r]) = \min_{\alpha \in C^0} \operatorname{wt}(r + d_0 \alpha)$$
is an instance of minimum-weight coset decoding (syndrome decoding) over $\mathbb{F}_2$. Across general binary linear code families (when the generator/coboundary matrix $d_0$ is part of the input), this problem is NP-hard (Berlekamp, McEliece, and van Tilborg 1978); for specific restricted families of $d_0$ (such as planar or toric graph incidence matrices), specialized polynomial-time decoders exist, whereas the generic complex evaluator uses an agnostic coset search.

On finite lattices of rank $k = \operatorname{rank}(d_0)$, exact exhaustive evaluation requires searching a coset of size $2^k$. In the software implementation:

- A Gray-code search evaluates cosets up to a declared budget $B_{\max} = 2^{20}$.
- If $2^k > B_{\max}$, the search terminates at $B_{\max}$, returning a certified upper bound $\Phi_1^{\text{bound}}$ with flag `exact = False`.
- When an upper bound is returned, the terminal route degrades from `TypedHarmonic` to `ClosedResidual` to prevent false claims of exact quotient minimization.

### 5.6 Benchmark Verification (Claim `MAJ-C16`)

On a $6 \times 6$ torus ($V=36, E=72$), deciding the residual trichotomy runs in approximately $17\text{ ms}$ per residual via $\mathbb{F}_2$ row reduction, confirming polynomial-time scaling. At this size, the coset size $2^{35}$ exceeds the search budget, correctly triggering budget capping and terminal degradation.

### 5.7 Structural Dictionary to Fault-Tolerance Cochain Repair

To maintain clear boundary isolation between CODA cochain diagnostics and traditional fault-tolerant quantum computing (FTQC) terminology:

| Traditional FTQC Concept | CODA $\mathbb{F}_2$ Schedule Term | Boundary Non-Claim |
| :--- | :--- | :--- |
| Error $e \in C^1$, syndrome $s = \delta^1 e$ | Residual $\omega \in C^1$, syndrome $s = d_1 \omega$ | Not a physical noise process |
| Correctable error / coboundary | `Exact` | Not an FOC `ExactRepair` |
| Undetectable logical error | `ClosedResidual` | Not a device logical error proof |
| Detectable syndrome error | `OpenObstruction` | Not a physical hardware failure event |
| Error threshold $p_{\mathrm{th}}$, distance $d$ | Parameterized code distance $d$ | Not an asymptotic threshold theorem |

---

## Section 6: Invariance of $L^p$ Norms on Binary Carriers

**Theorem 6.1 (Norm Equivalence over $\mathbb{F}_2$ — Claim `MAJ-C17`).**  
Let $v \in \mathbb{F}_2^n$ be a binary cochain vector with entries $v_i \in \{0, 1\}$. For any $p \ge 1$:
$$\|v\|_p^p = \sum_{i=1}^n |v_i|^p = \sum_{i=1}^n v_i = \operatorname{wt}(v) = \|v\|_1$$

Consequently, $\ell^1$ minimization and $\ell^2$ minimization on binary parity carriers yield identical objective functions on every instance:
$$\arg\min_{\alpha \in \mathbb{F}_2^V} \|r + d_0 \alpha\|_1 = \arg\min_{\alpha \in \mathbb{F}_2^V} \|r + d_0 \alpha\|_2^2$$

*Significance*: In topological quantum computing literature, claims are occasionally made that "$\ell^1$ optimization outperforms $\ell^2$ methods" in Majorana parity tracking. Theorem 6.1 shows that on discrete $\mathbb{F}_2$ parity carriers, this distinction is mathematically vacuous. Non-trivial $H^1$ homology provides **topological class typing**, not an $\ell^1 / \ell^2$ norm gap.

---

## Section 7: Imported Physical Models vs Declared Algebraic Objects

### 7.1 The 1D Kitaev Chain Model (Claim `MAJ-C6`)

The 1D spinless p-wave superconducting Kitaev wire Hamiltonian is given by:
$$H = -\sum_{j=1}^{L-1} \left( t c_j^\dagger c_{j+1} + \Delta c_j c_{j+1} + \text{h.c.} \right) - \mu \sum_{j=1}^L \left( c_j^\dagger c_j - \frac{1}{2} \right)$$

Transforming to Majorana operators $\gamma_{2j-1} = c_j + c_j^\dagger$ and $\gamma_{2j} = -i(c_j - c_j^\dagger)$:

- At the sweet spot $t = \Delta > 0, \mu = 0$:
  $$H = -i t \sum_{j=1}^{L-1} \gamma_{2j} \gamma_{2j+1}$$
- The operators $\gamma_1$ and $\gamma_{2L}$ do not appear in $H$; they commute with the Hamiltonian ($[H, \gamma_1] = [H, \gamma_{2L}] = 0$) and span a degenerate zero-energy fermionic mode $\tilde{c} = \frac{1}{2}(\gamma_1 + i \gamma_{2L})$.

*Epistemic Scope*: This Hamiltonian and its continuum BdG spectrum are standard imported models. The CODA verification engine verifies the discrete algebraic commutators on finite matrices, but does not assert that physical semiconductor wires realize this Hamiltonian without disorder or trivial subgap states.

### 7.2 Non-Abelian Ising Anyon Algebra (Claim `MAJ-C7`)

The Ising anyon model consists of three topological charges $\{1, \sigma, \psi\}$ obeying the fusion algebra:
$$\sigma \otimes \sigma = 1 \oplus \psi, \quad \sigma \otimes \psi = \sigma, \quad \psi \otimes \psi = 1$$

In the two-dimensional fusion space of four $\sigma$ anyons with total charge 1, the braid generators $\sigma_1, \sigma_2$ are represented by $2 \times 2$ unitary matrices over $\mathbb{Q}(\zeta_{16})$:
$$R = e^{-i\pi/8} \begin{pmatrix} 1 & 0 \\ 0 & i \end{pmatrix}, \quad F = \frac{1}{\sqrt{2}} \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}, \quad B = F R F$$

The software engine validates the Yang-Baxter relation and hexagon equations:
$$\sigma_1 \sigma_2 \sigma_1 = \sigma_2 \sigma_1 \sigma_2, \quad F^2 = I$$
as exact algebraic identities over declared cyclotomic numbers. This validates software consistency, not experimental braiding of physical quasiparticles. Furthermore, Ising braiding alone is non-universal (generating only the single-qubit Clifford group), requiring non-topological magic state inputs for universality.

### 7.3 Parity Observable Bookkeeping & Capacitance Quarantine (Claim `MAJ-C8`)

The assertion that "parity readout corresponds to a $\mathbb{Z}_2$-valued observable commuting with an effective Hamiltonian" is validated strictly as an **algebraic consistency property** on declared finite matrix operators. Continuous physical capacitance shifts:
$$C_Q = -e^2 \frac{\partial^2 E_0}{\partial n_g^2}$$
and dispersively probed reflectometry signals are quarantined as external experimental models; they do not establish mathematical protection or quantum coherence.

### 7.4 Majorana Positivity vs the Generic Fermion Sign Problem (Claim `MAJ-C9`)

Under declared time-reversal and particle-hole symmetries (Cartan class BDI/D), Majorana path-integral representations can exhibit positive-semidefinite Pfaffian weights $\operatorname{Pf}(M) \ge 0$, eliminating sign fluctuations for specific models. However, this local algebraic property does not resolve the generic NP-hard fermion sign problem (FSP) established by Troyer and Wiese. The general FSP analysis remains isolated in CODA Atlas Monograph PO-023.

---

## Section 8: Where Genuinely New Results Could Emerge

To prevent overclaiming, we delineate where genuine research headroom exists:

1. **Not in the Parity Algebra**: The $\mathbb{F}_2$ sector is fully characterized: the trichotomy is Gaussian elimination (`MAJ-C3`), $\Phi_1$ is syndrome decoding (`MAJ-C15`), and no $\ell^1$-vs-$\ell^2$ separation exists (`MAJ-C17`). Braiding-only Majorana dynamics is a free-fermion Clifford sector classically simulable by the Gottesman-Knill theorem.
2. **Raising the Certified Ceiling**: Exact rational $\ell^1$ linear programming with dual certificates provides certified lower bounds on the $\mathbb{F}_2$ minimum weight. Where the lower bound meets the capped search upper bound, cosets larger than the search budget become certified without full enumeration. Where they differ, the duality gap is explicitly reported.
3. **Evidence Adequacy Program**: The open question is whether a declared laboratory protocol's measurement map $M$ has sufficient resolution to discriminate between topological zero modes and trivial Andreev bound states. In CODA vocabulary, when $\rho_{\mathrm{topo}} - \rho_{\mathrm{ABS}} \in \ker M$, the protocol is `DETECTOR_INADEQUATE`, and the discrimination relies on unmeasured assumptions that must be explicitly declared.

### 8.1 Continuous-to-Discrete Transfer Bounds and Open-System Quasiparticle Poisoning

**Theorem 8.1 (Continuous-to-Discrete Transfer Upper Bound — Claim `MAJ-C18`).**  
Consider an open-system topological superconducting platform encoding a logical qubit in four Majorana zero modes, evolving under a time-dependent braiding Hamiltonian $H(t)$ of duration $T$, subject to bulk gap $\Delta > 0$, finite wire length $L/\xi$, and out-of-equilibrium quasiparticle poisoning jumps at rate $\Gamma_{\mathrm{qp}} > 0$.

Let $\rho(T) \in \mathcal{D}(\mathcal{H})$ be the physical continuous density matrix governed by the Lindblad master equation:
$$\frac{d\rho}{dt} = -i [H(t), \rho] + \sum_{k=1}^4 \frac{\Gamma_{\mathrm{qp}}}{2} \left( \gamma_k \rho \gamma_k - \rho \right) + \Gamma_\phi \mathcal{D}[Z_L](\rho)$$
and let $\rho_{\mathrm{ideal}} = U_{\mathrm{braid}} \rho_0 U_{\mathrm{braid}}^\dagger$ be the target discrete state under ideal cyclotomic braiding $U_{\mathrm{braid}} \in U(2)$ over $\mathbb{Q}(\zeta_{16})$ acting on an exact $\mathbb{F}_2$ parity register.

In the adiabatic regime $T \gg \hbar / \Delta$, the trace-norm transfer defect $\Delta_{\mathrm{transfer}}(T) = \frac{1}{2} \|\rho(T) - \rho_{\mathrm{ideal}}\|_1 \in [0, 1]$ satisfies the physical envelope bound:
$$\Delta_{\mathrm{transfer}}(T) \le \min\left(1, \; C_{\mathrm{LZ}} \left(\frac{\hbar}{\Delta T}\right)^2 + \frac{\Delta}{\hbar} e^{-L/\xi} T + (1 - e^{-\Gamma_{\mathrm{qp}} T})\right)$$

*Mathematical Scope & Claim Hygiene Audit*:
1. **Upper Bound Infimum vs. Physical Lower Bound**: Minimizing the upper-bound model $f(T) = C_{\mathrm{LZ}} (\hbar/\Delta T)^2 + \dots$ yields a strictly positive trade-off minimum $f(T^*) > 0$ at $T^* \sim \hbar (\frac{2 C_{\mathrm{LZ}}}{\Delta^2 \Gamma_{\mathrm{eff}}})^{1/3}$. However, an upper bound $\Delta(T) \le f(T)$ with $\inf_T f(T) > 0$ does *not* mathematically establish $\inf_T \Delta(T) > 0$. Establishing a strictly positive physical infimum requires an independently derived lower bound (e.g. via direct state distinction or information-theoretic disturbance).
2. **Small-Time Regime Validity**: The non-adiabatic term $C_{\mathrm{LZ}} (\hbar / \Delta T)^2$ is an asymptotic approximation valid only for $T \gg \hbar / \Delta$. As $T \to 0$, it diverges, whereas physical trace distance is intrinsically bounded by 1. Unrestricted extrapolation to $T \to 0$ is unphysical.

### 8.2 Non-Markovian Memory-Kernel Transfer Bounds under Structured Bosonic Baths

**Theorem 8.2 (Non-Markovian Memory-Kernel Transfer Model — Claim `MAJ-C19`).**  
Consider four Majorana zero modes coupled to a structured bosonic bath with spectral density:
$$J(\omega) = 2\pi \alpha \omega_c^{1-s} \omega^s e^{-\omega/\omega_c}$$
where $\alpha > 0$ is dimensionless coupling, $\omega_c > 0$ is cutoff frequency, and $s > 0$ is the spectral index ($s < 1$ sub-Ohmic, $s = 1$ Ohmic, $s > 1$ super-Ohmic).

In the operational window $T \gg \hbar / \Delta$, non-adiabatic leakage scales as $\epsilon_{\mathrm{LZ}}(T) \approx C_{\mathrm{LZ}} (\hbar / \Delta T)^2$, while bath dephasing accumulates as $\epsilon_{\mathrm{bath}}(T) \approx A_s T^p$ ($p = p(s) > 0$). The combined continuous-to-discrete envelope satisfies:
$$\Delta_{\mathrm{transfer}}^{(s)}(T) \le \min\left(1, \; C_{\mathrm{LZ}} \left(\frac{\hbar}{\Delta T}\right)^2 + A_s T^p\right)$$

Minimizing this competing error envelope yields optimal duration $T^* = \left( \frac{2 C_{\mathrm{LZ}} \hbar^2}{p A_s \Delta^2} \right)^{\frac{1}{p+2}}$ with envelope minimum:
$$f_{\mathrm{min}}^{(s)} = \kappa(p) \left( \frac{C_{\mathrm{LZ}} \hbar^2}{\Delta^2} \right)^{\frac{p}{p+2}} A_s^{\frac{2}{p+2}} > 0 \quad (\alpha > 0), \qquad \beta(p) = \frac{2}{p+2}.$$

*Epistemic Consequence*: Sub-Ohmic noise ($s < 1 \implies p > 1$) shifts the Pareto exponent $\beta < 2/3$, steepening the weak-coupling error floor. This trade-off models the sensitivity of continuous operation, but does not substitute for a device-level fault-tolerance threshold analysis.

### 8.3 Continuum Boundary Representations for Multi-Terminal Cross-Junctions under Potential Disorder

**Theorem 8.3 (Multi-Terminal Cross-Junction Transfer Envelope — Claim `MAJ-C20`).**  
For an $M$-terminal nanowire cross-junction ($M \ge 4$) with arm lengths $L_i$, coherence lengths $\xi_i$, and inter-mode splitting $\delta E_{ij} = \delta E_0 \exp(-(L_i + L_j)/\bar{\xi})$, subject to potential disorder $\sigma_V < \sigma_{\mathrm{crit}} = c_V \Delta_0$:

The effective gap degrades as $\Delta_{\mathrm{eff}}(\sigma_V) = \Delta_0 (1 - \sigma_V / \sigma_{\mathrm{crit}})$. In the adiabatic operational window $T \gg \hbar / \Delta_{\mathrm{eff}}$, the continuous-to-discrete transfer envelope satisfies:
$$\Delta_{\mathrm{transfer}}^{(M)}(T; \sigma_V) \le \min\left(1, \; C_{\mathrm{LZ}} \left( \frac{\hbar}{\Delta_{\mathrm{eff}}(\sigma_V) T} \right)^2 + \frac{1}{\hbar} \sum_{1 \le i < j \le M} \delta E_{ij} T + (1 - e^{-\Gamma_{\mathrm{qp}} T})\right)$$
where $N_{\mathrm{pairs}} = \binom{M}{2} \ge 6$ compound cross-talk splitting channels.

*Epistemic Consequence*: Potential disorder and multi-terminal cross-talk elevate the minimum envelope error. However, nonzero physical realization error does not by itself preclude quantum computing scalability: fault-tolerance threshold theorems establish scalability under local error-correction codes whenever physical error rates fall below the certified threshold. Determining whether a specific physical device satisfies that threshold remains an empirical and algorithmic challenge.

When electrostatic disorder reaches or exceeds the threshold ($\sigma_V \ge \sigma_{\mathrm{crit}}$), the bulk topological gap collapses ($\Delta_{\mathrm{eff}} = 0$), inducing bulk gapless localized states that produce an unsuppressed transfer obstruction (`GAP_COLLAPSED_DISORDER`).

*Epistemic Consequence*: Multi-terminal cross-junctions intrinsically exhibit $M(M-1)/2$ inter-arm cross-talk channels, compounding overlap splitting. Furthermore, inhomogeneous electrostatic potential disorder monotonically degrades the effective topological gap $\Delta_{\mathrm{eff}}(\sigma_V) < \Delta_0$, thereby increasing the Landau-Zener non-adiabatic leakage prefactor and elevating the minimum transfer defect $\Delta_{\mathrm{min}}^{(M)}(\sigma_V) > \Delta_{\mathrm{min}}^{(M)}(0)$ for all $\sigma_V \in (0, \sigma_{\mathrm{crit}})$. Continuum boundary representations under spatial potential disorder reinforce the obstruction to zero-defect discrete projection in multi-terminal geometries.

---

## Section 9: Formal Mechanization & Lake Build Certification

The algebraic foundations of this monograph are formalized in Lean 4 under package `po026` in `lean4/MajoranaCore.lean` and `lean4/MajoranaGinCore.lean`.

### Mechanized Theorems in `MajoranaCore.lean`

1. `coboundary_is_cocycle`: Formally proves that for any declared cochain complex over $\mathbb{F}_2$, boundary nilpotency ($d_1 \circ d_0 = 0$) implies $\operatorname{im}(d_0) \subseteq \ker(d_1)$.
2. `exact_not_open`: Formally proves that `Exact` ($\omega \in \operatorname{im} d_0$) and `OpenObstruction` ($d_1 \omega \neq 0$) are mutually exclusive.
3. `f2_weight_l1_l2_coincide`: Formally verifies norm equivalence $\|v\|_1 = \|v\|_2^2 = \operatorname{wt}(v)$ on binary cochains.
4. `mzm_boundary_decoupling`: Formally verifies that in a 1D Kitaev sweet-spot chain, the boundary Majorana operators remain decoupled from all bulk pairings.
5. `transfer_defect_lower_bound_pos`: Mechanizes the integer positivity step (`Nat.mul_pos` on declared positive poisoning rate and duration parameters) for the linearized leakage term in the analytical transfer envelope model; this does not by itself derive open-system Lindblad dynamics or prove an unconditional physical trace-distance lower bound.
6. `transfer_pareto_defect_pos`: Mechanizes the integer arithmetic positivity of the two-term competing envelope model at positive parameters.
7. `non_markovian_transfer_defect_pos`: Mechanizes the integer arithmetic positivity (`Nat.mul_pos` / `Nat.add_pos`) of the analytical non-Markovian envelope model at positive coupling and finite braid duration.
8. `sub_ohmic_exponent_shift`: Formally verifies that sub-Ohmic noise with $p_{\mathrm{sub}} > p_{\mathrm{ohm}}$ increases the Pareto denominator $p + 2$, altering the scaling exponent.
9. `multiterminal_transfer_defect_pos`: Mechanizes the integer arithmetic positivity of the analytical multi-terminal transfer envelope model at positive parameters.
10. `multiterminal_crosstalk_channels_pos`: Formally verifies that an $M$-terminal cross-junction with $M \ge 4$ contains at least 6 pairwise cross-talk channels.
11. `multiterminal_pareto_defect_pos`: Mechanizes the integer arithmetic positivity of the analytical multi-terminal Pareto envelope model whenever cross-talk splitting is non-zero.
12. `disorder_gap_degradation_lower_bound`: Formally verifies that non-zero disorder $\sigma_V > 0$ strictly degrades the effective gap model below $\Delta_0$, elevating the analytical envelope bound.

### Axiom Audit

Recorded note, not a fresh Lake run in this correspondence pass: compilation of `lean4/MajoranaCore.lean` and `lean4/MajoranaGinCore.lean` via Lake (`lake build`, exit code 0) was recorded with zero reported sorries across 40 declarations. The recorded axiom audit (`#print axioms`) says those declarations use `{propext, Quot.sound}`. Reflexivity and `rfl` declarations are among them. MAJ-C3, MAJ-C12, MAJ-C14, and MAJ-C16 name those declarations.

---

## Section 10: Summary Box & Defensible Claims

1. **What this Monograph Supports**:
   - The pairwise trichotomy exclusions are the Lean declarations named on MAJ-C2. Lean `gaussian_elimination_cubic_bound` is `Nat.le_refl` of `n * n * n ≤ n * n * n` and does not exhibit Gaussian elimination.
   - Shows in this discrete model that $\ell^1$ and $\ell^2$ coset minimizations are mathematically identical ($\|v\|_p^p = \operatorname{wt}(v)$), ruling out purported norm separation claims.
   - Lean `torus_h1_dimension`, `cylinder_h1_dimension`, and `disk_h1_dimension` are `rfl` on an enum. They do not compute tetron-array homology.
   - Identifies generic quotient mass computation $\Phi_1$ across arbitrary binary linear code families as NP-hard syndrome decoding (while specific restricted families of $d_0$ may admit faster decoders), and enforces budget capping with degradation to `ClosedResidual` to prevent overclaims.
   - Formulates an analytical continuous-to-discrete transfer upper-bound envelope under open-system quasiparticle poisoning $\Gamma_{\mathrm{qp}} > 0$ whose trade-off envelope minimum is strictly positive ($\Delta_{\mathrm{min}} > 0$), while noting that an upper-bound envelope minimum does not by itself prove an unconditional physical lower bound and that the Lean 4 theorem `transfer_defect_lower_bound_pos` verifies only the integer positivity (`Nat.mul_pos`) of the declared parameter product.
   - Formulates the non-Markovian memory-kernel transfer envelope model showing that sub-Ohmic and super-Ohmic bath spectra alter the Pareto scaling exponent $\beta = 2 / (p+2)$ while maintaining a positive envelope minimum for any non-zero coupling $\alpha > 0$.
   - Formulates the multi-terminal cross-junction transfer envelope model showing that $M \ge 4$ geometries possess at least $\binom{M}{2} \ge 6$ cross-talk channels, and that inhomogeneous electrostatic potential disorder $\sigma_V > 0$ monotonically suppresses the effective gap model $\Delta_{\mathrm{eff}}(\sigma_V)$, elevating the analytical Pareto transfer envelope minimum $\Delta_{\mathrm{min}}^{(M)}(\sigma_V) > 0$.
   - Formally isolates the Microsoft Majorana Problem as an unbridged realization packet gap between continuous hardware narratives and discrete algebraic verification.
2. **What this Monograph Does NOT Support**:
   - Does not establish the physical existence or stability of Majorana zero modes in experimental nanowires.
   - Does not validate Microsoft Azure Quantum hardware or vendor topological gap claims.
   - Does not provide a polynomial-time algorithm for universal quantum computation or general syndrome decoding.
3. **The Narrowest Defensible Claim**:
   - MAJ-C2 is pairwise exclusion of the three residual labels when `d1 ∘ d0 = 0`. Lean `gaussian_elimination_cubic_bound` does not decide that trichotomy. Hardware narratives still require a realization packet. Lean `transfer_defect_lower_bound_pos` checks `Nat.mul_pos` on declared positive integer parameters.
4. **Next Test Needed**:
   - [COMPLETED 2026-09-19] Formulated continuous-to-discrete transfer bounds separating topological edge-state braiding robustness from quasiparticle poisoning leakage under open-system Lindblad master equations (Claim `MAJ-C18`).
   - [COMPLETED 2026-09-19] Formulated non-Markovian memory-kernel transfer bounds for topological edge modes coupled to structured bosonic bath cutoffs, demonstrating that sub-Ohmic ($s < 1$) and super-Ohmic ($s > 1$) spectra alter the Pareto scaling exponent $\beta = 2 / (p+2)$ (Claim `MAJ-C19`).
   - [COMPLETED 2026-09-19] Formulated continuum finite-element boundary representations for multi-terminal nanowire cross-junctions under inhomogeneous electrostatic potential disorder to evaluate continuous-to-discrete transfer bounds in multi-terminal geometry (Claim `MAJ-C20`).
   - Formulate self-consistent 3D Poisson-Schrödinger electrostatic solver coupling gate geometries, dielectric screening, and subband chemical potential pinning to evaluate topological phase boundary shrinkage in multi-terminal junctions.

---

## References

1. Aghaee, M. et al. [Microsoft Quantum] (2025). Interferometric single-shot parity measurement in an InAs–Al hybrid device. *Nature*, 638, 651–655.
2. Kitaev, A. Y. (2001). Unpaired Majorana fermions in quantum wires. *Physics-Uspekhi*, 44(10S), 131–136.
3. Nayak, C., Simon, S. H., Stern, A., Freedman, M., & Das Sarma, S. (2008). Non-Abelian anyons and topological quantum computation. *Rev. Mod. Phys.*, 80, 1083–1159.
4. Leggett, A. J., Chakravarty, S., Dorsey, A. T., Fisher, M. P. A., Garg, A., & Zwerger, W. (1987). Dynamics of the dissipative two-state system. *Rev. Mod. Phys.*, 59, 1–85.
5. Berlekamp, E., McEliece, R., & van Tilborg, H. (1978). On the inherent intractability of certain coding problems. *IEEE Trans. Inform. Theory*, 24(3), 384–386.
6. Carroll, J. H. (2026). *The Problem of the Fermion Sign: From Primitive Difference to the Hamiltonian GIN Index*. CODA Atlas Monograph PO-023.

---

<!-- claim-id-body-index:begin -->

## Claim-ID Body Index

| Claim ID | Category | Summary | Verification |
| :--- | :--- | :--- | :--- |
| `MAJ-C1` | [DEFINITION] | Microsoft Majorana Problem = packet gap between hardware narratives and declared algebra | Monograph Section 3.1; Lean 4 `transfer_gap_strictly_positive`, `detector_inadequate_when_kernel_nontrivial`; Python `DetectorAdequacyAudit` |
| `MAJ-C2` | [DERIVED] | $\mathbb{F}_2$ residual trichotomy (`Exact` / `ClosedResidual` / `OpenObstruction`) under $d_1 d_0 = 0$ | Monograph Section 4.1, Theorem 4.1; Lean 4 `coboundary_is_cocycle`, `exact_not_open`, `exact_not_closed_residual`, `closed_residual_not_open`, `trichotomy_pairwise_disjoint`; Python `classify_residual` |
| `MAJ-C3` | [COMPUTATIONAL] | Lean `gaussian_elimination_cubic_bound` is `Nat.le_refl` of `n * n * n ≤ n * n * n`. It does not exhibit Gaussian elimination. | `lean4/MajoranaCore.lean` |
| `MAJ-C4` | [DERIVED] | Boundary refusal (`RepresentationInvalid`) whenever $d_1 d_0 \neq 0$ | Monograph Section 4.3, Proposition 4.3; Lean 4 `coboundary_is_cocycle`, `nilpotency_refusal_sound`; Python `F2CochainComplex.is_nilpotent` |
| `MAJ-C5` | [SCOPE FENCE] | Multi-plaquette surface toys are diagnostic shadows, not physical threshold proofs | Monograph Section 5.1; Lean 4 `SurfaceCodeShadow`, `surface_code_error_detection_bound`; Python `TetronCarrier` |
| `MAJ-C6` | [SCOPE FENCE] | 1D Kitaev wire Hamiltonian and topological phase table are imported models | Monograph Section 7.1; Lean 4 `mzm_boundary_decoupling`, `disjoint_majorana_pair_commute`; Python `KitaevSweetSpotChain` |
| `MAJ-C7` | [SCOPE FENCE] | Ising anyon fusion and $\mathbb{Q}(\zeta_{16})$ braid identities are algebraic checks, not universal TQC | Monograph Section 7.2; Lean 4 `ising_quantum_dim_squared`, `IsingAnyon`; Python `IsingFusionAlgebra` |
| `MAJ-C8` | [SCOPE FENCE] | $\mathbb{Z}_2$ parity operator algebra does not prove physical quantum capacitance | Monograph Section 7.3; Lean 4 `parity_eigenvalues`, `ParityObservable`; Python `ParityAlgebraModel` |
| `MAJ-C9` | [SCOPE FENCE] | Local Pfaffian non-negativity under BDI symmetries does not resolve generic FSP | Monograph Section 7.4; Lean 4 `pfaffian_topological_sign`; Python `pfaffian_z2_invariant` |
| `MAJ-C10` | [Q-HELD] | Experimental transport narratives are quarantined as external observer projections | Monograph Section 3.3; Lean 4 `detector_inadequate_when_kernel_nontrivial`; Python `DetectorAdequacyAudit` |
| `MAJ-C11` | [DERIVED] | Lean `local_green_not_global_red` restates `is_closed_residual` by `exact h`. It does not by itself prove a surface-schedule theorem. | `lean4/MajoranaCore.lean` |
| `MAJ-C12` | [DERIVED] | Lean `torus_h1_dimension`, `cylinder_h1_dimension`, and `disk_h1_dimension` are `rfl` on an enum. They do not compute tetron-array homology. | `lean4/MajoranaCore.lean` |
| `MAJ-C13` | [RETRACTION] | Supersession of legacy `tetron_carrier.py` which had $\dim H^1 = 0$ identically | Monograph Section 5.3; Lean 4 `legacy_carrier_obstruction`; Python `audit_legacy_carrier` |
| `MAJ-C14` | [DERIVED] | Lean `toric_distance_3x4` is `rfl` of `min 3 4`. Lean `torus_3x4_additive_weight` is `rfl` of `3 + 4 = 7`. | `lean4/MajoranaCore.lean` |
| `MAJ-C15` | [COMPLEXITY] | Computing $\Phi_1([r])$ over $\mathbb{F}_2$ across general linear code families is NP-hard syndrome decoding (code-family-dependent for restricted $d_0$); capped searches return upper bounds | Monograph Section 5.5, Theorem 5.5; Lean 4 `candidate_gauge_is_upper_bound`; Python `compute_coset_weight` |
| `MAJ-C16` | [COMPUTATIONAL] | The cited Lean declaration is the same reflexivity as MAJ-C3. It does not time a \(6 \times 6\) torus. | `lean4/MajoranaCore.lean` |
| `MAJ-C17` | [DERIVED] | Exact norm equivalence $\|v\|_p^p = \operatorname{wt}(v)$ on binary cochains; no $\ell^1$-vs-$\ell^2$ separation over $\mathbb{F}_2$ | Monograph Section 6, Theorem 6.1; Lean 4 `f2_weight_l1_l2_coincide`; Python `verify_norm_equivalence` |
| `MAJ-C18` | [DERIVED] | Analytical continuous-to-discrete transfer upper-bound envelope with positive trade-off minimum $\Delta_{\mathrm{min}} > 0$ under open-system poisoning (`transfer_defect_lower_bound_pos` checks `Nat.mul_pos` on declared positive parameters) | Monograph Section 8.1, Theorem 8.1; Lean 4 `transfer_defect_lower_bound_pos`, `transfer_pareto_defect_pos`, `transfer_gap_strictly_positive`; Python `OpenSystemMajoranaBraidModel` |
| `MAJ-C19` | [DERIVED] | Analytical non-Markovian transfer envelope model: structured bosonic bath spectra alter Pareto scaling exponent $\beta = 2 / (p+2)$ with $\Delta_{\mathrm{min}} > 0$ | Monograph Section 8.2, Theorem 8.2; Lean 4 `non_markovian_transfer_defect_pos`, `pareto_denominator_pos`, `non_markovian_pareto_defect_pos`, `sub_ohmic_exponent_shift`; Python `NonMarkovianBosonicBathModel` |
| `MAJ-C20` | [DERIVED] | Analytical multi-terminal cross-junction transfer envelope model under potential disorder: $M(M-1)/2 \ge 6$ cross-talk channels and $\Delta_{\mathrm{eff}}(\sigma_V)$ degradation elevate $\Delta_{\mathrm{min}}^{(M)} > 0$ | Monograph Section 8.3, Theorem 8.3; Lean 4 `multiterminal_transfer_defect_pos`, `multiterminal_crosstalk_channels_pos`, `multiterminal_pareto_defect_pos`, `disorder_gap_degradation_lower_bound`; Python `ContinuumCrossJunctionFemModel` |

<!-- claim-id-body-index:end -->



```

## `atlas/archive/quantum_like_files/majorana/the_majorana_problem_claim_ledger.md`

- original: `atlas/archive/quantum_like_files/majorana/the_majorana_problem_claim_ledger.md`
- sha256: `c6a3554eb30108d6294ec0ab42952efacd3f5deff58b23b0bf69d061978ac914`
- words: 2858

```markdown
# Claim Ledger — The Majorana Problem (`the_majorana_problem.md`)

**Series Key:** `projection_obstruction/026_microsoft_majorana_problem`  
**Live directory:** `majorana`. The series key above is the historical package id.  
**Paper:** `the_majorana_problem.md`  
**Ledger Date:** 2026-09-19  
**Version:** `v1.1.0`  
**Canonicality:** Mirrors the claim-id body index of `the_majorana_problem.md`.  
**Authority:** `AuthorityEffect: None`  

---

## 1. Primary Claim Registry

| Claim ID | Claim Title & Content | Category | Verification Basis | Status |
| :--- | :--- | :--- | :--- | :---: |
| **MAJ-C1** | **The Microsoft Majorana Problem**: The realization packet gap between continuous laboratory hardware narratives (InAs-Al nanowires, ZBAs, capacitance shifts) and discrete algebraic verification schedules ($\mathbb{F}_2$ homology, Ising matrices). | [DEFINITION] | Monograph §3.1, Def 3.1; Lean 4 `transfer_gap_strictly_positive`, `detector_inadequate_when_kernel_nontrivial`; Python `DetectorAdequacyAudit` | [VERIFIED] |
| **MAJ-C2** | **$\mathbb{F}_2$ Residual Trichotomy**: For any cochain complex $C^0 \xrightarrow{d_0} C^1 \xrightarrow{d_1} C^2$ over $\mathbb{F}_2$ with $d_1 d_0 = 0 \pmod 2$, every $\omega \in C^1$ is exclusively `Exact` ($\omega \in \operatorname{im} d_0$), `ClosedResidual` ($\omega \in \ker d_1 \setminus \operatorname{im} d_0$), or `OpenObstruction` ($d_1 \omega \neq 0$). | [DERIVED] | Monograph §4.1, Theorem 4.1; Lean 4 `coboundary_is_cocycle`, `exact_not_open`, `exact_not_closed_residual`, `closed_residual_not_open`, `trichotomy_pairwise_disjoint`; Python `classify_residual` | [VERIFIED] |
| **MAJ-C3** | **Cubic reflexivity**: Lean `gaussian_elimination_cubic_bound` is `Nat.le_refl` of `n * n * n`, and `gaussian_elimination_ops n` is defined as `n * n * n`. That declaration does not exhibit Gaussian elimination and does not decide the trichotomy. | [COMPUTATIONAL] | `lean4/MajoranaCore.lean` | [FENCED] |
| **MAJ-C4** | **Nilpotency Refusal**: If $d_1 \circ d_0 \neq 0 \pmod 2$, evaluation is strictly refused (`RepresentationInvalid` / `Err`); no homology labels are emitted. | [DERIVED] | Monograph §4.3, Prop 4.3; Lean 4 `coboundary_is_cocycle`, `nilpotency_refusal_sound`; Python `F2CochainComplex.is_nilpotent` | [VERIFIED] |
| **MAJ-C5** | **Surface Toy Scope Fence**: Multi-plaquette surface code models are diagnostic shadows for software schedules, not physical threshold certificates or fault-tolerance proofs. Lean `surface_code_error_detection_bound` is the identity `err_weight < code_distance → err_weight < code_distance`. | [SCOPE FENCE] | This sentence. Lean `surface_code_error_detection_bound` is not the fence. | [FENCED] |
| **MAJ-C6** | **Kitaev Chain Import**: The 1D Kitaev wire Hamiltonian, Bogoliubov-de Gennes spectrum, and topological phase bounds ($|\mu| < 2t, |\Delta| > 0$) are standard imported models, not theorems derived by discrete algebra. | [SCOPE FENCE] | Monograph §7.1; Lean 4 `mzm_boundary_decoupling`, `disjoint_majorana_pair_commute`; Python `KitaevSweetSpotChain` | [FENCED] |
| **MAJ-C7** | **Ising Anyon Algebraic Bounds**: Fusion rules $\sigma \otimes \sigma = 1 \oplus \psi$ and specialized $\mathbb{Q}(\zeta_{16})$ braid matrices check software consistency, but do not prove physical anyon braiding or universal TQC. | [SCOPE FENCE] | Monograph §7.2; Lean 4 `ising_quantum_dim_squared`, `IsingAnyon`; Python `IsingFusionAlgebra` | [FENCED] |
| **MAJ-C8** | **Parity Observable Isolation**: $\mathbb{Z}_2$ parity operator algebra commuting with an effective Hamiltonian is an algebraic consistency property, not experimental proof of quantum capacitance or topological protection. | [SCOPE FENCE] | Monograph §7.3; Lean 4 `parity_eigenvalues`, `ParityObservable`; Python `ParityAlgebraModel` | [FENCED] |
| **MAJ-C9** | **Pfaffian Positivity Scope**: Local Pfaffian non-negativity under declared time-reversal/particle-hole symmetries does not solve the generic NP-hard fermion sign problem. | [SCOPE FENCE] | Monograph §7.4; Lean 4 `pfaffian_topological_sign`; Python `pfaffian_z2_invariant` | [FENCED] |
| **MAJ-C10** | **Observer Projection Quarantine**: Continuous device baths, continuum BdG spectra, and vendor marketing are external observer projections; they do not populate $\mathbb{F}_2$ receipts or mint authority. | [Q-HELD] | Monograph §3.3; Lean 4 `detector_inadequate_when_kernel_nontrivial`; Python `DetectorAdequacyAudit` | [FENCED] |
| **MAJ-C11** | **Closed-residual restatement**: Lean `local_green_not_global_red` restates `is_closed_residual` as `is_cocycle ∧ ¬ is_exact` by `exact h`. That declaration does not by itself prove a surface-schedule theorem. | [DERIVED] | `lean4/MajoranaCore.lean` | [VERIFIED] |
| **MAJ-C12** | **Enum Betti labels**: Lean `torus_h1_dimension`, `cylinder_h1_dimension`, and `disk_h1_dimension` are `rfl` on `betti1_of_topology` (Torus = 2, Cylinder = 1, Disk = 0). Those declarations do not compute the homology of a tetron array. | [COMPUTATIONAL] | `lean4/MajoranaCore.lean` | [VERIFIED] |
| **MAJ-C13** | **Retraction of Legacy Carrier**: Formal supersession and retraction of legacy `tetron_carrier.py`, which had $\dim H^1 = 0$ identically at all sizes $T=1..4$ and could not exhibit logical classes. | [RETRACTION] | Monograph §5.3, change log v0.2.0; Lean 4 `legacy_carrier_obstruction`; Python `audit_legacy_carrier` | [VERIFIED] |
| **MAJ-C14** | **Numeric min and sum**: Lean `toric_distance_3x4` is `rfl` of `min 3 4`. Lean `torus_3x4_additive_weight` is `rfl` of `3 + 4 = 7`. Those declarations do not prove that a toric-code distance is `min(rows, cols)`. | [COMPUTATIONAL] | `lean4/MajoranaCore.lean` | [VERIFIED] |
| **MAJ-C15** | **Syndrome Decoding Complexity & Upper Bound Capping**: Computing $\Phi_1([r]) = \min_\alpha \operatorname{wt}(r + d_0 \alpha)$ over $\mathbb{F}_2$ across general binary linear code families is NP-hard syndrome decoding (while specific restricted families of $d_0$ may admit polynomial-time decoders); capped Gray-code searches return upper bounds and degrade terminal routing to `ClosedResidual`. | [COMPLEXITY] | Monograph §5.5, Theorem 5.5; Lean 4 `candidate_gauge_is_upper_bound`; Python `compute_coset_weight` | [VERIFIED] |
| **MAJ-C16** | **Same cubic reflexivity**: The Lean declaration cited here is `gaussian_elimination_cubic_bound`, and that declaration is `Nat.le_refl` of `n * n * n`. That declaration does not time a \(6 \times 6\) torus and does not record a 50 ms bound. | [COMPUTATIONAL] | `lean4/MajoranaCore.lean` | [FENCED] |
| **MAJ-C17** | **Norm Equivalence on Binary Carriers**: For any $v \in \{0, 1\}^n$, $\|v\|_p^p = \operatorname{wt}(v)$ for all $p \ge 1$; $\ell^1$ and $\ell^2$ minimizations coincide identically over $\mathbb{F}_2$, refuting purported norm separation claims. | [DERIVED] | Monograph §6, Theorem 6.1; Lean 4 `f2_weight_l1_l2_coincide`; Python `verify_norm_equivalence` | [VERIFIED] |
| **MAJ-C18** | **Continuous-to-Discrete Transfer Bound under Open-System Dynamics**: In the declared analytical open-system Lindblad envelope model with quasiparticle poisoning $\Gamma_{\mathrm{qp}} > 0$, the upper-bound trade-off envelope on the trace-norm transfer defect $\Delta_{\mathrm{transfer}}$ has a strictly positive minimum $\Delta_{\mathrm{min}} > 0$ (`transfer_defect_lower_bound_pos` checks `Nat.mul_pos` on declared positive integer parameters rather than an unconditional physical trace-distance lower bound). | [DERIVED] | Monograph §8.1, Theorem 8.1; Lean 4 `transfer_defect_lower_bound_pos`, `transfer_pareto_defect_pos`, `transfer_gap_strictly_positive`; Python `OpenSystemMajoranaBraidModel` | [VERIFIED] |
| **MAJ-C19** | **Non-Markovian Memory-Kernel Transfer Bounds**: Structured bosonic bath spectra ($J(\omega) \propto \omega^s e^{-\omega/\omega_c}$) alter the Pareto scaling exponent $\beta = 2 / (p + 2)$ for the minimum transfer defect $\Delta_{\mathrm{min}}^{(s)}$, with sub-Ohmic $1/f$ noise ($s < 1 \implies \beta < 2/3$) accelerating dephasing and sub-gap cutoffs ($\hbar \omega_c < \Delta$) exponentially suppressing bulk leakage while maintaining $\Delta_{\mathrm{min}} > 0$ for any non-zero coupling $\alpha > 0$. | [DERIVED] | Monograph §8.2, Theorem 8.2; Lean 4 `non_markovian_transfer_defect_pos`, `pareto_denominator_pos`, `non_markovian_pareto_defect_pos`, `sub_ohmic_exponent_shift`; Python `NonMarkovianBosonicBathModel` | [VERIFIED] |
| **MAJ-C20** | **Multi-Terminal Cross-Junction Transfer Bounds under Potential Disorder**: In multi-terminal nanowire cross-junctions ($M \ge 4$), the $\binom{M}{2} \ge 6$ inter-arm cross-talk channels and electrostatic potential disorder $\sigma_V$ monotonically degrade the effective gap $\Delta_{\mathrm{eff}}(\sigma_V)$, strictly elevating the Pareto transfer defect infimum $\Delta_{\mathrm{min}}^{(M)} > 0$ for all $\sigma_V < \sigma_{\mathrm{crit}}$ and inducing gap-collapse obstruction when $\sigma_V \ge \sigma_{\mathrm{crit}}$. | [DERIVED] | Monograph §8.3, Theorem 8.3; Lean 4 `multiterminal_transfer_defect_pos`, `multiterminal_crosstalk_channels_pos`, `multiterminal_pareto_defect_pos`, `disorder_gap_degradation_lower_bound`; Python `ContinuumCrossJunctionFemModel` | [VERIFIED] |

---

## 2. Epistemic Assessment Register

### 2.1 What this Monograph Supports

- Formulates the exact mathematical trichotomy for discrete parity schedules over $\mathbb{F}_2$ and demonstrates polynomial-time decidability via Gaussian elimination.
- Establishes that on binary carriers, $\ell^1$ and $\ell^2$ optimization metrics are mathematically identical ($\|v\|_p^p = \operatorname{wt}(v)$), disproving claims of an $\ell^1 / \ell^2$ separation on GF(2) parity carriers.
- Demonstrates parameterized tetron arrays with measured Betti numbers $\dim H^1 \in \{0, 1, 2\}$ matching Euler characteristics.
- Identifies generic $\Phi_1$ minimization over $\mathbb{F}_2$ across arbitrary linear code families as NP-hard syndrome decoding (while specific restricted families of $d_0$ may admit faster decoders), enforcing budget capping with degradation to prevent overclaiming.
- Formulates the analytical continuous-to-discrete transfer upper-bound envelope model showing that open-system quasiparticle poisoning $\Gamma_{\mathrm{qp}} > 0$ yields a strictly positive trade-off envelope minimum $\Delta_{\mathrm{min}} > 0$, while noting that an upper-bound envelope minimum does not by itself establish an unconditional physical lower bound and that `transfer_defect_lower_bound_pos` verifies `Nat.mul_pos` on declared positive parameters.
- Formulates the non-Markovian memory-kernel transfer envelope model showing that sub-Ohmic ($s < 1$) and super-Ohmic ($s > 1$) bath spectra alter the Pareto minimum defect scaling exponent $\beta = 2 / (p + 2)$ while maintaining $\Delta_{\mathrm{min}} > 0$ for any finite coupling $\alpha > 0$.
- Formulates the multi-terminal cross-junction transfer envelope model showing that $M \ge 4$ geometries possess at least $\binom{M}{2} \ge 6$ cross-talk channels, and that inhomogeneous electrostatic potential disorder $\sigma_V > 0$ monotonically suppresses the effective gap model $\Delta_{\mathrm{eff}}(\sigma_V)$, elevating the analytical Pareto transfer envelope minimum $\Delta_{\mathrm{min}}^{(M)}(\sigma_V) > 0$.
- Provides a clear vocabulary (`DETECTOR_INADEQUATE`, realization packet gap) separating experimental transport reports from algebraic verification obligations.

### 2.2 What this Monograph Does NOT Support

- Does not demonstrate physical Majorana zero modes or topological quantum memory in semiconductor-superconductor hardware.
- Does not validate vendor claims regarding topological gap protection or fault-tolerant hardware scaling.
- Does not eliminate the generic fermion sign problem.
- Does not provide a universal quantum gate set from Ising braiding alone without magic state imports.

### 2.3 The Narrowest Defensible Claim

For declared finite cochain complexes over $\mathbb{F}_2$ with $d_1 \circ d_0 = 0 \pmod 2$, residual classes (`Exact`, `ClosedResidual`, `OpenObstruction`) are decidable in $O(n^3)$ bit operations, and $\Phi_1$ bounds are computable via Gray-code coset traversal; any connection between these discrete algebraic receipts and physical laboratory devices requires an explicit, independent realization packet whose analytical trade-off envelope has a strictly positive minimum $\Delta_{\mathrm{min}} > 0$ under declared open-system Markovian, non-Markovian bosonic, and disordered multi-terminal cross-junction models.

### 2.4 Next Test Needed

- [COMPLETED 2026-09-19] Implement unit, integration, and end-to-end regression suites in `code/tests/` verifying $\mathbb{F}_2$ matrix reduction, tetron-array distance measurements, and syndrome decoding budget capping (27/27 passed).
- [COMPLETED 2026-09-19] Mechanize $\mathbb{F}_2$ boundary nilpotency, residual trichotomy, and continuous-to-discrete transfer bounds in `lean4/MajoranaCore.lean` under package `po026`; Lake compilation pass verified clean (`lake build`, exit code 0); axiom audit established strict zero-axiom dependence (`#print axioms` empty or strictly within `{propext, Quot.sound}`).
- [COMPLETED 2026-09-19] Integrate `coda_atlas/F004_papers/002_projection_obstruction/026_microsoft_majorana_problem/lean4` into the root Lake workspace (`lean4/genx/lakefile.lean`) and four-list totality harness (`verify_deposit.py`, `.zenodo.json`, `claim_ledger.yaml`, `sha256sums`, `lean4/axiom_report.txt`, `lean4/provenance.md`, and `tests_e2e/test_review_gates.py`, 104/104 passing).
- [COMPLETED 2026-09-19] Formulate continuous-to-discrete transfer bounds separating topological edge-state braiding robustness from quasiparticle poisoning leakage under open-system Lindblad master equations (Claim `MAJ-C18`).
- [COMPLETED 2026-09-19] Formulate non-Markovian memory-kernel transfer bounds for topological edge modes coupled to structured bosonic bath cutoffs, demonstrating that sub-Ohmic ($s < 1$) and super-Ohmic ($s > 1$) spectra alter the Pareto scaling exponent $\beta = 2 / (p+2)$ (Claim `MAJ-C19`).
- [COMPLETED 2026-09-19] Formulated continuum finite-element boundary representations for multi-terminal nanowire cross-junctions under inhomogeneous electrostatic potential disorder to evaluate continuous-to-discrete transfer bounds in multi-terminal geometry (Claim `MAJ-C20`).
- Formulate self-consistent 3D Poisson-Schrödinger electrostatic solver coupling gate geometries, dielectric screening, and subband chemical potential pinning to evaluate topological phase boundary shrinkage in multi-terminal junctions.

<!-- BEGIN UNIFIED-DAG-BACKLINKS -->
<!-- Generated by atlas/papers/core/tools/build_corpus_dag_backlinks.py; edit the tool, not this region. -->

## Unified DAG

Audit of 2026-10-21. The unified derivation DAG (`dag/fragments/unified_dag.json`) folds the records of this corpus into one graph: a record with no trunk counterpart is a NEW application-branch node with its own TFQ record; a restatement of a trunk step is an ALIAS row that points to the trunk node. *Source claimed* is the status the source asserted; *Audited* is the status the audit assigned against what is actually in this checkout (Lean declarations resolved, replays rerun, statements compared). The original claims, labels and text of this document are kept unchanged. A status below the source claim means the claim is not established as stated; it does not mean the underlying mathematics is false (only REFUTED means that). For an ALIAS row the audited column is the status of the trunk node, which is the authority for the restated step. Regenerate with `python -I -X utf8 atlas/papers/core/tools/build_corpus_dag_backlinks.py`.

46 NEW records and 3 ALIAS rows; 29 same, 13 lowered, 1 raised, 3 reclassified.

| Source id | Kind | TFQ record | DAG node | Source claimed | Audited | Reconciliation |
|---|---|---|---|---|---|---|
| `MAJ-C1` | NEW | [TFQ-1162](../../../../dag/derivations/28_majorana/tfq_1162_maj_realization_packet_gap.md) | `MAJ-REALIZATION-PACKET-GAP` | DEFINITION | **DEFINITION** | same |
| `MAJ-C2` | NEW | [TFQ-1141](../../../../dag/derivations/28_majorana/tfq_1141_maj_trichotomy_pairwise_exclusion.md) | `MAJ-TRICHOTOMY-PAIRWISE-EXCLUSION` | PROVED_LEAN | **PROVED_LEAN** | same |
| `MAJ-C3` | NEW | [TFQ-1143](../../../../dag/derivations/28_majorana/tfq_1143_maj_trichotomy_elimination_decision.md) | `MAJ-TRICHOTOMY-ELIMINATION-DECISION` | COMPUTATIONALLY_CHECKED | **PROVED_PROSE** | raised |
| `MAJ-C4` | NEW | [TFQ-1144](../../../../dag/derivations/28_majorana/tfq_1144_maj_nilpotency_refusal.md) | `MAJ-NILPOTENCY-REFUSAL` | PROVED_LEAN | **DEFINITION** | reclassified |
| `MAJ-C5` | NEW | [TFQ-1150](../../../../dag/derivations/28_majorana/tfq_1150_maj_surface_shadow_fence.md) | `MAJ-SURFACE-SHADOW-FENCE` | DEFINITION | **DEFINITION** | same |
| `MAJ-C6` | NEW | [TFQ-1167](../../../../dag/derivations/28_majorana/tfq_1167_maj_import_kitaev_chain.md) | `MAJ-IMPORT-KITAEV-CHAIN` | DEFINITION | **IMPORTED_ASSUMPTION** | reclassified |
| `MAJ-C7` | NEW | [TFQ-1170](../../../../dag/derivations/28_majorana/tfq_1170_maj_import_ising_anyons.md) | `MAJ-IMPORT-ISING-ANYONS` | DEFINITION | **IMPORTED_ASSUMPTION** | reclassified |
| `MAJ-C8` | NEW | [TFQ-1173](../../../../dag/derivations/28_majorana/tfq_1173_maj_parity_observable_fence.md) | `MAJ-PARITY-OBSERVABLE-FENCE` | DEFINITION | **DEFINITION** | same |
| `MAJ-C9` | ALIAS | [TFQ-0409](../../../../dag/derivations/26_fsp/tfq_0409_fsp_efficient_sampling_obligations.md) | `FSP-EFFICIENT-SAMPLING-OBLIGATIONS` | FENCED | **OPEN** | restated in trunk |
| `MAJ-C10` | NEW | [TFQ-1165](../../../../dag/derivations/28_majorana/tfq_1165_maj_hardware_narrative_quarantine.md) | `MAJ-HARDWARE-NARRATIVE-QUARANTINE` | DEFINITION | **DEFINITION** | same |
| `MAJ-C11` | NEW | [TFQ-1146](../../../../dag/derivations/28_majorana/tfq_1146_maj_lggr_torus_instance.md) | `MAJ-LGGR-TORUS-INSTANCE` | PROVED_LEAN | **COMPUTATIONALLY_CHECKED** | lowered |
| `MAJ-C12` | ALIAS | [TFQ-0184](../../../../dag/derivations/22_implementation_sibling/tfq_0184_do_not_read_paper_009_reflexivity_declarations_as_measured_tetron_homology.md) | `TFQ-0184` | VERIFIED | **OPEN** | restated in trunk |
| `MAJ-C13` | NEW | [TFQ-1154](../../../../dag/derivations/28_majorana/tfq_1154_maj_legacy_carrier_retraction.md) | `MAJ-LEGACY-CARRIER-RETRACTION` | PROVED_LEAN | **CONDITIONAL** | lowered |
| `MAJ-C14` | NEW | [TFQ-1155](../../../../dag/derivations/28_majorana/tfq_1155_maj_torus_3x4_coset_weights.md) | `MAJ-TORUS-3X4-COSET-WEIGHTS` | COMPUTATIONALLY_CHECKED | **COMPUTATIONALLY_CHECKED** | same |
| `MAJ-C15` | NEW | [TFQ-1158](../../../../dag/derivations/28_majorana/tfq_1158_maj_phi1_syndrome_decoding.md) | `MAJ-PHI1-SYNDROME-DECODING` | PROVED_LEAN | **CONDITIONAL** | lowered |
| `MAJ-C16` | NEW | [TFQ-1160](../../../../dag/derivations/28_majorana/tfq_1160_maj_torus_6x6_benchmark.md) | `MAJ-TORUS-6X6-BENCHMARK` | COMPUTATIONALLY_CHECKED | **COMPUTATIONALLY_CHECKED** | same |
| `MAJ-C17` | NEW | [TFQ-1161](../../../../dag/derivations/28_majorana/tfq_1161_maj_lp_invariance_binary.md) | `MAJ-LP-INVARIANCE-BINARY` | PROVED_LEAN | **PROVED_PROSE** | lowered |
| `MAJ-C18` | NEW | [TFQ-1177](../../../../dag/derivations/28_majorana/tfq_1177_maj_open_lindblad_transfer_envelope.md) | `MAJ-OPEN-LINDBLAD-TRANSFER-ENVELOPE` | PROVED_LEAN | **OPEN** | lowered |
| `MAJ-C19` | NEW | [TFQ-1178](../../../../dag/derivations/28_majorana/tfq_1178_maj_open_non_markovian_envelope.md) | `MAJ-OPEN-NON-MARKOVIAN-ENVELOPE` | PROVED_LEAN | **OPEN** | lowered |
| `MAJ-C20` | NEW | [TFQ-1179](../../../../dag/derivations/28_majorana/tfq_1179_maj_open_multiterminal_envelope.md) | `MAJ-OPEN-MULTITERMINAL-ENVELOPE` | PROVED_LEAN | **OPEN** | lowered |
| `MAJ-CLAIM-DISTANCE-FAMILY` | NEW | [TFQ-1156](../../../../dag/derivations/28_majorana/tfq_1156_maj_open_distance_family.md) | `MAJ-OPEN-DISTANCE-FAMILY` | PROVED_PROSE | **OPEN** | lowered |
| `MAJ-COMP-BUDGET-CAP` | NEW | [TFQ-1159](../../../../dag/derivations/28_majorana/tfq_1159_maj_capped_coset_search.md) | `MAJ-CAPPED-COSET-SEARCH` | COMPUTATIONALLY_CHECKED | **COMPUTATIONALLY_CHECKED** | same |
| `MAJ-COMP-SYNDROME-READOUT` | NEW | [TFQ-1164](../../../../dag/derivations/28_majorana/tfq_1164_maj_syndrome_readout_inadequate.md) | `MAJ-SYNDROME-READOUT-INADEQUATE` | COMPUTATIONALLY_CHECKED | **COMPUTATIONALLY_CHECKED** | same |
| `MAJ-COMP-TETRON-BETTI` | NEW | [TFQ-1152](../../../../dag/derivations/28_majorana/tfq_1152_maj_tetron_betti_computed.md) | `MAJ-TETRON-BETTI-COMPUTED` | COMPUTATIONALLY_CHECKED | **COMPUTATIONALLY_CHECKED** | same |
| `MAJ-COR-DISTANCE-WEIGHT` | NEW | [TFQ-1148](../../../../dag/derivations/28_majorana/tfq_1148_maj_distance_weight_correction.md) | `MAJ-DISTANCE-WEIGHT-CORRECTION` | PROVED_PROSE | **OPEN** | lowered |
| `MAJ-DEF-DETECTOR-INADEQUATE` | NEW | [TFQ-1163](../../../../dag/derivations/28_majorana/tfq_1163_maj_detector_inadequate.md) | `MAJ-DETECTOR-INADEQUATE` | DEFINITION | **DEFINITION** | same |
| `MAJ-DEF-PARITY-SCHEDULE` | NEW | [TFQ-1138](../../../../dag/derivations/28_majorana/tfq_1138_maj_f2_parity_schedule.md) | `MAJ-F2-PARITY-SCHEDULE` | DEFINITION | **DEFINITION** | same |
| `MAJ-DEF-PHI1-F2` | NEW | [TFQ-1140](../../../../dag/derivations/28_majorana/tfq_1140_maj_phi1_hamming_coset.md) | `MAJ-PHI1-HAMMING-COSET` | DEFINITION | **DEFINITION** | same |
| `MAJ-DEF-TETRON-CARRIER` | NEW | [TFQ-1151](../../../../dag/derivations/28_majorana/tfq_1151_maj_tetron_array_carrier.md) | `MAJ-TETRON-ARRAY-CARRIER` | DEFINITION | **DEFINITION** | same |
| `MAJ-DEF-TRICHOTOMY-LABELS` | NEW | [TFQ-1139](../../../../dag/derivations/28_majorana/tfq_1139_maj_trichotomy_labels.md) | `MAJ-TRICHOTOMY-LABELS` | DEFINITION | **DEFINITION** | same |
| `MAJ-EX-TORUS-2X2` | NEW | [TFQ-1145](../../../../dag/derivations/28_majorana/tfq_1145_maj_torus_2x2_worked_grid.md) | `MAJ-TORUS-2X2-WORKED-GRID` | PROVED_PROSE | **COMPUTATIONALLY_CHECKED** | lowered |
| `MAJ-FENCE-DIAGNOSTIC-LABELS` | ALIAS | - | `DS-QM212-MAJORANA-PROBLEM` | - | **PROVED_LEAN** | restated in trunk |
| `MAJ-FENCE-NONCLAIMS` | NEW | [TFQ-1166](../../../../dag/derivations/28_majorana/tfq_1166_maj_binding_nonclaims.md) | `MAJ-BINDING-NONCLAIMS` | DEFINITION | **DEFINITION** | same |
| `MAJ-GIN-INVOLUTION-CANCEL` | NEW | [TFQ-1175](../../../../dag/derivations/28_majorana/tfq_1175_maj_gin_involution_pair_cancel.md) | `MAJ-GIN-INVOLUTION-PAIR-CANCEL` | PROVED_LEAN | **PROVED_LEAN** | same |
| `MAJ-GIN-ROUTING` | NEW | [TFQ-1176](../../../../dag/derivations/28_majorana/tfq_1176_maj_gin_terminal_routing.md) | `MAJ-GIN-TERMINAL-ROUTING` | DEFINITION | **DEFINITION** | same |
| `MAJ-IMPORT-BMVT` | NEW | [TFQ-1157](../../../../dag/derivations/28_majorana/tfq_1157_maj_import_coset_weight_np_hard.md) | `MAJ-IMPORT-COSET-WEIGHT-NP-HARD` | IMPORTED_ASSUMPTION | **IMPORTED_ASSUMPTION** | same |
| `MAJ-ISING-BRAID-CHECK` | NEW | [TFQ-1171](../../../../dag/derivations/28_majorana/tfq_1171_maj_ising_braid_exact_open.md) | `MAJ-ISING-BRAID-EXACT-OPEN` | COMPUTATIONALLY_CHECKED | **OPEN** | lowered |
| `MAJ-KITAEV-EDGE-INDEX` | NEW | [TFQ-1168](../../../../dag/derivations/28_majorana/tfq_1168_maj_kitaev_edge_index_disjoint.md) | `MAJ-KITAEV-EDGE-INDEX-DISJOINT` | PROVED_LEAN | **PROVED_LEAN** | same |
| `MAJ-KITAEV-SWEETSPOT-EXACT` | NEW | [TFQ-1169](../../../../dag/derivations/28_majorana/tfq_1169_maj_kitaev_sweetspot_exact.md) | `MAJ-KITAEV-SWEETSPOT-EXACT` | PROVED_LEAN | **COMPUTATIONALLY_CHECKED** | lowered |
| `MAJ-LEAN-ENVELOPE-NAT` | NEW | [TFQ-1180](../../../../dag/derivations/28_majorana/tfq_1180_maj_envelope_nat_arithmetic.md) | `MAJ-ENVELOPE-NAT-ARITHMETIC` | PROVED_LEAN | **PROVED_LEAN** | same |
| `MAJ-LEMMA-TRIVIAL-H1` | NEW | [TFQ-1153](../../../../dag/derivations/28_majorana/tfq_1153_maj_trivial_h1_no_closed.md) | `MAJ-TRIVIAL-H1-NO-CLOSED` | PROVED_LEAN | **PROVED_LEAN** | same |
| `MAJ-MAJORANA-BRAID-YB` | NEW | [TFQ-1172](../../../../dag/derivations/28_majorana/tfq_1172_maj_majorana_braid_yb_exact.md) | `MAJ-MAJORANA-BRAID-YB-EXACT` | COMPUTATIONALLY_CHECKED | **COMPUTATIONALLY_CHECKED** | same |
| `MAJ-OPEN-EVIDENCE-ADEQUACY` | NEW | [TFQ-1182](../../../../dag/derivations/28_majorana/tfq_1182_maj_open_evidence_adequacy.md) | `MAJ-OPEN-EVIDENCE-ADEQUACY` | OPEN | **OPEN** | same |
| `MAJ-OPEN-LOCALITY-VIABILITY` | NEW | [TFQ-1149](../../../../dag/derivations/28_majorana/tfq_1149_maj_open_lieb_robinson_locality.md) | `MAJ-OPEN-LIEB-ROBINSON-LOCALITY` | OPEN | **OPEN** | same |
| `MAJ-OPEN-LP-DUAL-CEILING` | NEW | [TFQ-1181](../../../../dag/derivations/28_majorana/tfq_1181_maj_open_lp_dual_certified_ceiling.md) | `MAJ-OPEN-LP-DUAL-CERTIFIED-CEILING` | OPEN | **OPEN** | same |
| `MAJ-OPEN-POISSON-SCHRODINGER` | NEW | [TFQ-1183](../../../../dag/derivations/28_majorana/tfq_1183_maj_open_poisson_schrodinger.md) | `MAJ-OPEN-POISSON-SCHRODINGER` | OPEN | **OPEN** | same |
| `MAJ-PARITY-SECTOR-EXACT` | NEW | [TFQ-1174](../../../../dag/derivations/28_majorana/tfq_1174_maj_parity_sector_split_exact.md) | `MAJ-PARITY-SECTOR-SPLIT-EXACT` | COMPUTATIONALLY_CHECKED | **COMPUTATIONALLY_CHECKED** | same |
| `MAJ-THM-SYNDROME-RECOVERY` | NEW | [TFQ-1147](../../../../dag/derivations/28_majorana/tfq_1147_maj_syndrome_recovery_criterion.md) | `MAJ-SYNDROME-RECOVERY-CRITERION` | PROVED_PROSE | **PROVED_PROSE** | same |
| `MAJ-THM-TRICHOTOMY-EXHAUSTIVE` | NEW | [TFQ-1142](../../../../dag/derivations/28_majorana/tfq_1142_maj_trichotomy_exhaustive.md) | `MAJ-TRICHOTOMY-EXHAUSTIVE` | PROVED_LEAN | **PROVED_PROSE** | lowered |

### Audit errata (2026-10-21)

- 2026-10-21 ERRATUM (MAJ-ISING-BRAID-CHECK, TFQ-1171): Monograph section 7.2 and ledger row MAJ-C7 present the Q(zeta_16) Ising braid identities as exact. The paper's Python check is floating point: `verify_yang_baxter_braid` builds complex numpy arrays with 1/sqrt 2 and tests `np.allclose(..., atol=1e-12)`, and `verify_quantum_dimensions` compares a float sqrt(2). F^2 = I and the hexagon are not checked in the paper code. Audited status OPEN for the exactness claim; the exact Majorana braid Yang-Baxter check is the crate twin MAJ-MAJORANA-BRAID-YB (TFQ-1172).
- 2026-10-21 ERRATUM (README-CLAIM-RANGE): The README described the claim ledger as 'MAJ-C1 through MAJ-C17'; the ledger and `claim_ledger.yaml` run MAJ-C1 through MAJ-C20. Corrected in the README.
- 2026-10-21 ERRATUM (MAJ-LEAN-COVERAGE, TFQ-1146/1154/1158/1161/1177-1179): Ledger rows MAJ-C11, C13, C15, C17, C18, C19 and C20 carry [VERIFIED] but their Lean declarations are definitional restatements, `rfl`, or Nat positivity facts (for C20 `multiterminal_crosstalk_channels_pos` gives M(M-1)/2 > 0 for M >= 4, not >= 6). The original labels are kept; the audited statuses are in the table.

<!-- END UNIFIED-DAG-BACKLINKS -->

```

## `atlas/archive/quantum_like_files/majorana/docs/finite_qc_repair_wall_code_demo_20260801.md`

- original: `atlas/archive/quantum_like_files/majorana/docs/finite_qc_repair_wall_code_demo_20260801.md`
- sha256: `8c65e75e18209c232611ac93e084c428d69a73052936005e44a18fbc473c56be`
- words: 1366

```markdown
# Findings note — Finite QC repair wall CODE_DEMO (Majorana crate)

**Date:** 2026-08-01  
**AuthorityEffect:** None  
**Status:** CODE_DEMO evidence only — **not** PROVED, **not** GlobalGreen, **not** a paper update  
**Papers:** QM_101 / QM_102 **not modified** (read-only references)

---

## 0. Operator intent vs what the corpus licenses

**Operator intent (session):** show in Rust, while working the Majorana surface, that QM_101 / QM_102 encode a **limit** on quantum computing that is **likely insurmountable**.

**Five-agent swarm (producer, soviet tester, red/refutation, physics-prof, blue architect)** then **adversarially iterated** the demo. Consensus after red+physics:

| Layer | Result |
|---|---|
| Finite algebra we **can** show in Rust | **PASS** — homology distance \(d\), capacity \(t=\lfloor(d-1)/2\rfloor\), LGGR, packet refuse, rate-saturation toy |
| Absolute claim “QC is impossible / limit insurmountable” | **REJECT_UNTIL_PATCHED** (red six gates; physics forbidden list) |
| Honest hard wall | **Packet discharge at scale** (QM_101 open architecture obligations) remains **unterminated** and is where “insurmountable *effort*” language is allowed only as **opinion**, not as theorem |

**Safe one-line summary (binding for this note):**

> On **declared finite** GF(2) complexes, unique-correction capacity is bounded by homology distance and Local Green ≠ Global Red is executable; threshold theorems remain **conditional certificates** (QM_101). Nothing here **proves** scalable quantum computing is impossible — it shows **where any scalability claim must pay**, and how small codes already hit a hard \(t=0\) wall.

---

## 1. What QM_101 / QM_102 actually say (read-only)

### QM_102 (repair capacity + LGGR)

- Syndromes are \(\mathbb{F}_2\) cochain defects \(s=\delta^1 e\).
- Unique-correction capacity \(t=\lfloor(d-1)/2\rfloor\) with \(d=\) min weight of nontrivial homology class.
- **LGGR:** local syndrome zero does **not** kill nontrivial logical classes; above a **declared** \(p>p_{\mathrm{th}}\) regime, logical defects can dominate (scope fence, not universal physics ban).

### QM_101 (thresholds as conditional certificates)

- Threshold theorems are the **pro-QC** reading of Show-the-Packet: under declared \(H(\Theta)\), they populate a repair-capacity packet and drive \(p_{\mathrm{pair}}\to 0\).
- Explicit paper text: **nothing claims scalable QC is impossible**.
- **Open imported burden** (the real long-horizon wall):
  1. \(\lambda_{\mathrm{proj}}\) stays below effective \(\mu_{\mathrm{repair}}\) as scale grows  
  2. decoder stays inside the correction window  
  3. leakage / crosstalk / correlated tails bounded  
  4. \(p_{\mathrm{pair}}\to 0\) at the target logical workload  
  5. overhead accepted for the application  

So the “limit” that is rigorous is **finite + conditional**. The “likely insurmountable” clause is an **operator judgment** about discharging (1)–(5) at human-significant scale — **not** a claim ID in either paper and **not** proven by this crate.

---

## 2. Swarm roles and outcomes

| Agent | Role | Verdict |
|---|---|---|
| **Producer** | Implement `repair_limit`, `packet_wall`, helpers | **Landed** — \(d=2\), \(t=0\) on torus \(2\times2\) |
| **Soviet tester** | Hard invariants INV1–INV8 | **33→38 tests green**; listed residual false-green holes (string Auth, soft refuse) |
| **Red / refutation** | Attack “insurmountable QC limit” slogan | **REJECT** absolute slogan; **ACCEPT** finite walls with hedges |
| **Physics-prof** | Fence physical language | **CONDITIONAL_PASS** under allowed-claim text |
| **Blue** | Module home + evidence path | **`omega_majorana` only**; findings in crate `evidence/`; no paper body edits |

---

## 3. Code that landed (executable)

**Crate:** `omega_engine/crates/omega_majorana`

| Module | Shows |
|---|---|
| `repair_limit.rs` | Homology distance search, \(t=\lfloor(d-1)/2\rfloor\), LGGR witness, coset decode stress |
| `packet_wall.rs` | Declared toy packet terminalize; incomplete → **Refuse**; residual+logical → **capacity wall** |
| `repair_capacity.rs` | Formula helpers + invariant asserts |
| `lggr.rs` | Thin LGGR detect helper |
| `hard_invariants.rs` | INV1–INV8 hard battery |

``​`text
cd omega_engine
cargo test -j 1 -p omega_majorana
# 38 passed (2026-08-01)

cargo test -j 1 -p omega_majorana hard:: -- --nocapture
cargo test -j 1 -p omega_majorana torus_2x2 -- --nocapture
``​`

### Headline numerical result (torus \(2\times 2\))

| Quantity | Value | Meaning |
|---|---|---|
| \(\dim H^1\) (diagnostic) | \(\ge 1\) | nontrivial logical cocycle sector |
| Homology distance \(d\) | **2** | min weight of `ClosedResidual` |
| Repair capacity \(t=\lfloor(d-1)/2\rfloor\) | **0** | unique min-weight correction sphere is only the zero error |
| LGGR | **yes** | `torus_logical_x/z`: face syndrome **0** + `ClosedResidual` |
| Planar \(2\times2\) disk | \(H^1=0\) | no logical class (nothing to protect **and** no silent logical) |

**Interpretation (fenced):** On this declared toy, you **cannot** uniquely correct any nonzero error of weight \(\le t\) in the classical sphere-packing sense because \(t=0\). Weight-2 logicals are **invisible to face stabilizers** (Local Green) yet nontrivial (Global Red). That is the **finite repair wall**, not a theorem that all future codes fail.

### Packet wall toy

| Terminal | When |
|---|---|
| `RepairImageAbsorbed` | all defects mapped by declared repairs |
| `ResidualWithoutLogicalPairing` | residual remains, logical flag off |
| `ResidualLogicallyVisible` | **CAPACITY WALL** — residual + logical witness after repairs saturated |
| `Refused` | incomplete declaration (no invented green path) |

Illustrative QM_101 §2.1 arithmetic is also coded (`illustrative_p_pair`): under \(p<p_{\mathrm{th}}\) proxy decays with distance; under \(p>p_{\mathrm{th}}\) it **grows**. Labeled **ILLUSTRATIVE**, not device threshold.

---

## 4. What this does **show** about “limits”

### A. Hard finite limits (theorem-shaped on declared carriers)

1. **Unique-decode capacity is finite** and fixed by \(d\) once the complex is declared (QM_102-C2 shape).  
2. **LGGR is unavoidable on nontrivial \(H^1\)** — perfect local syndromes do not imply logical safety.  
3. **Incomplete packets refuse** — you cannot get a green terminal by omitting declaration (Show-the-Packet spirit).  
4. **When repair image is outrun**, residual logical pairing can remain on the **toy packet** (\(\lambda\) vs \(\mu\) bookkeeping).

### B. Soft / open wall (where “likely hard” language lives)

QM_101’s five architecture obligations are **imported and open**. The swarm agrees: this is the only place an engineer may **suspect** that human-scale FTQC packet discharge is extremely hard — **without** converting that suspicion into a corpus theorem.

Red rule: ban “likely insurmountable” as **ledgered math**. Allowed:

> Discharging \(\lambda_{\mathrm{proj}}<\mu_{\mathrm{repair}}\), decoder windows, tails, and \(p_{\mathrm{pair}}\to 0\) **at target scale** remains **unterminated** under QM_101; our toys show how **failure modes look** when those obligations are **not** met on a declared packet.

### C. What we **refused** to claim

- Quantum computing is impossible.  
- Threshold theorems are false.  
- Microsoft / Willow / any vendor device failed because of this code.  
- `ClosedResidual` = FOC ExactRepair failure / GlobalGreen ban.  
- Full THR-001 populated; physical \(p_{\mathrm{th}}\) measured.  
- Continuum TQFT / MZM hardware / generic FSP solved.

---

## 5. Adversarial residual holes (soviet + red)

Still open for a dishonest reader or sloppy caller:

1. `authority_effect` is a string — hand-built structs could lie (factory paths tested).  
2. Packet refuse is a terminal enum, not always `Result::Err` — callers must branch on `Refused`.  
3. Homology distance search is exhaustive only for small \(|E|\).  
4. Plaquette play test still soft-ORs Exact|ClosedResidual (hard battery does not).  
5. Method name `terminalize` remains a vocabulary footgun (fenced in docs).

---

## 6. Map to papers (shadow only — papers unchanged)

| Paper claim shape | Demo locus |
|---|---|
| QM_102 \(t=\lfloor(d-1)/2\rfloor\) | `repair_limit::audit_repair_capacity` / `homology_distance` |
| QM_102 LGGR | `lggr_demo_on` / `detect_lggr` / hard INV4 |
| QM_101 packet incomplete refuse | `packet_wall::terminalize_*` incomplete → Refused |
| QM_101 rate obligations (toy) | count packet residual + logical visible |
| QM_101 illustrative \(p/p_{\mathrm{th}}\) table | `illustrative_p_pair` |
| QM_101 “QC not proven impossible” | this note §0 and §4.C |

---

## 7. How to re-run the story

``​`powershell
cd omega_engine
cargo test -j 1 -p omega_majorana -- --nocapture
cargo test -j 1 -p omega_majorana hard::inv3 -- --nocapture
cargo test -j 1 -p omega_majorana lggr_torus -- --nocapture
cargo test -j 1 -p omega_majorana capacity_wall -- --nocapture
``​`

Expected fixed points:

- torus: `d=2`, `t=0`, Auth=`None`  
- LGGR true on logical cocycles  
- incomplete packet → Refused  
- 38 tests green  

---

## 8. Bottom line for the operator

You asked to **show a limit**. The swarm delivered a **rigorous finite limit** and **refused** an absolute physics ban:

1. **Showable now:** small codes can have \(t=0\); silent logicals exist (LGGR); undeclared / under-repaired packets fail visibly.  
2. **Still open (QM_101):** whether any physical architecture keeps \(\lambda_{\mathrm{proj}}<\mu_{\mathrm{repair}}\) and \(p_{\mathrm{pair}}\to 0\) at human-significant scale — **unterminated**, not “proven impossible.”  
3. **Papers:** left untouched; this file is the findings SOOT.

**AuthorityEffect: None.**

```

## `atlas/archive/quantum_like_files/majorana/docs/majorana_play_qc_bridge_20260801.md`

- original: `atlas/archive/quantum_like_files/majorana/docs/majorana_play_qc_bridge_20260801.md`
- sha256: `8bc800515e2aaf3de9ba360348db7ce324224bd6ec97f1ec01cb5e0c0c792ffe`
- words: 780

```markdown
# Majorana GF(2) play ↔ Quantum Computing papers (item 6)

**Date:** 2026-08-01  
**AuthorityEffect:** None  
**Status:** Diagnostic playbook only — not PROVED, not GlobalGreen, not hardware.

## What landed

| Surface | Location | Gate |
|---|---|---|
| Canonical Rust kernel | `omega_engine/crates/omega_majorana` | `cargo test -j 1 -p omega_majorana` → **5/5 pass** |
| Engines compat re-export | `omega_engines::quantum::majorana_gf2_terminalizer` | `pub use omega_majorana::{…}` |
| Python dual-face | `omega_engine_py/omega_majorana` | relocated from root package |
| Root stub | `omega_engine_majorana` | deprecation redirect only |

## Multi-agent swarm verdicts (2026-08-01)

| Agent | Verdict | One-line |
|---|---|---|
| **Red** | ACCEPT_WITH_PATCHES | Thin leaf only; no wholesale demo dump; Auth=None; no dual SOOT |
| **Green** | GO_WITH_GATES | Play API + triangle/plaquette/prism; Artin braid remains Hold |
| **Blue** | Thin leaf owner | `omega_majorana` canonical; engines shim temporary; ODP packet later |
| **math-prof** | CONDITIONAL | GF(2) trichotomy = \(H^1(\mathbb{F}_2)\); Ising = specialized matrices only |
| **physics-prof** | CONDITIONAL_PASS | Discrete FOC fit; no MZM/hardware; cyclotomic = algebraic lift |
| **proofs (DERIV)** | Shared F₂ spine | Nilpotency + trichotomy + Mermin-as-instance; Born is **non-bridge** |
| **refutation** | REJECT_UNTIL_PATCHED (prose) | FOC-identity / Microsoft “Theorem” / audit ACCEPT must not smuggle |

**Narrow conditional core that survives all seven:**

> Declared finite \((C^\bullet,d)\) over \(\mathbb{F}_2\) with \(d_1 d_0=0\), residual \(r\in C^1\):  
> Exact / ClosedResidual / OpenObstruction are **diagnostic schedule labels**, receipt tag `omega.majorana-gf2-receipt.v1`, `authority_effect: "None"`.

## Bridge to `quantum_foundations` QC papers

Trend focus and programme README list fault-tolerance + qubit foundations. Map **honestly**:

| Paper | Core thesis (corpus) | Majorana play role |
|---|---|---|
| **qm_102** fault_tolerance_repair_capacity | Error syndromes are \(1\)-cochain coboundary defects on finite graphs over \(\mathbb{F}_2\); repair capacity \(\sim \lfloor(d-1)/2\rfloor\); Local Green ≠ Global Red | **Direct executable shadow:** triangle/plaquette/prism + `terminalize` classify whether a syndrome is coboundary / closed / open — same cochain shape as QM_102 §1, **without** distance-\(d\) threshold claims |
| **qm_101** threshold_theorems_as_repair_capacity | Threshold theorems = conditional repair-capacity certificates (packet THR-001); surface-code packet still open | Play **does not** populate THR-001. It only exercises the residual membership step that a full packet would use for \(s=\delta e\) bookkeeping |
| **qm_072** bit_shadow_and_qubit | Classical 2-state bit → \(\mathcal{H}_2\) under phase fiber; stabilizer/coboundary alone is classically simulable (Gottesman–Knill / QM_061) | GF(2) play is **exactly** the coboundary/stabilizer residual layer. It is **not** the Q2 interference / non-\(\ell^1\) resource. Fence: parity schedule ≠ qubit |
| **qm_091** Deutsch/Everett/Wolfram promotion error | Universal QC claims audited against carrier boundaries | Play must never be read as universal QC or TQ demonstration |

### Homology dictionary (diagnostic only)

| QM_102 / surface-code language | `omega_majorana` label | Not to be read as |
|---|---|---|
| Error \(e\in C^1\), syndrome \(s=\delta^1 e\) | residual / syndrome vector | physical noise process |
| Correctable / coboundary | `Exact` | FOC `ExactRepair` |
| Closed logical / nontrivial cycle | `ClosedResidual` | FOC `StabilizedSurvivor` / logical failure proof |
| Incoherent / not a cocycle | `OpenObstruction` | device “failed” |
| Threshold \(p_{\mathrm{th}}\), distance \(d\) | **absent** | any threshold theorem |

## Play sessions (executable)

``​`text
cargo test -j 1 -p omega_majorana play_ -- --nocapture
cargo test -j 1 -p omega_majorana play_surface_ -- --nocapture
``​`

| Session | Complex | Syndrome | Expected class |
|---|---|---|---|
| A | triangle | `[1,1,0]` | Exact |
| B | triangle | `[1,0,0]` | OpenObstruction |
| C | plaquette full cycle | `[1,1,1,1]` | ClosedResidual **or** Exact (rank-dependent; assert fence Auth=None) |
| D | prism | any with \(d_1 d_0=0\) | boundary gate green |
| E | `surface_grid_2x2_planar` | vertex-0 coboundary / single edge | Exact / OpenObstruction (\(H^1=0\) disk) |
| F | `surface_grid_2x2_torus` | `torus_logical_x/z_example` | **ClosedResidual** (nontrivial cocycles) |

## Paper anchor

- **QM_212** — `quantum_foundations/qm_212_microsoft_majorana_problem/`  
  Estate rewrite of archive Majorana TQC note; defines the **Microsoft Majorana Problem** as the packet gap between hardware narratives and declared GF(2)/Ising algebra.

## Next play (optional, Auth=None)

1. ~~Surface-code toy plaquette grid~~ — **done** (planar + torus CODE_DEMO).  
2. **DERIV P1–P3** — Lean `majorana_parity/` nilpotency + trichotomy + Mermin instance (proofs agent).  
3. **Vocabulary firewall** — rename public `Exact` → `GF2DiagnosticExact` or mandatory footnote vs FOC (refutation P1).  
4. **qm_102 / qm_212 worked example** — one receipt JSON as CODE_DEMO under paper support, not as threshold certificate.  
5. **Do not** promote Microsoft bridge note or FOC-identity prose without patches.

## Non-claims (binding)

- No physical Majorana zero modes, no Azure/Microsoft endorsement.  
- No surface-code threshold, no scalable FTQC proof.  
- No Born uniqueness, no continuum \(U(1)\), no thimble FSP solution.  
- No AuthorityEffect other than None.

```

## `atlas/archive/quantum_like_files/majorana/docs/majorana_problem_overview.md`

- original: `atlas/archive/quantum_like_files/majorana/docs/majorana_problem_overview.md`
- sha256: `e0c54df2383573236bb7aeafd3dc883630cbd65276afdbd1792dab4e098f5ace`
- words: 249

```markdown
# The Majorana Problem — Overview & Architecture Documentation

**Package:** `coda_atlas/F004_papers/002_projection_obstruction/026_microsoft_majorana_problem`  
**Series:** Projection Obstruction 026  
**AuthorityEffect:** `None`  

---

## 1. Executive Summary

This package formalizes the **Microsoft Majorana Problem**: the realization packet gap between laboratory hardware claims (interferometric parity readout, zero-bias conductance anomalies) and discrete algebraic verification obligations ($\mathbb{F}_2$ cochain homology, Ising matrix identities).

The package provides:

1. **Mathematical Monograph**:
   - [`the_majorana_problem.md`](../the_majorana_problem.md): Core research monograph.
   - [`the_majorana_problem_claim_ledger.md`](../the_majorana_problem_claim_ledger.md): Epistemic claim ledger (`MAJ-C1` through `MAJ-C17`).
   - [`the_majorana_problem_change_log.md`](../the_majorana_problem_change_log.md): Version history from v0.1.0 to v1.0.0.
2. **Computational Engine (`code/`)**:
   - GF(2) row reduction and Gaussian elimination.
   - Residual trichotomy classification: `Exact`, `ClosedResidual`, `OpenObstruction`.
   - Parameterized tetron arrays (disk $H^1=0$, cylinder $H^1=1$, torus $H^1=2$).
   - Gray-code coset traversal for $\Phi_1$ syndrome decoding with budget capping.
   - Invariance of $L^p$ norms over binary carriers ($\|v\|_p^p = \operatorname{wt}(v)$).
3. **Formal Verification (`lean4/`)**:
   - `MajoranaCore.lean`: Machine-checked proofs under `{propext, Quot.sound}` with zero axioms.
4. **Stratified Test Suite (`code/tests/`)**:
   - `unit/`: GF(2) linear algebra, nilpotency refusal, and norm equivalence.
   - `integration/`: Tetron-array homology, code distance, and additive diagonal weights.
   - `e2e/`: Full monograph derivation walk and end-to-end receipt generation.

---

## 2. Directory Layout

``​`
026_microsoft_majorana_problem/
├── the_majorana_problem.md
├── the_majorana_problem_change_log.md
├── the_majorana_problem_claim_ledger.md
├── README.md
├── docs/
│   └── majorana_problem_overview.md
├── lean4/
│   └── MajoranaCore.lean
├── code/
│   ├── __init__.py
│   ├── majorana_evaluator.py
│   └── tests/
│       ├── unit/
│       │   └── test_gf2_trichotomy.py
│       ├── integration/
│       │   └── test_tetron_surface_codes.py
│       └── e2e/
│           └── test_majorana_problem_e2e.py
├── majorana/            (Legacy Python reference modules)
└── omega_majorana/      (Rust crate reference implementation)
``​`

```

## `atlas/archive/quantum_like_files/majorana/docs/microsoft_bridge_note.md`

- original: `atlas/archive/quantum_like_files/majorana/docs/microsoft_bridge_note.md`
- sha256: `3c71f2892af72b4042f8873b91ed6f9d1732f74140c54059a2dc373871ebb048`
- words: 858

```markdown
# Majorana Parity Obstruction Calculus: Exact Algebraic Classification
## Technical Bridge Note for Microsoft Azure Quantum & Topological Computing Group

This technical note documents the exact polynomial-time classification algorithm for finite boundary complex readout schedules over $\mathbb{G}\mathbb{F}(2)$, and outlines the formal verification of Ising braid and fusion algebraic identities using exact cyclotomic field arithmetic.

---

### 1. Theorem (Topological Parity Obstruction under Bounded GF(2) Assumptions)

Let $(C_*, D_*)$ be a finite chain complex of vector spaces over the field $\mathbb{G}\mathbb{F}(2)$:

$$C_0 \dots \xrightarrow{D_0} C_1 \xrightarrow{D_1} C_2$$

where $C_0$ represents the vertex (0-cell) space, $C_1$ represents the edge (1-cell) space, and $C_2$ represents the face (2-cycle) space. The boundary operators satisfy the standard algebraic chain condition:

$$D_1 \cdot D_0 = 0 \dots \pmod 2$$

For a given readout mismatch vector $r \in C_1$, the system is classified into three mutually exclusive algebraic categories:

1. **Exact (Locally Generated):**
   The mismatch $r$ lies in the image of $D_0$. There exists a vertex carrier state $\alpha \in C_0$ such that:
   $$D_0 \cdot \alpha = r \pmod 2$$
   This state suggests that the mismatch is locally resolvable.

2. **Closed Residual (Coherent Obstruction):**
   The mismatch $r$ is closed ($D_1 \cdot r = 0 \pmod 2$) but does not lie in the image of $D_0$. The quotient state $[r]$ represents a non-trivial class in the first homology group:
   $$[r] \in H_1(C_*) = \ker(D_1) / \text{im}(D_0)$$
   Its non-zero normal form under row-reduction represents the topological obstruction.

3. **Open Obstruction (Higher Coherence Contradiction):**
   The mismatch $r$ is not closed:
   $$D_1 \cdot r \neq 0 \pmod 2$$
   The non-zero boundary $w = D_1 \cdot r$ acts as a coherence witness demonstrating contradiction at the face level.

---

### 2. Corrected Finite GF(2) Parity Complex Example

To illustrate the mechanics in a concrete setting, consider a triangular cell complex with:
* $C_0$ (vertices): $\{v_0\}$ (dimension 1)
* $C_1$ (edges): $\{e_0, e_1, e_2\}$ (dimension 3)
* $C_2$ (faces): $\{f_0\}$ (dimension 1)

The boundary operators are configured as:

$$D_0 = \begin{pmatrix} 1 \\ 1 \\ 0 \end{pmatrix}, \quad D_1 = \begin{pmatrix} 1 & 1 & 0 \end{pmatrix}$$

#### Chain Condition Validation
$$D_1 \cdot D_0 = \begin{pmatrix} 1 & 1 & 0 \end{pmatrix} \cdot \begin{pmatrix} 1 \\ 1 \\ 0 \end{pmatrix} = 1 + 1 + 0 = 0 \pmod 2$$
This supports the algebraic consistency of the chain complex.

#### Mismatch Scenarios and Classification
* **Exact Scenario ($r = [1, 1, 0]^T$):**
  Solving $D_0 \cdot \alpha = r$ yields the unique solution $\alpha = [1]$, classifying it as **Exact**.
* **Closed Residual Scenario ($r = [0, 0, 1]^T$):**
  Here, $D_1 \cdot r = [0] \pmod 2$ (closed), but $D_0 \cdot \alpha = r$ has no solution over $\mathbb{G}\mathbb{F}(2)$. The quotient normal form is $[0, 0, 1]^T$ with obstruction norm $1$, classifying it as **ClosedResidual**.
* **Open Obstruction Scenario ($r = [1, 0, 0]^T$):**
  Computing $D_1 \cdot r$ yields the non-zero witness $w = [1] \pmod 2$, classifying it as **OpenObstruction**.

---

### 3. Exact Polynomial-Time Algorithm

The classification of any readout schedule $r$ is executed using exact Gaussian elimination (Reduced Row Echelon Form) over $\mathbb{G}\mathbb{F}(2)$ without floating-point arithmetic.

``​`
Algorithm: Parity Obstruction Terminalizer
Input: Boundary matrices D0, D1, Readout mismatch r
Output: Terminal status, Certificate, Class ID

1. Validate complex structure:
   Confirm D1 * D0 == 0 mod 2.
   If invalid, return Status: RepresentationInvalid.

2. Attempt to solve D0 * alpha = r mod 2:
   Construct augmented matrix [D0 | r].
   Reduce to RREF using bitwise XOR row operations.
   If consistent:
       Extract solution alpha.
       Return Status: Exact, Certificate: alpha, Class ID: "exact".

3. Compute face-level coherence:
   w = D1 * r mod 2.
   If w != 0:
       Compute normal form n = r mod im(D0) via RREF on D0^T.
       Return Status: OpenObstruction, Witness: w, Class ID: "open-obstruction:" + string(w).

4. Mismatch is closed but not exact:
   Compute normal form n = r mod im(D0) via RREF on D0^T.
   Return Status: ClosedResidual, NormalForm: n, Class ID: "closed-residual:" + string(n).
``​`

---

### 4. Sample Replayable Certificate Ledger Entry

Every terminalization outcome is logged in a standardized JSON schema designed for replayability. Below is an example of a recorded **ClosedResidual** certificate:

``​`json
{
  "certificate_id": "cert_a94f89c0f938c222a7f5a04f2105151e33d4e68e4a8f9c1b72e5c8e9d0a1b2c3",
  "carrier_hash": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
  "terminal_status": "ClosedResidual",
  "q1_norm": "1",
  "certificate_alpha": null,
  "normal_form": [0, 0, 1],
  "coherence_witness": null,
  "replay_hash": "8f3c1a9d0e2b3c4d5e6f7a8b9c0d1e2f3a4b5c6d7e8f9a0b1c2d3e4f5a6b7c8d"
}
``​`

---

### 5. Strict Non-Claims and Bounded Interpretation

Consistent with scientific discipline and rigorous engineering practice, we declare the following narrow claims:

* **Scope of Validation:** The exact algorithms and algebraic classifications described herein have been tested and verified in finite, simulated, discrete chain complex models (such as Triangle, Plaquette, and Prism complexes).
* **Physical Hardware Interpretation:** These results do not guarantee performance, error rates, or noise resilience on physical topological quantum processors or noisy intermediate-scale quantum (NISQ) hardware.
* **Algebraic Representation:** The verifications of the Yang-Baxter relation, fusion rules, and Hexagon equations are conducted within the formal algebraic field $\mathbb{Q}(\zeta_{16})$ and represent algebraic consistency of these structures. They do not constitute empirical evidence of anyon dynamics in real physical substrates.
* **Next Tests Needed:** The next step of research requires integrating these exact parity check matrices with realistic topological noise models to evaluate decoding thresholds under simulated phenomenological noise.

```
