
# One Way of Seeing — Phase 4: DAG changes

Status: blueprint; the JSON below is the exact content to insert into `dag/derivation_dag.json` after the three modules build and their receipts exist. Counts are planned (Derived from the Phase 3 sources); the validator run is scheduled, not yet done. The 433 existing edges were not reproduced in the snapshot (A8): the edge objects below use the keys `from`, `to`, `kind`; at implementation they are written in the key names the existing edge objects use, and the validator decides. No existing node, edge, receipt, or evidence file is changed except the four summary fields listed in section 5.

## 1. New nodes: three DERIVED

```json
{
  "id": "DER-83",
  "code": "OWS-CORE-COUNTING-COST-ACCOUNT-INDEPENDENCE-BOOKKEEPING",
  "title": "Counting Cost Forced on a Declared Sector List, Two-Sector Counting Account Reaching 4, One-Way Independence, Signed-Permutation Bookkeeping, and the Dual Bound on a Sector List",
  "bucket": "DERIVED",
  "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
  "layer": "8_ONE_WAY_OF_SEEING_SEAM",
  "research_map_refs": ["N05", "N06", "N29", "N30", "OQ-07", "RT-11"],
  "statement": "In lean4/OmegaCodex/Core.lean: on a declared repeat-free sector list, a cost that is disjoint-support additive, nonnegatively homogeneous, and sign-symmetric equals the counting cost with weights read off single cuts (counting_cost_forced, cost_head, decompose), and weights are equal along any cost-preserving relabeling (weight_equal_along_relabeling); a probe within the declared weights never reads more than the counting cost on a sector list (sector_bound, pairingOn_le_costOn) and on two sectors (pairing_le_countCost); the two-sector counting account with stagings (1, 0), (0, 1) and probes (1, 1), (1, -1) has correlators (1, 1, 1, -1), readout sum 4, basis defect +4, nonnegative normalized tables with both marginals 1/2 (pr_correlators, pr_account_reaches_four, basis_defect_four, prob4_nonneg, prob4_normalized, prob4_marginal_left, prob4_marginal_right), and its comparison changes the total cost pair-dependently (comparison_changes_total); (1, 0) is independent of (1, -1) for every rational multiple while the reverse fails at a = -1, b = 1, (1, 0) is read at full cost by the family (1, s) and (1, -1) by one probe only (e1_independent_of_fminus, fminus_not_independent_of_e1, e1_certificate_family, fminus_certificate_unique); nonnegative pairs are self-dual and split with zero pairing (nonneg_pairs_self_dual, nonneg_pair_splits); an additive, sign-respecting, cost-preserving map of the two-sector counting account sends the two unit stagings to one of the eight signed permutation pairs (signed_permutation_of_counting_invariant, counting_symmetries_are_signed_permutations); the counting cost doubles under the double map and the counting capacity scales by 4 (countCost_double, countCapacity_doubling); the third-order sum of iabs vanishes on nonnegative values (iabs_third_order_sum_zero). Declared: the sector list, the three cost laws, the probe bound, the readout prescription prob4.",
  "artifacts": {
    "lean_file": "lean4/OmegaCodex/Core.lean",
    "lean_module": "OmegaCodex.Core",
    "receipt_json": "dag/derivations/06_wdp/lean_receipts/omega_codex_core_verification.json",
    "lean_theorems": ["vadd_comm", "vsub_eq_neg_vsub", "vsub_eq_vadd_vneg", "vadd_vzero", "vsub_vzero", "vzero_vadd", "vzero_vsub", "vadd_self", "vsub_self", "vadd_vneg_self", "vadd_vsub_self", "vsub_vadd_vsub", "vadd_vadd_right", "vsub_vadd_right", "vadd_vsub_right", "vsub_vsub_right", "vadd_vadd_vadd", "vsub_vadd_vadd", "vadd_vsub_vsub", "vsub_vsub_vsub", "vsmul_zero_cast", "vsmul_succ", "vsmul_neg", "four_sq", "cost_vzero", "cost_head", "decompose", "disjoint_head_rest", "supported_rest", "weightedCount_congr", "counting_cost_forced", "weight_equal_along_relabeling", "sector_bound", "pairingOn_le_costOn", "pairing_le_countCost", "countCost_e1", "countCost_e2", "countCost_fplus", "countCost_fminus", "probeBound_fplus", "probeBound_fminus", "pr_correlators", "pr_account_reaches_four", "prob4_normalized", "prob4_marginal_left", "prob4_marginal_right", "prob4_nonneg", "basis_defect_four", "comparison_changes_total", "countCost_double", "countCapacity_doubling", "e1_independent_of_fminus", "fminus_not_independent_of_e1", "e1_certificate_family", "fminus_certificate_unique", "nonneg_pairs_self_dual", "nonneg_pair_splits", "axis_of_unit_cost", "signed_permutation_of_counting_invariant", "counting_symmetries_are_signed_permutations", "iabs_of_nonneg", "iabs_third_order_sum_zero"],
    "python_checks": ["scripts/check_omega_codex_seam.py", "tests/test_omega_codex_seam.py", "scripts/check_primitive_difference.py"],
    "doc_refs": ["docs/one_way_of_seeing/02_glossary.md", "docs/one_way_of_seeing/seam_slices.md", "docs/one_way_of_seeing/03_master_chain.md", "dag/derivations/06_wdp/der_83/evidence/04_module_map.md"]
  },
  "unpriced_inputs_or_admissions": ["S0_lean_core_host", "S5_additive_cost_target"],
  "defines_admissions": []
}
```

```json
{
  "id": "DER-84",
  "code": "OWS-RECOVERY-CAPACITY-BOUND-AND-TWO-MOVES",
  "title": "Capacity Bound as an Integer Inequality and the Two Recovery Moves over Abstract Comparison Data: Upper Half to Law, Law to Bit Clause and S^2 <= 8, Law to Reciprocity, Polarized Pairing without Continuity",
  "bucket": "DERIVED",
  "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
  "layer": "8_ONE_WAY_OF_SEEING_SEAM",
  "research_map_refs": ["N29", "N30", "N31"],
  "statement": "In lean4/OmegaCodex/Recovery.lean, over stagings S -> Int with pointwise operations and a capacity map cap : Staging S -> Int (ordered target Int, declared): (p + q)^2 <= 2 (p^2 + q^2) and the bit clause (e00 + e10)^2 + (e01 - e11)^2 <= 4 gives (e00 + e01 + e10 - e11)^2 <= 8 (sq_sum_le_twice, chsh_sq_le_eight_of_bitClause); the counting table (1, 1, 1, -1) violates the clause with value 8 while the all-agree table meets it with 4, and the correlators of the two-sector counting account violate it (counting_table_violates_bitClause, all_agree_table_meets_bitClause, counting_table_capacity_eight, counting_account_violates_bitClause); the upper half of the law with doubling gives the full law (law_of_upper_half); from the law: cap vzero = 0, evenness, doubling (cap_vzero, cap_vneg, cap_double), the polarized pairing pol u v = cap (u + v) - cap (u - v) is symmetric, additive in each argument, integer-homogeneous, and satisfies pol u u = 4 cap u (pol_symm, pol_double_right, pol_add_left, pol_add_right, pol_vzero_left, pol_vneg_left, pol_smul_nat, pol_smul_left, pol_smul_right, pol_self, cap_smul_sq, cap_expand); under the law and nonnegativity, independence with cleared denominators holds iff the polarized pairing vanishes, hence reciprocity (le_mul_of_nonneg_of_one_le, mul_le_neg_of_nonneg_of_le_neg_one, pol_eq_zero_of_independent, independent_of_pol_zero, independent_iff_pol_zero, reciprocity_of_law); for additive probes bounded by the capacity and stagings of capacity at most 1, the law gives the bit clause and S^2 <= 8 (bit_clause_of_law, chsh_sq_le_eight_of_law). No continuity and no ordering beyond Int is used. The law and reciprocity themselves are Props, not derived here (OWE-14, OWE-15).",
  "artifacts": {
    "lean_file": "lean4/OmegaCodex/Recovery.lean",
    "lean_module": "OmegaCodex.Recovery",
    "receipt_json": "dag/derivations/06_wdp/lean_receipts/omega_codex_recovery_verification.json",
    "lean_theorems": ["int_sq_nonneg", "sq_sum_le_twice", "chsh_sq_le_eight_of_bitClause", "counting_table_violates_bitClause", "all_agree_table_meets_bitClause", "counting_table_capacity_eight", "counting_account_violates_bitClause", "law_of_upper_half", "cap_vzero", "cap_vneg", "cap_double", "pol_symm", "pol_double_right", "pol_add_left", "pol_add_right", "pol_vzero_left", "pol_vneg_left", "pol_smul_nat", "pol_smul_left", "pol_smul_right", "pol_self", "cap_smul_sq", "cap_expand", "le_mul_of_nonneg_of_one_le", "mul_le_neg_of_nonneg_of_le_neg_one", "pol_eq_zero_of_independent", "independent_of_pol_zero", "independent_iff_pol_zero", "reciprocity_of_law", "bit_clause_of_law", "chsh_sq_le_eight_of_law"],
    "python_checks": ["scripts/check_omega_codex_seam.py", "tests/test_omega_codex_seam.py", "scripts/check_primitive_difference.py"],
    "doc_refs": ["docs/one_way_of_seeing/02_glossary.md", "docs/one_way_of_seeing/seam_slices.md", "docs/one_way_of_seeing/03_master_chain.md"]
  },
  "unpriced_inputs_or_admissions": ["S0_lean_core_host", "S5_additive_cost_target"],
  "defines_admissions": []
}
```

```json
{
  "id": "DER-85",
  "code": "OWS-BRIDGE-PAIR-SCALARS-READOUT-NONSELECTION-AND-ONE-MECHANISM",
  "title": "Pair Scalars a + b sqrt 2, Readout Non-Selection (Quartic and Conjugate Rivals, 625-Pair Grid), the Quadratic Capacity Law from the Two-Point Identity, the Gram Pairing as Polarization, the 2-Adic Normalizer Obstruction, and Finite Forms of Three Negative Boundaries",
  "bucket": "DERIVED",
  "status_detail": "LEAN4_AND_PYTHON_VERIFIED",
  "layer": "8_ONE_WAY_OF_SEEING_SEAM",
  "research_map_refs": ["N20", "N29", "N30", "N31"],
  "statement": "In lean4/OmegaCodex/Bridge.lean, with the pair type Rt2 for a + b sqrt 2 (product, conjugation, decidable positivity; sqrt2_squares_to_two, conj_involutive, sqrt2_times, rt2double_add): on (3, 4, 0)/5 the quartic total moves from 337/625 = 1348/2500 to 9608/10000 = 2402/2500 under the two-sector comparison while the quadratic total stays 1 (quartic_rival_not_conserved); on the conjugate state (-(3 + 8 sqrt 2)/17, (12 - 2 sqrt 2)/17) the quadratic, conjugate, and midpoint readouts sum to 1 with sector weights (137 +- 48 sqrt 2)/289 and (152 -+ 48 sqrt 2)/289, the midpoint reads 1 + sqrt 2 to 3 and 3 + 2 sqrt 2 to 17 (conjugate_state_divergence), and the conjugate readout reverses the order declared by the cost on (sqrt 2 - 1, 1) (conjugate_readout_reverses_order); the quadratic readout conserves the comparison total on all pair scalars and is sqrt 2-homogeneous (cross_identity, quadratic_readout_conserves, quadratic_readout_sqrt2_homogeneous, quadratic_readout_conserves_normalized, quadratic_readout_is_sqrt2_homogeneous), and all three readouts conserve on the 625-pair grid (conservation_on_grid, conjugate_sqrt2_homogeneous_on_grid); the two-sector quadratic capacity satisfies the law as DER-62's two-point identity per sector, is nonnegative, and is reciprocal (quadCapacity_conserves, quadCapacity_nonneg, quadCapacity_reciprocity) while the counting capacity violates the law at (e1, e2) (countCapacity_violates_law); DER-61's pairing is the polarization of its own self-pairing and that self-pairing satisfies the law (polarization_identity, sum_sq_identity, gram_pairing_is_polarization, gram_capacity_conserves); no integer scalar squares to 2 and none normalizes the shared part of e1, e2 (no_integer_scalar_squares_to_two via DER-62's int_two_mul_sq_ne_sq, shared_part_has_no_integer_normalizer); under the law the polarized pairing exists with symmetry, additivity, integer homogeneity and pol u u = 4 cap u (pairing_from_law). Finite boundaries: the third-order sum of the counting cost vanishes on nonnegative stagings while the same cost reaches 4 (counting_third_order_sum_zero with DER-83's pr_account_reaches_four); an indefinite capacity satisfies the law and is nonnegative on e1, e2, e1 + e2 but negative on e1 - e2 (indefinite_capacity_conserves, weak_positivity_does_not_give_pairing); no cost-preserving symmetry of the counting account sends e1 to (1, 1) (no_counting_symmetry_mixes_sectors). Declared: the fixed embedding of pair scalars; the continuous statements of the boundaries stay Supplied.",
  "artifacts": {
    "lean_file": "lean4/OmegaCodex/Bridge.lean",
    "lean_module": "OmegaCodex.Bridge",
    "receipt_json": "dag/derivations/06_wdp/lean_receipts/omega_codex_bridge_verification.json",
    "lean_theorems": ["sqrt2_squares_to_two", "conj_involutive", "sqrt2_times", "rt2double_add", "quartic_rival_not_conserved", "conjugate_state_divergence", "conjugate_readout_reverses_order", "cross_identity", "quadratic_readout_conserves", "quadratic_readout_sqrt2_homogeneous", "quadratic_readout_conserves_normalized", "quadratic_readout_is_sqrt2_homogeneous", "conservation_on_grid", "conjugate_sqrt2_homogeneous_on_grid", "quadCapacity_conserves", "quadCapacity_nonneg", "quadCapacity_reciprocity", "countCapacity_violates_law", "polarization_identity", "sum_sq_identity", "gram_pairing_is_polarization", "gram_capacity_conserves", "no_integer_scalar_squares_to_two", "shared_part_has_no_integer_normalizer", "pairing_from_law", "counting_third_order_sum_zero", "indefinite_capacity_conserves", "weak_positivity_does_not_give_pairing", "no_counting_symmetry_mixes_sectors"],
    "python_checks": ["scripts/check_omega_codex_seam.py", "tests/test_omega_codex_seam.py", "scripts/check_primitive_difference.py"],
    "doc_refs": ["docs/one_way_of_seeing/02_glossary.md", "docs/one_way_of_seeing/seam_slices.md", "docs/one_way_of_seeing/03_master_chain.md", "dag/derivations/06_wdp/der_85/evidence/06_upstream_map.md"]
  },
  "unpriced_inputs_or_admissions": ["S0_lean_core_host", "S5_additive_cost_target", "M1_carrier_multiplicity"],
  "defines_admissions": []
}
```

## 2. New nodes: three OWED (the moves and the scalar clause, priced)

```json
{
  "id": "OWE-14",
  "code": "OWS-RECIPROCITY-ADMISSION",
  "title": "Reciprocity of Independence (Move 1) as a Priced Admission",
  "bucket": "OWED",
  "status_detail": "OPEN_PROOF_OBLIGATION",
  "layer": "8_ONE_WAY_OF_SEEING_SEAM",
  "research_map_refs": ["N29", "N31"],
  "statement": "OWED: the first recovery move, Reciprocity cap := forall u v, Independent cap u v -> Independent cap v u with Independent cap u v := forall a b, 0 < b -> b * (b * (4 * cap u)) <= 4 * cap (b u + a v) (lean4/OmegaCodex/Recovery.lean), enters as an admission. Price: one symmetry law for the independence relation of a declared capacity; it adds no new sort and no new map; it is refuted by one ordered pair, and the two-sector counting account refutes it (DER-83: e1_independent_of_fminus, fminus_not_independent_of_e1). What it buys: under capacity conservation it is derived (DER-84: reciprocity_of_law), so the admission is needed only where capacity conservation is not admitted. The converse, reciprocity to capacity conservation with three or more sectors, is Supplied (glossary, Move 1 cell) and formalized nowhere; with two sectors it is false (the hexagon cost reaches 3).",
  "artifacts": {
    "lean_file": "lean4/OmegaCodex/Recovery.lean",
    "lean_module": "OmegaCodex.Recovery",
    "receipt_json": "dag/derivations/06_wdp/lean_receipts/omega_codex_recovery_verification.json",
    "lean_theorems": ["reciprocity_of_law", "independent_iff_pol_zero"],
    "python_checks": ["scripts/check_omega_codex_seam.py"],
    "doc_refs": ["docs/one_way_of_seeing/02_glossary.md", "docs/one_way_of_seeing/03_master_chain.md"]
  },
  "unpriced_inputs_or_admissions": ["reciprocity_admission"],
  "defines_admissions": ["reciprocity_admission"]
}
```

```json
{
  "id": "OWE-15",
  "code": "OWS-CAPACITY-CONSERVATION-ADMISSION",
  "title": "Capacity Conservation under Re-Presentation (Move 2) as a Priced Admission",
  "bucket": "OWED",
  "status_detail": "OPEN_PROOF_OBLIGATION",
  "layer": "8_ONE_WAY_OF_SEEING_SEAM",
  "research_map_refs": ["N29", "N30", "N31"],
  "statement": "OWED: the second recovery move, CapacityConservation cap := forall u v, cap (u + v) + cap (u - v) = 2 * (cap u + cap v) (lean4/OmegaCodex/Recovery.lean), enters as an admission. Price: one universally quantified identity over all pairs of stagings of the declared window for a declared capacity; it adds no new sort and no new map; it is refuted by one pair, and the two-sector counting capacity refutes it at (e1, e2) (DER-85: countCapacity_violates_law; DER-83: basis_defect_four); its upper half suffices given doubling (DER-84: law_of_upper_half). What it buys: the polarized pairing with symmetry, additivity, integer homogeneity and pol u u = 4 cap u (DER-84, DER-85: pairing_from_law), reciprocity (DER-84: reciprocity_of_law), the bit clause and S^2 <= 8 (DER-84: bit_clause_of_law, chsh_sq_le_eight_of_law). Where it is derived rather than admitted: the two-sector quadratic capacity (DER-85: quadCapacity_conserves, as DER-62's two-point identity), DER-61's self-pairing (DER-85: gram_capacity_conserves). It is not derived from the counting cost, from disjoint additivity, or from reciprocity in two sectors; IMG-03 therefore stays IMAGINED.",
  "artifacts": {
    "lean_file": "lean4/OmegaCodex/Recovery.lean",
    "lean_module": "OmegaCodex.Recovery",
    "receipt_json": "dag/derivations/06_wdp/lean_receipts/omega_codex_recovery_verification.json",
    "lean_theorems": ["law_of_upper_half", "bit_clause_of_law", "chsh_sq_le_eight_of_law", "reciprocity_of_law"],
    "python_checks": ["scripts/check_omega_codex_seam.py"],
    "doc_refs": ["docs/one_way_of_seeing/02_glossary.md", "docs/one_way_of_seeing/03_master_chain.md"]
  },
  "unpriced_inputs_or_admissions": ["capacity_conservation_admission"],
  "defines_admissions": ["capacity_conservation_admission"]
}
```

```json
{
  "id": "OWE-17",
  "code": "OWS-SQRT2-HOMOGENEITY-ADMISSION",
  "title": "sqrt 2-Homogeneity of a Readout on Pair Scalars as a Priced Admission",
  "bucket": "OWED",
  "status_detail": "OPEN_PROOF_OBLIGATION",
  "layer": "8_ONE_WAY_OF_SEEING_SEAM",
  "research_map_refs": ["N23", "N31"],
  "statement": "OWED: Sqrt2Homogeneous g := forall x, g (sqrt2 * x) = 2 * g x on pair scalars (lean4/OmegaCodex/Bridge.lean) enters as an admission for an abstract readout or capacity that satisfies the law. Price: one identity for one scalar; it is needed only where the normalized comparison (division by sqrt 2) is used; it is refuted by any readout failing it. Where it is derived: the quadratic readout (DER-85: quadratic_readout_sqrt2_homogeneous); where it is witnessed: the conjugate readout on the 25-pair grid (DER-85: conjugate_sqrt2_homogeneous_on_grid). The ordering argument that would force it for every law-satisfying readout is not written natively.",
  "artifacts": {
    "lean_file": "lean4/OmegaCodex/Bridge.lean",
    "lean_module": "OmegaCodex.Bridge",
    "receipt_json": "dag/derivations/06_wdp/lean_receipts/omega_codex_bridge_verification.json",
    "lean_theorems": ["quadratic_readout_sqrt2_homogeneous", "quadratic_readout_is_sqrt2_homogeneous", "conjugate_sqrt2_homogeneous_on_grid"],
    "python_checks": ["scripts/check_omega_codex_seam.py"],
    "doc_refs": ["docs/one_way_of_seeing/02_glossary.md", "docs/one_way_of_seeing/seam_slices.md"]
  },
  "unpriced_inputs_or_admissions": ["sqrt2_homogeneity_admission"],
  "defines_admissions": ["sqrt2_homogeneity_admission"]
}
```

## 3. IMG nodes touched: none discharged

| Node | Decision | Written reason |
|---|---|---|
| IMG-03 | stays IMAGINED | the pairing it asks for exists under the law (`pairing_from_law`), but the law is not derived from the counting cost: `countCapacity_violates_law`; the law is now a priced admission (OWE-15); no receipt discharges `parseval_l2_pairing_admission` |
| IMG-04 | stays IMAGINED | the quadratic readout's mass partition (DER-62) and the bit clause (DER-84) are its finite shadows; frame-additivity over all projectors is not stated |
| IMG-05 | untouched | — |

The `statement` of IMG-03 gains one sentence appended (the only change to an existing node text): "Phase 4 (One Way of Seeing): the pairing exists under capacity conservation (DER-84, DER-85: pairing_from_law); capacity conservation is a priced admission (OWE-15) refuted by the counting capacity (DER-85: countCapacity_violates_law); this node stays IMAGINED."

## 4. New edges (25)

| from | to | kind | reason |
|---|---|---|---|
| DER-27 | DER-83 | derives | orbit-constant weights, list form (`weight_equal_along_relabeling`) |
| DER-14 | DER-83 | derives | signed permutations of sectors preserve the counting cost |
| DER-51 | DER-83 | derives | the dual bound in list form (`pairingOn_le_costOn`) |
| DER-01 | DER-83 | derives | the two positions of the cut are the two sectors `Bool` |
| DER-83 | DER-84 | imports | `OmegaCodex.Core` |
| DER-84 | DER-85 | imports | `OmegaCodex.Recovery` |
| DER-62 | DER-85 | imports | `parseval_two_point_identity`, `int_two_mul_sq_ne_sq` |
| DER-61 | DER-85 | imports | `observerPairing`, `dot`, `GroupHom.map_add` |
| DER-60 | DER-85 | imports | `signedAdd`, `signedNeg` through DER-61 |
| DER-51 | DER-85 | derives | receipt and polarized pairing are compared (`pairing_from_law`) |
| DER-50 | DER-85 | derives | sector weights and readout non-determination |
| DER-83 | OWE-01 | requires_admission | `S0_lean_core_host` |
| DER-83 | OWE-03 | requires_admission | `S5_additive_cost_target` |
| DER-84 | OWE-01 | requires_admission | `S0_lean_core_host` |
| DER-84 | OWE-03 | requires_admission | `S5_additive_cost_target` |
| DER-85 | OWE-01 | requires_admission | `S0_lean_core_host` |
| DER-85 | OWE-03 | requires_admission | `S5_additive_cost_target` |
| DER-85 | OWE-04 | requires_admission | `M1_carrier_multiplicity` (inherited from DER-62) |
| DER-84 | IMG-03 | supports | the pairing under the law |
| DER-85 | IMG-03 | supports | the quadratic capacity law; the normalizer obstruction |
| DER-85 | IMG-04 | supports | mass partition and bit clause as finite shadows |
| OWE-14 | IMG-03 | gates | reciprocity admitted |
| OWE-15 | IMG-03 | gates | capacity conservation admitted |
| OWE-15 | IMG-04 | gates | capacity conservation admitted |
| OWE-17 | IMG-03 | gates | `√2`-homogeneity admitted |

Acyclicity (Derived from the list): every new edge goes from an existing node or a new DER node to a new node, or from a new node to an IMG node, or from a new DER node to an OWE node that has no outgoing edge to the new nodes; no cycle is introduced. `edges_count`: 433 → 458.

## 5. Updated summary fields

```json
"buckets": {
  "DERIVED": { "count": 78, "definition": "unchanged text" },
  "OWED": { "count": 15, "definition": "unchanged text" },
  "IMAGINED": { "count": 10, "definition": "unchanged text" }
},
"edges_count": 458
```

`lean_inventory` gains three entries:

```json
{ "module": "OmegaCodex.Core", "source": "lean4/OmegaCodex/Core.lean", "receipt": "dag/derivations/06_wdp/lean_receipts/omega_codex_core_verification.json", "theorems_checked": 71, "allowed_axioms": ["Quot.sound", "propext"] },
{ "module": "OmegaCodex.Recovery", "source": "lean4/OmegaCodex/Recovery.lean", "receipt": "dag/derivations/06_wdp/lean_receipts/omega_codex_recovery_verification.json", "theorems_checked": 34, "allowed_axioms": ["Quot.sound", "propext"] },
{ "module": "OmegaCodex.Bridge", "source": "lean4/OmegaCodex/Bridge.lean", "receipt": "dag/derivations/06_wdp/lean_receipts/omega_codex_bridge_verification.json", "theorems_checked": 40, "allowed_axioms": ["Quot.sound", "propext"] }
```

`admissions_catalog` gains three entries:

```json
"reciprocity_admission": "OWE-14",
"capacity_conservation_admission": "OWE-15",
"sqrt2_homogeneity_admission": "OWE-17"
```

`claim_hygiene_scope` becomes:

```json
"claim_hygiene_scope": {
  "supports": "A machine-readable, acyclicity-checked dependency graph separating 78 derived results (checked by 1398 constructive Lean 4.33.0 theorems across 57 modules with 100% theorem coverage and Python 3 standard-library check scripts), 15 explicit admissions and open bridge obligations, and 10 planned downstream Cosmos extensions; the One Way of Seeing seam (DER-83, DER-84, DER-85) records which identities the two recovery moves force once admitted (OWE-14, OWE-15, OWE-17).",
  "does_not_support": "Any claim that the 11 open bridge obligations (OWE-05 through OWE-10, OWE-12 through OWE-17) are unconditionally discharged, that the two recovery moves are derived from the counting cost or from disjoint additivity, that reciprocity forces capacity conservation with two sectors, that simplified or externally stepped models substitute for endogenous source mechanisms, or that finite constructive models establish continuous physical field theories.",
  "narrowest_defensible_claim": "Every node in the 103-node derivation DAG is explicitly typed as DERIVED (78), OWED (15), or IMAGINED (10), all 1398 theorems across 57 Lean modules are bound to SHA-256 receipts with zero sorry and zero Classical.choice, all required admission edges are accounted for, and the counting cost's failure of both recovery moves is kernel-checked.",
  "next_test_needed": "Re-run python scripts/validate_derivation_dag.py --run-checks and OMEGA_TEST_LEAN_MUTATIONS=1 python -m unittest discover -s tests -p \"test_lean_receipts.py\" -v whenever Lean modules, receipts, or DAG nodes are updated; run python scripts/check_omega_codex_seam.py after any change to the seam modules."
}
```

The `all_97_nodes_summary` key is renamed to match the new count only if the validator reads the count from the key name; otherwise the key keeps its name and the three DER and three OWE summaries are appended. Read at implementation.

## 6. Validator run

Scheduled, not run: `python scripts/validate_derivation_dag.py --run-checks` after the three receipts exist. Expected: 103 nodes, 458 edges, acyclic, bucket counts 78/15/10, every `lean_theorems` list matched by its receipt, every `python_checks` path present and exiting 0. The result is reported as the actual output at implementation, together with `OMEGA_TEST_LEAN_MUTATIONS=1 python -m unittest discover -s tests -p "test_lean_receipts.py" -v`.

## 7. Files touched (planned)

| File | Change |
|---|---|
| `dag/derivation_dag.json` | six nodes, 25 edges, four summary fields, three inventory entries, three catalog entries, one sentence appended to IMG-03 |
| `lakefile.toml` | the `OmegaCodex` library |
| `docs/omega_codex_{core,recovery,bridge}_verification.json` | new receipts |
| `scripts/check_primitive_difference.py` | three module registrations with the axiom policy |
| `scripts/check_omega_codex_seam.py`, `tests/test_omega_codex_seam.py` | new |
| `.github/workflows/*` | three `--verify-receipt` calls and the new test file |
| `docs/research_map.md` | one paragraph pointing to `docs/one_way_of_seeing/` (optional; no node renumbering) |

No file is deleted, moved, or renamed; `evidence/` and the migration manifests are untouched.

