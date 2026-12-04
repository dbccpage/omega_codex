# Claim Ledger · Stage 06 · Witnessed Difference Programme (WDP) Core

- **Folder Path**: `dag/derivations/06_wdp/`
- **Place in the Derivation**: Rung 2–5 (Finite Distinction, Relational Retention, Behavioral Quotient, Observer Descent, Guarded History Coherence, and Cochain Transport)
- **Canonical Reading Entry**: [`dag/derivations/06_wdp/route/README.md`](route/README.md)
- **Naming Rule**: Node-prefixed snake_case derivation page `der_<node_number>_<stage_or_domain_slug>_<subject_slug>.md` (for example, `der_163_wdp_completion_relative_2adic_obstruction_moving_witness.md` in `06_wdp` identifies its DAG node ID and exact mathematical subject), paired with evidence receipts under `evidence/lean_receipts/<module>_verification.json` or subfolder packets `der_<id>_<slug>/`. (concrete example: `der_163_wdp_completion_relative_2adic_obstruction_moving_witness.md`)
- **Primary DAG Claims Covered**: 151 (`DERIVED`: 63, `OWED`: 88; status details: `DERIVED_CONDITIONALLY`: 1, `DISCHARGED_PROOF_OBLIGATION`: 46, `LEAN4_AND_RUST_VERIFIED`: 59, `LEAN4_VERIFIED`: 3, `OPEN_PROOF_OBLIGATION`: 40, `PRICED_PROOF_OBLIGATION`: 1, `SUPPLIED_HOST_TERMS`: 1)

## File Inventory Summary

### Role Breakdown

| Role | File Count |
|---|---|
| `derivation_text` | 165 |
| `executable_check` | 3 |
| `fixture` | 1 |
| `historical_archive` | 142 |
| `receipt` | 278 |
| `source_material` | 43 |

### Edition Breakdown

| Edition | File Count |
|---|---|
| `active_codex` | 446 |
| `historical_intake` | 36 |
| `recovered_source` | 8 |
| `tfqm_pinned` | 142 |

## Five-Question Canonical Claim Records

Every claim assigned primarily to `dag/derivations/06_wdp/` is documented below with its exact node ID, `bucket`, `status_detail`, and `holds_on` terms, answering the five canonical questions:
1. What exactly is the statement, and on what terms (`holds_on`) does it hold?
2. Which input nodes does it use, and what do their typed edges mean here?
3. What argument, construction, or counterexample gets from those inputs to the result?
4. Which named theorem or executable check verifies which part, and where is its receipt?
5. What remains conditional, unverified, or owed?

---

### `DER-83` · Counting Cost Forced on a Declared Sector List, Two-Sector Counting Account Reaching 4, One-Way Independence, Signed-Permutation Bookkeeping, and the Dual Bound on a Sector List

- **Code**: `OWS-CORE-COUNTING-COST-ACCOUNT-INDEPENDENCE-BOOKKEEPING` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`, `S5_additive_cost_target`
- **1. Statement and Terms (`holds_on`)**:
  In lean/OmegaCodex/Core.lean: on a declared repeat-free sector list, a cost that is disjoint-support additive, nonnegatively homogeneous, and sign-symmetric equals the counting cost with weights read off single cuts (counting_cost_forced, cost_head, decompose), and weights are equal along any cost-preserving relabeling (weight_equal_along_relabeling); a probe within the declared weights never reads more than the counting cost on a sector list (sector_bound, pairingOn_le_costOn) and on two sectors (pairing_le_countCost); the two-sector counting account with stagings (1, 0), (0, 1) and probes (1, 1), (1, -1) has correlators (1, 1, 1, -1), readout sum 4, basis defect +4, nonnegative normalized tables with both marginals 1/2 (pr_correlators, pr_account_reaches_four, basis_defect_four, prob4_nonneg, prob4_normalized, prob4_marginal_left, prob4_marginal_right), and its comparison changes the total cost pair-dependently (comparison_changes_total); (1, 0) is independent of (1, -1) for every rational multiple while the reverse fails at a = -1, b = 1, (1, 0) is read at full cost by the family (1, s) and (1, -1) by one probe only (e1_independent_of_fminus, fminus_not_independent_of_e1, e1_certificate_family, fminus_certificate_unique); nonnegative pairs are self-dual and split with zero pairing (nonneg_pairs_self_dual, nonneg_pair_splits); an additive, sign-respecting, cost-preserving map of the two-sector counting account sends the two unit stagings to one of the eight signed permutation pairs (signed_permutation_of_counting_invariant, counting_symmetries_are_signed_permutations); the counting cost doubles under the double map and the counting capacity scales by 4 (countCost_double, countCapacity_doubling); the third-order sum of iabs vanishes on nonnegative values (iabs_third_order_sum_zero). Declared: the sector list, the three cost laws, the probe bound, the readout prescription prob4.
  *Terms required*: `S0_lean_core_host`, `S5_additive_cost_target`.
- **2. Input Nodes and Typed Edges**:
  - `DER-27` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Orbit-constant weights in list form (weight_equal_along_relabeling).*
  - `DER-14` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Signed permutations of sectors preserve the counting cost.*
  - `DER-51` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Dual bound in list form (pairingOn_le_costOn).*
  - `DER-01` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Two positions of the cut supply the two sectors Bool.*
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Requires Lean core host S0_lean_core_host.*
  - `OWE-03` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Requires additive cost target S5_additive_cost_target.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `OmegaCodex.Core` (`fm/lean/OmegaCodex/Core.lean`) and Rust implementation `code/rust/src/spine/information/counting_account.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`, `S5_additive_cost_target`) and upstream inputs without `Classical.choice` or `sorryAx`: In lean/OmegaCodex/Core.lean: on a declared repeat-free sector list, a cost that is disjoint-support additive, nonnegatively homogeneous, and sign-symmetric equals the counting cost with weights read off single cuts (counting_cost_forced, cost_head, decompose), and weights are equal along any cost-preserving relabeling (weight_equal_along_relabeling); a probe within the declared weights never reads more than the counting cost on a sector list (sector_bound, pairingOn_le_costOn) and on two sectors (pairing_le_countCost); the two-sector counting account with stagings (1, 0), (0, 1) and probes (1, 1), (1, -1) has correlators (1, 1, 1, -1), readout sum 4, basis defect +4, nonnegative normalized tables with both marginals 1/2 (pr_correlators, pr_account_reaches_four, basis_defect_four, prob4_nonneg, prob4_normalized, prob4_marginal_left, prob4_marginal_right), and its comparison changes the total cost pair-dependently (comparison_changes_total); (1, 0) is independent of (1, -1) for every rational multiple while the reverse fails at a = -1, b = 1, (1, 0) is read at full cost by the family (1, s) and (1, -1) by one probe only (e1_independent_of_fminus, fminus_not_independent_of_e1, e1_certificate_family, fminus_certificate_unique); nonnegative pairs are self-dual and split with zero pairing (nonneg_pairs_self_dual, nonneg_pair_splits); an additive, sign-respecting, cost-preserving map of the two-sector counting account sends the two unit stagings to one of the eight signed permutation pairs (signed_permutation_of_counting_invariant, counting_symmetries_are_signed_permutations); the counting cost doubles under the double map and the counting capacity scales by 4 (countCost_double, countCapacity_doubling); the third-order sum of iabs vanishes on nonnegative values (iabs_third_order_sum_zero). Declared: the sector list, the three cost laws, the probe bound, the readout prescription prob4.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (71)**: `vadd_comm`, `vsub_eq_neg_vsub`, `vsub_eq_vadd_vneg`, `vadd_vzero`, `vsub_vzero`, `vzero_vadd`, `vzero_vsub`, `vadd_self`, `vsub_self`, `vadd_vneg_self`, `vadd_vsub_self`, `vsub_vadd_vsub`, `vadd_vadd_right`, `vsub_vadd_right`, `vadd_vsub_right`, `vsub_vsub_right`, `vadd_vadd_vadd`, `vsub_vadd_vadd`, `vadd_vsub_vsub`, `vsub_vsub_vsub`, `vsmul_zero_cast`, `vsmul_succ`, `vsmul_neg`, `four_sq`, `cost_vzero`, ... (71 total declarations)
  - **Lean verification receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/omega_codex_core_verification.json`
  - **Executable Rust checks (4)**: `code/rust/src/checks/checks_g06/src/bin/check_omega_codex_seam.rs`, `code/rust/src/checks/checks_g08/tests/test_one_way_of_seeing.rs`, `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`, `code/rust/tests/spine/information.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/08_spine/one_way_of_seeing/02_glossary.md`, `dag/derivations/08_spine/one_way_of_seeing/seam_slices.md`, `dag/derivations/08_spine/one_way_of_seeing/03_master_chain.md`, `dag/derivations/06_wdp/der_83/evidence/04_module_map.md`, `dag/derivations/06_wdp/der_83_ows_core_counting_cost_account_independence_bookkeeping.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`, `OWE-03`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/OmegaCodex/Core.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-84` · Capacity Bound as an Integer Inequality and the Two Recovery Moves over Abstract Comparison Data: Upper Half to Law, Law to Bit Clause and S^2 <= 8, Law to Reciprocity, Polarized Pairing without Continuity

- **Code**: `OWS-RECOVERY-CAPACITY-BOUND-AND-TWO-MOVES` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`, `S5_additive_cost_target`
- **1. Statement and Terms (`holds_on`)**:
  In lean/OmegaCodex/Recovery.lean, over stagings S -> Int with pointwise operations and a capacity map cap : Staging S -> Int (ordered target Int, declared): (p + q)^2 <= 2 (p^2 + q^2) and the bit clause (e00 + e10)^2 + (e01 - e11)^2 <= 4 gives (e00 + e01 + e10 - e11)^2 <= 8 (sq_sum_le_twice, chsh_sq_le_eight_of_bitClause); the counting table (1, 1, 1, -1) violates the clause with value 8 while the all-agree table meets it with 4, and the correlators of the two-sector counting account violate it (counting_table_violates_bitClause, all_agree_table_meets_bitClause, counting_table_capacity_eight, counting_account_violates_bitClause); the upper half of the law with doubling gives the full law (law_of_upper_half); from the law: cap vzero = 0, evenness, doubling (cap_vzero, cap_vneg, cap_double), the polarized pairing pol u v = cap (u + v) - cap (u - v) is symmetric, additive in each argument, integer-homogeneous, and satisfies pol u u = 4 cap u (pol_symm, pol_double_right, pol_add_left, pol_add_right, pol_vzero_left, pol_vneg_left, pol_smul_nat, pol_smul_left, pol_smul_right, pol_self, cap_smul_sq, cap_expand); under the law and nonnegativity, independence with cleared denominators holds iff the polarized pairing vanishes, hence reciprocity (le_mul_of_nonneg_of_one_le, mul_le_neg_of_nonneg_of_le_neg_one, pol_eq_zero_of_independent, independent_of_pol_zero, independent_iff_pol_zero, reciprocity_of_law); for additive probes bounded by the capacity and stagings of capacity at most 1, the law gives the bit clause and S^2 <= 8 (bit_clause_of_law, chsh_sq_le_eight_of_law). No continuity and no ordering beyond Int is used. The law and reciprocity themselves are Props, not derived here (OWE-14, OWE-15).
  *Terms required*: `S0_lean_core_host`, `S5_additive_cost_target`.
- **2. Input Nodes and Typed Edges**:
  - `DER-83` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *OmegaCodex.Recovery imports OmegaCodex.Core.*
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Requires Lean core host S0_lean_core_host.*
  - `OWE-03` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Requires additive cost target S5_additive_cost_target.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `OmegaCodex.Recovery` (`fm/lean/Math/OmegaCodex/Recovery.lean`) and Rust implementation `code/rust/src/spine/information/recovery_two_moves.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`, `S5_additive_cost_target`) and upstream inputs without `Classical.choice` or `sorryAx`: In lean/OmegaCodex/Recovery.lean, over stagings S -> Int with pointwise operations and a capacity map cap : Staging S -> Int (ordered target Int, declared): (p + q)^2 <= 2 (p^2 + q^2) and the bit clause (e00 + e10)^2 + (e01 - e11)^2 <= 4 gives (e00 + e01 + e10 - e11)^2 <= 8 (sq_sum_le_twice, chsh_sq_le_eight_of_bitClause); the counting table (1, 1, 1, -1) violates the clause with value 8 while the all-agree table meets it with 4, and the correlators of the two-sector counting account violate it (counting_table_violates_bitClause, all_agree_table_meets_bitClause, counting_table_capacity_eight, counting_account_violates_bitClause); the upper half of the law with doubling gives the full law (law_of_upper_half); from the law: cap vzero = 0, evenness, doubling (cap_vzero, cap_vneg, cap_double), the polarized pairing pol u v = cap (u + v) - cap (u - v) is symmetric, additive in each argument, integer-homogeneous, and satisfies pol u u = 4 cap u (pol_symm, pol_double_right, pol_add_left, pol_add_right, pol_vzero_left, pol_vneg_left, pol_smul_nat, pol_smul_left, pol_smul_right, pol_self, cap_smul_sq, cap_expand); under the law and nonnegativity, independence with cleared denominators holds iff the polarized pairing vanishes, hence reciprocity (le_mul_of_nonneg_of_one_le, mul_le_neg_of_nonneg_of_le_neg_one, pol_eq_zero_of_independent, independent_of_pol_zero, independent_iff_pol_zero, reciprocity_of_law); for additive probes bounded by the capacity and stagings of capacity at most 1, the law gives the bit clause and S^2 <= 8 (bit_clause_of_law, chsh_sq_le_eight_of_law). No continuity and no ordering beyond Int is used. The law and reciprocity themselves are Props, not derived here (OWE-14, OWE-15).
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (34)**: `int_sq_nonneg`, `sq_sum_le_twice`, `chsh_sq_le_eight_of_bitClause`, `counting_table_violates_bitClause`, `all_agree_table_meets_bitClause`, `counting_table_capacity_eight`, `counting_account_violates_bitClause`, `law_of_upper_half`, `cap_vzero`, `cap_vneg`, `cap_double`, `pol_symm`, `pol_double_right`, `pol_add_left`, `pol_add_right`, `pol_vzero_left`, `pol_vneg_left`, `pol_smul_nat`, `pol_smul_left`, `pol_smul_right`, `pol_self`, `cap_smul_sq`, `cap_expand`, `le_mul_of_nonneg_of_one_le`, `mul_le_neg_of_nonneg_of_le_neg_one`, ... (34 total declarations)
  - **Lean verification receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/omega_codex_recovery_verification.json`
  - **Executable Rust checks (4)**: `code/rust/src/checks/checks_g06/src/bin/check_omega_codex_seam.rs`, `code/rust/src/checks/checks_g08/tests/test_one_way_of_seeing.rs`, `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`, `code/rust/tests/spine/information.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/08_spine/one_way_of_seeing/02_glossary.md`, `dag/derivations/08_spine/one_way_of_seeing/seam_slices.md`, `dag/derivations/08_spine/one_way_of_seeing/03_master_chain.md`, `dag/derivations/06_wdp/der_84_ows_recovery_capacity_bound_and_two_moves.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`, `OWE-03`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/OmegaCodex/Recovery.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-85` · Pair Scalars a + b sqrt 2, Readout Non-Selection (Quartic and Conjugate Rivals, 625-Pair Grid), the Quadratic Capacity Law from the Two-Point Identity, the Gram Pairing as Polarization, the 2-Adic Normalizer Obstruction, and Finite Forms of Three Negative Boundaries

- **Code**: `OWS-BRIDGE-PAIR-SCALARS-READOUT-NONSELECTION-AND-ONE-MECHANISM` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`, `S5_additive_cost_target`, `M1_carrier_multiplicity`
- **1. Statement and Terms (`holds_on`)**:
  In lean/OmegaCodex/Bridge.lean, with the pair type Rt2 for a + b sqrt 2 (product, conjugation, decidable positivity; sqrt2_squares_to_two, conj_involutive, sqrt2_times, rt2double_add): on (3, 4, 0)/5 the quartic total moves from 337/625 = 1348/2500 to 9608/10000 = 2402/2500 under the two-sector comparison while the quadratic total stays 1 (quartic_rival_not_conserved); on the conjugate state (-(3 + 8 sqrt 2)/17, (12 - 2 sqrt 2)/17) the quadratic, conjugate, and midpoint readouts sum to 1 with sector weights (137 +- 48 sqrt 2)/289 and (152 -+ 48 sqrt 2)/289, the midpoint reads 1 + sqrt 2 to 3 and 3 + 2 sqrt 2 to 17 (conjugate_state_divergence), and the conjugate readout reverses the order declared by the cost on (sqrt 2 - 1, 1) (conjugate_readout_reverses_order); the quadratic readout conserves the comparison total on all pair scalars and is sqrt 2-homogeneous (cross_identity, quadratic_readout_conserves, quadratic_readout_sqrt2_homogeneous, quadratic_readout_conserves_normalized, quadratic_readout_is_sqrt2_homogeneous), and all three readouts conserve on the 625-pair grid (conservation_on_grid, conjugate_sqrt2_homogeneous_on_grid); the two-sector quadratic capacity satisfies the law as DER-62's two-point identity per sector, is nonnegative, and is reciprocal (quadCapacity_conserves, quadCapacity_nonneg, quadCapacity_reciprocity) while the counting capacity violates the law at (e1, e2) (countCapacity_violates_law); DER-61's pairing is the polarization of its own self-pairing and that self-pairing satisfies the law (polarization_identity, sum_sq_identity, gram_pairing_is_polarization, gram_capacity_conserves); no integer scalar squares to 2 and none normalizes the shared part of e1, e2 (no_integer_scalar_squares_to_two via DER-62's int_two_mul_sq_ne_sq, shared_part_has_no_integer_normalizer); under the law the polarized pairing exists with symmetry, additivity, integer homogeneity and pol u u = 4 cap u (pairing_from_law). Finite boundaries: the third-order sum of the counting cost vanishes on nonnegative stagings while the same cost reaches 4 (counting_third_order_sum_zero with DER-83's pr_account_reaches_four); an indefinite capacity satisfies the law and is nonnegative on e1, e2, e1 + e2 but negative on e1 - e2 (indefinite_capacity_conserves, weak_positivity_does_not_give_pairing); no cost-preserving symmetry of the counting account sends e1 to (1, 1) (no_counting_symmetry_mixes_sectors). Declared: the fixed embedding of pair scalars; the continuous statements of the boundaries stay Supplied.
  *Terms required*: `S0_lean_core_host`, `S5_additive_cost_target`, `M1_carrier_multiplicity`.
- **2. Input Nodes and Typed Edges**:
  - `DER-84` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *OmegaCodex.Bridge imports OmegaCodex.Recovery.*
  - `DER-62` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Bridge imports parseval_two_point_identity and int_two_mul_sq_ne_sq.*
  - `DER-61` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Bridge imports observerPairing, dot, and GroupHom.map_add.*
  - `DER-60` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Signed completion operations through DER-61.*
  - `DER-51` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Receipt and polarized pairing compared in pairing_from_law.*
  - `DER-50` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Sector weights and readout non-determination.*
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Requires Lean core host S0_lean_core_host.*
  - `OWE-03` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Requires additive cost target S5_additive_cost_target.*
  - `OWE-04` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Requires carrier multiplicity M1_carrier_multiplicity.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `OmegaCodex.Bridge` (`fm/lean/Math/OmegaCodex/Bridge.lean`) and Rust implementation `code/rust/src/spine/information/pair_scalars.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`, `S5_additive_cost_target`, `M1_carrier_multiplicity`) and upstream inputs without `Classical.choice` or `sorryAx`: In lean/OmegaCodex/Bridge.lean, with the pair type Rt2 for a + b sqrt 2 (product, conjugation, decidable positivity; sqrt2_squares_to_two, conj_involutive, sqrt2_times, rt2double_add): on (3, 4, 0)/5 the quartic total moves from 337/625 = 1348/2500 to 9608/10000 = 2402/2500 under the two-sector comparison while the quadratic total stays 1 (quartic_rival_not_conserved); on the conjugate state (-(3 + 8 sqrt 2)/17, (12 - 2 sqrt 2)/17) the quadratic, conjugate, and midpoint readouts sum to 1 with sector weights (137 +- 48 sqrt 2)/289 and (152 -+ 48 sqrt 2)/289, the midpoint reads 1 + sqrt 2 to 3 and 3 + 2 sqrt 2 to 17 (conjugate_state_divergence), and the conjugate readout reverses the order declared by the cost on (sqrt 2 - 1, 1) (conjugate_readout_reverses_order); the quadratic readout conserves the comparison total on all pair scalars and is sqrt 2-homogeneous (cross_identity, quadratic_readout_conserves, quadratic_readout_sqrt2_homogeneous, quadratic_readout_conserves_normalized, quadratic_readout_is_sqrt2_homogeneous), and all three readouts conserve on the 625-pair grid (conservation_on_grid, conjugate_sqrt2_homogeneous_on_grid); the two-sector quadratic capacity satisfies the law as DER-62's two-point identity per sector, is nonnegative, and is reciprocal (quadCapacity_conserves, quadCapacity_nonneg, quadCapacity_reciprocity) while the counting capacity violates the law at (e1, e2) (countCapacity_violates_law); DER-61's pairing is the polarization of its own self-pairing and that self-pairing satisfies the law (polarization_identity, sum_sq_identity, gram_pairing_is_polarization, gram_capacity_conserves); no integer scalar squares to 2 and none normalizes the shared part of e1, e2 (no_integer_scalar_squares_to_two via DER-62's int_two_mul_sq_ne_sq, shared_part_has_no_integer_normalizer); under the law the polarized pairing exists with symmetry, additivity, integer homogeneity and pol u u = 4 cap u (pairing_from_law). Finite boundaries: the third-order sum of the counting cost vanishes on nonnegative stagings while the same cost reaches 4 (counting_third_order_sum_zero with DER-83's pr_account_reaches_four); an indefinite capacity satisfies the law and is nonnegative on e1, e2, e1 + e2 but negative on e1 - e2 (indefinite_capacity_conserves, weak_positivity_does_not_give_pairing); no cost-preserving symmetry of the counting account sends e1 to (1, 1) (no_counting_symmetry_mixes_sectors). Declared: the fixed embedding of pair scalars; the continuous statements of the boundaries stay Supplied.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (40)**: `sqrt2_squares_to_two`, `conj_involutive`, `sqrt2_times`, `rt2double_add`, `quartic_rival_not_conserved`, `conjugate_state_divergence`, `conjugate_readout_reverses_order`, `cross_identity`, `quadratic_readout_conserves`, `quadratic_readout_sqrt2_homogeneous`, `quadratic_readout_conserves_normalized`, `quadratic_readout_is_sqrt2_homogeneous`, `conservation_on_grid`, `conjugate_sqrt2_homogeneous_on_grid`, `quadCapacity_conserves`, `quadCapacity_nonneg`, `quadCapacity_reciprocity`, `countCapacity_violates_law`, `polarization_identity`, `sum_sq_identity`, `gram_pairing_is_polarization`, `gram_capacity_conserves`, `no_integer_scalar_squares_to_two`, `shared_part_has_no_integer_normalizer`, `pairing_from_law`, ... (40 total declarations)
  - **Lean verification receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/omega_codex_bridge_verification.json`
  - **Executable Rust checks (4)**: `code/rust/src/checks/checks_g06/src/bin/check_omega_codex_seam.rs`, `code/rust/src/checks/checks_g08/tests/test_one_way_of_seeing.rs`, `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`, `code/rust/tests/spine/information.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/08_spine/one_way_of_seeing/02_glossary.md`, `dag/derivations/08_spine/one_way_of_seeing/seam_slices.md`, `dag/derivations/08_spine/one_way_of_seeing/03_master_chain.md`, `dag/derivations/06_wdp/der_85/evidence/06_upstream_map.md`, `dag/derivations/06_wdp/der_85_ows_bridge_pair_scalars_readout_nonselection_and_one_mechanism.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`, `OWE-03`, `OWE-04`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/OmegaCodex/Bridge.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-17` · sqrt 2-Homogeneity of a Readout on Pair Scalars as a Priced Admission

- **Code**: `OWS-SQRT2-HOMOGENEITY-ADMISSION` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16116` · **Holds On (`holds_on`)**: `sqrt2_homogeneity_terms`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16116 on the stated terms. Every pair-valued readout on Z[sqrt(2)] satisfying the parallelogram identity and monotonicity along positive scalar rays satisfies Sqrt2Homogeneous. Both integer Pell comparisons and the Archimedean argument use the actual ordered pair carrier. Squaring the first coordinate satisfies the law alone and refutes the conclusion at one. Historical obligation: OWED: Sqrt2Homogeneous g := forall x, g (sqrt2 * x) = 2 * g x on pair scalars (lean/OmegaCodex/Bridge.lean) enters as an admission for an abstract readout or capacity that satisfies the law. Price: one identity for one scalar; it is needed only where the normalized comparison (division by sqrt 2) is used; it is refuted by any readout failing it. Where it is derived: the quadratic readout (DER-85: quadratic_readout_sqrt2_homogeneous); where it is witnessed: the conjugate readout on the 25-pair grid (DER-85: conjugate_sqrt2_homogeneous_on_grid). The ordering argument that would force it for every law-satisfying readout is not written natively.
  *Terms required*: `sqrt2_homogeneity_terms`.
- **2. Input Nodes and Typed Edges**:
  - `DER-85` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Quadratic readout satisfies sqrt 2-homogeneity; abstract law requires OWE-17.*
  - `DER-16116` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *DER-16116 answers the stated obligation on the documented domain.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`sqrt2_homogeneity_terms`) by `DER-16116` (`DER-16116` (`WitnessedDifference.OrderedPairReadout`: `ext`, `law_zero`, `scale_succ`, `unscale_step`)). Retrieve `DER-16116` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16116 on the stated terms. Every pair-valued readout on Z[sqrt(2)] satisfying the parallelogram identity and monotonicity along positive scalar rays satisfies Sqrt2Homogeneous. Both integer Pell comparisons and the Archimedean argument use the actual ordered pair carrier. Squaring the first coordinate satisfies the law alone and refutes the conclusion at one. Historical obligation: OWED: Sqrt2Homogeneous g := forall x, g (sqrt2 * x) = 2 * g x on pair scalars (lean/OmegaCodex/Bridge.lean) enters as an admission for an abstract readout or capacity that satisfies the law. Price: one identity for one scalar; it is needed only where the normalized comparison (division by sqrt 2) is used; it is refuted by any readout failing it. Where it is derived: the quadratic readout (DER-85: quadratic_readout_sqrt2_homogeneous); where it is witnessed: the conjugate readout on the 25-pair grid (DER-85: conjugate_sqrt2_homogeneous_on_grid). The ordering argument that would force it for every law-satisfying readout is not written natively.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (3)**: `quadratic_readout_sqrt2_homogeneous`, `quadratic_readout_is_sqrt2_homogeneous`, `conjugate_sqrt2_homogeneous_on_grid`
  - **Lean verification receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/omega_codex_bridge_verification.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g06/src/bin/check_omega_codex_seam.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/08_spine/one_way_of_seeing/02_glossary.md`, `dag/derivations/08_spine/one_way_of_seeing/seam_slices.md`, `dag/derivations/08_spine/ready_obligations_2026_11_20.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`sqrt2_homogeneity_terms`) by `DER-16116`. Retrieve `DER-16116` for its exact statement, terms, and evidence.

---

### `DER-166` · Bounded census: two-occupant exchange rephasing on all 1,098 labelled graphs with 2 to 5 sites

- **Code**: `FINITE-COMPUTATION-TWO-OCCUPANT-EXCHANGE-SIGN-INDEX` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  FINITE_COMPUTATION. Enumerated every labelled simple graph on 2, 3, 4 and 5 sites (2+8+64+1024 = 1098, edgeless included, no isomorphism quotient); for each, built the configuration graph on sorted two-occupant configurations (hop along a graph edge, ordered-occupancy sign; label true when the amplitude is +1) and searched for a diagonal +1/-1 rephasing. Each verdict carries a certificate re-verified by an independent function: a rephasing (edge by edge) or a closed configuration walk with odd label xor (step by step). Cost measure: graphs examined, 1098. Counts: 249 bipartite and rephasable, 177 bipartite and obstructed, 672 nonbipartite and obstructed, 0 nonbipartite and rephasable. Observed on these 1,098 graphs: the search verdict equals the condition that every site component is a path or isolated site (249 such graphs, 0 disagreements between two independent code paths); an exhaustive assignment search agrees on the 74 graphs with at most 4 sites. The condition bipartite alone disagrees with the search on 177 graphs; the smallest is the 4-site star with edges (0,1),(0,2),(0,3). The odd certificates instantiate odd_closed_walk_no_gauge of DER-155, and the 330 fundamental closed walks of the rephasable graphs are instances of even_of_gauge; the certificate here is any nonempty closed walk with odd xor, whereas the legacy one is a simple cycle of length at least 4; the configuration-graph construction is not in that module. A pass does not show any statement for 6 or more sites, a general rephasability criterion, other occupant numbers, other basis changes or other coefficient conventions. Source: research/exchange_coefficients/ (bipartite_index.py, EXCHANGE_SIGN_INDEX.md) at 19L57G1@217130a.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `DER-155` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *The finite computation instantiates 2 statements of this module at a stated bound and extends none of them beyond it.*
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *The check is stated on the carrier of the Lean statements it instantiates, which name S0_lean_core_host.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.SignedGraphBalance` (`fm/lean/Math/WitnessedDifference/SignedGraphBalance.lean`) and Rust implementation `code/rust/src/spine/distinction.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: FINITE_COMPUTATION. Enumerated every labelled simple graph on 2, 3, 4 and 5 sites (2+8+64+1024 = 1098, edgeless included, no isomorphism quotient); for each, built the configuration graph on sorted two-occupant configurations (hop along a graph edge, ordered-occupancy sign; label true when the amplitude is +1) and searched for a diagonal +1/-1 rephasing. Each verdict carries a certificate re-verified by an independent function: a rephasing (edge by edge) or a closed configuration walk with odd label xor (step by step). Cost measure: graphs examined, 1098. Counts: 249 bipartite and rephasable, 177 bipartite and obstructed, 672 nonbipartite and obstructed, 0 nonbipartite and rephasable. Observed on these 1,098 graphs: the search verdict equals the condition that every site component is a path or isolated site (249 such graphs, 0 disagreements between two independent code paths); an exhaustive assignment search agrees on the 74 graphs with at most 4 sites. The condition bipartite alone disagrees with the search on 177 graphs; the smallest is the 4-site star with edges (0,1),(0,2),(0,3). The odd certificates instantiate odd_closed_walk_no_gauge of DER-155, and the 330 fundamental closed walks of the rephasable graphs are instances of even_of_gauge; the certificate here is any nonempty closed walk with odd xor, whereas the legacy one is a simple cycle of length at least 4; the configuration-graph construction is not in that module. A pass does not show any statement for 6 or more sites, a general rephasability criterion, other occupant numbers, other basis changes or other coefficient conventions. Source: research/exchange_coefficients/ (bipartite_index.py, EXCHANGE_SIGN_INDEX.md) at 19L57G1@217130a.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (2)**: `odd_closed_walk_no_gauge`, `even_of_gauge`
  - **Lean verification receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_signed_graph_balance_verification.json`
  - **Executable Rust checks (3)**: `code/rust/src/checks/checks_g06/src/bin/check_exchange_sign_index.rs`, `code/rust/src/checks/checks_g06/tests/test_check_exchange_sign_index.rs`, `code/rust/tests/spine/distinction.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/integration/legacy_2026-11-09/WAVE4_REPORT.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/SignedGraphBalance.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-23` · Readings of the stake rules E2, E5, E6, E7 and E9 and their invariance under regime isomorphism

- **Code**: `STAKE-RULES-E2-E5-E6-E7-E9-READINGS-ISO-INVARIANCE` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16039` · **Holds On (`holds_on`)**: `stake_rule_readings_terms`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16039. The pinned E2, E5, E6, E7 and E9 verdict functions induce apart and same readings. Cardinalities of finite well-formed marked-context profiles, orbit membership and class count are preserved by regime isomorphisms, giving reading_carried for every rule on every in-range pair.
  *Terms required*: `stake_rule_readings_terms`.
- **2. Input Nodes and Typed Edges**:
  - `DER-135` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The genesis transport module carries readings for four of the nine rules and records the other five as having none.*
  - `DER-16039` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *The pinned E2, E5, E6, E7 and E9 verdict functions induce apart and same readings. Cardinalities of finite well-formed marked-context profiles, orbit membership and class count are preserved by regime isomorphisms, giving reading_carried for every rule on every in-range pair.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`stake_rule_readings_terms`) by `DER-16039` (`DER-16039` (`WitnessedDifference.StakeMenuTransport`: `unique_spec`, `mem_profile`, `profile_le`, `profile_card_iso`)). Retrieve `DER-16039` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16039. The pinned E2, E5, E6, E7 and E9 verdict functions induce apart and same readings. Cardinalities of finite well-formed marked-context profiles, orbit membership and class count are preserved by regime isomorphisms, giving reading_carried for every rule on every in-range pair.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16039`
  - **Lean verification receipt**: `see discharging node(s) `DER-16039``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16039`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/integration/legacy_2026-11-09/WAVE4_OWED.md`, `dag/derivations/06_wdp/stake_menu_and_demand.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`stake_rule_readings_terms`) by `DER-16039`. Retrieve `DER-16039` for its exact statement, terms, and evidence.

---

### `OWE-25` · Label-map capability separating stake rules that read one observable (finer capability count)

- **Code**: `RULE-LABEL-MAP-CAPABILITY-FINER-COUNT` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16039` · **Holds On (`holds_on`)**: `rule_label_map_capability_terms`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16039. Adding the verdict function to the observable list distinguishes E3/E4 and E2/E7. For declaring an engine among the 144 members of allEngines, the least refined capability count is seven, attained by minEngineE1.
  *Terms required*: `rule_label_map_capability_terms`.
- **2. Input Nodes and Typed Edges**:
  - `DER-135` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The module states that E3 and E4 differ in demand verdicts while giving them one observable, which a finer capability count would have to separate.*
  - `DER-74` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The engine declaration module counts observables per rule and so gives E3 and E4 equal counts.*
  - `DER-16039` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Adding the verdict function to the observable list distinguishes E3/E4 and E2/E7. For declaring an engine among the 144 members of allEngines, the least refined capability count is seven, attained by minEngineE1.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`rule_label_map_capability_terms`) by `DER-16039` (`DER-16039` (`WitnessedDifference.StakeMenuTransport`: `unique_spec`, `mem_profile`, `profile_le`, `profile_card_iso`)). Retrieve `DER-16039` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16039. Adding the verdict function to the observable list distinguishes E3/E4 and E2/E7. For declaring an engine among the 144 members of allEngines, the least refined capability count is seven, attained by minEngineE1.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16039`
  - **Lean verification receipt**: `see discharging node(s) `DER-16039``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16039`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/integration/legacy_2026-11-09/WAVE4_OWED.md`, `dag/derivations/06_wdp/stake_menu_and_demand.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`rule_label_map_capability_terms`) by `DER-16039`. Retrieve `DER-16039` for its exact statement, terms, and evidence.

---

### `OWE-28` · Holonomy Criterion for Natural Sections Without the Constant-Roots Hypothesis (Choice-Priced)

- **Code**: `NATURAL-SECTION-HOLONOMY-WITHOUT-ROOT-CHOICE` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16040` · **Holds On (`holds_on`)**: `holonomy_root_choice_terms`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16040. For arbitrary HFamily, unrestricted gluing selects representatives of every setoid and entails excluded middle. The three-element Heyting chain separates weak excluded middle from excluded middle at the propositional level. A choice operation suffices for unrestricted gluing, and ClassicalComponentGluing supplies a checked classical host instance. DER-14502 gives the exact WLEM equivalence for sign families. No equivalence between unrestricted gluing and excluded middle is asserted.
  *Terms required*: `holonomy_root_choice_terms`.
- **2. Input Nodes and Typed Edges**:
  - `DER-132` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The holonomy criterion section_iff_loops_fixed carries a constant-roots hypothesis and leaves the statement without it uncarried.*
  - `DER-361` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Gives a conditional construction and a lower bound on unrestricted gluing.*
  - `DER-14502` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Establishes unrestrictedGluing_on_signFamilies_iff_wlem and the 5-element Fork5 Heyting separation, retiring holonomy_root_choice_terms as PRICED (WLEM / DER-14502) while leaving sufficiency on arbitrary HFamily open.*
  - `DER-16040` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *For arbitrary HFamily, unrestricted gluing selects representatives of every setoid and entails excluded middle. The three-element Heyting chain separates weak excluded middle from excluded middle at the propositional level. A choice operation suffices for unrestricted gluing, and ClassicalComponentGluing supplies a checked classical host instance. DER-14502 gives the exact WLEM equivalence for sign families. No equivalence between unrestricted gluing and excluded middle is asserted.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`holonomy_root_choice_terms`) by `DER-16040` (`DER-16040` (`WitnessedDifference.TraceAndGluing`: `no_trace_classifier`, `overlapping_allocation`, `independent_iff_disjoint`, `independent_ten_slot_floor`)). Retrieve `DER-16040` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16040. For arbitrary HFamily, unrestricted gluing selects representatives of every setoid and entails excluded middle. The three-element Heyting chain separates weak excluded middle from excluded middle at the propositional level. A choice operation suffices for unrestricted gluing, and ClassicalComponentGluing supplies a checked classical host instance. DER-14502 gives the exact WLEM equivalence for sign families. No equivalence between unrestricted gluing and excluded middle is asserted.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16040`
  - **Lean verification receipt**: `see discharging node(s) `DER-16040``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16040`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/08_spine/der_361_component_holonomy_and_weak_excluded_middle.md`, `dag/derivations/integration/legacy_2026-11-09/WAVE4_OWED.md`, `dag/derivations/08_spine/der_14500_cohomology_stage5.md`, `dag/derivations/06_wdp/visible_trace_and_component_gluing.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`holonomy_root_choice_terms`) by `DER-16040`. Retrieve `DER-16040` for its exact statement, terms, and evidence.

---

### `OWE-39` · Whether two-way demand transport along every rung isomorphism forces a uniform stake

- **Code**: `STAKE-UNIFORM-NECESSITY-FOR-TWO-WAY-DEMAND-TRANSPORT` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16039` · **Holds On (`holds_on`)**: `stake_weaker_than_uniform_terms`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16039. A stake constant on increasing pairs transports HasDemand in both directions under every regime isomorphism. Apart on increasing pairs and Free otherwise is a concrete nonuniform stake satisfying that transport.
  *Terms required*: `stake_weaker_than_uniform_terms`.
- **2. Input Nodes and Typed Edges**:
  - `DER-106` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *RungIso carries demand transport under Uniform and the forward direction under LabelPreserved, and leaves undecided whether Uniform is necessary.*
  - `DER-16039` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *A stake constant on increasing pairs transports HasDemand in both directions under every regime isomorphism. Apart on increasing pairs and Free otherwise is a concrete nonuniform stake satisfying that transport.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`stake_weaker_than_uniform_terms`) by `DER-16039` (`DER-16039` (`WitnessedDifference.StakeMenuTransport`: `unique_spec`, `mem_profile`, `profile_le`, `profile_card_iso`)). Retrieve `DER-16039` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16039. A stake constant on increasing pairs transports HasDemand in both directions under every regime isomorphism. Apart on increasing pairs and Free otherwise is a concrete nonuniform stake satisfying that transport.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16039`
  - **Lean verification receipt**: `see discharging node(s) `DER-16039``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16039`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/integration/legacy_2026-11-09/WAVE4_OWED.md`, `dag/derivations/06_wdp/stake_menu_and_demand.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`stake_weaker_than_uniform_terms`) by `DER-16039`. Retrieve `DER-16039` for its exact statement, terms, and evidence.

---

### `OWE-110` · Operational bridge for the exchange sign: an observation that does not contain the character determines which character it realises

- **Code**: `ASS-OBSERVATION-TO-CHARACTER-CONNECTOR` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16101` · **Holds On (`holds_on`)**: `exchange_observation_character_connector`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16101 on the stated terms. For the stated sum/difference port model a record returns a character exactly when its fit is unique. Equal nonzero arms with a dark sum port select the sign. A one-arm record fits both characters. The result uses the declared measurement model and asserts no performed experiment. Historical obligation: OWED: DER-330 classifies the exchange characters (exactly the trivial one and the sign) and shows that the character laws do not select the sign; its equivalences (operational_nontrivial_iff_faithful, operational_nontrivial_iff_labels_separate) relate readings of one supplied character. Not established: which character an observation realises. Discharge requires a declared observation type whose values do not contain a character, a map from observations to ExchangeCharacter (or to the DER-174 index below 2) defined without reference to the desired value, and core Lean statements that the map is determined by the observation and that a declared class of observations yields OperationalNontrivial; or, for an observation that does not determine the character, an explicit unresolved result instead of a default to the sign. Supplying the sign, nontriviality, faithfulness or label separation as an input does not discharge this node. Source: adversarial review of PR #52 (2026-11-11), finding 3; 19L57G1 ASS-11 keeps the end-to-end connector open. Until met, DER-330 is a classification over supplied characters and is not an operational or physical derivation of the sign.
  *Terms required*: `exchange_observation_character_connector`.
- **2. Input Nodes and Typed Edges**:
  - `DER-330` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *the classification leaves open which character an observation realises; the equivalences of DER-330 read one supplied character.*
  - `DER-16101` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *DER-16101 answers the stated obligation on the documented domain.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`exchange_observation_character_connector`) by `DER-16101` (`DER-16101` (`WitnessedDifference.ExchangePortObservation`: `inferred_iff_unique`, `dark_sum_selects`, `dark_sum_nontrivial`, `other_port_selects_trivial`)). Retrieve `DER-16101` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16101 on the stated terms. For the stated sum/difference port model a record returns a character exactly when its fit is unique. Equal nonzero arms with a dark sum port select the sign. A one-arm record fits both characters. The result uses the declared measurement model and asserts no performed experiment. Historical obligation: OWED: DER-330 classifies the exchange characters (exactly the trivial one and the sign) and shows that the character laws do not select the sign; its equivalences (operational_nontrivial_iff_faithful, operational_nontrivial_iff_labels_separate) relate readings of one supplied character. Not established: which character an observation realises. Discharge requires a declared observation type whose values do not contain a character, a map from observations to ExchangeCharacter (or to the DER-174 index below 2) defined without reference to the desired value, and core Lean statements that the map is determined by the observation and that a declared class of observations yields OperationalNontrivial; or, for an observation that does not determine the character, an explicit unresolved result instead of a default to the sign. Supplying the sign, nontriviality, faithfulness or label separation as an input does not discharge this node. Source: adversarial review of PR #52 (2026-11-11), finding 3; 19L57G1 ASS-11 keeps the end-to-end connector open. Until met, DER-330 is a classification over supplied characters and is not an operational or physical derivation of the sign.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16101`
  - **Lean verification receipt**: `see discharging node(s) `DER-16101``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16101`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/notes/wdp_exchange_sign_character.md`, `dag/derivations/08_spine/ready_obligations_2026_11_20.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`exchange_observation_character_connector`) by `DER-16101`. Retrieve `DER-16101` for its exact statement, terms, and evidence.

---

### `OWE-111` · Marked-neighbourhood graph model: the definitions of DER-332 against the text of arXiv:hep-th/9203041 v1

- **Code**: `TAW-LEIBNIZIAN-GRAPH-SOURCE-TEXT` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16041` · **Holds On (`holds_on`)**: `marked_neighbourhood_graph_source_text`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16041. Barbour and Smolin v1, section 4, specifies the connections between vertices in the marked ball. The source note pairs all five definitions with text or equation (5), and identifies the graph extension of the ring terminology. On the triangle-tail example Lean computes both induced and traversed-edge readings, giving first distinctions at one and two.
  *Terms required*: `marked_neighbourhood_graph_source_text`.
- **2. Input Nodes and Typed Edges**:
  - `DER-332` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *the definitions are Supplied from a paraphrase of the source.*
  - `DER-16041` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Barbour and Smolin v1, section 4, specifies the connections between vertices in the marked ball. The source note pairs all five definitions with text or equation (5), and identifies the graph extension of the ring terminology. On the triangle-tail example Lean computes both induced and traversed-edge readings, giving first distinctions at one and two.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`marked_neighbourhood_graph_source_text`) by `DER-16041` (`DER-16041` (`WitnessedDifference.MarkedGraphBounds`: `mem_ball`, `self_within`, `stable`, `ball_growth`)). Retrieve `DER-16041` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16041. Barbour and Smolin v1, section 4, specifies the connections between vertices in the marked ball. The source note pairs all five definitions with text or equation (5), and identifies the graph extension of the ring terminology. On the triangle-tail example Lean computes both induced and traversed-edge readings, giving first distinctions at one and two.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16041`
  - **Lean verification receipt**: `see discharging node(s) `DER-16041``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16041`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/notes/wdp_leibnizian_graph.md`, `dag/derivations/06_wdp/marked_graph_obligations.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`marked_neighbourhood_graph_source_text`) by `DER-16041`. Retrieve `DER-16041` for its exact statement, terms, and evidence.

---

### `OWE-112` · Marked-neighbourhood graph model: the bound n - 1 on the first telling-apart step and a decision procedure better than a search of all maps

- **Code**: `TAW-LEIBNIZIAN-GRAPH-STEP-BOUND` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16041` · **Holds On (`holds_on`)**: `marked_neighbourhood_graph_step_bound`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16041. Every reachable vertex is within n−1 steps. Any common covering radius bounds K. The certified markedDecision enumerates b^(a−1) assignments on balls of sizes a,b, fixes the mark and reconstructs an inverse by scanning the source ball.
  *Terms required*: `marked_neighbourhood_graph_step_bound`.
- **2. Input Nodes and Typed Edges**:
  - `DER-332` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *K_ij exists by a search of all maps; its bound n - 1 and a faster procedure are open.*
  - `DER-16041` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Every reachable vertex is within n−1 steps. Any common covering radius bounds K. The certified markedDecision enumerates b^(a−1) assignments on balls of sizes a,b, fixes the mark and reconstructs an inverse by scanning the source ball.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`marked_neighbourhood_graph_step_bound`) by `DER-16041` (`DER-16041` (`WitnessedDifference.MarkedGraphBounds`: `mem_ball`, `self_within`, `stable`, `ball_growth`)). Retrieve `DER-16041` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16041. Every reachable vertex is within n−1 steps. Any common covering radius bounds K. The certified markedDecision enumerates b^(a−1) assignments on balls of sizes a,b, fixes the mark and reconstructs an inverse by scanning the source ball.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16041`
  - **Lean verification receipt**: `see discharging node(s) `DER-16041``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16041`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/notes/wdp_leibnizian_graph.md`, `dag/derivations/06_wdp/marked_graph_obligations.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`marked_neighbourhood_graph_step_bound`) by `DER-16041`. Retrieve `DER-16041` for its exact statement, terms, and evidence.

---

### `OWE-113` · Marked-neighbourhood graph model: told apart iff no symmetry, for graphs that are not connected

- **Code**: `TAW-LEIBNIZIAN-GRAPH-NOT-CONNECTED` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16041` · **Holds On (`holds_on`)**: `marked_neighbourhood_graph_not_connected`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16041. Component isomorphisms at radius n−1 extend to automorphisms by acting inside a component or interchanging two components and fixing the rest. Rigidity and being told apart are equivalent on every finite simple graph.
  *Terms required*: `marked_neighbourhood_graph_not_connected`.
- **2. Input Nodes and Typed Edges**:
  - `DER-332` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *the converse is stated for connected graphs only; the component-extension argument is written, not checked.*
  - `DER-16041` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Component isomorphisms at radius n−1 extend to automorphisms by acting inside a component or interchanging two components and fixing the rest. Rigidity and being told apart are equivalent on every finite simple graph.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`marked_neighbourhood_graph_not_connected`) by `DER-16041` (`DER-16041` (`WitnessedDifference.MarkedGraphBounds`: `mem_ball`, `self_within`, `stable`, `ball_growth`)). Retrieve `DER-16041` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16041. Component isomorphisms at radius n−1 extend to automorphisms by acting inside a component or interchanging two components and fixing the rest. Rigidity and being told apart are equivalent on every finite simple graph.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16041`
  - **Lean verification receipt**: `see discharging node(s) `DER-16041``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16041`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/notes/wdp_leibnizian_graph.md`, `dag/derivations/06_wdp/marked_graph_obligations.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`marked_neighbourhood_graph_not_connected`) by `DER-16041`. Retrieve `DER-16041` for its exact statement, terms, and evidence.

---

### `OWE-114` · Marked-neighbourhood graph model: 'told apart' against the behavioural quotient of DER-39

- **Code**: `TAW-LEIBNIZIAN-GRAPH-BEHAVIOURAL-QUOTIENT` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16041` · **Holds On (`holds_on`)**: `marked_neighbourhood_graph_behavioural_quotient`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16041. For the deterministic DER-39 action increasing the radius and reading cumulative ball size, discreteness of behavioral equivalence on the initial vertex states implies every distinct pair is told apart.
  *Terms required*: `marked_neighbourhood_graph_behavioural_quotient`.
- **2. Input Nodes and Typed Edges**:
  - `DER-332` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *the behavioural-quotient reading is computed for two readings and not stated in Lean.*
  - `DER-16041` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *For the deterministic DER-39 action increasing the radius and reading cumulative ball size, discreteness of behavioral equivalence on the initial vertex states implies every distinct pair is told apart.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`marked_neighbourhood_graph_behavioural_quotient`) by `DER-16041` (`DER-16041` (`WitnessedDifference.MarkedGraphBounds`: `mem_ball`, `self_within`, `stable`, `ball_growth`)). Retrieve `DER-16041` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16041. For the deterministic DER-39 action increasing the radius and reading cumulative ball size, discreteness of behavioral equivalence on the initial vertex states implies every distinct pair is told apart.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16041`
  - **Lean verification receipt**: `see discharging node(s) `DER-16041``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16041`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/notes/wdp_leibnizian_graph.md`, `dag/derivations/06_wdp/marked_graph_obligations.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`marked_neighbourhood_graph_behavioural_quotient`) by `DER-16041`. Retrieve `DER-16041` for its exact statement, terms, and evidence.

---

### `OWE-115` · Marked-neighbourhood graph model: the variety for large n, maximising graphs, and an action built from it

- **Code**: `TAW-LEIBNIZIAN-GRAPH-LARGE-N-VARIETY` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16041` · **Holds On (`holds_on`)**: `marked_neighbourhood_graph_large_n_variety`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16041. The exact reciprocal-radius score lies between n/(n−1) and n. A connected maximizer exists for every n≥6 and the maximum at six is six. The static finite action is the score. The other variety is represented by powers of the adjacency table and a list of exact square-root radicands, evaluated on the three-vertex path.
  *Terms required*: `marked_neighbourhood_graph_large_n_variety`.
- **2. Input Nodes and Typed Edges**:
  - `DER-332` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *only V' <= n is stated; large-n statements and the other variety are open.*
  - `DER-16041` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *The exact reciprocal-radius score lies between n/(n−1) and n. A connected maximizer exists for every n≥6 and the maximum at six is six. The static finite action is the score. The other variety is represented by powers of the adjacency table and a list of exact square-root radicands, evaluated on the three-vertex path.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`marked_neighbourhood_graph_large_n_variety`) by `DER-16041` (`DER-16041` (`WitnessedDifference.MarkedGraphBounds`: `mem_ball`, `self_within`, `stable`, `ball_growth`)). Retrieve `DER-16041` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16041. The exact reciprocal-radius score lies between n/(n−1) and n. A connected maximizer exists for every n≥6 and the maximum at six is six. The static finite action is the score. The other variety is represented by powers of the adjacency table and a list of exact square-root radicands, evaluated on the three-vertex path.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16041`
  - **Lean verification receipt**: `see discharging node(s) `DER-16041``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16041`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/notes/wdp_leibnizian_graph.md`, `dag/derivations/06_wdp/marked_graph_obligations.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`marked_neighbourhood_graph_large_n_variety`) by `DER-16041`. Retrieve `DER-16041` for its exact statement, terms, and evidence.

---

### `OWE-116` · Finite Fisher form: source text, the closed ring in Lean, the quotient by the square root, the particle form of the variety, the choice among the three ways of writing a term, and every limit

- **Code**: `TAW-DISCRETE-FISHER-OPEN-ITEMS` · **Bucket**: `OWED` · **Status Detail**: `PRICED_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `discrete_fisher_form_open_items`
- **1. Statement and Terms (`holds_on`)**:
  Lean checks cyclic Fisher variation and the exact mixed-pair term lost when both particle indices are restricted to the horizon. The restriction is exact iff there are no exterior indices or the visible sum of squares is zero. The literal continuum integral (27) with (29) has a different scaling from (30), even at constant density, and a density-dependent leading term in dimension one. A smooth periodic quantile sample gives an explicit Fisher term and order-N^(-2) correction on its stated sampling law. Recovering a proposed general particle law requires a specified treatment of mixed pairs, normalisation and quantitative quadrature. Equations (31) and (52) were transcribed from the supplied v1 PDF. Historical obligation: OWED: DER-336 states, for integer tables, the exact change of the sum of squared differences of neighbouring entries when one interior entry of a chain is moved, and three identities comparing ways to write one term from the squares of the entries. Not established: (1) eqs. (31) and (52) of arXiv:1506.02938 v1 against the published text word for word; they were read from a text extraction; discharge: the exact quotations recorded in dag/derivations/06_wdp/notes/wdp_discrete_fisher.md; (2) the step identity for a closed ring as a core Lean statement; the finite check finds no failure on 1080 rings of 3 to 6 points, but no Lean statement exists; (3) a core Lean statement of the first-order change per unit of rho_j as -4 times the second difference of a over a_j, which needs rational numbers or a cross-multiplied form with a declared positivity hypothesis; (4) the particle form of the source's variety (its eqs. 6 to 9) and its relation to the integrand of eq. (31), including the term of order N^(-2/d); (5) which of the three ways of writing a term, if any, the source intends, and a price for the remainders of the forward and mean forms beyond the finite counts; (6) any statement about a limit of many points, a continuum density, an equation of motion, or whether the remainders factor through the relative holonomy of DER-195. Supplying a limit, a continuum identity, or the choice of the mid form as an input does not discharge this node.
  *Terms required*: `discrete_fisher_form_open_items`.
- **2. Input Nodes and Typed Edges**:
  - `DER-336` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *the step is stated for a chain of integers and the three forms term by term; the source text, the closed ring, the quotient, the particle form, the choice of form and every limit stay open.*
  - `DER-16113` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *DER-16113 answers the stated obligation on the documented domain.*
- **3. Argument, Construction, or Counterexample**:
  Priced bridge obligation (`status_detail: PRICED_PROOF_OBLIGATION`). Defines or prices the explicit bridge terms (`discrete_fisher_form_open_items`) required by conditional downstream results, paired with separating countermodels when those terms are omitted: Lean checks cyclic Fisher variation and the exact mixed-pair term lost when both particle indices are restricted to the horizon. The restriction is exact iff there are no exterior indices or the visible sum of squares is zero. The literal continuum integral (27) with (29) has a different scaling from (30), even at constant density, and a density-dependent leading term in dimension one. A smooth periodic quantile sample gives an explicit Fisher term and order-N^(-2) correction on its stated sampling law. Recovering a proposed general particle law requires a specified treatment of mixed pairs, normalisation and quantitative quadrature. Equations (31) and (52) were transcribed from the supplied v1 PDF. Historical obligation: OWED: DER-336 states, for integer tables, the exact change of the sum of squared differences of neighbouring entries when one interior entry of a chain is moved, and three identities comparing ways to write one term from the squares of the entries. Not established: (1) eqs. (31) and (52) of arXiv:1506.02938 v1 against the published text word for word; they were read from a text extraction; discharge: the exact quotations recorded in dag/derivations/06_wdp/notes/wdp_discrete_fisher.md; (2) the step identity for a closed ring as a core Lean statement; the finite check finds no failure on 1080 rings of 3 to 6 points, but no Lean statement exists; (3) a core Lean statement of the first-order change per unit of rho_j as -4 times the second difference of a over a_j, which needs rational numbers or a cross-multiplied form with a declared positivity hypothesis; (4) the particle form of the source's variety (its eqs. 6 to 9) and its relation to the integrand of eq. (31), including the term of order N^(-2/d); (5) which of the three ways of writing a term, if any, the source intends, and a price for the remainders of the forward and mean forms beyond the finite counts; (6) any statement about a limit of many points, a continuum density, an equation of motion, or whether the remainders factor through the relative holonomy of DER-195. Supplying a limit, a continuum identity, or the choice of the mid form as an input does not discharge this node.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/notes/wdp_discrete_fisher.md`, `dag/derivations/09_information/owe_116_discrete_fisher_open_items.md`, `dag/derivations/08_spine/ready_obligations_2026_11_20.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Priced bridge obligation (`bucket: OWED`, `status_detail: PRICED_PROOF_OBLIGATION`). Supplies the priced term(s) (`discrete_fisher_form_open_items`) to conditional downstream derivations; discharging the bridge unconditionally requires a constructive derivation of `discrete_fisher_form_open_items` from weaker upstream terms.

---

### `OWE-117` · The External Witness (SelD) as an Admission of the Side Branch Only, and the Open Question It Raises: Whether Witness Depends on Contrast or Only Its Articulation Does

- **Code**: `EXT-WITNESS-SELD-ADMISSION` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `external_witness_selD`
- **1. Statement and Terms (`holds_on`)**:
  OWED: SelD (a licence of x to y needs a licensor distinct from both, Omnisyndetics Vol I v2.1 section 1.9) is an admission of the side branch DER-337 only; the main line does not make it. What DER-337 decides is its price given an asserted licence, irreflexivity and the no-both-orientations law: one more place than the two-point floor of DER-102, and one more pointing where a unique map out is wanted. Not established: (1) the question the source raises before SelD, recorded as open and not as a result: does the inability to articulate witness without contrast show that witness depends on contrast, or only that articulation does? The source (sections 1.5 to 1.8) argues that when equality and inequality are not distinguished the situation is unresolved, with both alternatives still available in potential, and concludes that contrast is irreducible. That treats 'neither answer has been settled'. It does not treat 'what would make these answers, this question, or settlement available has not been admitted', and it does not show the second must contain the first. In the source, distinction comes first and witness enters later as certification of closure (section 2.2); in the Codex, witness is the provisional name for what might precede the ability to distinguish. These are two roles for one word and DER-337 is about neither. Also open on the Codex side: what gives witness any content before it can identify, distinguish, register a difference or support an attribution; (2) whether any later step of the Codex (observer, readout, retention) forces an external witness; DER-86 reduces possible witnessing to irreflexivity through the identity readout, which SelD forbids, and one reading holds that an off-diagonal witness need not be a third simultaneous place because retention could supply it; both are readings, not statements; (3) the source's closure layer (Inv, Ret, Pres with a unique external unit, truth tokens) as Lean statements; (4) fidelity to the source, read from a PDF text extraction; the source defines NoRev and Nons twice (pinned in DER-337) and its Model A (section 0.3) fails its axiom C0 of section 1.9; (5) a comparison of the two floors' bills inside one common class of objects, stated as a minimum with a task, a comparison class and a cost measure. Admitting SelD on the main line, citing the source's prose, or naming an observer does not discharge this node.
  *Terms required*: `external_witness_selD`.
- **2. Input Nodes and Typed Edges**:
  - `DER-337` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *SelD is priced on the branch; whether a later step forces it, the source's closure layer, source fidelity and a common-class comparison stay open.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`external_witness_selD`) required to resolve it: OWED: SelD (a licence of x to y needs a licensor distinct from both, Omnisyndetics Vol I v2.1 section 1.9) is an admission of the side branch DER-337 only; the main line does not make it. What DER-337 decides is its price given an asserted licence, irreflexivity and the no-both-orientations law: one more place than the two-point floor of DER-102, and one more pointing where a unique map out is wanted. Not established: (1) the question the source raises before SelD, recorded as open and not as a result: does the inability to articulate witness without contrast show that witness depends on contrast, or only that articulation does? The source (sections 1.5 to 1.8) argues that when equality and inequality are not distinguished the situation is unresolved, with both alternatives still available in potential, and concludes that contrast is irreducible. That treats 'neither answer has been settled'. It does not treat 'what would make these answers, this question, or settlement available has not been admitted', and it does not show the second must contain the first. In the source, distinction comes first and witness enters later as certification of closure (section 2.2); in the Codex, witness is the provisional name for what might precede the ability to distinguish. These are two roles for one word and DER-337 is about neither. Also open on the Codex side: what gives witness any content before it can identify, distinguish, register a difference or support an attribution; (2) whether any later step of the Codex (observer, readout, retention) forces an external witness; DER-86 reduces possible witnessing to irreflexivity through the identity readout, which SelD forbids, and one reading holds that an off-diagonal witness need not be a third simultaneous place because retention could supply it; both are readings, not statements; (3) the source's closure layer (Inv, Ret, Pres with a unique external unit, truth tokens) as Lean statements; (4) fidelity to the source, read from a PDF text extraction; the source defines NoRev and Nons twice (pinned in DER-337) and its Model A (section 0.3) fails its axiom C0 of section 1.9; (5) a comparison of the two floors' bills inside one common class of objects, stated as a minimum with a task, a comparison class and a cost measure. Admitting SelD on the main line, citing the source's prose, or naming an observer does not discharge this node.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/notes/wdp_external_witness.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`external_witness_selD`) plus a source-bound verification receipt.

---

### `DER-600` · One Definition of Presentation, Compression and Emission, with Sameness of Finite Presentations Decided and Priced

- **Code**: `CODEX-PRESENTATION-SAMENESS-DECIDED-AND-PRICED` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`, `M3_step_history_dynamics`
- **1. Statement and Terms (`holds_on`)**:
  In fm/lean/Math/OmegaCodex/Presentation.lean, gives rung 5 one shared vocabulary: a Presentation over declared contexts and readouts is a carrier with an action and an observer; emission emit P x sends a finite context word to the readout after running it; two pointed presentations are Same when their emissions are equal (same_iff), which on one carrier is DER-39's behavioural equivalence (same_iff_behavioralEq). A Compression is a surjective carrier map commuting with action and observer; it preserves emission and sameness (Compression.emit_eq, Compression.preserves_same), compressions compose, and DER-39's behavioural quotient is a compression whose points are Same only when equal (quotient_same_iff_eq). Given a section of a compression's map as data, the compression factors the quotient map uniquely (quotient_coarsest_of_section, Compression.factor_unique); kernelComparison_unique is the kernel form. The current construction assumes the section; an attempted sectionless proof used Classical.choice and is not in the module, and no theorem states that a section or choice is necessary. A terminating, locally confluent rewrite system with a supplied normaliser presents its equivalence classes: two terms are Same iff their normal forms agree iff they are equivalent (rewrite_same_iff_nf_eq, rewrite_same_iff_eqv, via DER-89). Exit test, for presentations on Fin n and Fin m, a finite context list cs and decidable readout equality: Moore refinement on the n*m product table decides SameOn cs (decideSame_correct), and decides Same when cs lists every context (decideSame_iff_same). Three kinds of result are kept apart. On the refinement relation: it is stable after n*m - 1 rounds (price_rounds, rounds_lt), so any difference shows on a word over cs of length < n*m (distinguishing_word_lt, not_sameOn_iff_short_word). On the tables: the round-0 table has n*m entries, one readout comparison each (readoutComparisons_eq). On a supplied accounting model: lookupBudget is a stated expression and price_total is an inequality about it; it is not an instrumented count of an execution and not a runtime or optimality result. The comparison class is this one procedure; no lower bound is stated. Parity on 2 and 4 states is decided Same; parity against is-three on 4 states is decided not Same with the one-letter word exhibited.
  *Terms required*: `S0_lean_core_host`, `M3_step_history_dynamics`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Uses the Lean 4 core host: structures, quotients (Quot.sound) and propext.*
  - `OWE-04` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Uses M3 step dynamics: a declared action of contexts on a carrier and its word closure.*
  - `DER-39` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Sameness on one carrier is DER-39's behavioural equivalence; the coarsest compression is DER-39's behavioural quotient.*
  - `DER-89` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Newman's lemma and normal-form quotient give the rewrite-system presentation and its sameness test.*
  - `DER-34` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *The partition-cardinality stabilisation bound prices the refinement rounds.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `OmegaCodex.Presentation` (`fm/lean/Math/OmegaCodex/Presentation.lean`) and Rust implementation `code/rust/src/presentation/sameness.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`, `M3_step_history_dynamics`) and upstream inputs without `Classical.choice` or `sorryAx`: In fm/lean/Math/OmegaCodex/Presentation.lean, gives rung 5 one shared vocabulary: a Presentation over declared contexts and readouts is a carrier with an action and an observer; emission emit P x sends a finite context word to the readout after running it; two pointed presentations are Same when their emissions are equal (same_iff), which on one carrier is DER-39's behavioural equivalence (same_iff_behavioralEq). A Compression is a surjective carrier map commuting with action and observer; it preserves emission and sameness (Compression.emit_eq, Compression.preserves_same), compressions compose, and DER-39's behavioural quotient is a compression whose points are Same only when equal (quotient_same_iff_eq). Given a section of a compression's map as data, the compression factors the quotient map uniquely (quotient_coarsest_of_section, Compression.factor_unique); kernelComparison_unique is the kernel form. The current construction assumes the section; an attempted sectionless proof used Classical.choice and is not in the module, and no theorem states that a section or choice is necessary. A terminating, locally confluent rewrite system with a supplied normaliser presents its equivalence classes: two terms are Same iff their normal forms agree iff they are equivalent (rewrite_same_iff_nf_eq, rewrite_same_iff_eqv, via DER-89). Exit test, for presentations on Fin n and Fin m, a finite context list cs and decidable readout equality: Moore refinement on the n*m product table decides SameOn cs (decideSame_correct), and decides Same when cs lists every context (decideSame_iff_same). Three kinds of result are kept apart. On the refinement relation: it is stable after n*m - 1 rounds (price_rounds, rounds_lt), so any difference shows on a word over cs of length < n*m (distinguishing_word_lt, not_sameOn_iff_short_word). On the tables: the round-0 table has n*m entries, one readout comparison each (readoutComparisons_eq). On a supplied accounting model: lookupBudget is a stated expression and price_total is an inequality about it; it is not an instrumented count of an execution and not a runtime or optimality result. The comparison class is this one procedure; no lower bound is stated. Parity on 2 and 4 states is decided Same; parity against is-three on 4 states is decided not Same with the one-letter word exhibited.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (66)**: `emit_nil`, `emit_cons`, `same_iff`, `Same.refl`, `Same.symm`, `Same.trans`, `same_iff_behavioralEq`, `map_run`, `emit_eq`, `same`, `preserves_same`, `ext`, `kernel_le_behavioral`, `quotient_same_iff_eq`, `factor_spec`, `factor_unique`, `quotient_coarsest_of_section`, `kernelComparison_unique`, `rewrite_emit`, `rewrite_same_iff_nf_eq`, `rewrite_same_iff_eqv`, `sameOn_iff_same`, `countTrue_le_length`, `countTrue_mono`, `eq_of_countTrue_eq`, ... (66 total declarations)
  - **Lean verification receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/omega_codex_presentation_verification.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`, `code/rust/tests/presentation/observers.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/08_spine/codex_spine.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`, `OWE-04`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/OmegaCodex/Presentation.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-400` · Located Cell Prices: Each of the Four Cells into the Located Reading Is Boolean Comprehension, and the Locatedness Schema Is the Weak Law plus Unique Choice into Bool

- **Code**: `LOCATED-CELL-PRICES-BOOLEAN-COMPREHENSION` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In fm/lean/Math/WitnessedDifference/LocatedCellPrices.lean (formal distinction only): with EM (excluded middle over Prop), BoolComp (every predicate on every type has a Boolean characteristic function) and UniqueChoiceBool (a total single-valued relation into Bool is the graph of a function) as definitions, BoolComp is EM together with UniqueChoiceBool (boolComp_iff); each of the four implications into reading Bl that DER-103 leaves OPEN, quantified over every Setting, is equivalent to BoolComp (cell_a_bl_iff, cell_bs_bl_iff, cell_bc_bl_iff, cell_f_bl_iff, jointly open_cells_priced); UniqueChoiceBool is a Boolean readout of the decided propositions (uniqueChoiceBool_iff_decided_readout); the least relation on a pair is located exactly when identity with each endpoint has a Boolean characteristic function (edge_located_iff) and that, asked of every carrier with two distinct points, gives EM (edge_located_schema_em); locatedness of every observer apartness of DER-90 is equivalent to the weak law together with UniqueChoiceBool (located_schema_iff). PRICED, not derived free, not refuted; no statement that the principles lack a derivation in the host.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *DER-400 uses OWE-01; see der_400_located_cell_prices_boolean_comprehension.md section 1.3.*
  - `DER-103` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-400 uses DER-103; see der_400_located_cell_prices_boolean_comprehension.md section 1.3.*
  - `DER-90` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-400 uses DER-90; see der_400_located_cell_prices_boolean_comprehension.md section 1.3.*
  - `DER-331` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-400 uses DER-331; see der_400_located_cell_prices_boolean_comprehension.md section 1.3.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.LocatedCellPrices` (`fm/lean/Math/WitnessedDifference/LocatedCellPrices.lean`) and Rust implementation `code/rust/src/spine/supply.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In fm/lean/Math/WitnessedDifference/LocatedCellPrices.lean (formal distinction only): with EM (excluded middle over Prop), BoolComp (every predicate on every type has a Boolean characteristic function) and UniqueChoiceBool (a total single-valued relation into Bool is the graph of a function) as definitions, BoolComp is EM together with UniqueChoiceBool (boolComp_iff); each of the four implications into reading Bl that DER-103 leaves OPEN, quantified over every Setting, is equivalent to BoolComp (cell_a_bl_iff, cell_bs_bl_iff, cell_bc_bl_iff, cell_f_bl_iff, jointly open_cells_priced); UniqueChoiceBool is a Boolean readout of the decided propositions (uniqueChoiceBool_iff_decided_readout); the least relation on a pair is located exactly when identity with each endpoint has a Boolean characteristic function (edge_located_iff) and that, asked of every carrier with two distinct points, gives EM (edge_located_schema_em); locatedness of every observer apartness of DER-90 is equivalent to the weak law together with UniqueChoiceBool (located_schema_iff). PRICED, not derived free, not refuted; no statement that the principles lack a derivation in the host.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (37)**: `boolComp_em`, `boolComp_uniqueChoice`, `boolComp_of_em_uniqueChoice`, `boolComp_iff`, `boolComp_of_decision`, `uniqueChoiceBool_iff_decided_readout`, `located_of_boolComp`, `lvlR_edge`, `lvlR_irrefl`, `lvlR_read`, `lvlS_read`, `lvlR_cotrans`, `encO_a`, `encO_f`, `encS_bs`, `twoR_irrefl`, `encTwo_bc`, `cell_bc_bl_em`, `char_of_located_lvlR`, `char_of_located_lvlS`, `cell_a_bl_iff`, `cell_bs_bl_iff`, `cell_bc_bl_iff`, `cell_f_bl_iff`, `open_cells_priced`, ... (37 total declarations)
  - **Lean verification receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_located_cell_prices_verification.json`
  - **Executable Rust checks (3)**: `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`, `code/rust/src/checks/checks_g09/tests/test_located_cell_prices_mutations.rs`, `code/rust/tests/spine/supply.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/08_spine/codex_spine.md`, `dag/derivations/06_wdp/der_400_located_cell_prices_boolean_comprehension.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/LocatedCellPrices.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-401` · Two-ness Supply: the Floor Supply Is an Embedded Host Bool, and Is Not Created by Maps, by Properties Kept along the Morphisms of DER-102, or by Unit, Empty, Product, Function, Subtype, Quotient and Dependent Formers

- **Code**: `TWONESS-SUPPLY-EMBEDDED-BOOL-THREE-CLASSES` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`, `S1_off_diagonal_pair_witness`
- **1. Statement and Terms (`holds_on`)**:
  In fm/lean/Math/WitnessedDifference/TwonessSupply.lean (formal distinction only; every statement that something is not obtained is relative to a stated comparison class): for a pair a, b of one carrier, a != b is one proposition with: a predicate holds of a and not of b; an irreflexive relation relates a to b; a map into some type separates them; an injective map from Bool sends false to a and true to b (ne_iff_pred_separates, ne_iff_irrefl_related, ne_iff_readout, ne_iff_bool_embeds); a carrier has an irreflexive relation with a related pair exactly when Bool embeds in it (floor_supply_iff_bool_embeds). Class 1, maps: inequality is reflected by every map and a carrier with at most one point maps onto carriers with at most one point only (ne_reflected, atMostOne_image, atMostOne_of_onto, two_of_onto). Class 2, properties kept along the morphisms of DER-102: every pointed witnessed relation has exactly one morphism to the one-point reflexive object, onto (loop_terminal, one_point_quotient), so no such property holding of some object implies that the designated points differ (two_not_from_forward_property). Class 3, type formers: over a sort with at most one point, carriers coded by Unit, Empty, product and function space have at most one point (interp_atMostOne, no_floor_on_code), likewise subtypes, quotients, dependent pairs and dependent functions; the closure stops at sum, Prop and two-constructor inductives (sum_two, prop_two, bool_two, option_two). Reading A holds on Prop pointed at False, True with no inductive two-point type (propSetting_a): a supply swap. Unshared ends over a label sort are irreflexive exactly when the labels differ (label_ends_irrefl_iff). A Boolean map separating every distinct pair of every carrier gives WLEM and follows from BoolComp (boolSeparation_wlem, boolSeparation_of_boolComp). NO-GO in the three classes; two-ness is not derived from less; no statement about constructions outside the classes.
  *Terms required*: `S0_lean_core_host`, `S1_off_diagonal_pair_witness`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *DER-401 uses OWE-01; see der_401_twoness_supply_embedded_bool_three_classes.md section 1.3.*
  - `OWE-02` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *DER-401 uses OWE-02; see der_401_twoness_supply_embedded_bool_three_classes.md section 1.3.*
  - `DER-102` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-401 uses DER-102; see der_401_twoness_supply_embedded_bool_three_classes.md section 1.3.*
  - `DER-103` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-401 uses DER-103; see der_401_twoness_supply_embedded_bool_three_classes.md section 1.3.*
  - `DER-331` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-401 uses DER-331; see der_401_twoness_supply_embedded_bool_three_classes.md section 1.3.*
  - `DER-333` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-401 uses DER-333; see der_401_twoness_supply_embedded_bool_three_classes.md section 1.3.*
  - `DER-45` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-401 uses DER-45; see der_401_twoness_supply_embedded_bool_three_classes.md section 1.3.*
  - `DER-90` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-401 uses DER-90; see der_401_twoness_supply_embedded_bool_three_classes.md section 1.3.*
  - `DER-400` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-401 uses DER-400; see der_401_twoness_supply_embedded_bool_three_classes.md section 1.3.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.TwonessSupply` (`fm/lean/Math/WitnessedDifference/TwonessSupply.lean`) and Rust implementation `code/rust/src/spine/supply.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`, `S1_off_diagonal_pair_witness`) and upstream inputs without `Classical.choice` or `sorryAx`: In fm/lean/Math/WitnessedDifference/TwonessSupply.lean (formal distinction only; every statement that something is not obtained is relative to a stated comparison class): for a pair a, b of one carrier, a != b is one proposition with: a predicate holds of a and not of b; an irreflexive relation relates a to b; a map into some type separates them; an injective map from Bool sends false to a and true to b (ne_iff_pred_separates, ne_iff_irrefl_related, ne_iff_readout, ne_iff_bool_embeds); a carrier has an irreflexive relation with a related pair exactly when Bool embeds in it (floor_supply_iff_bool_embeds). Class 1, maps: inequality is reflected by every map and a carrier with at most one point maps onto carriers with at most one point only (ne_reflected, atMostOne_image, atMostOne_of_onto, two_of_onto). Class 2, properties kept along the morphisms of DER-102: every pointed witnessed relation has exactly one morphism to the one-point reflexive object, onto (loop_terminal, one_point_quotient), so no such property holding of some object implies that the designated points differ (two_not_from_forward_property). Class 3, type formers: over a sort with at most one point, carriers coded by Unit, Empty, product and function space have at most one point (interp_atMostOne, no_floor_on_code), likewise subtypes, quotients, dependent pairs and dependent functions; the closure stops at sum, Prop and two-constructor inductives (sum_two, prop_two, bool_two, option_two). Reading A holds on Prop pointed at False, True with no inductive two-point type (propSetting_a): a supply swap. Unshared ends over a label sort are irreflexive exactly when the labels differ (label_ends_irrefl_iff). A Boolean map separating every distinct pair of every carrier gives WLEM and follows from BoolComp (boolSeparation_wlem, boolSeparation_of_boolComp). NO-GO in the three classes; two-ness is not derived from less; no statement about constructions outside the classes.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (34)**: `not_two_of_atMostOne`, `ne_iff_pred_separates`, `ne_iff_irrefl_related`, `ne_iff_readout`, `ne_iff_bool_embeds`, `floor_supply_iff_bool_embeds`, `two_iff_bool_embeds`, `ne_reflected`, `atMostOne_image`, `atMostOne_of_onto`, `two_of_onto`, `no_irrefl_related_of_atMostOne`, `loop_terminal`, `one_point_quotient`, `two_reflected_by_hom`, `forward_property_holds_of_loop`, `two_not_from_forward_property`, `interp_atMostOne`, `no_floor_on_code`, `atMostOne_subtype`, `atMostOne_quot`, `atMostOne_sigma`, `atMostOne_pi`, `sum_two`, `option_two`, ... (34 total declarations)
  - **Lean verification receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_twoness_supply_verification.json`
  - **Executable Rust checks (3)**: `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`, `code/rust/src/checks/checks_g09/tests/test_twoness_supply_mutations.rs`, `code/rust/tests/spine/supply.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/08_spine/codex_spine.md`, `dag/derivations/06_wdp/der_401_twoness_supply_embedded_bool_three_classes.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`, `OWE-02`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/TwonessSupply.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-402` · Pointing Extraction: Producing the Pointing of a Single-Edge Relation as Data Is Unique Choice, and Costs Nothing from a One-Occurrence Quiver or an Enumerated Boolean Table

- **Code**: `POINTING-EXTRACTION-UNIQUE-CHOICE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In fm/lean/Math/WitnessedDifference/PointingExtraction.lean (formal distinction only): a relation is single-edge when it relates exactly one ordered pair of distinct points (SingleEdge, a proposition); such a relation is irreflexive and its pair is unique (singleEdge_irrefl, singleEdge_pair_unique). PointingExtraction (on every carrier, a function from single-edge relations to a related ordered pair) is equivalent to UniqueChoice (a total single-valued relation between two types is the graph of a function) (pointingExtraction_iff_uniqueChoice), and UniqueChoice gives UniqueChoiceBool (uniqueChoice_bool). Nothing is paid when the relation comes from a quiver with one occurrence, whose relation relates exactly the pair of its two end values (one_occurrence_pointing, one_occurrence_singleEdge_iff), or from a Boolean table on a carrier with a supplied enumeration, where a search returns the pair (firstEdge_finds, firstEdge_is_pointing). PRICED; the pointing is not produced as data from a proposition-valued single-edge relation; no statement that unique choice lacks a derivation in the host.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *DER-402 uses OWE-01; see der_402_pointing_extraction_unique_choice.md section 1.3.*
  - `DER-331` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-402 uses DER-331; see der_402_pointing_extraction_unique_choice.md section 1.3.*
  - `DER-103` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-402 uses DER-103; see der_402_pointing_extraction_unique_choice.md section 1.3.*
  - `DER-400` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-402 uses DER-400; see der_402_pointing_extraction_unique_choice.md section 1.3.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.PointingExtraction` (`fm/lean/Math/WitnessedDifference/PointingExtraction.lean`) and Rust implementation `code/rust/src/spine/supply.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In fm/lean/Math/WitnessedDifference/PointingExtraction.lean (formal distinction only): a relation is single-edge when it relates exactly one ordered pair of distinct points (SingleEdge, a proposition); such a relation is irreflexive and its pair is unique (singleEdge_irrefl, singleEdge_pair_unique). PointingExtraction (on every carrier, a function from single-edge relations to a related ordered pair) is equivalent to UniqueChoice (a total single-valued relation between two types is the graph of a function) (pointingExtraction_iff_uniqueChoice), and UniqueChoice gives UniqueChoiceBool (uniqueChoice_bool). Nothing is paid when the relation comes from a quiver with one occurrence, whose relation relates exactly the pair of its two end values (one_occurrence_pointing, one_occurrence_singleEdge_iff), or from a Boolean table on a carrier with a supplied enumeration, where a search returns the pair (firstEdge_finds, firstEdge_is_pointing). PRICED; the pointing is not produced as data from a proposition-valued single-edge relation; no statement that unique choice lacks a derivation in the host.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (14)**: `singleEdge_irrefl`, `singleEdge_pair_unique`, `singleEdge_edge`, `pointingExtraction_of_uniqueChoice`, `optR_singleEdge`, `getSome_spec`, `uniqueChoice_of_pointingExtraction`, `pointingExtraction_iff_uniqueChoice`, `uniqueChoice_bool`, `one_occurrence_pointing`, `one_occurrence_singleEdge_iff`, `mem_pairs`, `firstEdge_finds`, `firstEdge_is_pointing`
  - **Lean verification receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_pointing_extraction_verification.json`
  - **Executable Rust checks (3)**: `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`, `code/rust/src/checks/checks_g09/tests/test_pointing_extraction_mutations.rs`, `code/rust/tests/spine/supply.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/08_spine/codex_spine.md`, `dag/derivations/06_wdp/der_402_pointing_extraction_unique_choice.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/PointingExtraction.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-403` · Horn Above-Point Converse on Every Carrier: Transfer above the Point Is Entailment of r x x -> x = y, without Decidable Equality

- **Code**: `HORN-ABOVE-POINT-CONVERSE-EVERY-CARRIER` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In fm/lean/Math/WitnessedDifference/HornAbovePointConverse.lean (formal distinction only, about the two-variable Horn grammar of DER-112): for every clause set phi with TransfersAbovePoint phi, every carrier alpha : Type with no DecidableEq argument, and every relation r on alpha with Holds r phi, the clause r x x -> x = y holds on r (transfers_above_point_imp_entails_forces_singleton); hence TransfersAbovePoint phi is equivalent to: on every type every model satisfies that clause (transfers_above_point_iff_entails_forces_singleton). The case split on x = y is replaced by a decidable search in the grammar: a Boolean table on Bool kept below the pullback of r along false to x, true to y is not a model, so some clause is violated at some pair (exists_violation); the head is falsum (absurd), the identity atom off the diagonal (x = y), or a relation atom that adds one entry (one_round); four entries bound the search (falseCount_upd_lt, search_ends). DERIVED; nothing about grammars with more variables, other atoms or carriers in other universes.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *DER-403 uses OWE-01; see der_403_horn_above_point_converse_every_carrier.md section 1.3.*
  - `DER-112` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-403 uses DER-112; see der_403_horn_above_point_converse_every_carrier.md section 1.3.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.HornAbovePointConverse` (`fm/lean/Math/WitnessedDifference/HornAbovePointConverse.lean`) and Rust implementation `code/rust/src/spine/supply.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In fm/lean/Math/WitnessedDifference/HornAbovePointConverse.lean (formal distinction only, about the two-variable Horn grammar of DER-112): for every clause set phi with TransfersAbovePoint phi, every carrier alpha : Type with no DecidableEq argument, and every relation r on alpha with Holds r phi, the clause r x x -> x = y holds on r (transfers_above_point_imp_entails_forces_singleton); hence TransfersAbovePoint phi is equivalent to: on every type every model satisfies that clause (transfers_above_point_iff_entails_forces_singleton). The case split on x = y is replaced by a decidable search in the grammar: a Boolean table on Bool kept below the pullback of r along false to x, true to y is not a model, so some clause is violated at some pair (exists_violation); the head is falsum (absurd), the identity atom off the diagonal (x = y), or a relation atom that adds one entry (one_round); four entries bound the search (falseCount_upd_lt, search_ends). DERIVED; nothing about grammars with more variables, other atoms or carriers in other universes.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (14)**: `bool_pair_search`, `clause_search`, `set_search`, `exists_violation`, `atom_transfer`, `upd_keeps`, `falseCount_upd_lt`, `below_upd`, `one_round`, `search_ends`, `seed_below`, `transfers_above_point_imp_entails_forces_singleton`, `transfers_above_point_iff_entails_forces_singleton`, `predicate_carrier_instance`
  - **Lean verification receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_horn_above_point_converse_verification.json`
  - **Executable Rust checks (3)**: `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`, `code/rust/src/checks/checks_g09/tests/test_horn_above_point_converse_mutations.rs`, `code/rust/tests/spine/supply.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/08_spine/codex_spine.md`, `dag/derivations/06_wdp/der_403_horn_above_point_converse_every_carrier.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/HornAbovePointConverse.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-341` · Adapter Gate for the Seven Rust Witness Tags

- **Code**: `WDP-SEVEN-TAG-ADAPTER-GATE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For the seven Rust witness tags Registration, Distinction, Residual, Observation, Evaluation, Reaccess, and Receipt, a same-tag request passes the adapter gate. For distinct source and target tags the gate passes exactly when the ordered adapter is declared, and otherwise returns ScopeViolation. Lean models declarations as ordered tag pairs. Rust compares exact adapter names and checks all 49 ordered tag pairs, testing missing, reversed, and exact declarations on each of the 42 cross-tag pairs. Passing concerns declaration membership; hypothesis validity and token construction are separate.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core supplies finite inductive tags, decidable equality and list membership.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.WitnessRoleAdapter` (`fm/lean/WitnessedDifference/WitnessRoleAdapter.lean`) and Rust implementation `code/rust/src/wdp/chapters/ch02_residuals_witness.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For the seven Rust witness tags Registration, Distinction, Residual, Observation, Evaluation, Reaccess, and Receipt, a same-tag request passes the adapter gate. For distinct source and target tags the gate passes exactly when the ordered adapter is declared, and otherwise returns ScopeViolation. Lean models declarations as ordered tag pairs. Rust compares exact adapter names and checks all 49 ordered tag pairs, testing missing, reversed, and exact declarations on each of the 42 cross-tag pairs. Passing concerns declaration membership; hypothesis validity and token construction are separate.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (3)**: `same_role_passes_gate`, `cross_role_passes_gate_iff_declared`, `undeclared_cross_role_refuses`
  - **Lean verification receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/WitnessRoleAdapter.verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/port/wdp.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/der_341_witness_role_adapter_gate.md`, `atlas/archive/001_witnessed_difference_programme/witnessed_difference_programme_claim_ledger.md`, `atlas/archive/001_witnessed_difference_programme/witnessed_difference_programme.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/WitnessedDifference/WitnessRoleAdapter.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-118` · Amplitude addition for finite path sums over a supplied carrier

- **Code**: `ACT-PATH-AMPLITUDE-CARRIER` · **Bucket**: `OWED` · **Status Detail**: `SUPPLIED_HOST_TERMS` · **Holds On (`holds_on`)**: `path_amplitude_carrier`
- **1. Statement and Terms (`holds_on`)**:
  Supplied for DER-344. AmpCarrier extends the PhaseCarrier of DER-343, whose product is associative with a unit. It adds an associative, commutative sum with zero as identity. The product distributes over the sum on both sides and zero annihilates the product on both sides. These laws supply the addition of alternative path weights for the finite sum and its composition law. The list of middle configurations and the one-step kernel are separate parameters. The admission is local to the path-sum construction and does not select a carrier or a physical amplitude rule.
  *Terms required*: `path_amplitude_carrier`.
- **2. Input Nodes and Typed Edges**:
  - No upstream DAG edges (root term, intake boundary, or self-contained floor node).
- **3. Argument, Construction, or Counterexample**:
  Supplied host term or unfreezing choice boundary (`status_detail: SUPPLIED_HOST_TERMS`). Declares the explicit agreement terms (`path_amplitude_carrier`) supplied to downstream derivations rather than an open proof target: Supplied for DER-344. AmpCarrier extends the PhaseCarrier of DER-343, whose product is associative with a unit. It adds an associative, commutative sum with zero as identity. The product distributes over the sum on both sides and zero annihilates the product on both sides. These laws supply the addition of alternative path weights for the finite sum and its composition law. The list of middle configurations and the one-step kernel are separate parameters. The admission is local to the path-sum construction and does not select a carrier or a physical amplitude rule.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/notes/wdp_path_sum.md`, `dag/derivations/08_succession/der_344_path_sum_composition.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Supplied agreement term boundary (`bucket: OWED`, `status_detail: SUPPLIED_HOST_TERMS`). Holds by explicit agreement between the parties on terms (`path_amplitude_carrier`).

---

### `DER-345` · Reindexing, gauge covariance, and quadratic composition of finite path sums

- **Code**: `ACT-PATH-SUM-REINDEX-QUADRATIC` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`, `path_amplitude_carrier`
- **1. Statement and Terms (`holds_on`)**:
  Seven Lean results for DER-344. Permutations preserve the sum with multiplicities. A mapped list with its transported kernel preserves amplitude. A gauge change with the supplied interior inverse transports the amplitude by endpoint factors in order. Middle configurations with zero incoming weights can be removed. For every odd period there is a unique stationary midpoint residue. With a full-turn phase and the full residue list, the quadratic two-step amplitude factors into the phase at that midpoint and an endpoint-independent sum. At period four over the Gaussian integers, the amplitudes at (0,0) and (0,1) are zero and 4i, and no endpoint-independent scalar times the direct kernel matches both.
  *Terms required*: `S0_lean_core_host`, `path_amplitude_carrier`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core supplies host arithmetic, lists and equality.*
  - `OWE-118` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *The carrier laws for amplitude addition and multiplication are supplied.*
  - `DER-344` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Extends the finite list path sum and uses its list-sum laws.*
  - `DER-175` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Uses the Gaussian integer product from CharacterOrthogonality for the period-four fixture.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.PathSumExtensions` (`fm/lean/Math/WitnessedDifference/PathSumExtensions.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`, `path_amplitude_carrier`) and upstream inputs without `Classical.choice` or `sorryAx`: Seven Lean results for DER-344. Permutations preserve the sum with multiplicities. A mapped list with its transported kernel preserves amplitude. A gauge change with the supplied interior inverse transports the amplitude by endpoint factors in order. Middle configurations with zero incoming weights can be removed. For every odd period there is a unique stationary midpoint residue. With a full-turn phase and the full residue list, the quadratic two-step amplitude factors into the phase at that midpoint and an endpoint-independent sum. At period four over the Gaussian integers, the amplitudes at (0,0) and (0,1) are zero and 4i, and no endpoint-independent scalar times the direct kernel matches both.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (14)**: `amp_perm`, `amp_relabel`, `amp_gauge_covariant`, `amp_prune_zero_incoming`, `odd_midpoint_exists_unique_mod`, `odd_quadratic_path_sum`, `fourth_period_obstruction`, `completed_square`, `gauss_periodic`, `phase_add`, `residueSum_shift`, `residueSum_shift_one`, `sum_filter_zero`, `sum_perm`
  - **Lean verification receipt**: `dag/derivations/integration/evidence/lean_receipts/wdp_path_sum_extensions_verification.json`
  - **Executable Rust checks (1)**: `code/rust/tests/spine/succession.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/notes/wdp_path_sum_extensions.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`, `OWE-118`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/PathSumExtensions.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-120` · The Continuum of the Finite Action Chain: A Phase for a Real Action, the Path Sum as an Integral, Stationary Phase beyond the Quadratic Cost, and Stationarity under Every Variation

- **Code**: `ACT-CONTINUUM-OF-FINITE-ACTION-CHAIN` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16112` · **Holds On (`holds_on`)**: `action_continuum_bridge_terms`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16112 on the stated terms. Signed dyadic phase refinement, addition and accumulated per-step quantization error are checked in core Lean. On the stated real-analysis and complex-amplitude terms, a normalized finite refresh process converges weakly to a composable endpoint amplitude on real polygonal paths. The derivation gives a nonstationary cancellation bound and the variational equation for smooth stationary paths. OWE-46 separately tracks the conserved charge. Historical obligation: OWED: give a bridge from the finite action chain to a continuum amplitude over a declared space of real paths. (1) Extend the finite phase laws of DER-343 and DER-347 to a declared real action and a circle-valued phase. State compatibility of the finite phase carriers, the scaling of cost per turn, and how the circle is obtained. OWE-49 concerns the dyadic tower and OWE-48 supplies the separate circle and integration obligation. (2) Start from the finite path sum and composition of DER-344 under the supplied amplitude carrier OWE-118. Specify the discretizations, normalization, notion of convergence and hypotheses, and establish a well-defined limit and its relation to composition. (3) For costs beyond the quadratic special case of DER-345 and DER-347, state the regularity, phase and scaling hypotheses and establish a nonstationary cancellation bound. (4) Relate the finite differences for one relabelling in DER-348 and the integer polynomial variation in DER-107 to a derivative under a declared class of variations. Give the hypotheses under which its vanishing yields the proposed equation of motion. (5) The real one-parameter conserved charge remains OWE-46. Discharge requires explicit approximation statements and convergence proofs connecting the finite results to each continuum claim under a declared analysis host. No continuum, physical or probability claim is established here. Admission reserved for the bridge: action_continuum_bridge_terms.
  *Terms required*: `action_continuum_bridge_terms`.
- **2. Input Nodes and Typed Edges**:
  - `DER-343` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *the phase is a power of a supplied element for a natural-number action; a phase for a real action is owed.*
  - `DER-344` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *the path sum and its composition law are over finite lists; a limit with a normalisation is owed.*
  - `DER-347` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *the exact law holds for the quadratic cost only; cancellation away from a stationary configuration for other costs is owed.*
  - `DER-348` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *stationarity is for one relabelling and a finite difference; stationarity under every variation with a derivative is owed.*
  - `DER-15000` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Provides finite dyadic Cayley consistency bounds while keeping continuum wavepacket identification on OWE-120 open.*
  - `DER-15001` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Separates normalized dense modular-action iteration from fixed-time Cayley evolution while keeping OWE-120 open.*
  - `DER-15002` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Separates explicit-gap linear-action cancellation from gapless non-cancellation while keeping OWE-120 item 3 open.*
  - `DER-16112` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *DER-16112 answers the stated obligation on the documented domain.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`action_continuum_bridge_terms`) by `DER-16112` (`DER-16112` (`WitnessedDifference.ActionPhaseRefinement`: `error_eq_remainders`, `accumulated_rounding`, `refinement_preserves_phase`, `join_cost`)). Retrieve `DER-16112` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16112 on the stated terms. Signed dyadic phase refinement, addition and accumulated per-step quantization error are checked in core Lean. On the stated real-analysis and complex-amplitude terms, a normalized finite refresh process converges weakly to a composable endpoint amplitude on real polygonal paths. The derivation gives a nonstationary cancellation bound and the variational equation for smooth stationary paths. OWE-46 separately tracks the conserved charge. Historical obligation: OWED: give a bridge from the finite action chain to a continuum amplitude over a declared space of real paths. (1) Extend the finite phase laws of DER-343 and DER-347 to a declared real action and a circle-valued phase. State compatibility of the finite phase carriers, the scaling of cost per turn, and how the circle is obtained. OWE-49 concerns the dyadic tower and OWE-48 supplies the separate circle and integration obligation. (2) Start from the finite path sum and composition of DER-344 under the supplied amplitude carrier OWE-118. Specify the discretizations, normalization, notion of convergence and hypotheses, and establish a well-defined limit and its relation to composition. (3) For costs beyond the quadratic special case of DER-345 and DER-347, state the regularity, phase and scaling hypotheses and establish a nonstationary cancellation bound. (4) Relate the finite differences for one relabelling in DER-348 and the integer polynomial variation in DER-107 to a derivative under a declared class of variations. Give the hypotheses under which its vanishing yields the proposed equation of motion. (5) The real one-parameter conserved charge remains OWE-46. Discharge requires explicit approximation statements and convergence proofs connecting the finite results to each continuum claim under a declared analysis host. No continuum, physical or probability claim is established here. Admission reserved for the bridge: action_continuum_bridge_terms.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16112`
  - **Lean verification receipt**: `see discharging node(s) `DER-16112``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16112`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/notes/wdp_action_continuum_owed.md`, `dag/derivations/08_spine/ready_obligations_2026_11_20.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`action_continuum_bridge_terms`) by `DER-16112`. Retrieve `DER-16112` for its exact statement, terms, and evidence.

---

### `DER-366` · Finite observer readouts and the external authorization gate

- **Code**: `WDP-OBSERVER-READOUT` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Lean checks the declared two-value, three-message table. Error, lie and honest delivery are pairwise disjoint on each claim row. The constant choice of m2 can agree with witness 0 when the sender retained 1. In the request table, pay executes exactly when it is proposed and the external grant matches. For any report and proposal map into {keep, pay}, the intact gate returns keep when the external grant is absent or mismatched. The three finite statements use no axioms. The general conditional gate uses propext through TFQ-0626. The Rust comparison checks all 288 claim rows and 12 request rows with the Lean toolchain enabled. The grant is supplied separately and its validity is an input.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Host logic for the Lean core proofs (S0_lean_core_host).*
  - `TFQ-0626` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *The external-grant gate uses admittedStep and unpermitted_proposal_noop from ProposalAdmissionBridge.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.ObserverReadout` (`fm/lean/WitnessedDifference/ObserverReadout.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Lean checks the declared two-value, three-message table. Error, lie and honest delivery are pairwise disjoint on each claim row. The constant choice of m2 can agree with witness 0 when the sender retained 1. In the request table, pay executes exactly when it is proposed and the external grant matches. For any report and proposal map into {keep, pay}, the intact gate returns keep when the external grant is absent or mismatched. The three finite statements use no axioms. The general conditional gate uses propext through TFQ-0626. The Rust comparison checks all 288 claim rows and 12 request rows with the Lean toolchain enabled. The grant is supplied separately and its validity is an input.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (4)**: `claim_labels_disjoint`, `bullshit_can_agree`, `request_gate_matches_grant`, `no_pay_without_grant`
  - **Lean verification receipt**: `dag/derivations/06_wdp/observer_readout/evidence/observer_readout_verification.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`, `code/rust/src/checks/checks_g08/tests/test_observer_readout.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/observer_readout/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/WitnessedDifference/ObserverReadout.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-367` · Woland final-candidate verdict refinement

- **Code**: `WOLAND-FINAL-CANDIDATE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Fix a completed, correctly bound host recheck that exited zero on one checked manifest. Two endings expose the same recheck report. One retains that manifest and the other has a different final manifest. No deterministic decoder of the recheck report is exact on both endings. Any report-only decoder that avoids a false pass must withhold CHECK_PASSED on both. A host-custodied observation of manifest equality makes the verdict exact: matching manifests give CHECK_PASSED and differing manifests give OPEN_RESIDUAL with CHECK_NOT_ON_FINAL_CANDIDATE. With the observation withheld, the model leaves both endings open with the comparison unobserved. All four Lean theorems have empty axiom dependencies. The Rust fixture passes all four combinations.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core is the host logic (S0_lean_core_host).*
  - `DER-153` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *The Woland proof applies no_exact_evaluator_of_collision to two endings with one passing recheck report and different final-manifest verdicts.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.WolandFinalCandidate` (`fm/lean/WitnessedDifference/WolandFinalCandidate.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Fix a completed, correctly bound host recheck that exited zero on one checked manifest. Two endings expose the same recheck report. One retains that manifest and the other has a different final manifest. No deterministic decoder of the recheck report is exact on both endings. Any report-only decoder that avoids a false pass must withhold CHECK_PASSED on both. A host-custodied observation of manifest equality makes the verdict exact: matching manifests give CHECK_PASSED and differing manifests give OPEN_RESIDUAL with CHECK_NOT_ON_FINAL_CANDIDATE. With the observation withheld, the model leaves both endings open with the comparison unobserved. All four Lean theorems have empty axiom dependencies. The Rust fixture passes all four combinations.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (4)**: `no_exact_recheck_decoder`, `sound_recheck_decoder_cannot_pass`, `decode_granted`, `decode_withheld`
  - **Lean verification receipt**: `dag/derivations/06_wdp/woland_final_candidate/evidence/lean_receipts/woland_final_candidate_verification.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`, `code/rust/src/checks/checks_g08/tests/test_woland_final_candidate.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/woland_final_candidate/README.md`, `dag/derivations/06_wdp/woland_final_candidate/evidence/rust_verification.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/WitnessedDifference/WolandFinalCandidate.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-368` · Woland acceptance-successor verdict refinement

- **Code**: `WOLAND-ACCEPTANCE-SUCCESSOR` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Fix a completed, correctly bound, exit-zero host recheck as the last recheck. An admitted successor keeps the checker and prior source paths, binds the parent state, and changes the command and source ID. Across the four combinations of current acceptance and final manifest, CHECK_PASSED holds exactly when the original acceptance remains current and the checked manifest remains final. The successor gives OPEN_RESIDUAL with CURRENT_ACCEPTANCE_UNCHECKED and mismatch COMMAND, even when the final manifest also differs. Either comparison alone loses a verdict distinction. All four Lean theorems have empty axiom dependencies. Rust checks all four combinations.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core is the host logic (S0_lean_core_host).*
  - `DER-367` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Reuse the finite checked/changed manifest space and extend its verdict analysis to a fixed recheck under an admitted acceptance successor.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.WolandAcceptanceSuccessor` (`fm/lean/WitnessedDifference/WolandAcceptanceSuccessor.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Fix a completed, correctly bound, exit-zero host recheck as the last recheck. An admitted successor keeps the checker and prior source paths, binds the parent state, and changes the command and source ID. Across the four combinations of current acceptance and final manifest, CHECK_PASSED holds exactly when the original acceptance remains current and the checked manifest remains final. The successor gives OPEN_RESIDUAL with CURRENT_ACCEPTANCE_UNCHECKED and mismatch COMMAND, even when the final manifest also differs. Either comparison alone loses a verdict distinction. All four Lean theorems have empty axiom dependencies. Rust checks all four combinations.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (4)**: `pass_iff_current_and_final`, `successor_precedes_manifest`, `no_exact_acceptance_only_decoder`, `no_exact_manifest_only_decoder`
  - **Lean verification receipt**: `dag/derivations/06_wdp/woland_acceptance_successor/evidence/lean_receipts/woland_acceptance_successor_verification.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`, `code/rust/src/checks/checks_g08/tests/test_woland_acceptance_successor.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/woland_acceptance_successor/README.md`, `dag/derivations/06_wdp/woland_acceptance_successor/evidence/rust_verification.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/WitnessedDifference/WolandAcceptanceSuccessor.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-369` · Woland successor recheck verdict

- **Code**: `WOLAND-SUCCESSOR-RECHECK` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Fix an admitted, current Woland acceptance successor and an original replayed recheck. Before the successor has a replayed recheck, the verdict stays OPEN_RESIDUAL with CURRENT_ACCEPTANCE_UNCHECKED. The latest successor recheck controls the verdict regardless of the original exit: blocked gives LAST_RECHECK_BLOCKED, a binding mismatch gives CHECK_BINDING_MISMATCH, and a differing final manifest gives CHECK_NOT_ON_FINAL_CANDIDATE. A completed, correctly bound successor recheck on the final manifest gives CHECK_PASSED at exit zero and CHECK_FAILED otherwise. Six Lean theorems have no axiom dependencies. Seven Rust tests cover both original exits in each case.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core is the host logic (S0_lean_core_host).*
  - `DER-368` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Continue its admitted successor scenario through the successor’s own replay pair while retaining the final-manifest criterion.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.WolandSuccessorRecheck` (`fm/lean/WitnessedDifference/WolandSuccessorRecheck.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Fix an admitted, current Woland acceptance successor and an original replayed recheck. Before the successor has a replayed recheck, the verdict stays OPEN_RESIDUAL with CURRENT_ACCEPTANCE_UNCHECKED. The latest successor recheck controls the verdict regardless of the original exit: blocked gives LAST_RECHECK_BLOCKED, a binding mismatch gives CHECK_BINDING_MISMATCH, and a differing final manifest gives CHECK_NOT_ON_FINAL_CANDIDATE. A completed, correctly bound successor recheck on the final manifest gives CHECK_PASSED at exit zero and CHECK_FAILED otherwise. Six Lean theorems have no axiom dependencies. Seven Rust tests cover both original exits in each case.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (6)**: `original_exit_irrelevant`, `prior_recheck_stays_open`, `blocked_successor_stays_open`, `binding_mismatch_precedes_manifest`, `changed_manifest_precedes_exit`, `current_final_exit_decides`
  - **Lean verification receipt**: `dag/derivations/06_wdp/woland_successor_recheck/evidence/lean_receipts/woland_successor_recheck_verification.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`, `code/rust/src/checks/checks_g08/tests/test_woland_successor_recheck.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/woland_successor_recheck/README.md`, `dag/derivations/06_wdp/woland_successor_recheck/evidence/rust_verification.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/WitnessedDifference/WolandSuccessorRecheck.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-370` · Woland newest replay pair across successors

- **Code**: `WOLAND-NEWEST-RECHECK` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In a finite chronological Woland history with admitted continuation markers, replay at index i sees precisely the earlier observations and the markers effective at or before i. A pair is eligible when its observation carries a check or is blocked and the replayed action is a recheck with the same action ID. The selector returns the newest eligible pair, or none if every pair is ineligible. Later continuation markers leave earlier replay unchanged. A blocked eligible pair outranks any older completed check. The result concerns replay-pair selection; receipt binding and verdict evaluation follow selection.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core is the host logic (S0_lean_core_host).*
  - `DER-369` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Expands the replay-pair selection premise used by the successor-recheck verdict model.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.WolandNewestRecheck` (`fm/lean/WitnessedDifference/WolandNewestRecheck.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In a finite chronological Woland history with admitted continuation markers, replay at index i sees precisely the earlier observations and the markers effective at or before i. A pair is eligible when its observation carries a check or is blocked and the replayed action is a recheck with the same action ID. The selector returns the newest eligible pair, or none if every pair is ineligible. Later continuation markers leave earlier replay unchanged. A blocked eligible pair outranks any older completed check. The result concerns replay-pair selection; receipt binding and verdict evaluation follow selection.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (7)**: `first_eligible_exact`, `none_iff_no_eligible`, `select_newest_iff`, `future_continuation_invisible`, `boundary_continuation_visible`, `replay_unchanged_by_future_continuation`, `blocked_matching_recheck_eligible`
  - **Lean verification receipt**: `dag/derivations/06_wdp/woland_newest_recheck/evidence/lean_receipts/woland_newest_recheck_verification.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`, `code/rust/src/checks/checks_g08/tests/test_woland_newest_recheck.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/woland_newest_recheck/README.md`, `dag/derivations/06_wdp/woland_newest_recheck/evidence/rust_verification.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/WitnessedDifference/WolandNewestRecheck.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-371` · Woland verdict from the selected recheck

- **Code**: `WOLAND-SELECTED-RECHECK-VERDICT` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Fix a final candidate, its host-custodied manifest, an effective acceptance, and supplied historical replay and receipt data. The newest eligible replay pair determines the verdict. If no pair is eligible there is no host check on record. If the selected action's acceptance is stale, the verdict is CURRENT_ACCEPTANCE_UNCHECKED even when the pair is blocked. For a current action, blocking precedes receipt evaluation. For a current unblocked pair with a receipt, binding mismatch precedes manifest mismatch, and a correctly bound receipt on the final manifest gives CHECK_PASSED at exit zero or CHECK_FAILED otherwise. The verdict reads no other receipt once the pair is fixed.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core is the host logic (S0_lean_core_host).*
  - `DER-369` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Reuse the completed recheck verdict precedence.*
  - `DER-370` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Use historical prefix replay and newest eligible pair selection.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.WolandSelectedRecheckVerdict` (`fm/lean/WitnessedDifference/WolandSelectedRecheckVerdict.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Fix a final candidate, its host-custodied manifest, an effective acceptance, and supplied historical replay and receipt data. The newest eligible replay pair determines the verdict. If no pair is eligible there is no host check on record. If the selected action's acceptance is stale, the verdict is CURRENT_ACCEPTANCE_UNCHECKED even when the pair is blocked. For a current action, blocking precedes receipt evaluation. For a current unblocked pair with a receipt, binding mismatch precedes manifest mismatch, and a correctly bound receipt on the final manifest gives CHECK_PASSED at exit zero or CHECK_FAILED otherwise. The verdict reads no other receipt once the pair is fixed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (7)**: `newest_pair_determines_verdict`, `stale_precedes_blocking_and_receipt`, `current_blocked_precedes_receipt`, `current_completed_uses_selected_receipt`, `other_receipts_irrelevant`, `no_selected_pair_no_host_check`, `selected_completed_outcome`
  - **Lean verification receipt**: `dag/derivations/06_wdp/woland_selected_recheck_verdict/evidence/lean_receipts/woland_selected_recheck_verdict_verification.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`, `code/rust/src/checks/checks_g08/tests/test_woland_selected_recheck_verdict.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/woland_selected_recheck_verdict/README.md`, `dag/derivations/06_wdp/woland_selected_recheck_verdict/evidence/rust_verification.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/WitnessedDifference/WolandSelectedRecheckVerdict.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-372` · Woland first mismatched binding field

- **Code**: `WOLAND-FIRST-BINDING-MISMATCH` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Woland reports the first mismatched binding field. Current acceptance uses CHECKER_ID, COMMAND, SOURCE in that order, comparing an absent source as the empty string. Receipt binding uses CHECKER_ID, COMMAND, INITIAL_TASK, SOURCE in that order, and checks source only when the action binds a nonempty source. Each returned field differs and every earlier applicable field agrees. No mismatch is returned exactly when all applicable comparisons agree.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core is the host logic (S0_lean_core_host).*
  - `DER-371` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Refines the selected verdict model with the exact field order and the optional source rules.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.WolandFirstBindingMismatch` (`fm/lean/WitnessedDifference/WolandFirstBindingMismatch.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Woland reports the first mismatched binding field. Current acceptance uses CHECKER_ID, COMMAND, SOURCE in that order, comparing an absent source as the empty string. Receipt binding uses CHECKER_ID, COMMAND, INITIAL_TASK, SOURCE in that order, and checks source only when the action binds a nonempty source. Each returned field differs and every earlier applicable field agrees. No mismatch is returned exactly when all applicable comparisons agree.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (6)**: `acceptance_first_iff`, `receipt_first_iff`, `acceptance_none_iff`, `receipt_none_iff`, `absent_acceptance_source_matches_empty`, `unbound_receipt_source_ignored`
  - **Lean verification receipt**: `dag/derivations/06_wdp/woland_first_binding_mismatch/evidence/lean_receipts/woland_first_binding_mismatch_verification.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`, `code/rust/src/checks/checks_g08/tests/test_woland_first_binding_mismatch.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/woland_first_binding_mismatch/README.md`, `dag/derivations/06_wdp/woland_first_binding_mismatch/evidence/rust_verification.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/WitnessedDifference/WolandFirstBindingMismatch.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-373` · External journal pins reject shorter histories

- **Code**: `ENGINE-EXTERNAL-PIN` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Given a separately retained head pin, a journal whose record count is strictly shorter fails exact head verification even if the reported head token equals the pinned token.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core provides the host logic and the declared finite data carriers.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.EngineEvidence` (`fm/lean/WitnessedDifference/EngineEvidence.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Given a separately retained head pin, a journal whose record count is strictly shorter fails exact head verification even if the reported head token equals the pinned token.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (1)**: `strict_prefix_refused`
  - **Lean verification receipt**: `dag/derivations/06_wdp/engine_evidence/evidence/lean_receipts/engine_evidence.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`, `code/rust/src/checks/checks_g08/tests/test_engine_evidence.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/engine_evidence/der_373/README.md`, `dag/derivations/06_wdp/engine_evidence/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/WitnessedDifference/EngineEvidence.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-374` · Single-segment journal recovery separates an unacknowledged tail

- **Code**: `ENGINE-RECOVERY-TAIL` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  With a pin at a nonempty position in the current segment, recovery returns a partial result exactly when there is one extra record and its verified predecessor is the pinned head. An absent pin yields unverifiable.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core provides the host logic and the declared finite data carriers.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.EngineEvidence` (`fm/lean/WitnessedDifference/EngineEvidence.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: With a pin at a nonempty position in the current segment, recovery returns a partial result exactly when there is one extra record and its verified predecessor is the pinned head. An absent pin yields unverifiable.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (2)**: `recovery_partial_iff`, `no_pin_unverifiable`
  - **Lean verification receipt**: `dag/derivations/06_wdp/engine_evidence/evidence/lean_receipts/engine_evidence.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`, `code/rust/src/checks/checks_g08/tests/test_engine_evidence.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/engine_evidence/der_374/README.md`, `dag/derivations/06_wdp/engine_evidence/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/WitnessedDifference/EngineEvidence.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-375` · Accepted dispatch reservations preserve three resource limits

- **Code**: `ENGINE-RESERVATION-LIMITS` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  From a spend vector within its call, token and cost limits, every successful finite run of fresh reservations returns a vector within all three limits.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core provides the host logic and the declared finite data carriers.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.EngineEvidence` (`fm/lean/WitnessedDifference/EngineEvidence.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: From a spend vector within its call, token and cost limits, every successful finite run of fresh reservations returns a vector within all three limits.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (1)**: `reservations_preserve_limits`
  - **Lean verification receipt**: `dag/derivations/06_wdp/engine_evidence/evidence/lean_receipts/engine_evidence.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`, `code/rust/src/checks/checks_g08/tests/test_engine_evidence.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/engine_evidence/der_375/README.md`, `dag/derivations/06_wdp/engine_evidence/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/WitnessedDifference/EngineEvidence.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-376` · Pending charges and settlement without overrun

- **Code**: `ENGINE-SETTLEMENT` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  A pending reservation continues to consume its reserved amount. Replacing that charge with actual usage at most the reserved amount preserves a previously satisfied limit. An extra reservation that would exceed the pending total is inadmissible.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core provides the host logic and the declared finite data carriers.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.EngineEvidence` (`fm/lean/WitnessedDifference/EngineEvidence.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: A pending reservation continues to consume its reserved amount. Replacing that charge with actual usage at most the reserved amount preserves a previously satisfied limit. An extra reservation that would exceed the pending total is inadmissible.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (2)**: `settlement_preserves_limit`, `pending_recovery_refuses_extra`
  - **Lean verification receipt**: `dag/derivations/06_wdp/engine_evidence/evidence/lean_receipts/engine_evidence.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`, `code/rust/src/checks/checks_g08/tests/test_engine_evidence.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/engine_evidence/der_376/README.md`, `dag/derivations/06_wdp/engine_evidence/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/WitnessedDifference/EngineEvidence.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-377` · Learned guard activation requires scoped host evidence

- **Code**: `ENGINE-SCOPED-GUARD` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  After validation of the guard, scope and profile, the projected activation decision is positive exactly when external admission is present, suspension is absent, host health is positive and both observations match the requested subject.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core provides the host logic and the declared finite data carriers.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.EngineEvidence` (`fm/lean/WitnessedDifference/EngineEvidence.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: After validation of the guard, scope and profile, the projected activation decision is positive exactly when external admission is present, suspension is absent, host health is positive and both observations match the requested subject.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (1)**: `guard_admission_evidence`
  - **Lean verification receipt**: `dag/derivations/06_wdp/engine_evidence/evidence/lean_receipts/engine_evidence.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`, `code/rust/src/checks/checks_g08/tests/test_engine_evidence.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/engine_evidence/der_377/README.md`, `dag/derivations/06_wdp/engine_evidence/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/WitnessedDifference/EngineEvidence.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-378` · Acknowledged requests replay the stored outcome

- **Code**: `ENGINE-ACKNOWLEDGED-REPLAY` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  If the first matching key in an acknowledged prefix has outcome a, then appending any suffix preserves the stored-a decision for that key and the replay selects no execution.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core provides the host logic and the declared finite data carriers.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.EngineEvidence` (`fm/lean/WitnessedDifference/EngineEvidence.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: If the first matching key in an acknowledged prefix has outcome a, then appending any suffix preserves the stored-a decision for that key and the replay selects no execution.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (1)**: `acknowledged_replay_stays_stored`
  - **Lean verification receipt**: `dag/derivations/06_wdp/engine_evidence/evidence/lean_receipts/engine_evidence.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`, `code/rust/src/checks/checks_g08/tests/test_engine_evidence.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/engine_evidence/der_378/README.md`, `dag/derivations/06_wdp/engine_evidence/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/WitnessedDifference/EngineEvidence.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-379` · Child receipts require every bound parent

- **Code**: `ENGINE-PARENT-BINDING` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  If a child lists a required parent key and digest, and current lookup for that key is missing or differs, then the child's parent binding check fails.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core provides the host logic and the declared finite data carriers.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.EngineEvidence` (`fm/lean/WitnessedDifference/EngineEvidence.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: If a child lists a required parent key and digest, and current lookup for that key is missing or differs, then the child's parent binding check fails.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (1)**: `changed_parent_refuses`
  - **Lean verification receipt**: `dag/derivations/06_wdp/engine_evidence/evidence/lean_receipts/engine_evidence.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`, `code/rust/src/checks/checks_g08/tests/test_engine_evidence.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/engine_evidence/der_379/README.md`, `dag/derivations/06_wdp/engine_evidence/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/WitnessedDifference/EngineEvidence.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-380` · Expired attestations remain expired as time advances

- **Code**: `ENGINE-ATTESTATION-EXPIRY` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The verifier's issue window uses inclusive issuance and exclusive expiry. If the expiry has been reached, the time check refuses at every later supplied time.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core provides the host logic and the declared finite data carriers.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.EngineEvidence` (`fm/lean/WitnessedDifference/EngineEvidence.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: The verifier's issue window uses inclusive issuance and exclusive expiry. If the expiry has been reached, the time check refuses at every later supplied time.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (1)**: `expired_attestation_stays_expired`
  - **Lean verification receipt**: `dag/derivations/06_wdp/engine_evidence/evidence/lean_receipts/engine_evidence.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`, `code/rust/src/checks/checks_g08/tests/test_engine_evidence.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/engine_evidence/der_380/README.md`, `dag/derivations/06_wdp/engine_evidence/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/WitnessedDifference/EngineEvidence.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-381` · False-positive rates require true-negative counts

- **Code**: `ENGINE-FPR-NONIDENTIFICATION` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For a fixed positive false-positive count, distinct true-negative counts give unequal false-positive rates by exact cross multiplication. Fixing the reported true-positive and false-positive totals therefore leaves the false-positive rate undetermined without true-negative information.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core provides the host logic and the declared finite data carriers.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.EngineEvidence` (`fm/lean/WitnessedDifference/EngineEvidence.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For a fixed positive false-positive count, distinct true-negative counts give unequal false-positive rates by exact cross multiplication. Fixing the reported true-positive and false-positive totals therefore leaves the false-positive rate undetermined without true-negative information.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (1)**: `missing_negatives_change_fpr`
  - **Lean verification receipt**: `dag/derivations/06_wdp/engine_evidence/evidence/lean_receipts/engine_evidence.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`, `code/rust/src/checks/checks_g08/tests/test_engine_evidence.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/engine_evidence/der_381/README.md`, `dag/derivations/06_wdp/engine_evidence/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/WitnessedDifference/EngineEvidence.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-382` · Pooling preserves a shared false-discovery bound

- **Code**: `ENGINE-FDP-POOLING` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  If two count panels meet the same upper bound by exact cross multiplication, the summed panel meets it too. With a positive threshold denominator and nonempty panels, this is a bound on the pooled false-discovery proportion.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core provides the host logic and the declared finite data carriers.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.EngineEvidence` (`fm/lean/WitnessedDifference/EngineEvidence.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: If two count panels meet the same upper bound by exact cross multiplication, the summed panel meets it too. With a positive threshold denominator and nonempty panels, this is a bound on the pooled false-discovery proportion.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (1)**: `pooling_preserves_discovery_bound`
  - **Lean verification receipt**: `dag/derivations/06_wdp/engine_evidence/evidence/lean_receipts/engine_evidence.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`, `code/rust/src/checks/checks_g08/tests/test_engine_evidence.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/engine_evidence/der_382/README.md`, `dag/derivations/06_wdp/engine_evidence/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/WitnessedDifference/EngineEvidence.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-383` · Equal crash evidence blocks exactly-once retry

- **Code**: `ENGINE-EFFECT-ACK-CRASH` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For a single non-idempotent effect with one serial recovery decision, if a crash before execution and a crash after execution but before any durable outcome give the same recovery observation, no deterministic hold-or-retry policy based on that observation yields exactly one execution in both cases. Retrying after the effect has occurred gives two executions. Correct per-effect readback of which cut occurred supplies a policy that yields exactly one.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core supplies the finite types, cases and natural counts for the recovery model.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.EffectAckCrash` (`fm/lean/WitnessedDifference/EffectAckCrash.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For a single non-idempotent effect with one serial recovery decision, if a crash before execution and a crash after execution but before any durable outcome give the same recovery observation, no deterministic hold-or-retry policy based on that observation yields exactly one execution in both cases. Retrying after the effect has occurred gives two executions. Correct per-effect readback of which cut occurred supplies a policy that yields exactly one.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (3)**: `indistinguishable_cuts_no_exactly_once`, `retry_after_effect_counts_twice`, `observed_cut_suffices`
  - **Lean verification receipt**: `dag/derivations/06_wdp/effect_ack_crash/evidence/lean_receipts/effect_ack_crash.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`, `code/rust/src/checks/checks_g08/tests/test_effect_ack_crash.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/effect_ack_crash/README.md`, `dag/derivations/06_wdp/effect_ack_crash/evidence/replay.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/WitnessedDifference/EffectAckCrash.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-384` · Finite clock synchronization and its cycle obstruction

- **Code**: `WDP-FINITE-CLOCK-COMPARISON` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Given local clock observers with registered succession, retained rational readouts on a common scale, and declared event matches on a finite connected bidirected graph with antisymmetric comparison offsets, a global additive correction fits all offsets exactly when every closed walk has sum zero. The potential is unique up to a common additive constant, and independent clock-origin changes preserve closed sums and exactness. A three-clock example has pairwise satisfiable offsets 1/2, 1/3 and 1/4 with nonzero cycle sum 13/12. This is a synchronization result for supplied comparisons. Elapsed time on a physical history requires a separate clock law.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core supplies finite vertex types, typed paths and the host logic for the constructive rational quotient.*
  - `TFQ-0551` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Reuses typed paths, additive duration under concatenation, and telescoping when offsets are differences of a potential.*
  - `TFQ-0589` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Reuses the observer packet and its memory law for retaining and retrieving local clock readouts.*
  - `TFQ-0617` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Reuses the constructive rational quotient and its additive and order operations for exact clock readouts and offsets.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.ClockComparison` (`fm/lean/WitnessedDifference/ClockComparison.lean`) and Rust implementation `code/rust/src/wdp/clock_comparison.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Given local clock observers with registered succession, retained rational readouts on a common scale, and declared event matches on a finite connected bidirected graph with antisymmetric comparison offsets, a global additive correction fits all offsets exactly when every closed walk has sum zero. The potential is unique up to a common additive constant, and independent clock-origin changes preserve closed sums and exactness. A three-clock example has pairwise satisfiable offsets 1/2, 1/3 and 1/4 with nonzero cycle sum 13/12. This is a synchronization result for supplied comparisons. Elapsed time on a physical history requires a separate clock law.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (28)**: `tick_retained`, `Tick.readout_advances`, `EventMatch.equalized_iff`, `matched_readouts_iff_potential`, `sum_of_potential`, `potential_iff_closed_sums_zero`, `finite_connected_potential_iff`, `nonzero_cycle_obstructs`, `potentials_differ_by_constant`, `origin_shift_of_readouts`, `potential_add_constant`, `sum_shiftOrigin`, `closed_sum_shiftOrigin`, `potential_shiftOrigin`, `exactness_shiftOrigin_iff`, `triangle_cycle_sum`, `each_pair_satisfiable`, `triangle_inconsistent`, `add_differences`, `add_right_cancel`, `add_sub_cancel`, `neg_sub`, `rat_add_right_comm`, `rat_telescope`, `select_fin_walks`, ... (28 total declarations)
  - **Lean verification receipt**: `dag/derivations/06_wdp/clock_comparison/evidence/lean_receipts/clock_comparison.json`
  - **Executable Rust checks (1)**: `code/rust/tests/port/wdp.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/clock_comparison/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/WitnessedDifference/ClockComparison.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9136` · Exact square-mass blocks for supplied finite weights

- **Code**: `FINITE-RATIONAL-BLOCKS-FOR-SUPPLIED-WEIGHTS` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For a finite ordered list of natural weights with positive sum N, put m*N copies of the exact rational 1/N in the block of weight m. Its squared mass is m/N, the flattened list has N*N coordinates and its total squared mass is one. The constructive rational host is DER-9124. This is an arithmetic realization of supplied weights on a refined carrier, with sector-weight selection (OWE-09), coherent phase and the IMG-03 scalar and pairing requirements still open.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core and the previously constructed rational quotient are the host.*
  - `DER-9124` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Uses the constructive rational quotient and checked integer embedding.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.RationalWeightBlocks` (`fm/lean/Math/WitnessedDifference/RationalWeightBlocks.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For a finite ordered list of natural weights with positive sum N, put m*N copies of the exact rational 1/N in the block of weight m. Its squared mass is m/N, the flattened list has N*N coordinates and its total squared mass is one. The constructive rational host is DER-9124. This is an arithmetic realization of supplied weights on a refined carrier, with sector-weight selection (OWE-09), coherent phase and the IMG-03 scalar and pairing requirements still open.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (3)**: `RationalWeightBlocks.block_mass`, `RationalWeightBlocks.coordinate_count`, `RationalWeightBlocks.normalized`
  - **Lean verification receipt**: `dag/derivations/06_wdp/rational_weight_blocks/evidence/lean.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g09/tests/test_rational_weight_blocks.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/rational_weight_blocks/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/RationalWeightBlocks.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9137` · A shared-root potential realizes cycle repair weights as rational blocks

- **Code**: `WEIGHTED-CYCLE-REPAIR-MINIMA-TO-RATIONAL-BLOCKS` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`, `S5_additive_cost_target`
- **1. Statement and Terms (`holds_on`)**:
  For a supplied finite family of cycles sharing only vertex zero, with natural edge prices and a supplied lightest edge in each cycle, one common integer potential attains all sector minima m_i = w_min,i * |h_i| and minimizes the sum of weighted absolute residual costs. Each m_i is invariant under gauge shift. If their total N is positive, DER-9136 realizes square masses m_i/N on N*N rational coordinates with unit square mass. A pair of two-edge cycles sharing both vertices can have separate minimum sum 1 and common minimum 2. Cycle incidence, price selection (OWE-09), phase, and the inner-product bridge remain open.
  *Terms required*: `S0_lean_core_host`, `S5_additive_cost_target`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core hosts the finite cycle and rational calculations.*
  - `OWE-03` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *The cost is the additive sum of weighted absolute residuals over the supplied cycles.*
  - `DER-114` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *The constructive per-cycle lower bound and attaining potential supply each sector weight.*
  - `DER-9136` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Applies the rational block construction to the resulting list of sector minima.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.CycleRepairWeightBlocks` (`fm/lean/Math/WitnessedDifference/CycleRepairWeightBlocks.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`, `S5_additive_cost_target`) and upstream inputs without `Classical.choice` or `sorryAx`: For a supplied finite family of cycles sharing only vertex zero, with natural edge prices and a supplied lightest edge in each cycle, one common integer potential attains all sector minima m_i = w_min,i * |h_i| and minimizes the sum of weighted absolute residual costs. Each m_i is invariant under gauge shift. If their total N is positive, DER-9136 realizes square masses m_i/N on N*N rational coordinates with unit square mass. A pair of two-edge cycles sharing both vertices can have separate minimum sum 1 and common minimum 2. Cycle incidence, price selection (OWE-09), phase, and the inner-product bridge remain open.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (5)**: `WitnessedDifference.CycleRepairWeightBlocks.common_potential_attains_each`, `WitnessedDifference.CycleRepairWeightBlocks.simultaneous_minimum`, `WitnessedDifference.CycleRepairWeightBlocks.weights_gauge_invariant`, `WitnessedDifference.CycleRepairWeightBlocks.lift_realizes_joint_minimum`, `WitnessedDifference.CycleRepairWeightBlocks.two_shared_vertices_can_raise_the_minimum`
  - **Lean verification receipt**: `dag/derivations/06_wdp/cycle_repair_weight_blocks/evidence/lean.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g09/tests/test_cycle_repair_weight_blocks.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/cycle_repair_weight_blocks/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`, `OWE-03`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/CycleRepairWeightBlocks.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9138` · Exact overlap test for joint attainment of weighted cycle repair minima

- **Code**: `CHECKED-CYCLE-REPAIR-OVERLAP-COMPATIBILITY` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`, `S5_additive_cost_target`
- **1. Statement and Terms (`holds_on`)**:
  For supplied finite cycle charts with one common root, strict lightest edge prices determine the local minimizing vertex values relative to that root. A common integer potential attains every separate minimum exactly when the values agree on all identified vertices. The Boolean overlap test decides agreement and table lookup constructs a joint attainer. The construction on agreement also works when prices tie. With strict prices, disagreement forces the joint weighted absolute residual cost above the sum of the separate minima by at least one. Chart and price selection remain supplied (OWE-09); phase and the inner-product bridge remain open.
  *Terms required*: `S0_lean_core_host`, `S5_additive_cost_target`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core hosts the finite chart and integer arithmetic.*
  - `OWE-03` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *The proof uses the sum of weighted absolute residuals as the declared cost.*
  - `DER-114` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *A strictly lightest edge fixes a minimizing cycle residual; the constructive potential gives its rooted values.*
  - `DER-9137` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Uses the cycle costs and weights already linked to normalized rational blocks.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.CycleRepairOverlap` (`fm/lean/Math/WitnessedDifference/CycleRepairOverlap.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`, `S5_additive_cost_target`) and upstream inputs without `Classical.choice` or `sorryAx`: For supplied finite cycle charts with one common root, strict lightest edge prices determine the local minimizing vertex values relative to that root. A common integer potential attains every separate minimum exactly when the values agree on all identified vertices. The Boolean overlap test decides agreement and table lookup constructs a joint attainer. The construction on agreement also works when prices tie. With strict prices, disagreement forces the joint weighted absolute residual cost above the sum of the separate minima by at least one. Chart and price selection remain supplied (OWE-09); phase and the inner-product bridge remain open.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (6)**: `WitnessedDifference.CycleRepairOverlap.minimum_fixes_relative_potential`, `WitnessedDifference.CycleRepairOverlap.assemble_recovers_vertex`, `WitnessedDifference.CycleRepairOverlap.assemble_attains`, `WitnessedDifference.CycleRepairOverlap.joint_minimum_iff_overlap_agrees`, `WitnessedDifference.CycleRepairOverlap.overlap_check_exact`, `WitnessedDifference.CycleRepairOverlap.disagreement_forces_positive_gap`
  - **Lean verification receipt**: `dag/derivations/06_wdp/cycle_repair_overlap/evidence/lean.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g09/tests/test_cycle_repair_overlap.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/cycle_repair_overlap/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`, `OWE-03`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/CycleRepairOverlap.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9139` · Signed rational repair blocks and a finite mixing comparison

- **Code**: `SIGNED-CYCLE-REPAIR-WEIGHT-BLOCKS` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For supplied oriented weighted cycles, multiplying circulation by the lightest edge price gives an integer charge c whose magnitude is the separately attained cycle cost of DER-9137. The weighted charges survive common gauge shifts. For positive sum N of charge magnitudes, negating DER-9136 coordinates on negative charges gives block sum c, block square mass |c|/N, and total square mass one on N*N coordinates. Equality of full lift records is equality of ordered charge lists. For the given (1,1) and (1,-1) cycle charges, identical squared input weights produce the distinct outputs (49/50,1/50) and (1/50,49/50) under one specified rational mixer. Orientation, prices, alignment, and mixer are supplied; coherent phase and the general inner-product bridge remain open.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core and the registered constructive rationals host the finite arithmetic.*
  - `DER-9136` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Uses the rational block normalization and keeps the magnitudes of its coordinates.*
  - `DER-9137` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Identifies absolute weighted circulation with the existing sector weight.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.SignedCycleWeightBlocks` (`fm/lean/Math/WitnessedDifference/SignedCycleWeightBlocks.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For supplied oriented weighted cycles, multiplying circulation by the lightest edge price gives an integer charge c whose magnitude is the separately attained cycle cost of DER-9137. The weighted charges survive common gauge shifts. For positive sum N of charge magnitudes, negating DER-9136 coordinates on negative charges gives block sum c, block square mass |c|/N, and total square mass one on N*N coordinates. Equality of full lift records is equality of ordered charge lists. For the given (1,1) and (1,-1) cycle charges, identical squared input weights produce the distinct outputs (49/50,1/50) and (1/50,49/50) under one specified rational mixer. Orientation, prices, alignment, and mixer are supplied; coherent phase and the general inner-product bridge remain open.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (10)**: `WitnessedDifference.SignedCycleWeightBlocks.signed_block_recovers_charge`, `WitnessedDifference.SignedCycleWeightBlocks.signed_block_mass`, `WitnessedDifference.SignedCycleWeightBlocks.reverse_charge_negates_block`, `WitnessedDifference.SignedCycleWeightBlocks.lift_recovers_charges`, `WitnessedDifference.SignedCycleWeightBlocks.lift_normalized`, `WitnessedDifference.SignedCycleWeightBlocks.lift_equality_iff_charges`, `WitnessedDifference.SignedCycleWeightBlocks.magnitude_recovers_cycle_weights`, `WitnessedDifference.SignedCycleWeightBlocks.cycle_charges_gauge_invariant`, `WitnessedDifference.SignedCycleWeightBlocks.mix_preserves_pair_mass`, `WitnessedDifference.SignedCycleWeightBlocks.fixed_mixing_sees_cycle_sign`
  - **Lean verification receipt**: `dag/derivations/06_wdp/signed_cycle_weight_blocks/evidence/lean.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g09/tests/test_signed_cycle_weight_blocks.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/signed_cycle_weight_blocks/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/SignedCycleWeightBlocks.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9200` · Exact Gaussian-rational width for two normalized weights

- **Code**: `GAUSSIAN-RATIONAL-UNIT-WEIGHT-WIDTH` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Pairing adjacent real rational coordinates preserves square mass and uses the rounded-up half of the input length, including for DER-9136 blocks. At unit total mass the two specified sectors with masses 1/3 and 2/3 each require at least two Gaussian-rational coordinates, with an exact witness of total width four. The vector (1, 1+i) has squared mass ratio 1:2 and has no common Gaussian-rational rescaling to unit mass. Multiplication by the supplied i preserves sector mass, and two applications negate every coordinate. The sectors and carrier are inputs; the general geometry remains open.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core and the registered constructive rationals host the exact arithmetic.*
  - `DER-9136` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *The mass-preserving packing applies to the registered rational square-weight blocks.*
  - `TFQ-0617` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Uses the Gaussian-rational carrier, multiplicative square norm and the supplied i.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.GaussianWeightWidth` (`fm/lean/Math/WitnessedDifference/GaussianWeightWidth.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Pairing adjacent real rational coordinates preserves square mass and uses the rounded-up half of the input length, including for DER-9136 blocks. At unit total mass the two specified sectors with masses 1/3 and 2/3 each require at least two Gaussian-rational coordinates, with an exact witness of total width four. The vector (1, 1+i) has squared mass ratio 1:2 and has no common Gaussian-rational rescaling to unit mass. Multiplication by the supplied i preserves sector mass, and two applications negate every coordinate. The sectors and carrier are inputs; the general geometry remains open.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (9)**: `WitnessedDifference.GaussianWeightWidth.one_coordinate_cannot_realize_thirds`, `WitnessedDifference.GaussianWeightWidth.pack_preserves_mass`, `WitnessedDifference.GaussianWeightWidth.pack_coordinate_count`, `WitnessedDifference.GaussianWeightWidth.square_weight_blocks_pack_exactly`, `WitnessedDifference.GaussianWeightWidth.thirds_require_two_coordinates`, `WitnessedDifference.GaussianWeightWidth.two_sector_width_four_is_least`, `WitnessedDifference.GaussianWeightWidth.ray_ratio_exists_without_a_unit_representative`, `WitnessedDifference.GaussianWeightWidth.quarter_turn_preserves_refined_mass`, `WitnessedDifference.GaussianWeightWidth.quarter_turn_twice_is_sign_flip`
  - **Lean verification receipt**: `dag/derivations/06_wdp/gaussian_weight_width/evidence/lean.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g09/tests/test_gaussian_weight_width.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/gaussian_weight_width/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/GaussianWeightWidth.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9201` · Separate sector readouts and relative quarter turns in a two-coordinate pairing

- **Code**: `RELATIVE-PHASE-PAIRING-BOUNDARY` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For supplied Hermitian two-coordinate forms over Gaussian rationals, the separate axis readouts and common quarter turn admit every off-diagonal coefficient c. The two antipodal joint comparisons with second coordinates ±1 and ±i detect the real and imaginary parts of c separately; both equalities hold exactly when c is zero. Invariance under turning just the second coordinate by i is equivalent to c = 0. A sum-of-squares rival with nonzero c agrees on the axes and disagrees on a joint state. On aligned DER-9200 blocks the diagonal and coupled joint readouts are 1 and 13/9, with the latter becoming 10/9 under a turn of the second block alone. The Hermitian class and phase operation are supplied.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core and the constructive rational host supply the arithmetic.*
  - `DER-9200` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Uses the explicit unit-normalized thirds blocks and Gaussian-rational quarter turn.*
  - `TFQ-0617` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Uses the Gaussian-rational scalar and norm arithmetic from the finite Hermitian host.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.RelativePhasePairing` (`fm/lean/Math/WitnessedDifference/RelativePhasePairing.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For supplied Hermitian two-coordinate forms over Gaussian rationals, the separate axis readouts and common quarter turn admit every off-diagonal coefficient c. The two antipodal joint comparisons with second coordinates ±1 and ±i detect the real and imaginary parts of c separately; both equalities hold exactly when c is zero. Invariance under turning just the second coordinate by i is equivalent to c = 0. A sum-of-squares rival with nonzero c agrees on the axes and disagrees on a joint state. On aligned DER-9200 blocks the diagonal and coupled joint readouts are 1 and 13/9, with the latter becoming 10/9 under a turn of the second block alone. The Hermitian class and phase operation are supplied.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (8)**: `WitnessedDifference.RelativePhasePairing.axis_readouts`, `WitnessedDifference.RelativePhasePairing.common_quarter_turn`, `WitnessedDifference.RelativePhasePairing.two_comparisons_determine_cross_term`, `WitnessedDifference.RelativePhasePairing.relative_quarter_turn_iff_diagonal`, `WitnessedDifference.RelativePhasePairing.neither_comparison_alone_suffices`, `WitnessedDifference.RelativePhasePairing.coupled_rival_is_sum_of_squares`, `WitnessedDifference.RelativePhasePairing.coupled_rival_disagrees_on_joint_state`, `WitnessedDifference.RelativePhasePairing.normalized_thirds_allow_distinct_couplings`
  - **Lean verification receipt**: `dag/derivations/06_wdp/relative_phase_pairing/evidence/lean.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g09/tests/test_relative_phase_pairing.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/relative_phase_pairing/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/RelativePhasePairing.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9202` · Finite sector calibration and the squared repair-cost obstruction

- **Code**: `FINITE-SECTOR-CAPACITY-CALIBRATION` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For any integer-valued capacity C on a finite list of integer staging coordinates, the parallelogram law and invariance under a sign flip in any one coordinate are equivalent to C(u) being the sum of C(e_i) times u_i squared. Its polarized difference is four times the corresponding weighted dot product. On two supplied unit-price two-edge cycles sharing one root, the jointly attained minimum is 1, 1, 2, 2 at the two axis stagings, their sum, and their difference. The squared minima give 8 versus 4 in the parallelogram law. Sector choices, capacity laws and calibrations are inputs to the recovery, and this repair cost cannot supply the law by squaring.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *The constructive Lean host supplies integers, finite coordinates and proofs.*
  - `DER-84` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Uses the capacity law definitions and integer homogeneity derived by polarization.*
  - `DER-9137` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Uses the common-potential proof of simultaneous attainment over all potentials.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.SectorCapacity` (`fm/lean/Math/WitnessedDifference/SectorCapacity.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For any integer-valued capacity C on a finite list of integer staging coordinates, the parallelogram law and invariance under a sign flip in any one coordinate are equivalent to C(u) being the sum of C(e_i) times u_i squared. Its polarized difference is four times the corresponding weighted dot product. On two supplied unit-price two-edge cycles sharing one root, the jointly attained minimum is 1, 1, 2, 2 at the two axis stagings, their sum, and their difference. The squared minima give 8 versus 4 in the parallelogram law. Sector choices, capacity laws and calibrations are inputs to the recovery, and this repair cost cannot supply the law by squaring.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (7)**: `WitnessedDifference.SectorCapacity.sector_calibration_determines_capacity`, `WitnessedDifference.SectorCapacity.diagonal_respects_signs`, `WitnessedDifference.SectorCapacity.diagonal_conserves_capacity`, `WitnessedDifference.SectorCapacity.finite_sign_invariant_capacity_iff_diagonal`, `WitnessedDifference.SectorCapacity.polarized_capacity_is_weighted_dot`, `WitnessedDifference.SectorCapacity.repair_cost_is_minimum`, `WitnessedDifference.SectorCapacity.repair_cost_squared_fails_capacity_conservation`
  - **Lean verification receipt**: `dag/derivations/06_wdp/sector_capacity/evidence/lean.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g09/tests/test_sector_capacity.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/sector_capacity/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/SectorCapacity.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9203` · Real pairing from separate repair minima and collapse through their total

- **Code**: `RESOLVED-REPAIR-MINIMA-AND-REAL-PAIRING` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For a supplied weighted shared-root cycle family, multiply the claims of each sector by its integer staging coordinate. Squaring each separately attained minimum before summing gives the diagonal capacity with weights equal to the squares of the base weighted signed circulations. This capacity satisfies the parallelogram law and independent sign invariance. Polarization is four times the real dot product of the signed charge vectors. In the unit-price two-cycle model, every integer parallelogram capacity factoring through the scalar total minimum vanishes. The stages (2,0) and (1,1) share that minimum and their separate minima produce squared sums 4 and 2. The readout rule, fixed cycles and prices are supplied; complex phase and selection remain open.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *The constructive Lean host supplies the finite integer staging and arithmetic.*
  - `DER-9137` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Uses simultaneous attainment at the common potential for all the independently measured local minima.*
  - `DER-9139` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Uses that the minimum in a single cycle is the magnitude of the weighted signed circulation.*
  - `DER-9202` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Uses the existing diagonal capacity classification and weighted polarization.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.ResolvedRepairCapacity` (`fm/lean/Math/WitnessedDifference/ResolvedRepairCapacity.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For a supplied weighted shared-root cycle family, multiply the claims of each sector by its integer staging coordinate. Squaring each separately attained minimum before summing gives the diagonal capacity with weights equal to the squares of the base weighted signed circulations. This capacity satisfies the parallelogram law and independent sign invariance. Polarization is four times the real dot product of the signed charge vectors. In the unit-price two-cycle model, every integer parallelogram capacity factoring through the scalar total minimum vanishes. The stages (2,0) and (1,1) share that minimum and their separate minima produce squared sums 4 and 2. The readout rule, fixed cycles and prices are supplied; complex phase and selection remain open.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (5)**: `WitnessedDifference.ResolvedRepairCapacity.resolved_capacity_is_diagonal`, `WitnessedDifference.ResolvedRepairCapacity.resolved_capacity_conserves`, `WitnessedDifference.ResolvedRepairCapacity.resolved_pairing_is_dot_of_signed_charges`, `WitnessedDifference.ResolvedRepairCapacity.capacity_factoring_through_shared_root_total_is_zero`, `WitnessedDifference.ResolvedRepairCapacity.resolved_capacity_distinguishes_equal_totals`
  - **Lean verification receipt**: `dag/derivations/06_wdp/resolved_repair_capacity/evidence/lean.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g09/tests/test_resolved_repair_capacity.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/resolved_repair_capacity/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/ResolvedRepairCapacity.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9144` · Real polarization from paired-cycle repair minima

- **Code**: `PAIRED-CYCLE-REPAIR-MINIMA-AND-POLARIZATION` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Build a directed cycle from the ordered edge pairs of two supplied weighted cycles, using product claims and the product of their lightest prices. Its signed circulation and exact minimum repair cost are the respective products. For a supplied matching, the shared-root minimum over all integer potentials is the sum of the matched products of minima. Self-matching gives the DER-9203 quadratic capacity. The self-matched minima of two stages' sum and difference differ by four times the real dot product of the scaled signed circulations. The two matchings in the fixture yield minima 4 and 0. The product operation and matching are inputs, and the complex lift stays open.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Uses the constructive integer arithmetic and finite list operations of the Lean host.*
  - `DER-9137` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Uses exact shared-root attainment and its lower bound over all potentials.*
  - `DER-9139` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Uses the weighted signed circulation and its relation to the minimum.*
  - `DER-9203` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Identifies the self-matched minimum with the sector-resolved readout and gives its real polarization.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.PairedCycleRepair` (`fm/lean/Math/WitnessedDifference/PairedCycleRepair.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Build a directed cycle from the ordered edge pairs of two supplied weighted cycles, using product claims and the product of their lightest prices. Its signed circulation and exact minimum repair cost are the respective products. For a supplied matching, the shared-root minimum over all integer potentials is the sum of the matched products of minima. Self-matching gives the DER-9203 quadratic capacity. The self-matched minima of two stages' sum and difference differ by four times the real dot product of the scaled signed circulations. The two matchings in the fixture yield minima 4 and 0. The product operation and matching are inputs, and the complex lift stays open.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (7)**: `WitnessedDifference.PairedCycleRepair.paired_circulation_is_product`, `WitnessedDifference.PairedCycleRepair.paired_charge_is_product`, `WitnessedDifference.PairedCycleRepair.paired_weight_is_product`, `WitnessedDifference.PairedCycleRepair.matched_minimum_is_sum_of_products`, `WitnessedDifference.PairedCycleRepair.self_matched_minimum_is_capacity`, `WitnessedDifference.PairedCycleRepair.polarized_capacity_is_difference_of_attained_minima`, `WitnessedDifference.PairedCycleRepair.matching_changes_the_minimum`
  - **Lean verification receipt**: `dag/derivations/06_wdp/paired_cycle_repair/evidence/lean.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g09/tests/test_paired_cycle_repair.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/paired_cycle_repair/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/PairedCycleRepair.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9145` · Four-position Parseval identity and the Gaussian pairing from repair minima

- **Code**: `FOUR-RETURN-PARSEVAL-OF-REPAIR-MINIMA` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  On a supplied ordered four-position return over common finite integer sectors, the opposite-position differences transform by a quarter turn. They vanish exactly on rows fixed by the half turn. Four times the sum of the four original capacities equals the sum of total and alternating capacities plus twice the sum of the two difference capacities. This identity applies to the attained paired-cycle minima of DER-9144. Polarization of those minima on like and crossed differences computes four times the conjugate dot product of the Gaussian-integer charge vectors. Reversing the order preserves the difference capacity and conjugates its pairing. The return order and comparison of sectors across its positions are supplied; their derivation and the general Hilbert lift remain open.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Uses the constructive Lean host for finite integer staging and proof.*
  - `DER-62` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Uses the registered Gaussian-integer carrier and operations to identify the real quarter turn.*
  - `DER-84` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Uses integer capacity conservation and integer polarization.*
  - `DER-9144` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Uses the equality of paired minima with quadratic capacity and polarization.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.FourReturnRepair` (`fm/lean/Math/WitnessedDifference/FourReturnRepair.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: On a supplied ordered four-position return over common finite integer sectors, the opposite-position differences transform by a quarter turn. They vanish exactly on rows fixed by the half turn. Four times the sum of the four original capacities equals the sum of total and alternating capacities plus twice the sum of the two difference capacities. This identity applies to the attained paired-cycle minima of DER-9144. Polarization of those minima on like and crossed differences computes four times the conjugate dot product of the Gaussian-integer charge vectors. Reversing the order preserves the difference capacity and conjugates its pairing. The return order and comparison of sectors across its positions are supplied; their derivation and the general Hilbert lift remain open.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (11)**: `WitnessedDifference.FourReturnRepair.four_returns_cancel`, `WitnessedDifference.FourReturnRepair.relative_return_is_quarter_turn`, `WitnessedDifference.FourReturnRepair.half_turn_fixed_iff_odd_zero`, `WitnessedDifference.FourReturnRepair.four_return_parseval`, `WitnessedDifference.FourReturnRepair.odd_return_capacity_is_invariant`, `WitnessedDifference.FourReturnRepair.paired_cycle_minima_obey_four_return_parseval`, `WitnessedDifference.FourReturnRepair.odd_charge_turn_is_multiplication_by_i`, `WitnessedDifference.FourReturnRepair.odd_pairing_is_scaled_conjugate_dot`, `WitnessedDifference.FourReturnRepair.reversal_conjugates_charge_and_preserves_odd_capacity`, `WitnessedDifference.FourReturnRepair.reversing_the_return_order_conjugates_odd_pairing`, `WitnessedDifference.FourReturnRepair.four_return_can_retain_an_odd_component`
  - **Lean verification receipt**: `dag/derivations/06_wdp/four_return_repair/evidence/lean.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g09/tests/test_four_return_repair.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/four_return_repair/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/FourReturnRepair.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9146` · Binary return lifts and the distinct half-turn criterion

- **Code**: `BINARY-RETURN-CENTRAL-LIFT-CLASSIFICATION` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  On a supplied visible C2 coordinate and C2 kernel, associativity, visible projection and central kernel translation determine exactly two products by the square of a lifted step. The split product has all squares equal to identity. In the cyclic product either visible step lift squares to the nonidentity kernel element. These lifts act by opposite quarter turns on the four-position row, with reversal exchanging them and preserving the visible operation. The half turn can change the row's opposite-position readout while projecting to identity. An action of the original C2 always sends two steps to identity, and an action on Unit still hides the lifted half turn. The central lift and selection of its product remain supplied.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Uses the constructive host for finite product tables, functions and the carrier Unit.*
  - `DER-02` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Uses the existing two-element operation and its cancellation law as the visible history.*
  - `DER-9145` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Uses the registered return row, quarter turn and opposite-position difference readout.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.BinaryReturnLift` (`fm/lean/Math/WitnessedDifference/BinaryReturnLift.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: On a supplied visible C2 coordinate and C2 kernel, associativity, visible projection and central kernel translation determine exactly two products by the square of a lifted step. The split product has all squares equal to identity. In the cyclic product either visible step lift squares to the nonidentity kernel element. These lifts act by opposite quarter turns on the four-position row, with reversal exchanging them and preserving the visible operation. The half turn can change the row's opposite-position readout while projecting to identity. An action of the original C2 always sends two steps to identity, and an action on Unit still hides the lifted half turn. The central lift and selection of its product remain supplied.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (12)**: `WitnessedDifference.BinaryReturnLift.two_products_satisfy_lift_laws`, `WitnessedDifference.BinaryReturnLift.lift_product_is_determined_by_the_square`, `WitnessedDifference.BinaryReturnLift.split_lift_has_no_order_four_element`, `WitnessedDifference.BinaryReturnLift.nonsplit_lift_has_distinct_half_turn`, `WitnessedDifference.BinaryReturnLift.half_turn_is_independent_of_visible_lift`, `WitnessedDifference.BinaryReturnLift.reversing_lifts_preserves_product_and_projection`, `WitnessedDifference.BinaryReturnLift.no_visible_step_lift_fixed_by_reversal`, `WitnessedDifference.BinaryReturnLift.nonsplit_lift_acts_on_four_positions`, `WitnessedDifference.BinaryReturnLift.operation_reversal_effect_is_return_order_reversal`, `WitnessedDifference.BinaryReturnLift.c2_action_cannot_retain_a_half_turn`, `WitnessedDifference.BinaryReturnLift.one_place_hides_even_the_nonsplit_half_turn`, `WitnessedDifference.BinaryReturnLift.nonsplit_half_turn_can_change_a_staging`
  - **Lean verification receipt**: `dag/derivations/06_wdp/binary_return_lift/evidence/lean.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g09/tests/test_binary_return_lift.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/binary_return_lift/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/BinaryReturnLift.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9147` · Exact four-step orbit from a surviving half turn and two even arrivals

- **Code**: `FOUR-STEP-RETURN-FROM-TWO-EVEN-ARRIVALS` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Cancellation with a supplied undo removes adjacent inverse pairs. If the step is its own undo, the double step acts as identity. For an injective step at a supplied seed with distinct double-step arrival, bounding every even arrival by the seed and double-step arrival is equivalent to fourth-step closure. The orbit has four distinct arrivals, realizes the cyclic return product, and decides equality of forward histories by residues modulo four. With the undo, lifted labels decide all mixed word arrivals. A six-step example has inverse cancellation, alternating parity and a distinct double-step arrival, and fails fourth-step closure. Earlier reciprocity still has to supply the surviving double step and the even-arrival bound.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Uses the constructive host for functions, iterated actions and lists of steps.*
  - `DER-9146` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Identifies the recovered composition and inverse labels with the cyclic product of the binary lift.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.ReturnOrbit` (`fm/lean/Math/WitnessedDifference/ReturnOrbit.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Cancellation with a supplied undo removes adjacent inverse pairs. If the step is its own undo, the double step acts as identity. For an injective step at a supplied seed with distinct double-step arrival, bounding every even arrival by the seed and double-step arrival is equivalent to fourth-step closure. The orbit has four distinct arrivals, realizes the cyclic return product, and decides equality of forward histories by residues modulo four. With the undo, lifted labels decide all mixed word arrivals. A six-step example has inverse cancellation, alternating parity and a distinct double-step arrival, and fails fourth-step closure. Earlier reciprocity still has to supply the surviving double step and the even-arrival bound.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (13)**: `WitnessedDifference.ReturnOrbit.advance_add`, `WitnessedDifference.ReturnOrbit.inverse_pair_cancels_in_any_continuation`, `WitnessedDifference.ReturnOrbit.own_undo_forces_half_turn_collapse`, `WitnessedDifference.ReturnOrbit.two_even_arrivals_force_four_step_closure`, `WitnessedDifference.ReturnOrbit.recovered_orbit_intertwines_step`, `WitnessedDifference.ReturnOrbit.recovered_orbit_intertwines_product`, `WitnessedDifference.ReturnOrbit.orbit_has_exactly_four_distinct_labels`, `WitnessedDifference.ReturnOrbit.closing_orbit_factors_all_forward_histories`, `WitnessedDifference.ReturnOrbit.two_even_arrival_criterion_is_exact`, `WitnessedDifference.ReturnOrbit.arrival_equality_is_exactly_mod_four`, `WitnessedDifference.ReturnOrbit.reversible_histories_follow_the_recovered_lift`, `WitnessedDifference.ReturnOrbit.reversible_arrivals_equal_iff_lifted_labels_equal`, `WitnessedDifference.ReturnOrbit.inverse_cancellation_and_parity_allow_six_steps`
  - **Lean verification receipt**: `dag/derivations/06_wdp/return_orbit/evidence/lean.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g09/tests/test_return_orbit.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/return_orbit/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/ReturnOrbit.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9151` · Exact four-step return from two supplied partners

- **Code**: `PAIRED-PARTNER-EXACT-FOUR` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For two supplied fixed-point-free involutions on one carrier, the composite is invertible, is the identity exactly when the partners agree, and squares to the identity exactly when they commute. An exact four-step orbit injects eight labels into the carrier. This gives a sharp bound among indexed finite carriers, attained on eight positions, and specializes the two-even-arrival criterion of DER-9147. Rust checks 11,261 ordered matching pairs through size eight, including 5,040 with exact four-step seeds.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `TFQ-0553` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Uses ObserverResolution.not_injective_fin_of_lt to turn the eight-label injection into the lower bound for Fin n.*
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Uses the constructive host and the input data named in the derivation.*
  - `DER-9147` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Instantiates the exact four-step orbit and two-even-arrival criterion.*
  - `DER-9150` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Local partners motivate a separate supplied pair of compositions on one common carrier.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.PairedPartnerReturn` (`fm/lean/Math/WitnessedDifference/PairedPartnerReturn.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For two supplied fixed-point-free involutions on one carrier, the composite is invertible, is the identity exactly when the partners agree, and squares to the identity exactly when they commute. An exact four-step orbit injects eight labels into the carrier. This gives a sharp bound among indexed finite carriers, attained on eight positions, and specializes the two-even-arrival criterion of DER-9147. Rust checks 11,261 ordered matching pairs through size eight, including 5,040 with exact four-step seeds.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (17)**: `combined_injective`, `combined_identity_iff`, `combined_inverse`, `combined_square_identity_iff`, `exact_four_embeds_eight`, `minimum_eight`, `two_even_arrivals_embed_eight`, `exact_four_intertwines_cyclic_product`, `double_arrival_can_survive_without_fourth_closure`, `dropping_freeness_allows_four_positions`, `eightIndex_injective`, `injective_of_involution`, `partner_outside_cycle`, `reverse_advance`, `reverse_step`, `swapped_right_inverse`, `twoRows_injective`
  - **Lean verification receipt**: `dag/derivations/06_wdp/paired_partner_return/evidence/lean.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g09/tests/test_paired_partner_return.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/paired_partner_return/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/PairedPartnerReturn.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9152` · Cycle overlap and rational repair mass

- **Code**: `CYCLE-OVERLAP-RATIONAL-REPAIR-MASS` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For two supplied weighted integer cycle charts sharing the root and one other vertex, separately minimal repair costs are attainable together exactly when the intervals of admissible relative values intersect, including ties and zero prices. The checked chart transport preserves circulation and declared costs, disjoint aggregation commutes with normalization, and unit-price shared-root cycles realize every supplied finite nonnegative rational profile with a positive common denominator and positive total. Rust checks 8,748 chart cases and 252 profiles. Chart and price selection remain supplied.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Uses the constructive host and the input data named in the derivation.*
  - `DER-9137` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Uses shared-root minimization, sector and weight data.*
  - `DER-9138` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Extends chart overlap across all attainable values including ties.*
  - `DER-9139` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Uses signed price-weighted circulation and its absolute cost.*
  - `DER-9142` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Uses exact finite normalization.*
  - `DER-9150` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Supplied incidence gluing motivates the separate chart compatibility test.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.RepairMassBridge` (`fm/lean/Math/WitnessedDifference/RepairMassBridge.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For two supplied weighted integer cycle charts sharing the root and one other vertex, separately minimal repair costs are attainable together exactly when the intervals of admissible relative values intersect, including ties and zero prices. The checked chart transport preserves circulation and declared costs, disjoint aggregation commutes with normalization, and unit-price shared-root cycles realize every supplied finite nonnegative rational profile with a positive common denominator and positive total. Rust checks 8,748 chart cases and 252 profiles. Chart and price selection remain supplied.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (38)**: `arc_boundary_lower`, `arc_boundary_attained`, `split_boundary_minimum`, `split_minimum_lower`, `split_minimum_interval`, `interval_witness_sound`, `interval_witness_exact`, `joint_attainment_iff_intersection`, `quotient_chart_gauge_preserves_circulation`, `chart_cost_transport`, `chart_charge_and_minimum_transport`, `aggregate_disjoint_total`, `aggregate_disjoint_normalization`, `common_denominator_total`, `common_denominator_normalization`, `count_sector_exact`, `shared_root_realizes_profile`, `split_circulation`, `split_sector_minimum`, `split_sector_cost`, `sector_joint_attainment_iff_intersection`, `reoptimized_pair_minimum`, `closed_cost`, `closed_hol`, `distance_ordered`, ... (38 total declarations)
  - **Lean verification receipt**: `dag/derivations/06_wdp/repair_mass_bridge/evidence/lean.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g09/tests/test_repair_mass_bridge.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/repair_mass_bridge/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/RepairMassBridge.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9153` · Ordered return, shared staging and exact norm descent

- **Code**: `ORDERED-RETURN-RATIONAL-DESCENT` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  On a supplied weighted cycle family, scaled charges determine the stage values exactly on sectors with nonzero base charge, and paired minima and resolved diagonal capacity induce the same polarization on common integer stages. The paired-partner return gives the ordered four-position comparison and Gaussian quarter turn. A common anchor shift preserves the pairing while an independent shift can change it. Gaussian-rational squared-coordinate descent is equivalent to row sparsity in the finite common-denominator model. The sectors, staged readout, and comparison inputs are supplied.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Uses the constructive host and the input data named in the derivation.*
  - `DER-9151` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Uses the attained paired-partner orbit to supply an ordered four-return.*
  - `DER-9144` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Uses the paired-minimum evaluation on integer stages.*
  - `DER-9145` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Uses the four-position identity and signed quarter turn.*
  - `DER-9203` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Uses the resolved capacity on signed stage coordinates.*
  - `DER-263` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Uses the Gaussian-integer row-sparse descent theorem after clearing denominators.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.ReturnPairingBridge` (`fm/lean/Math/WitnessedDifference/ReturnPairingBridge.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: On a supplied weighted cycle family, scaled charges determine the stage values exactly on sectors with nonzero base charge, and paired minima and resolved diagonal capacity induce the same polarization on common integer stages. The paired-partner return gives the ordered four-position comparison and Gaussian quarter turn. A common anchor shift preserves the pairing while an independent shift can change it. Gaussian-rational squared-coordinate descent is equivalent to row sparsity in the finite common-denominator model. The sectors, staged readout, and comparison inputs are supplied.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (12)**: `stagedCharge_is_scaled_claim_charge`, `stagedCharge_eq_iff_active_agreement`, `stagedCharge_zero_iff_active_zero`, `shared_staging_polarizations`, `returnRow_advances_by_turn`, `attained_partner_order_carries_repair_pairing`, `common_anchor_shift_preserves_pairing`, `shifting_both_return_seeds_preserves_pairing`, `independent_anchor_shift_can_change_pairing`, `finite_entries_admit_common_denominator`, `rational_norm_descent_iff_row_sparse`, `common_quarter_turn_preserves_product`
  - **Lean verification receipt**: `dag/derivations/06_wdp/return_pairing_bridge/evidence/lean.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g09/tests/test_return_pairing_bridge.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/return_pairing_bridge/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/ReturnPairingBridge.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9154` · Conditional finite lift of attained repair weights

- **Code**: `CONDITIONAL-ATTAINED-WEIGHT-LIFT` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For a supplied scalar field, nonzero total, roots of the normalized weights, and unit-mass pairs, finite coordinate squared masses recover the normalized profile. The conjugate coordinate pairing is preserved by supplied permutations. For a supplied shared-root weighted cycle family with positive total, the same potential attains the charge magnitudes and the single-coordinate representation over the rationals agrees sector by sector with the refinement when the required roots and unit pairs are supplied. On encoded signed return charges, a closed-return shift acts by the coordinate quarter turn. Exact Rust checks and a pinned finite source comparison record the field, phase, and update inputs. IMG-03 remains open.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Uses the constructive host and the input data named in the derivation.*
  - `DER-9136` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Uses exact rational block mass for the coordinate comparison.*
  - `DER-9137` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Uses the common attaining cycle potential and sector weights.*
  - `DER-9139` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Identifies the charge magnitudes with weights.*
  - `DER-9124` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Uses the constructive rational field instance.*
  - `DER-9200` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Records the difference between a rational refinement and a single coordinate.*
  - `DER-9153` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Transfers the closed-return rotation into the coordinate-pair algebra.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.ConditionalCoordinateLift` (`fm/lean/Math/WitnessedDifference/ConditionalCoordinateLift.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For a supplied scalar field, nonzero total, roots of the normalized weights, and unit-mass pairs, finite coordinate squared masses recover the normalized profile. The conjugate coordinate pairing is preserved by supplied permutations. For a supplied shared-root weighted cycle family with positive total, the same potential attains the charge magnitudes and the single-coordinate representation over the rationals agrees sector by sector with the refinement when the required roots and unit pairs are supplied. On encoded signed return charges, a closed-return shift acts by the coordinate quarter turn. Exact Rust checks and a pinned finite source comparison record the field, phase, and update inputs. IMG-03 remains open.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (14)**: `multiplicative_mass`, `multiplication_associative`, `supplied_lift_has_weight`, `normalized_readout`, `normalized_raw_lift_readout`, `normalized_total`, `supplied_permutation_isometry`, `self_pair_is_total_squared_mass`, `pairing_conjugate_symmetric`, `supplied_coordinate_agrees_with_refined_mass`, `joint_repair_normalized_readout`, `closed_return_uses_coordinate_quarter_turn`, `pairTotal_permuted`, `scale_total`
  - **Lean verification receipt**: `dag/derivations/06_wdp/conditional_coordinate_lift/evidence/lean.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g07/tests/test_conditional_coordinate_lift.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/conditional_coordinate_lift/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/ConditionalCoordinateLift.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9155` · Pairwise overlap for supplied repair charts

- **Code**: `PAIRWISE-INTERVAL-REPAIR-GLUING` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For three supplied split-cycle charts with declared shared root and overlap, pairwise joint attainment gives a shared overlap value and separately minimum-attaining potentials for all three charts. For four supplied nonempty integer intervals, the twelve directed cross-inequalities give a common point, and each condition is necessary within that grammar. Rust checks all 4096 candidate subsets on 50625 bounded configurations and checks a separate binary-link obstruction. A global vertex-carrier gluing map has not been supplied. OWE-05 and IMG-03 remain open.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Uses the constructive host and supplied interval and split-cycle charts.*
  - `DER-9152` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Uses exact minimizing intervals and two-cycle joint attainment.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.FourIntervalGluing` (`fm/lean/Math/WitnessedDifference/FourIntervalGluing.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For three supplied split-cycle charts with declared shared root and overlap, pairwise joint attainment gives a shared overlap value and separately minimum-attaining potentials for all three charts. For four supplied nonempty integer intervals, the twelve directed cross-inequalities give a common point, and each condition is necessary within that grammar. Rust checks all 4096 candidate subsets on 50625 bounded configurations and checks a separate binary-link obstruction. A global vertex-carrier gluing map has not been supplied. OWE-05 and IMG-03 remain open.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (8)**: `median_mem`, `median_swap`, `median_rotate`, `triple_helly`, `pairwise_joint_attainment_gives_three`, `four_closed_helly`, `each_cross_inequality_is_needed`, `three_binary_links_can_conflict`
  - **Lean verification receipt**: `dag/derivations/06_wdp/four_interval_gluing/evidence/lean.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g09/tests/test_four_interval_gluing.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/four_interval_gluing/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/FourIntervalGluing.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9156` · Common repair on a carrier with two shared vertices

- **Code**: `SHARED-CARRIER-JOINT-ATTAINMENT` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For a supplied finite family of split cycles whose carrier identifies only the common root and common overlap and keeps all strict interiors private to each arc, pairwise joint attainment is equivalent to one rooted carrier potential attaining every independent chart minimum. Lean constructs the potential and checks the original costs. Identifying a third vertex can raise the joint minimum from zero to two in the two unit-price triangle example. OWE-05 and IMG-03 remain open.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Uses the constructive Lean host and supplied finite chart family.*
  - `DER-9152` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Uses the original split-cycle costs, arc potential, and minimizing intervals.*
  - `DER-9155` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Extends the finite interval overlap result to a family and supplies an explicit separated carrier.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.SharedCarrierGluing` (`fm/lean/Math/WitnessedDifference/SharedCarrierGluing.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For a supplied finite family of split cycles whose carrier identifies only the common root and common overlap and keeps all strict interiors private to each arc, pairwise joint attainment is equivalent to one rooted carrier potential attaining every independent chart minimum. Lean constructs the potential and checks the original costs. Identifying a third vertex can raise the joint minimum from zero to two in the two unit-price triangle example. OWE-05 and IMG-03 remain open.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (7)**: `common_interval_witness`, `finite_interval_helly`, `assembled_at_position`, `assembled_cost`, `carrier_minimum_implies_contains`, `shared_carrier_joint_attainment`, `third_shared_vertex_positive_gap`
  - **Lean verification receipt**: `dag/derivations/06_wdp/shared_carrier_gluing/evidence/lean.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g09/tests/test_shared_carrier_gluing.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/shared_carrier_gluing/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/SharedCarrierGluing.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9157` · Coordinate masses from jointly attained carrier costs

- **Code**: `ATTAINED-CARRIER-COORDINATE-READOUT` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For a supplied finite split-cycle carrier sharing only the root and overlap, pairwise joint attainment supplies one rooted potential attaining every independent chart minimum. Over the declared rational field, if the sum of the minima is nonzero and square roots of the normalized minima and unit-mass pairs are supplied for every chart, the squared coordinate masses equal the actual attained repair costs divided by their total, and sum to one. The readout equality holds for every attaining potential. OWE-05 and IMG-03 remain open.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Uses the constructive host and supplied finite chart and scalar inputs.*
  - `DER-9156` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Supplies a rooted potential realizing all independent chart minima on the declared carrier.*
  - `DER-9154` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Uses the supplied rational roots and unit-pair coordinate calculation.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.AttainedCarrierCoordinateLift` (`fm/lean/Math/WitnessedDifference/AttainedCarrierCoordinateLift.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For a supplied finite split-cycle carrier sharing only the root and overlap, pairwise joint attainment supplies one rooted potential attaining every independent chart minimum. Over the declared rational field, if the sum of the minima is nonzero and square roots of the normalized minima and unit-mass pairs are supplied for every chart, the squared coordinate masses equal the actual attained repair costs divided by their total, and sum to one. The readout equality holds for every attaining potential. OWE-05 and IMG-03 remain open.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (2)**: `attaining_potential_readout`, `joint_attainment_readout`
  - **Lean verification receipt**: `dag/derivations/06_wdp/attained_carrier_coordinate_lift/evidence/lean.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g07/tests/test_attained_carrier_coordinate_lift.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/attained_carrier_coordinate_lift/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/AttainedCarrierCoordinateLift.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-9158` · Formal replay of the interval candidate search

- **Code**: `INTERVAL-CANDIDATE-SEARCH-REPLAY` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  For four nonempty closed integer intervals, the grammar of subsets of the twelve ordered cross inequalities has 4096 masks. The Lean result equates the Boolean acceptance test with soundness for all integer endpoint assignments. Mask 4095 selects all twelve inequalities and is the sole sound mask in this grammar. The independent Rust search reproduces that survivor on the 50625 bounded configurations. OWE-05 and IMG-03 remain open.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Uses the constructive host and the supplied interval criterion grammar.*
  - `DER-9155` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Uses the four-interval sufficiency theorem, omission witnesses, and original search record.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.IntervalCandidateSearch` (`fm/lean/Math/WitnessedDifference/IntervalCandidateSearch.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: For four nonempty closed integer intervals, the grammar of subsets of the twelve ordered cross inequalities has 4096 masks. The Lean result equates the Boolean acceptance test with soundness for all integer endpoint assignments. Mask 4095 selects all twelve inequalities and is the sole sound mask in this grammar. The independent Rust search reproduces that survivor on the 50625 bounded configurations. OWE-05 and IMG-03 remain open.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (5)**: `sound_iff_all_cross`, `ordered_cross_encoding`, `passes_iff_sound`, `unique_survivor`, `bounded_sound_iff_unique`
  - **Lean verification receipt**: `dag/derivations/06_wdp/interval_candidate_search/evidence/lean.json`
  - **Executable Rust checks (1)**: `code/rust/src/checks/checks_g09/tests/test_four_interval_gluing.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/interval_candidate_search/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/IntervalCandidateSearch.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-3019` · Upstream (R): norm conservation on three sectors forces an additive (quadratic) readout …

- **Code**: `INTAKE-3019` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Original-host proof registered at DER-16307. Native Lean discharge remains open. Recovered claim (high value): Upstream (R): norm conservation on three sectors forces an additive (quadratic) readout (three_sector_norm_conservation_implies_quadratic_additivity) Read in dag/derivations/06_wdp/der_85/evidence/06_upstream_map.md (sha256 8ace8550e724), §2 last row. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-85` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-85.*
  - `DER-16307` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Original-host proof registered at DER-16307. Native Lean discharge remains open.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Original-host proof registered at DER-16307. Native Lean discharge remains open. Recovered claim (high value): Upstream (R): norm conservation on three sectors forces an additive (quadratic) readout (three_sector_norm_conservation_implies_quadratic_additivity) Read in dag/derivations/06_wdp/der_85/evidence/06_upstream_map.md (sha256 8ace8550e724), §2 last row. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/der_85/evidence/06_upstream_map.md`, `dag/derivations/integration/ready_intake_50/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3020` · Upstream (R) counterexample: a hexagon norm on two sectors satisfies reciprocity (Radon) without Ficken …

- **Code**: `INTAKE-3020` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (high value): Upstream (R) counterexample: a hexagon norm on two sectors satisfies reciprocity (Radon) without Ficken symmetry/the law and reaches CHSH S = 3 (hexagon_radon_reciprocity_without_ficken_reaches_three); so Move 1 alone does not give the 2sqrt2 bound Read in dag/derivations/06_wdp/der_85/evidence/06_upstream_map.md (sha256 8ace8550e724), §2 last-but-one row. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `OWE-14` (`OWED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to OWE-14.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (high value): Upstream (R) counterexample: a hexagon norm on two sectors satisfies reciprocity (Radon) without Ficken symmetry/the law and reaches CHSH S = 3 (hexagon_radon_reciprocity_without_ficken_reaches_three); so Move 1 alone does not give the 2sqrt2 bound Read in dag/derivations/06_wdp/der_85/evidence/06_upstream_map.md (sha256 8ace8550e724), §2 last-but-one row. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/der_85/evidence/06_upstream_map.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3021` · Upstream (R): Q(sqrt2) Hadamard quadratic readout family and monotonicity squeeze selecting the quadratic …

- **Code**: `INTAKE-3021` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Original-host proof registered at DER-16308. Native Lean discharge remains open. Recovered claim (high value): Upstream (R): Q(sqrt2) Hadamard quadratic readout family and monotonicity squeeze selecting the quadratic readout (qsqrt2_hadamard_quadratic_family_and_monotonicity_squeeze); explicitly not ported Read in dag/derivations/06_wdp/der_85/evidence/06_upstream_map.md (sha256 8ace8550e724), §2 qsqrt2 row. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-85` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-85.*
  - `DER-16308` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Original-host proof registered at DER-16308. Native Lean discharge remains open.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Original-host proof registered at DER-16308. Native Lean discharge remains open. Recovered claim (high value): Upstream (R): Q(sqrt2) Hadamard quadratic readout family and monotonicity squeeze selecting the quadratic readout (qsqrt2_hadamard_quadratic_family_and_monotonicity_squeeze); explicitly not ported Read in dag/derivations/06_wdp/der_85/evidence/06_upstream_map.md (sha256 8ace8550e724), §2 qsqrt2 row. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/der_85/evidence/06_upstream_map.md`, `dag/derivations/integration/ready_intake_50/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3022` · Graph-only forest exactness: for an edge list that is Acyclic (removing any edge occurrence leaves no …

- **Code**: `INTAKE-3022` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16204` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (high value): Graph-only forest exactness: for an edge list that is Acyclic (removing any edge occurrence leaves no return walk between its endpoints; no peeling order assumed), every integer and every rational edge weighting is exact (acyclic_integer_exact, acyclic_rational_exact); loops, parallel edges and... Read in dag/derivations/06_wdp/lggr_forest_handoff/README.md (sha256 01d09d0f71d7), Unfinished forest extension. A check exists (lean4/Handoffs/LggrForest/ForestAcyclicity.lean:acyclic_rational_exact) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed. Reconstruction: DER-16204 checks the following result. If each edge occurrence can be cut off from its other endpoint while preserving the sides of all remaining edges, every weighting is a potential difference over the integers and the rationals. The cited no-return-walk handoff also establishes both specializations directly.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-214` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-214.*
  - `DER-16204` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Integer and rational potentials on a graph forest on the stated carrier.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16204` (`DER-16204` (`WitnessedDifference.ForestCutPotential`: `potential`, `integer_exact`, `rational_exact`)). Retrieve `DER-16204` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Recovered claim (high value): Graph-only forest exactness: for an edge list that is Acyclic (removing any edge occurrence leaves no return walk between its endpoints; no peeling order assumed), every integer and every rational edge weighting is exact (acyclic_integer_exact, acyclic_rational_exact); loops, parallel edges and... Read in dag/derivations/06_wdp/lggr_forest_handoff/README.md (sha256 01d09d0f71d7), Unfinished forest extension. A check exists (lean4/Handoffs/LggrForest/ForestAcyclicity.lean:acyclic_rational_exact) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed. Reconstruction: DER-16204 checks the following result. If each edge occurrence can be cut off from its other endpoint while preserving the sides of all remaining edges, every weighting is a potential difference over the integers and the rationals. The cited no-return-walk handoff also establishes both specializations directly.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16204`
  - **Lean verification receipt**: `see discharging node(s) `DER-16204``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16204`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/lggr_forest_handoff/README.md`, `dag/derivations/08_spine/obligation_derivations/repair.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16204`. Retrieve `DER-16204` for its exact statement, terms, and evidence.

---

### `OWE-3249` · [model] On refined hosts, sector readout descends iff each block T_k=M_k*M_k is scalar on input fibres and …

- **Code**: `INTAKE-3249` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (medium value): [model] On refined hosts, sector readout descends iff each block T_k=M_k*M_k is scalar on input fibres and zero between fibres; row-sparsity neither necessary nor sufficient (diag(1,0) vs 3-4-5 rotation). Read in dag/derivations/06_wdp/conditional_coordinate_lift/evidence/model_reviews/route-coordinate-lift-fable.answer.md (sha256 c0e9aedd4abf), sec 5. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9154` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9154.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (medium value): [model] On refined hosts, sector readout descends iff each block T_k=M_k*M_k is scalar on input fibres and zero between fibres; row-sparsity neither necessary nor sufficient (diag(1,0) vs 3-4-5 rotation). Read in dag/derivations/06_wdp/conditional_coordinate_lift/evidence/model_reviews/route-coordinate-lift-fable.answer.md (sha256 c0e9aedd4abf), sec 5. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/conditional_coordinate_lift/evidence/model_reviews/route-coordinate-lift-fable.answer.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3250` · [model] Square updates on a one-coordinate host that both descend and preserve the total are exactly …

- **Code**: `INTAKE-3250` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (medium value): [model] Square updates on a one-coordinate host that both descend and preserve the total are exactly permutations with norm-one phases. Read in dag/derivations/06_wdp/conditional_coordinate_lift/evidence/model_reviews/route-coordinate-lift-fable.answer.md (sha256 c0e9aedd4abf), sec 6. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9154` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9154.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (medium value): [model] Square updates on a one-coordinate host that both descend and preserve the total are exactly permutations with norm-one phases. Read in dag/derivations/06_wdp/conditional_coordinate_lift/evidence/model_reviews/route-coordinate-lift-fable.answer.md (sha256 c0e9aedd4abf), sec 6. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/conditional_coordinate_lift/evidence/model_reviews/route-coordinate-lift-fable.answer.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3251` · Upstream (R): Ficken symmetry follows from the parallelogram law, fails for l1, and implies Birkhoff-James …

- **Code**: `INTAKE-3251` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (medium value): Upstream (R): Ficken symmetry follows from the parallelogram law, fails for l1, and implies Birkhoff-James symmetry and homogeneous isosceles orthogonality Read in dag/derivations/06_wdp/der_85/evidence/06_upstream_map.md (sha256 8ace8550e724), §2 Ficken row. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `OWE-14` (`OWED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to OWE-14.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (medium value): Upstream (R): Ficken symmetry follows from the parallelogram law, fails for l1, and implies Birkhoff-James symmetry and homogeneous isosceles orthogonality Read in dag/derivations/06_wdp/der_85/evidence/06_upstream_map.md (sha256 8ace8550e724), §2 Ficken row. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/der_85/evidence/06_upstream_map.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3252` · Upstream (R): SO(2) two-mode reversibility implies upper parallelogram, law and CHSH <= 2sqrt2; l1 fails …

- **Code**: `INTAKE-3252` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (medium value): Upstream (R): SO(2) two-mode reversibility implies upper parallelogram, law and CHSH <= 2sqrt2; l1 fails it (continuous premise kept Supplied; finite B3 ported) Read in dag/derivations/06_wdp/der_85/evidence/06_upstream_map.md (sha256 8ace8550e724), §2 SO2 row. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-85` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-85.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (medium value): Upstream (R): SO(2) two-mode reversibility implies upper parallelogram, law and CHSH <= 2sqrt2; l1 fails it (continuous premise kept Supplied; finite B3 ported) Read in dag/derivations/06_wdp/der_85/evidence/06_upstream_map.md (sha256 8ace8550e724), §2 SO2 row. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/der_85/evidence/06_upstream_map.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3253` · Upstream (R): Holder self-duality holds iff p = 2 (holder_self_dual_iff_p_eq_two)

- **Code**: `INTAKE-3253` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (medium value): Upstream (R): Holder self-duality holds iff p = 2 (holder_self_dual_iff_p_eq_two) Read in dag/derivations/06_wdp/der_85/evidence/06_upstream_map.md (sha256 8ace8550e724), §2 holder row. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-81` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-81.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (medium value): Upstream (R): Holder self-duality holds iff p = 2 (holder_self_dual_iff_p_eq_two) Read in dag/derivations/06_wdp/der_85/evidence/06_upstream_map.md (sha256 8ace8550e724), §2 holder row. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/der_85/evidence/06_upstream_map.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3254` · Upstream (R): Schur complement Gram PSD iff Tsirelson; l1 cosine Gram fails PSD

- **Code**: `INTAKE-3254` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (medium value): Upstream (R): Schur complement Gram PSD iff Tsirelson; l1 cosine Gram fails PSD Read in dag/derivations/06_wdp/der_85/evidence/06_upstream_map.md (sha256 8ace8550e724), §2 schur row. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-257` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-257.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (medium value): Upstream (R): Schur complement Gram PSD iff Tsirelson; l1 cosine Gram fails PSD Read in dag/derivations/06_wdp/der_85/evidence/06_upstream_map.md (sha256 8ace8550e724), §2 schur row. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/der_85/evidence/06_upstream_map.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3255` · Process replay of Anomalon record_log: the no-effect and effect-before-store cuts leave byte-identical …

- **Code**: `INTAKE-3255` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (medium value): Process replay of Anomalon record_log: the no-effect and effect-before-store cuts leave byte-identical journal segment and head pin, both recover as Orphan; keyed serve_once retry after a pre-ack crash returns Executed (2 effects), then Stored Read in dag/derivations/06_wdp/effect_ack_crash/README.md (sha256 0de1a37ed137), table. The reader could not decide whether a node carries it (DER-383 (replay is external-code evidence; Rust test checks_g08/test_effect_ack_crash checks the abstract decision only)). Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-383` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-383.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (medium value): Process replay of Anomalon record_log: the no-effect and effect-before-store cuts leave byte-identical journal segment and head pin, both recover as Orphan; keyed serve_once retry after a pre-ack crash returns Executed (2 effects), then Stored Read in dag/derivations/06_wdp/effect_ack_crash/README.md (sha256 0de1a37ed137), table. The reader could not decide whether a node carries it (DER-383 (replay is external-code evidence; Rust test checks_g08/test_effect_ack_crash checks the abstract decision only)). Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/effect_ack_crash/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3256` · Asserts: intent-only and effect-before-store runs have byte-identical segment and head pin, effect counts …

- **Code**: `INTAKE-3256` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (medium value): Asserts: intent-only and effect-before-store runs have byte-identical segment and head pin, effect counts 0 and 1, both recover Orphan; stored run recovers then completes with count 1; keyed retry executes again (count 2) then returns Stored Read in dag/derivations/06_wdp/effect_ack_crash/replay_harness.rs (sha256 939887816e4f), main(). The reader could not decide whether a node carries it (DER-383). Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-383` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-383.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (medium value): Asserts: intent-only and effect-before-store runs have byte-identical segment and head pin, effect counts 0 and 1, both recover Orphan; stored run recovers then completes with count 1; keyed retry executes again (count 2) then returns Stored Read in dag/derivations/06_wdp/effect_ack_crash/replay_harness.rs (sha256 939887816e4f), main(). The reader could not decide whether a node carries it (DER-383). Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/effect_ack_crash/replay_harness.rs`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3257` · An explicit unordered path satisfies the graph Acyclic predicate but fails the supplied-order Peel …

- **Code**: `INTAKE-3257` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16380` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16380. Recovered claim (medium value): An explicit unordered path satisfies the graph Acyclic predicate but fails the supplied-order Peel predicate (unordered_path_is_acyclic_not_peel) Read in dag/derivations/06_wdp/lggr_forest_handoff/README.md (sha256 01d09d0f71d7), Unfinished forest extension. A check exists (lean4/Handoffs/LggrForest/ForestAcyclicity.lean:unordered_path_is_acyclic_not_peel) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-214` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-214.*
  - `DER-16380` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges the target on its stated terms.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16380` (`DER-16380` (`Reasoning.ForestObstructions`: `unordered_path_is_acyclic_not_peel`)). Retrieve `DER-16380` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16380. Recovered claim (medium value): An explicit unordered path satisfies the graph Acyclic predicate but fails the supplied-order Peel predicate (unordered_path_is_acyclic_not_peel) Read in dag/derivations/06_wdp/lggr_forest_handoff/README.md (sha256 01d09d0f71d7), Unfinished forest extension. A check exists (lean4/Handoffs/LggrForest/ForestAcyclicity.lean:unordered_path_is_acyclic_not_peel) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16380`
  - **Lean verification receipt**: `see discharging node(s) `DER-16380``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16380`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/lggr_forest_handoff/README.md`, `dag/derivations/integration/shortlist_44/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16380`. Retrieve `DER-16380` for its exact statement, terms, and evidence.

---

### `OWE-3258` · Component roots equal iff undirected connectivity (roots_eq_iff_connected), reusing DER-192

- **Code**: `INTAKE-3258` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16381` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16381. Recovered claim (medium value): Component roots equal iff undirected connectivity (roots_eq_iff_connected), reusing DER-192 Read in dag/derivations/06_wdp/lggr_forest_handoff/README.md (sha256 01d09d0f71d7), Unfinished forest extension. A check exists (lean4/Handoffs/LggrForest/ForestAcyclicity.lean:roots_eq_iff_connected) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-192` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-192.*
  - `DER-16381` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges the target on its stated terms.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16381` (`DER-16381` (`Reasoning.ForestObstructions`: `roots_eq_iff_connected`)). Retrieve `DER-16381` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16381. Recovered claim (medium value): Component roots equal iff undirected connectivity (roots_eq_iff_connected), reusing DER-192 Read in dag/derivations/06_wdp/lggr_forest_handoff/README.md (sha256 01d09d0f71d7), Unfinished forest extension. A check exists (lean4/Handoffs/LggrForest/ForestAcyclicity.lean:roots_eq_iff_connected) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16381`
  - **Lean verification receipt**: `see discharging node(s) `DER-16381``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16381`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/lggr_forest_handoff/README.md`, `dag/derivations/integration/shortlist_44/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16381`. Retrieve `DER-16381` for its exact statement, terms, and evidence.

---

### `OWE-3259` · Legacy 19L57G1 source: flip observer family has no natural choice and no adapter kernel; report section …

- **Code**: `INTAKE-3259` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (medium value): Legacy 19L57G1 source: flip observer family has no natural choice and no adapter kernel; report section does not determine natural choice and conversely (five theorems); left out Read in dag/derivations/06_wdp/notes/wdp_exchange_sign_character.md (sha256 571f0a02330a), correspondence table. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-15` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-15.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (medium value): Legacy 19L57G1 source: flip observer family has no natural choice and no adapter kernel; report section does not determine natural choice and conversely (five theorems); left out Read in dag/derivations/06_wdp/notes/wdp_exchange_sign_character.md (sha256 571f0a02330a), correspondence table. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/notes/wdp_exchange_sign_character.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3260` · Quadratic Gauss sum: sum of zeta^(y^2) over Z/N vanishes when N = 2 mod 4 (only N = 2 shown, as …

- **Code**: `INTAKE-3260` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (medium value): Quadratic Gauss sum: sum of zeta^(y^2) over Z/N vanishes when N = 2 mod 4 (only N = 2 shown, as sign_single_sum_zero); general statement from a requester note Read in dag/derivations/06_wdp/notes/wdp_path_sum.md (sha256 5e4ef6f7ef1b), A correction .... Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-344` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-344.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (medium value): Quadratic Gauss sum: sum of zeta^(y^2) over Z/N vanishes when N = 2 mod 4 (only N = 2 shown, as sign_single_sum_zero); general statement from a requester note Read in dag/derivations/06_wdp/notes/wdp_path_sum.md (sha256 5e4ef6f7ef1b), A correction .... Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/notes/wdp_path_sum.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-3261` · WirPrimitiveChecks section B: the one-way property O as a tenth reading against DER-103's matrix: O …

- **Code**: `INTAKE-3261` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-705` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (medium value): WirPrimitiveChecks section B: the one-way property O as a tenth reading against DER-103's matrix: O implies W and D, O excludes Bs, and non-implications O vs A, Bs, Bc, Bl, C, E, F and W, A, Bs, Bc, Bl, C, D, E vs O (o_excludes_bs, nimp_o_*, nimp_*_o) Read in dag/derivations/06_wdp/notes/wdp_pointing_floor.md (sha256 164b00b871e2), Not claimed / Against the source file. Discharged by DER-705.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `DER-705` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *DER-705 discharges the section B one-way census.*
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-103` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-103.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-705` (`DER-705` (`WitnessedDifference.OneWayReading`: `imp_o_w`, `imp_o_d`, `o_excludes_bs`, `oLoop_o`)). Retrieve `DER-705` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Recovered claim (medium value): WirPrimitiveChecks section B: the one-way property O as a tenth reading against DER-103's matrix: O implies W and D, O excludes Bs, and non-implications O vs A, Bs, Bc, Bl, C, E, F and W, A, Bs, Bc, Bl, C, D, E vs O (o_excludes_bs, nimp_o_*, nimp_*_o) Read in dag/derivations/06_wdp/notes/wdp_pointing_floor.md (sha256 164b00b871e2), Not claimed / Against the source file. Discharged by DER-705.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-705`
  - **Lean verification receipt**: `see discharging node(s) `DER-705``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-705`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/notes/wdp_pointing_floor.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-705`. Retrieve `DER-705` for its exact statement, terms, and evidence.

---

### `OWE-4021` · Minkowski proper-time control (c=1): direct leg (0,0)->(10,0) elapses 10, via (5,3) legs of squared …

- **Code**: `INTAKE-4021` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-31918` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Resolved by DER-31918 (clock_witness). Recovered claim (low value): Minkowski proper-time control (c=1): direct leg (0,0)->(10,0) elapses 10, via (5,3) legs of squared interval 16 elapse 4+4=8; rational boost ((5t-3x)/4,(5x-3t)/4) preserves t^2-x^2 and sends (0,4) to (-3,5). Read in dag/derivations/06_wdp/clock_comparison/README.md (sha256 cdec01b383bf), Where relativity enters. A check exists (code/rust/tests/port/wdp/clock_comparison.rs (squared_interval / boosted_dt asserts)) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-384` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-384.*
  - `DER-31918` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-31918 (clock_witness).*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31918` (`DER-31918` (`Reasoning.ExactRationalReplays`: `clock_witness`, `neville_moments`, `affine_stages`, `weighted_sum_zero`)). Retrieve `DER-31918` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Resolved by DER-31918 (clock_witness). Recovered claim (low value): Minkowski proper-time control (c=1): direct leg (0,0)->(10,0) elapses 10, via (5,3) legs of squared interval 16 elapse 4+4=8; rational boost ((5t-3x)/4,(5x-3t)/4) preserves t^2-x^2 and sends (0,4) to (-3,5). Read in dag/derivations/06_wdp/clock_comparison/README.md (sha256 cdec01b383bf), Where relativity enters. A check exists (code/rust/tests/port/wdp/clock_comparison.rs (squared_interval / boosted_dt asserts)) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-31918`
  - **Lean verification receipt**: `see discharging node(s) `DER-31918``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-31918`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/clock_comparison/README.md`, `dag/derivations/integration/agent2_grade_one_remaining/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31918`. Retrieve `DER-31918` for its exact statement, terms, and evidence.

---

### `OWE-4022` · [model] Matched products: for nonnegative costs min of product = product of minima (control (2,3),(5,7) -> …

- **Code**: `INTAKE-4022` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-31997` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Resolved by DER-31997 (attained_products, signed_product_control). Recovered claim (low value): [model] Matched products: for nonnegative costs min of product = product of minima (control (2,3),(5,7) -> 10); fails with negative costs ((-1,2),(-3,1)). Read in dag/derivations/06_wdp/conditional_coordinate_lift/evidence/model_reviews/route-coordinate-lift-fable.answer.md (sha256 c0e9aedd4abf), sec 3. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9137` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9137.*
  - `DER-31997` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-31997 (attained_products, signed_product_control).*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31997` (`DER-31997` (`Reasoning.OrderedPolynomialControls`: `atom_val`, `add_val`, `sub_val`, `mul_val`)). Retrieve `DER-31997` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Resolved by DER-31997 (attained_products, signed_product_control). Recovered claim (low value): [model] Matched products: for nonnegative costs min of product = product of minima (control (2,3),(5,7) -> 10); fails with negative costs ((-1,2),(-3,1)). Read in dag/derivations/06_wdp/conditional_coordinate_lift/evidence/model_reviews/route-coordinate-lift-fable.answer.md (sha256 c0e9aedd4abf), sec 3. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-31997`
  - **Lean verification receipt**: `see discharging node(s) `DER-31997``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-31997`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/conditional_coordinate_lift/evidence/model_reviews/route-coordinate-lift-fable.answer.md`, `dag/derivations/integration/agent2_grade_one_remaining/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31997`. Retrieve `DER-31997` for its exact statement, terms, and evidence.

---

### `OWE-4023` · [model] Least joint-attainment failure c1=(0,1), c2=(1,0): capacity min(N(v1),N(v2)) violates …

- **Code**: `INTAKE-4023` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16609` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16609. Recovered claim (low value): [model] Least joint-attainment failure c1=(0,1), c2=(1,0): capacity min(N(v1),N(v2)) violates parallelogram law so admits no pairing. Read in dag/derivations/06_wdp/conditional_coordinate_lift/evidence/model_reviews/route-coordinate-lift-fable.answer.md (sha256 c0e9aedd4abf), sec 7. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9137` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9137.*
  - `DER-16609` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16609` (`DER-16609` (`Reasoning.SmallObstructions`: `incompatible_minima`, `capacity_fails_parallelogram`, `capacity_is_no_pairing_diagonal`)). Retrieve `DER-16609` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16609. Recovered claim (low value): [model] Least joint-attainment failure c1=(0,1), c2=(1,0): capacity min(N(v1),N(v2)) violates parallelogram law so admits no pairing. Read in dag/derivations/06_wdp/conditional_coordinate_lift/evidence/model_reviews/route-coordinate-lift-fable.answer.md (sha256 c0e9aedd4abf), sec 7. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16609`
  - **Lean verification receipt**: `see discharging node(s) `DER-16609``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16609`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/conditional_coordinate_lift/evidence/model_reviews/route-coordinate-lift-fable.answer.md`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16609`. Retrieve `DER-16609` for its exact statement, terms, and evidence.

---

### `OWE-4024` · [model] Conjugate pairing via q=(1+i)/2: z+=q a_i, z-=conj(q a_i) gives paired coordinates with sector …

- **Code**: `INTAKE-4024` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-31997` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Resolved by DER-31997 (paired_sector_mass). Recovered claim (low value): [model] Conjugate pairing via q=(1+i)/2: z+=q a_i, z-=conj(q a_i) gives paired coordinates with sector mass p_i without sqrt 2. Read in dag/derivations/06_wdp/conditional_coordinate_lift/evidence/model_reviews/route-wave5-sol-adversary.answer.md (sha256 b80bcd64729d), sec 3. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9154` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9154.*
  - `DER-31997` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-31997 (paired_sector_mass).*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31997` (`DER-31997` (`Reasoning.OrderedPolynomialControls`: `atom_val`, `add_val`, `sub_val`, `mul_val`)). Retrieve `DER-31997` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Resolved by DER-31997 (paired_sector_mass). Recovered claim (low value): [model] Conjugate pairing via q=(1+i)/2: z+=q a_i, z-=conj(q a_i) gives paired coordinates with sector mass p_i without sqrt 2. Read in dag/derivations/06_wdp/conditional_coordinate_lift/evidence/model_reviews/route-wave5-sol-adversary.answer.md (sha256 b80bcd64729d), sec 3. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-31997`
  - **Lean verification receipt**: `see discharging node(s) `DER-31997``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-31997`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/conditional_coordinate_lift/evidence/model_reviews/route-wave5-sol-adversary.answer.md`, `dag/derivations/integration/agent2_grade_one_remaining/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31997`. Retrieve `DER-31997` for its exact statement, terms, and evidence.

---

### `OWE-4025` · [model] Normalized composition p_i = sum_k alpha_k p_i^(k) with alpha_k proportional to w_k A_k (weight …

- **Code**: `INTAKE-4025` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-31997` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Resolved by DER-31997 (mass_mixture). Recovered claim (low value): [model] Normalized composition p_i = sum_k alpha_k p_i^(k) with alpha_k proportional to w_k A_k (weight times component total), not to w_k alone. Read in dag/derivations/06_wdp/conditional_coordinate_lift/evidence/model_reviews/route-wave5-sol-adversary.answer.md (sha256 b80bcd64729d), sec 4. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9154` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9154.*
  - `DER-31997` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-31997 (mass_mixture).*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31997` (`DER-31997` (`Reasoning.OrderedPolynomialControls`: `atom_val`, `add_val`, `sub_val`, `mul_val`)). Retrieve `DER-31997` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Resolved by DER-31997 (mass_mixture). Recovered claim (low value): [model] Normalized composition p_i = sum_k alpha_k p_i^(k) with alpha_k proportional to w_k A_k (weight times component total), not to w_k alone. Read in dag/derivations/06_wdp/conditional_coordinate_lift/evidence/model_reviews/route-wave5-sol-adversary.answer.md (sha256 b80bcd64729d), sec 4. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-31997`
  - **Lean verification receipt**: `see discharging node(s) `DER-31997``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-31997`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/conditional_coordinate_lift/evidence/model_reviews/route-wave5-sol-adversary.answer.md`, `dag/derivations/integration/agent2_grade_one_remaining/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31997`. Retrieve `DER-31997` for its exact statement, terms, and evidence.

---

### `OWE-4026` · [model] Conjugate duplication with half-weight readout Q_pair(E(z)) = Q(z) preserved by permutations …

- **Code**: `INTAKE-4026` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): [model] Conjugate duplication with half-weight readout Q_pair(E(z)) = Q(z) preserved by permutations commuting with the pairing involution. Read in dag/derivations/06_wdp/conditional_coordinate_lift/evidence/model_reviews/route-wave5-sol-design.answer.md (sha256 df8850e17bb4), sec 3. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9154` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9154.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): [model] Conjugate duplication with half-weight readout Q_pair(E(z)) = Q(z) preserved by permutations commuting with the pairing involution. Read in dag/derivations/06_wdp/conditional_coordinate_lift/evidence/model_reviews/route-wave5-sol-design.answer.md (sha256 df8850e17bb4), sec 3. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/conditional_coordinate_lift/evidence/model_reviews/route-wave5-sol-design.answer.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4027` · [model] Theorem E grouping/flattening: q_ij = p_i t_ij and S(A_i B_ij)=q_ij for nested jointly attained …

- **Code**: `INTAKE-4027` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): [model] Theorem E grouping/flattening: q_ij = p_i t_ij and S(A_i B_ij)=q_ij for nested jointly attained minima. Read in dag/derivations/06_wdp/conditional_coordinate_lift/evidence/model_reviews/route-wave5-sol-design.answer.md (sha256 df8850e17bb4), sec 4. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9154` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9154.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): [model] Theorem E grouping/flattening: q_ij = p_i t_ij and S(A_i B_ij)=q_ij for nested jointly attained minima. Read in dag/derivations/06_wdp/conditional_coordinate_lift/evidence/model_reviews/route-wave5-sol-design.answer.md (sha256 df8850e17bb4), sec 4. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/conditional_coordinate_lift/evidence/model_reviews/route-wave5-sol-design.answer.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4028` · Prose 1.2 claims run_empty, context_kernel_refl, enlarged_words_refine_kernel, …

- **Code**: `INTAKE-4028` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Prose 1.2 claims run_empty, context_kernel_refl, enlarged_words_refine_kernel, multi_step_horizon_lower_bound, pair-resolution budget lower bounds; none of these declarations exist in ContextReflection.lean. Read in dag/derivations/06_wdp/der_40_wdp_context_reflection_kernel_refinement.md (sha256 32a1f13dbe89), 1.2. The reader could not decide whether a node carries it (no reference). Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-40` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-40.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Prose 1.2 claims run_empty, context_kernel_refl, enlarged_words_refine_kernel, multi_step_horizon_lower_bound, pair-resolution budget lower bounds; none of these declarations exist in ContextReflection.lean. Read in dag/derivations/06_wdp/der_40_wdp_context_reflection_kernel_refinement.md (sha256 32a1f13dbe89), 1.2. The reader could not decide whether a node carries it (no reference). Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/der_40_wdp_context_reflection_kernel_refinement.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4029` · Prose: faithful state-to-profile representation, injective descent to profile quotient, 3-state …

- **Code**: `INTAKE-4029` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Prose: faithful state-to-profile representation, injective descent to profile quotient, 3-state countermodels separating static faithfulness from dynamic congruence. Read in dag/derivations/06_wdp/der_41_wdp_faithful_representation_profile_injectivity.md (sha256 1daef195a4e8), 1.2. The reader could not decide whether a node carries it (no reference). Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-41` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-41.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Prose: faithful state-to-profile representation, injective descent to profile quotient, 3-state countermodels separating static faithfulness from dynamic congruence. Read in dag/derivations/06_wdp/der_41_wdp_faithful_representation_profile_injectivity.md (sha256 1daef195a4e8), 1.2. The reader could not decide whether a node carries it (no reference). Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/der_41_wdp_faithful_representation_profile_injectivity.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4030` · Prose: readout/update map descends across a quotient iff kernel inclusion, uniqueness via Quotient.ind, …

- **Code**: `INTAKE-4030` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Prose: readout/update map descends across a quotient iff kernel inclusion, uniqueness via Quotient.ind, cross-fiber obstruction witnesses. Read in dag/derivations/06_wdp/der_43_wdp_observer_descent_kernel_factors.md (sha256 80a8bc5c97b1), 1.2. The reader could not decide whether a node carries it (no reference). Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-43` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-43.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Prose: readout/update map descends across a quotient iff kernel inclusion, uniqueness via Quotient.ind, cross-fiber obstruction witnesses. Read in dag/derivations/06_wdp/der_43_wdp_observer_descent_kernel_factors.md (sha256 80a8bc5c97b1), 1.2. The reader could not decide whether a node carries it (no reference). Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/der_43_wdp_observer_descent_kernel_factors.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4031` · Prose: every 1-cochain is gauge-equivalent via a unique rooted potential to one vanishing on all …

- **Code**: `INTAKE-4031` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Prose: every 1-cochain is gauge-equivalent via a unique rooted potential to one vanishing on all spanning-tree edges; fundamental chords capture holonomy. Read in dag/derivations/06_wdp/der_47_wdp_root_gauge_normalization_spanning_tree.md (sha256 8985736b3fda), 1.2. The reader could not decide whether a node carries it (no reference). Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-47` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-47.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Prose: every 1-cochain is gauge-equivalent via a unique rooted potential to one vanishing on all spanning-tree edges; fundamental chords capture holonomy. Read in dag/derivations/06_wdp/der_47_wdp_root_gauge_normalization_spanning_tree.md (sha256 8985736b3fda), 1.2. The reader could not decide whether a node carries it (no reference). Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/der_47_wdp_root_gauge_normalization_spanning_tree.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4032` · Prose: budget conservation initial_budget = remaining_budget + spent_admissions on accepted runs.

- **Code**: `INTAKE-4032` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Prose: budget conservation initial_budget = remaining_budget + spent_admissions on accepted runs. Read in dag/derivations/06_wdp/der_70_wdp_admission_count_and_substrate_budget_accounting.md (sha256 ceff95fb5cd2), 1.2. The reader could not decide whether a node carries it (no reference). Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-70` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-70.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Prose: budget conservation initial_budget = remaining_budget + spent_admissions on accepted runs. Read in dag/derivations/06_wdp/der_70_wdp_admission_count_and_substrate_budget_accounting.md (sha256 ceff95fb5cd2), 1.2. The reader could not decide whether a node carries it (no reference). Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/der_70_wdp_admission_count_and_substrate_budget_accounting.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4033` · Prose: multi-step transport composition identities, guarded trace concatenation invariants, quotient …

- **Code**: `INTAKE-4033` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Prose: multi-step transport composition identities, guarded trace concatenation invariants, quotient coherence lemmas. Read in dag/derivations/06_wdp/der_72_wdp_batch_10_canonical_transport_synthesis.md (sha256 b9964893527e), 1.2. The reader could not decide whether a node carries it (no reference). Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-72` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-72.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Prose: multi-step transport composition identities, guarded trace concatenation invariants, quotient coherence lemmas. Read in dag/derivations/06_wdp/der_72_wdp_batch_10_canonical_transport_synthesis.md (sha256 b9964893527e), 1.2. The reader could not decide whether a node carries it (no reference). Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/der_72_wdp_batch_10_canonical_transport_synthesis.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4034` · Prose: finite-window obstruction bounds, local-global overlap compatibility certificates, additive defect …

- **Code**: `INTAKE-4034` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Prose: finite-window obstruction bounds, local-global overlap compatibility certificates, additive defect subadditivity. Read in dag/derivations/06_wdp/der_73_wdp_batch_11_obstruction_and_window_synthesis.md (sha256 2cbbe5157b73), 1.2. The reader could not decide whether a node carries it (no reference). Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-73` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-73.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Prose: finite-window obstruction bounds, local-global overlap compatibility certificates, additive defect subadditivity. Read in dag/derivations/06_wdp/der_73_wdp_batch_11_obstruction_and_window_synthesis.md (sha256 2cbbe5157b73), 1.2. The reader could not decide whether a node carries it (no reference). Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/der_73_wdp_batch_11_obstruction_and_window_synthesis.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4035` · Prose: simplicial Bianchi conservation identities, curvature-holonomy coupling, discrete Gauss-Bonnet …

- **Code**: `INTAKE-4035` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Prose: simplicial Bianchi conservation identities, curvature-holonomy coupling, discrete Gauss-Bonnet invariant checks in WdpBatch12. Read in dag/derivations/06_wdp/der_74_wdp_batch_12_higher_cohomology_and_curvature_synthesis.md (sha256 375319badc72), 1.2. The reader could not decide whether a node carries it (no reference). Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-74` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-74.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Prose: simplicial Bianchi conservation identities, curvature-holonomy coupling, discrete Gauss-Bonnet invariant checks in WdpBatch12. Read in dag/derivations/06_wdp/der_74_wdp_batch_12_higher_cohomology_and_curvature_synthesis.md (sha256 375319badc72), 1.2. The reader could not decide whether a node carries it (no reference). Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/der_74_wdp_batch_12_higher_cohomology_and_curvature_synthesis.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4036` · Upstream (R): S^2 <= 4 sum E^2 (chsh_sq_le_four_mul_sum_sq)

- **Code**: `INTAKE-4036` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-31997` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Resolved by DER-31997 (four_readout_bound). Recovered claim (low value): Upstream (R): S^2 <= 4 sum E^2 (chsh_sq_le_four_mul_sum_sq) Read in dag/derivations/06_wdp/der_85/evidence/06_upstream_map.md (sha256 8ace8550e724), §2. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-84` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-84.*
  - `DER-31997` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-31997 (four_readout_bound).*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31997` (`DER-31997` (`Reasoning.OrderedPolynomialControls`: `atom_val`, `add_val`, `sub_val`, `mul_val`)). Retrieve `DER-31997` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Resolved by DER-31997 (four_readout_bound). Recovered claim (low value): Upstream (R): S^2 <= 4 sum E^2 (chsh_sq_le_four_mul_sum_sq) Read in dag/derivations/06_wdp/der_85/evidence/06_upstream_map.md (sha256 8ace8550e724), §2. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-31997`
  - **Lean verification receipt**: `see discharging node(s) `DER-31997``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-31997`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/der_85/evidence/06_upstream_map.md`, `dag/derivations/integration/agent2_grade_one_remaining/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31997`. Retrieve `DER-31997` for its exact statement, terms, and evidence.

---

### `OWE-4037` · Upstream (R): Apollonius and Frechet identities are each equivalent to the parallelogram law and fail for l1

- **Code**: `INTAKE-4037` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Upstream (R): Apollonius and Frechet identities are each equivalent to the parallelogram law and fail for l1 Read in dag/derivations/06_wdp/der_85/evidence/06_upstream_map.md (sha256 8ace8550e724), §2 Apollonius row. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-84` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-84.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Upstream (R): Apollonius and Frechet identities are each equivalent to the parallelogram law and fail for l1 Read in dag/derivations/06_wdp/der_85/evidence/06_upstream_map.md (sha256 8ace8550e724), §2 Apollonius row. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/der_85/evidence/06_upstream_map.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4038` · Upstream (R): Birkhoff-James orthogonality iff inner = 0 under parallelogram; BJ symmetry fails for l1 …

- **Code**: `INTAKE-4038` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Upstream (R): Birkhoff-James orthogonality iff inner = 0 under parallelogram; BJ symmetry fails for l1 (Move 1 in normed form) Read in dag/derivations/06_wdp/der_85/evidence/06_upstream_map.md (sha256 8ace8550e724), §2 BirkhoffJames row. The reader could not decide whether a node carries it (DER-84:independent_iff_pol_zero). Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-84` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-84.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Upstream (R): Birkhoff-James orthogonality iff inner = 0 under parallelogram; BJ symmetry fails for l1 (Move 1 in normed form) Read in dag/derivations/06_wdp/der_85/evidence/06_upstream_map.md (sha256 8ace8550e724), §2 BirkhoffJames row. The reader could not decide whether a node carries it (DER-84:independent_iff_pol_zero). Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/der_85/evidence/06_upstream_map.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4039` · Upstream (R): Ptolemy inequality fails for l1 and l-infinity

- **Code**: `INTAKE-4039` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-31753` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Resolved by DER-31753 (ptolemy_witnesses). Recovered claim (low value): Upstream (R): Ptolemy inequality fails for l1 and l-infinity Read in dag/derivations/06_wdp/der_85/evidence/06_upstream_map.md (sha256 8ace8550e724), §2 Ptolemy row. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-85` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-85.*
  - `DER-31753` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-31753 (ptolemy_witnesses).*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31753` (`DER-31753` (`Reasoning.ArithmeticControls`: `kitaev_cases`, `ptolemy_witnesses`, `flat_projection`, `neville_interval`)). Retrieve `DER-31753` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Resolved by DER-31753 (ptolemy_witnesses). Recovered claim (low value): Upstream (R): Ptolemy inequality fails for l1 and l-infinity Read in dag/derivations/06_wdp/der_85/evidence/06_upstream_map.md (sha256 8ace8550e724), §2 Ptolemy row. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-31753`
  - **Lean verification receipt**: `see discharging node(s) `DER-31753``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-31753`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/der_85/evidence/06_upstream_map.md`, `dag/derivations/integration/agent2_grade_one_remaining/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31753`. Retrieve `DER-31753` for its exact statement, terms, and evidence.

---

### `OWE-4040` · Upstream (R): l2 has Schoenberg four-point negative type, l1 fails it; Cayley-Menger four-point …

- **Code**: `INTAKE-4040` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Upstream (R): l2 has Schoenberg four-point negative type, l1 fails it; Cayley-Menger four-point determinant vanishes for l2 and fails for l1 Read in dag/derivations/06_wdp/der_85/evidence/06_upstream_map.md (sha256 8ace8550e724), §2 schoenberg/cayley rows. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-85` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-85.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Upstream (R): l2 has Schoenberg four-point negative type, l1 fails it; Cayley-Menger four-point determinant vanishes for l2 and fails for l1 Read in dag/derivations/06_wdp/der_85/evidence/06_upstream_map.md (sha256 8ace8550e724), §2 schoenberg/cayley rows. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/der_85/evidence/06_upstream_map.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4041` · Upstream (R): spin-factor Jordan algebra trace form satisfies the parallelogram law; Euler four-square and …

- **Code**: `INTAKE-4041` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Upstream (R): spin-factor Jordan algebra trace form satisfies the parallelogram law; Euler four-square and Hopf/Bloch norm identities Read in dag/derivations/06_wdp/der_85/evidence/06_upstream_map.md (sha256 8ace8550e724), §2 spinFactor/euler rows. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-85` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-85.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Upstream (R): spin-factor Jordan algebra trace form satisfies the parallelogram law; Euler four-square and Hopf/Bloch norm identities Read in dag/derivations/06_wdp/der_85/evidence/06_upstream_map.md (sha256 8ace8550e724), §2 spinFactor/euler rows. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/der_85/evidence/06_upstream_map.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4042` · Rust finite census: of all 81 ternary four-position rows exactly nine are fixed under a half turn

- **Code**: `INTAKE-4042` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-31730` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Resolved by DER-31730 (half_turn). Recovered claim (low value): Rust finite census: of all 81 ternary four-position rows exactly nine are fixed under a half turn Read in dag/derivations/06_wdp/four_return_repair/README.md (sha256 9f475e533e4c), Checks. A check exists (code/rust/src/checks/checks_g09 test_four_return_repair) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9145` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9145.*
  - `DER-31730` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-31730 (half_turn).*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31730` (`DER-31730` (`Reasoning.BudgetAndCountEvidence`: `total_budget`, `bounded_budget`, `indexed_steps`, `half_turn`)). Retrieve `DER-31730` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Resolved by DER-31730 (half_turn). Recovered claim (low value): Rust finite census: of all 81 ternary four-position rows exactly nine are fixed under a half turn Read in dag/derivations/06_wdp/four_return_repair/README.md (sha256 9f475e533e4c), Checks. A check exists (code/rust/src/checks/checks_g09 test_four_return_repair) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-31730`
  - **Lean verification receipt**: `see discharging node(s) `DER-31730``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-31730`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/four_return_repair/README.md`, `dag/derivations/integration/agent2_grade_one_remaining/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31730`. Retrieve `DER-31730` for its exact statement, terms, and evidence.

---

### `OWE-4043` · Rust census: 167,445 integer triples checked against 3(a^2+b^2)=k d^2 for k=1,2 with no solution; packing …

- **Code**: `INTAKE-4043` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Rust census: 167,445 integer triples checked against 3(a^2+b^2)=k d^2 for k=1,2 with no solution; packing lengths 0..15 Read in dag/derivations/06_wdp/gaussian_weight_width/README.md (sha256 f30aa1ab23c3), Checks. A check exists (code/rust/src/checks/checks_g09 test_gaussian_weight_width) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9200` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9200.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Rust census: 167,445 integer triples checked against 3(a^2+b^2)=k d^2 for k=1,2 with no solution; packing lengths 0..15 Read in dag/derivations/06_wdp/gaussian_weight_width/README.md (sha256 f30aa1ab23c3), Checks. A check exists (code/rust/src/checks/checks_g09 test_gaussian_weight_width) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/gaussian_weight_width/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4044` · Axiom audit: acyclic_integer_exact, acyclic_rational_exact etc

- **Code**: `INTAKE-4044` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-31829` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Resolved by DER-31829 (audited_acyclic_integer_exact, audited_acyclic_rational_exact, audited_parallel_edges_rejected, audited_triangle_rejected). Recovered claim (low value): Axiom audit: acyclic_integer_exact, acyclic_rational_exact etc. use only propext/Quot.sound; parallel_edges_rejected and triangle_rejected axiom-free Read in dag/derivations/06_wdp/lggr_forest_handoff/forest_draft/draft_4.txt (sha256 0060b2c9fe7f), whole file. A check exists (lean4/Handoffs/LggrForest/ForestAcyclicity.lean) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-214` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-214.*
  - `DER-31829` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-31829 (audited_acyclic_integer_exact, audited_acyclic_rational_exact, audited_parallel_edges_rejected, audited_triangle_rejected).*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31829` (`DER-31829` (`Reasoning.ArchivedGradeOne`: `circle_generator`, `midpoint`, `pair_bound`, `audited_acyclic_integer_exact`)). Retrieve `DER-31829` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Resolved by DER-31829 (audited_acyclic_integer_exact, audited_acyclic_rational_exact, audited_parallel_edges_rejected, audited_triangle_rejected). Recovered claim (low value): Axiom audit: acyclic_integer_exact, acyclic_rational_exact etc. use only propext/Quot.sound; parallel_edges_rejected and triangle_rejected axiom-free Read in dag/derivations/06_wdp/lggr_forest_handoff/forest_draft/draft_4.txt (sha256 0060b2c9fe7f), whole file. A check exists (lean4/Handoffs/LggrForest/ForestAcyclicity.lean) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-31829`
  - **Lean verification receipt**: `see discharging node(s) `DER-31829``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-31829`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/lggr_forest_handoff/forest_draft/draft_4.txt`, `dag/derivations/integration/agent2_grade_one_remaining/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31829`. Retrieve `DER-31829` for its exact statement, terms, and evidence.

---

### `OWE-4045` · A rational left inverse of F exists iff rank F = number of columns (admits_left_inverse); executable only, …

- **Code**: `INTAKE-4045` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): A rational left inverse of F exists iff rank F = number of columns (admits_left_inverse); executable only, not formalized Read in dag/derivations/06_wdp/lggr_transport_recovery/source/rust/transport.rs (sha256 7f0e886892e3), admits_left_inverse. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-38` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-38.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): A rational left inverse of F exists iff rank F = number of columns (admits_left_inverse); executable only, not formalized Read in dag/derivations/06_wdp/lggr_transport_recovery/source/rust/transport.rs (sha256 7f0e886892e3), admits_left_inverse. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/lggr_transport_recovery/source/rust/transport.rs`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4046` · Legacy 19L57G1 source: two coordinates of a triple presentation do not determine the third …

- **Code**: `INTAKE-4046` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-32046` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Resolved by DER-32046 (two_coordinates_do_not_determine_third). Recovered claim (low value): Legacy 19L57G1 source: two coordinates of a triple presentation do not determine the third (two_coordinates_do_not_determine_third); left out Read in dag/derivations/06_wdp/notes/wdp_exchange_sign_character.md (sha256 571f0a02330a), correspondence table. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-330` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-330.*
  - `DER-32046` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-32046 (two_coordinates_do_not_determine_third).*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-32046` (`DER-32046` (`Reasoning.TriplePresentationEvidence`: `two_coordinates_do_not_determine_third`)). Retrieve `DER-32046` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Resolved by DER-32046 (two_coordinates_do_not_determine_third). Recovered claim (low value): Legacy 19L57G1 source: two coordinates of a triple presentation do not determine the third (two_coordinates_do_not_determine_third); left out Read in dag/derivations/06_wdp/notes/wdp_exchange_sign_character.md (sha256 571f0a02330a), correspondence table. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-32046`
  - **Lean verification receipt**: `see discharging node(s) `DER-32046``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-32046`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/notes/wdp_exchange_sign_character.md`, `dag/derivations/integration/agent2_grade_one_remaining/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-32046`. Retrieve `DER-32046` for its exact statement, terms, and evidence.

---

### `OWE-4047` · Legacy 19L57G1 source: conditional_mixing_separation and count/calibration/mixing readouts; left out …

- **Code**: `INTAKE-4047` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Legacy 19L57G1 source: conditional_mixing_separation and count/calibration/mixing readouts; left out (registry REFERENCE) Read in dag/derivations/06_wdp/notes/wdp_exchange_sign_character.md (sha256 571f0a02330a), correspondence table. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-330` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-330.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Legacy 19L57G1 source: conditional_mixing_separation and count/calibration/mixing readouts; left out (registry REFERENCE) Read in dag/derivations/06_wdp/notes/wdp_exchange_sign_character.md (sha256 571f0a02330a), correspondence table. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/notes/wdp_exchange_sign_character.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4048` · Source fidelity finding: Omnisyndetics Vol I Model A (one point, empty distinction, section 0.3) fails its …

- **Code**: `INTAKE-4048` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-34048` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-34048. The only point in the supplied singleton with empty distinction has no successor, so C0 fails on the stated Model A. Volume I v2.1 specifies the model on PDF page 11 and states the axiom on PDF pages 26 and 38. The side branch’s separate licensor obligation remains open. Historical intake: Recovered claim (low value): Source fidelity finding: Omnisyndetics Vol I Model A (one point, empty distinction, section 0.3) fails its own axiom C0 (forall x exists y D(x,y)) of sections 1.9 and 2.2 Read in dag/derivations/06_wdp/notes/wdp_external_witness.md (sha256 b8ce39de8a5f), Open item 4. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `OWE-117` (`OWED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to OWE-117.*
  - `DER-34048` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *DER-34048 supplies singleton_fails_c0.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-34048` (`DER-34048` (`Reasoning.AgentFour.Remainder`: `singleton_fails_c0`)). Retrieve `DER-34048` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-34048. The only point in the supplied singleton with empty distinction has no successor, so C0 fails on the stated Model A. Volume I v2.1 specifies the model on PDF page 11 and states the axiom on PDF pages 26 and 38. The side branch’s separate licensor obligation remains open. Historical intake: Recovered claim (low value): Source fidelity finding: Omnisyndetics Vol I Model A (one point, empty distinction, section 0.3) fails its own axiom C0 (forall x exists y D(x,y)) of sections 1.9 and 2.2 Read in dag/derivations/06_wdp/notes/wdp_external_witness.md (sha256 b8ce39de8a5f), Open item 4. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-34048`
  - **Lean verification receipt**: `see discharging node(s) `DER-34048``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-34048`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/notes/wdp_external_witness.md`, `dag/derivations/integration/agent4_grade_one_remainder/manifest.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-34048`. Retrieve `DER-34048` for its exact statement, terms, and evidence.

---

### `OWE-4049` · Legacy 19L57G1 bounded morphism table over objects of carrier size at most 4 (entry …

- **Code**: `INTAKE-4049` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Legacy 19L57G1 bounded morphism table over objects of carrier size at most 4 (entry morphism-table-bounded); not carried, finite check here stops at 3 Read in dag/derivations/06_wdp/notes/wdp_morphism_classes.md (sha256 c1e05b561405), Scope. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-335` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-335.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Legacy 19L57G1 bounded morphism table over objects of carrier size at most 4 (entry morphism-table-bounded); not carried, finite check here stops at 3 Read in dag/derivations/06_wdp/notes/wdp_morphism_classes.md (sha256 c1e05b561405), Scope. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/notes/wdp_morphism_classes.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4050` · Rust: exact phase-exponent counts for every odd period through 37 over all signed endpoint pairs in …

- **Code**: `INTAKE-4050` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Rust: exact phase-exponent counts for every odd period through 37 over all signed endpoint pairs in [-N,N); all 16 two-state sign kernels for permutation/relabelling/gauge Read in dag/derivations/06_wdp/notes/wdp_path_sum_extensions.md (sha256 dbe2943b74d8), last paragraph. The reader could not decide whether a node carries it (DER-345 (statement does not mention the period-37 sweep)). Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-345` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-345.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Rust: exact phase-exponent counts for every odd period through 37 over all signed endpoint pairs in [-N,N); all 16 two-state sign kernels for permutation/relabelling/gauge Read in dag/derivations/06_wdp/notes/wdp_path_sum_extensions.md (sha256 dbe2943b74d8), last paragraph. The reader could not decide whether a node carries it (DER-345 (statement does not mention the period-37 sweep)). Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/notes/wdp_path_sum_extensions.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4051` · Rust: 19683 tables on 3 residues and 65536 on 4 residues against rotations; 342 kept table-rotation pairs …

- **Code**: `INTAKE-4051` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Rust: 19683 tables on 3 residues and 65536 on 4 residues against rotations; 342 kept table-rotation pairs exercised Read in dag/derivations/06_wdp/notes/wdp_relabel_noether.md (sha256 9023869cca25), Finite check. The reader could not decide whether a node carries it (DER-348). Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-348` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-348.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Rust: 19683 tables on 3 residues and 65536 on 4 residues against rotations; 342 kept table-rotation pairs exercised Read in dag/derivations/06_wdp/notes/wdp_relabel_noether.md (sha256 9023869cca25), Finite check. The reader could not decide whether a node carries it (DER-348). Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/notes/wdp_relabel_noether.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4052` · Derived (prose): a path whose steps all carry the same charge has a stationary interior (converse of …

- **Code**: `INTAKE-4052` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16610` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16610. Recovered claim (low value): Derived (prose): a path whose steps all carry the same charge has a stationary interior (converse of charge_conserved), via stationary_iff_charge_kept at each interior point Read in dag/derivations/06_wdp/notes/wdp_relabel_noether.md (sha256 9023869cca25), Statements, last row. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-348` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-348.*
  - `DER-16610` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Discharges this target on the terms of its named Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16610` (`DER-16610` (`Reasoning.RegisterCorollaries`: `stationary_of_constant_charge`)). Retrieve `DER-16610` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16610. Recovered claim (low value): Derived (prose): a path whose steps all carry the same charge has a stationary interior (converse of charge_conserved), via stationary_iff_charge_kept at each interior point Read in dag/derivations/06_wdp/notes/wdp_relabel_noether.md (sha256 9023869cca25), Statements, last row. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16610`
  - **Lean verification receipt**: `see discharging node(s) `DER-16610``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16610`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/notes/wdp_relabel_noether.md`, `dag/derivations/integration/next_thousand/results.tsv`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16610`. Retrieve `DER-16610` for its exact statement, terms, and evidence.

---

### `OWE-4053` · Written argument (not a theorem): on one cycle the cost with one orientation bit determines the class

- **Code**: `INTAKE-4053` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Written argument (not a theorem): on one cycle the cost with one orientation bit determines the class Read in dag/derivations/06_wdp/notes/wdp_relative_phase_witness.md (sha256 afa8469e12e3), Not shown. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-195` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-195.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Written argument (not a theorem): on one cycle the cost with one orientation bit determines the class Read in dag/derivations/06_wdp/notes/wdp_relative_phase_witness.md (sha256 afa8469e12e3), Not shown. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/notes/wdp_relative_phase_witness.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4054` · Swapping action costs turns the M1 cost change 0->10 into 10->0: witnesses alone cannot distinguish the …

- **Code**: `INTAKE-4054` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-31772` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Resolved by DER-31772 (reversed_cost). Recovered claim (low value): Swapping action costs turns the M1 cost change 0->10 into 10->0: witnesses alone cannot distinguish the two price comparisons Read in dag/derivations/06_wdp/observer_readout/README.md (sha256 91d75b11cc9d), Manipulation and cost, Derived. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-366` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-366.*
  - `DER-31772` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-31772 (reversed_cost).*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31772` (`DER-31772` (`Reasoning.ElementaryGradeOne`: `sum_scaled`, `cluster_factor`, `meron_vanishes`, `no_merons`)). Retrieve `DER-31772` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Resolved by DER-31772 (reversed_cost). Recovered claim (low value): Swapping action costs turns the M1 cost change 0->10 into 10->0: witnesses alone cannot distinguish the two price comparisons Read in dag/derivations/06_wdp/observer_readout/README.md (sha256 91d75b11cc9d), Manipulation and cost, Derived. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-31772`
  - **Lean verification receipt**: `see discharging node(s) `DER-31772``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-31772`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/observer_readout/README.md`, `dag/derivations/integration/agent2_grade_one_remaining/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31772`. Retrieve `DER-31772` for its exact statement, terms, and evidence.

---

### `OWE-4055` · In a binary census memory fault and forecast fault cannot both occur (b, r both differ from binary w …

- **Code**: `INTAKE-4055` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16790` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-16790. Recovered claim (low value): In a binary census memory fault and forecast fault cannot both occur (b, r both differ from binary w forces b = r); three values suffice for both Read in dag/derivations/06_wdp/observer_readout/README.md (sha256 91d75b11cc9d), Worked claims, Derived. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-366` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-366.*
  - `DER-16790` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-16790 (binary_and_ternary_faults). Discharges the target on the terms of the corresponding Lean declaration.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16790` (`DER-16790` (`Reasoning.BinaryReceiptControls`: `binary_and_ternary_faults`)). Retrieve `DER-16790` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-16790. Recovered claim (low value): In a binary census memory fault and forecast fault cannot both occur (b, r both differ from binary w forces b = r); three values suffice for both Read in dag/derivations/06_wdp/observer_readout/README.md (sha256 91d75b11cc9d), Worked claims, Derived. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16790`
  - **Lean verification receipt**: `see discharging node(s) `DER-16790``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16790`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/observer_readout/README.md`, `dag/derivations/integration/grade_one_receipts/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-16790`. Retrieve `DER-16790` for its exact statement, terms, and evidence.

---

### `OWE-4056` · Rust: normalized-potential enumeration over 81 pairs of weighted two-edge sources and their four-edge …

- **Code**: `INTAKE-4056` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Rust: normalized-potential enumeration over 81 pairs of weighted two-edge sources and their four-edge product cycles Read in dag/derivations/06_wdp/paired_cycle_repair/README.md (sha256 2e47c0b75e65), Checks. The reader could not decide whether a node carries it (DER-9144 (statement does not mention the 81-pair sweep)). Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9144` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9144.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Rust: normalized-potential enumeration over 81 pairs of weighted two-edge sources and their four-edge product cycles Read in dag/derivations/06_wdp/paired_cycle_repair/README.md (sha256 2e47c0b75e65), Checks. The reader could not decide whether a node carries it (DER-9144 (statement does not mention the 81-pair sweep)). Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/paired_cycle_repair/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4057` · Squared-minimum weights differ from linear weights: minima (1,2) normalize to (1/5,4/5) vs (1/3,2/3)

- **Code**: `INTAKE-4057` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-31772` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Resolved by DER-31772 (price_witness). Recovered claim (low value): Squared-minimum weights differ from linear weights: minima (1,2) normalize to (1/5,4/5) vs (1/3,2/3) Read in dag/derivations/06_wdp/resolved_repair_capacity/README.md (sha256 daa3488adea8), para 4. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9203` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9203.*
  - `DER-31772` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-31772 (price_witness).*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31772` (`DER-31772` (`Reasoning.ElementaryGradeOne`: `sum_scaled`, `cluster_factor`, `meron_vanishes`, `no_merons`)). Retrieve `DER-31772` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Resolved by DER-31772 (price_witness). Recovered claim (low value): Squared-minimum weights differ from linear weights: minima (1,2) normalize to (1/5,4/5) vs (1/3,2/3) Read in dag/derivations/06_wdp/resolved_repair_capacity/README.md (sha256 daa3488adea8), para 4. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-31772`
  - **Lean verification receipt**: `see discharging node(s) `DER-31772``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-31772`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/resolved_repair_capacity/README.md`, `dag/derivations/integration/agent2_grade_one_remaining/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31772`. Retrieve `DER-31772` for its exact statement, terms, and evidence.

---

### `OWE-4058` · Rust: 5,039 permutation and starting-state pairs on carriers 1..6 exhausted

- **Code**: `INTAKE-4058` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-31662` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Resolved by DER-31662 (permutation_starts). Recovered claim (low value): Rust: 5,039 permutation and starting-state pairs on carriers 1..6 exhausted Read in dag/derivations/06_wdp/return_orbit/README.md (sha256 a5351e650e28), Checks. The reader could not decide whether a node carries it (DER-9147 (statement omits the sweep size)). Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9147` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9147.*
  - `DER-31662` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-31662 (permutation_starts).*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31662` (`DER-31662` (`Reasoning.FiniteAuditControls`: `fair_bit_information`, `supplied_name_collision`, `missing_adapter`, `failure_partition`)). Retrieve `DER-31662` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Resolved by DER-31662 (permutation_starts). Recovered claim (low value): Rust: 5,039 permutation and starting-state pairs on carriers 1..6 exhausted Read in dag/derivations/06_wdp/return_orbit/README.md (sha256 a5351e650e28), Checks. The reader could not decide whether a node carries it (DER-9147 (statement omits the sweep size)). Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-31662`
  - **Lean verification receipt**: `see discharging node(s) `DER-31662``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-31662`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/return_orbit/README.md`, `dag/derivations/integration/agent2_grade_one_remaining/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31662`. Retrieve `DER-31662` for its exact statement, terms, and evidence.

---

### `OWE-4059` · Rust: 27 stage pairs on a three-sector fixture with a zero charge; 49 Gaussian-rational rows, exactly 25 …

- **Code**: `INTAKE-4059` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Rust: 27 stage pairs on a three-sector fixture with a zero charge; 49 Gaussian-rational rows, exactly 25 with two nonzero entries, each rejecting descent Read in dag/derivations/06_wdp/return_pairing_bridge/README.md (sha256 2fe014834ee6), Checks. The reader could not decide whether a node carries it (DER-9153 (statement omits counts)). Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-9153` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-9153.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Rust: 27 stage pairs on a three-sector fixture with a zero charge; 49 Gaussian-rational rows, exactly 25 with two nonzero entries, each rejecting descent Read in dag/derivations/06_wdp/return_pairing_bridge/README.md (sha256 2fe014834ee6), Checks. The reader could not decide whether a node carries it (DER-9153 (statement omits counts)). Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/return_pairing_bridge/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4060` · Old-form re-collapse control: on three data, adding an instance of the existing form at datum 2 loses …

- **Code**: `INTAKE-4060` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-31772` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Resolved by DER-31772 (recollapse). Recovered claim (low value): Old-form re-collapse control: on three data, adding an instance of the existing form at datum 2 loses separation of (0,2) while a fresh form keeps old separations and adds (1,2) Read in dag/derivations/06_wdp/route/2026-11-06-admission-replay-report.md (sha256 9da0c8709c7c), Executed checks, last paragraph. The reader could not decide whether a node carries it (DER-33 (fresh_response_has_history); re-collapse example not explicit in statement). Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-33` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-33.*
  - `DER-31772` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-31772 (recollapse).*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31772` (`DER-31772` (`Reasoning.ElementaryGradeOne`: `sum_scaled`, `cluster_factor`, `meron_vanishes`, `no_merons`)). Retrieve `DER-31772` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Resolved by DER-31772 (recollapse). Recovered claim (low value): Old-form re-collapse control: on three data, adding an instance of the existing form at datum 2 loses separation of (0,2) while a fresh form keeps old separations and adds (1,2) Read in dag/derivations/06_wdp/route/2026-11-06-admission-replay-report.md (sha256 9da0c8709c7c), Executed checks, last paragraph. The reader could not decide whether a node carries it (DER-33 (fresh_response_has_history); re-collapse example not explicit in statement). Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-31772`
  - **Lean verification receipt**: `see discharging node(s) `DER-31772``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-31772`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/route/2026-11-06-admission-replay-report.md`, `dag/derivations/integration/agent2_grade_one_remaining/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31772`. Retrieve `DER-31772` for its exact statement, terms, and evidence.

---

### `OWE-4061` · Bounded census: over the 25 vectors in {-2..2}^2, 32 ordered pairs have equal initial squared weights and …

- **Code**: `INTAKE-4061` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-31746` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Resolved by DER-31746 (mixed_weights). Recovered claim (low value): Bounded census: over the 25 vectors in {-2..2}^2, 32 ordered pairs have equal initial squared weights and different mixed squared weights (Python check) Read in dag/derivations/06_wdp/route/witnessed_non_sameness_to_interference.md (sha256 27829c7fdacd), Checks and provenance. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-173` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-173.*
  - `DER-31746` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-31746 (mixed_weights).*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31746` (`DER-31746` (`Reasoning.FiniteTableWitnesses`: `arc_cover`, `pr_obstruction`, `mixed_weights`, `no_common_scalar`)). Retrieve `DER-31746` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Resolved by DER-31746 (mixed_weights). Recovered claim (low value): Bounded census: over the 25 vectors in {-2..2}^2, 32 ordered pairs have equal initial squared weights and different mixed squared weights (Python check) Read in dag/derivations/06_wdp/route/witnessed_non_sameness_to_interference.md (sha256 27829c7fdacd), Checks and provenance. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-31746`
  - **Lean verification receipt**: `see discharging node(s) `DER-31746``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-31746`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/route/witnessed_non_sameness_to_interference.md`, `dag/derivations/integration/agent2_grade_one_remaining/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31746`. Retrieve `DER-31746` for its exact statement, terms, and evidence.

---

### `OWE-4062` · Declared unit-weight integer triangle: face-evaluation lower bound on L1 residual of any integer vertex …

- **Code**: `INTAKE-4062` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-32062` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Resolved by DER-32062 (distance_at_least, meet_neg, meet_nonneg). Recovered claim (low value): Declared unit-weight integer triangle: face-evaluation lower bound on L1 residual of any integer vertex potential, attained by explicit repairs (PregenesisWdpHandoffToL1) Read in dag/derivations/06_wdp/route/witnessed_non_sameness_to_interference.md (sha256 27829c7fdacd), section 5. The reader could not decide whether a node carries it (TFQ-0558 covers WDP handoff to L1; exact attainment theorem not confirmed). Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `TFQ-0558` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to TFQ-0558.*
  - `DER-32062` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-32062 (distance_at_least, meet_neg, meet_nonneg).*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-32062` (`DER-32062` (`Reasoning.ClosedTriangleEvidence`: `iabs_neg`, `iabs_add`, `iabs_three`, `l1_ge_face`)). Retrieve `DER-32062` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Resolved by DER-32062 (distance_at_least, meet_neg, meet_nonneg). Recovered claim (low value): Declared unit-weight integer triangle: face-evaluation lower bound on L1 residual of any integer vertex potential, attained by explicit repairs (PregenesisWdpHandoffToL1) Read in dag/derivations/06_wdp/route/witnessed_non_sameness_to_interference.md (sha256 27829c7fdacd), section 5. The reader could not decide whether a node carries it (TFQ-0558 covers WDP handoff to L1; exact attainment theorem not confirmed). Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-32062`
  - **Lean verification receipt**: `see discharging node(s) `DER-32062``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-32062`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/route/witnessed_non_sameness_to_interference.md`, `dag/derivations/integration/agent2_grade_one_remaining/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-32062`. Retrieve `DER-32062` for its exact statement, terms, and evidence.

---

### `OWE-4063` · The two phase-blind witnesses (1,1) and (1,-1) are not related by a single Gaussian-integer scalar (TFQM …

- **Code**: `INTAKE-4063` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-31746` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Resolved by DER-31746 (no_common_scalar). Recovered claim (low value): The two phase-blind witnesses (1,1) and (1,-1) are not related by a single Gaussian-integer scalar (TFQM PhaseFiber.lean:61) Read in dag/derivations/06_wdp/route/witnessed_non_sameness_to_interference.md (sha256 27829c7fdacd), section 6. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-173` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-173.*
  - `DER-31746` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-31746 (no_common_scalar).*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31746` (`DER-31746` (`Reasoning.FiniteTableWitnesses`: `arc_cover`, `pr_obstruction`, `mixed_weights`, `no_common_scalar`)). Retrieve `DER-31746` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Resolved by DER-31746 (no_common_scalar). Recovered claim (low value): The two phase-blind witnesses (1,1) and (1,-1) are not related by a single Gaussian-integer scalar (TFQM PhaseFiber.lean:61) Read in dag/derivations/06_wdp/route/witnessed_non_sameness_to_interference.md (sha256 27829c7fdacd), section 6. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-31746`
  - **Lean verification receipt**: `see discharging node(s) `DER-31746``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-31746`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/route/witnessed_non_sameness_to_interference.md`, `dag/derivations/integration/agent2_grade_one_remaining/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31746`. Retrieve `DER-31746` for its exact statement, terms, and evidence.

---

### `OWE-4064` · Sign-removal negative control: removing the sign difference removes the difference in mixed outputs

- **Code**: `INTAKE-4064` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-31746` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Resolved by DER-31746 (mixed_weights). Recovered claim (low value): Sign-removal negative control: removing the sign difference removes the difference in mixed outputs Read in dag/derivations/06_wdp/route/witnessed_non_sameness_to_interference.md (sha256 27829c7fdacd), section 6. The reader could not decide whether a node carries it (upstream TFQM InterferenceNonDescent.lean; not located in this repo). Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `DER-173` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to DER-173.*
  - `DER-31746` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-31746 (mixed_weights).*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31746` (`DER-31746` (`Reasoning.FiniteTableWitnesses`: `arc_cover`, `pr_obstruction`, `mixed_weights`, `no_common_scalar`)). Retrieve `DER-31746` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Resolved by DER-31746 (mixed_weights). Recovered claim (low value): Sign-removal negative control: removing the sign difference removes the difference in mixed outputs Read in dag/derivations/06_wdp/route/witnessed_non_sameness_to_interference.md (sha256 27829c7fdacd), section 6. The reader could not decide whether a node carries it (upstream TFQM InterferenceNonDescent.lean; not located in this repo). Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-31746`
  - **Lean verification receipt**: `see discharging node(s) `DER-31746``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-31746`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/route/witnessed_non_sameness_to_interference.md`, `dag/derivations/integration/agent2_grade_one_remaining/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31746`. Retrieve `DER-31746` for its exact statement, terms, and evidence.

---

### `OWE-4065` · Rust control: constant-false comparison (non-reflexive) allows identical profiles for distinct inputs and …

- **Code**: `INTAKE-4065` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-31746` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Resolved by DER-31746 (failed_comparison). Recovered claim (low value): Rust control: constant-false comparison (non-reflexive) allows identical profiles for distinct inputs and failed self-comparison Read in dag/derivations/06_wdp/tfq_0536_wdp_failed_sameness.md (sha256 c008f5cbbe22), Rust paragraph. A check exists (code/rust/tests/port/wdp/modules.rs:failed_sameness_not_interchangeable) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `TFQ-0536` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to TFQ-0536.*
  - `DER-31746` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-31746 (failed_comparison).*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31746` (`DER-31746` (`Reasoning.FiniteTableWitnesses`: `arc_cover`, `pr_obstruction`, `mixed_weights`, `no_common_scalar`)). Retrieve `DER-31746` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Resolved by DER-31746 (failed_comparison). Recovered claim (low value): Rust control: constant-false comparison (non-reflexive) allows identical profiles for distinct inputs and failed self-comparison Read in dag/derivations/06_wdp/tfq_0536_wdp_failed_sameness.md (sha256 c008f5cbbe22), Rust paragraph. A check exists (code/rust/tests/port/wdp/modules.rs:failed_sameness_not_interchangeable) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-31746`
  - **Lean verification receipt**: `see discharging node(s) `DER-31746``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-31746`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/tfq_0536_wdp_failed_sameness.md`, `dag/derivations/integration/agent2_grade_one_remaining/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31746`. Retrieve `DER-31746` for its exact statement, terms, and evidence.

---

### `OWE-4066` · Rust exhaustive census of all 4,674 pointed relations on Fin 1, Fin 2, Fin 3 matches closed forms, with …

- **Code**: `INTAKE-4066` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Rust exhaustive census of all 4,674 pointed relations on Fin 1, Fin 2, Fin 3 matches closed forms, with zero related equal endpoints under irreflexivity Read in dag/derivations/06_wdp/tfq_0537_wdp_pointed_apartness.md (sha256 f0459bc93de4), Rust paragraph. A check exists (code/rust/tests/port/wdp/chapters.rs:ch01_census_matches_enumeration) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `TFQ-0537` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to TFQ-0537.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Rust exhaustive census of all 4,674 pointed relations on Fin 1, Fin 2, Fin 3 matches closed forms, with zero related equal endpoints under irreflexivity Read in dag/derivations/06_wdp/tfq_0537_wdp_pointed_apartness.md (sha256 f0459bc93de4), Rust paragraph. A check exists (code/rust/tests/port/wdp/chapters.rs:ch01_census_matches_enumeration) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/tfq_0537_wdp_pointed_apartness.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4067` · Quotient defect Def(q) = |X| - |q(X)| vanishes iff q is injective on finite X

- **Code**: `INTAKE-4067` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-32067` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Resolved by DER-32067 (image_mem, image_bound, defect_iff_injective). Recovered claim (low value): Quotient defect Def(q) = |X| - |q(X)| vanishes iff q is injective on finite X Read in dag/derivations/06_wdp/tfq_0538_wdp_quotient_defect_root_p.md (sha256 a8abd7a171b3), 1.2, 1.5. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `TFQ-0538` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to TFQ-0538.*
  - `DER-32067` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-32067 (image_mem, image_bound, defect_iff_injective).*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-32067` (`DER-32067` (`Reasoning.FiniteImageAndRoots`: `image_mem`, `image_bound`, `full_image`, `defect_zero`)). Retrieve `DER-32067` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Resolved by DER-32067 (image_mem, image_bound, defect_iff_injective). Recovered claim (low value): Quotient defect Def(q) = |X| - |q(X)| vanishes iff q is injective on finite X Read in dag/derivations/06_wdp/tfq_0538_wdp_quotient_defect_root_p.md (sha256 a8abd7a171b3), 1.2, 1.5. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-32067`
  - **Lean verification receipt**: `see discharging node(s) `DER-32067``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-32067`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/tfq_0538_wdp_quotient_defect_root_p.md`, `dag/derivations/integration/agent2_grade_one_remaining/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-32067`. Retrieve `DER-32067` for its exact statement, terms, and evidence.

---

### `OWE-4068` · Seven witness roles; all 42 off-diagonal role coercions refuse with SCOPE_VIOLATION without a declared adapter

- **Code**: `INTAKE-4068` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-31662` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Resolved by DER-31662 (missing_adapter). Recovered claim (low value): Seven witness roles; all 42 off-diagonal role coercions refuse with SCOPE_VIOLATION without a declared adapter Read in dag/derivations/06_wdp/tfq_0539_wdp_seven_witness_roles.md (sha256 169dbc197dec), 1.2, 1.5. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `TFQ-0539` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to TFQ-0539.*
  - `DER-31662` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-31662 (missing_adapter).*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31662` (`DER-31662` (`Reasoning.FiniteAuditControls`: `fair_bit_information`, `supplied_name_collision`, `missing_adapter`, `failure_partition`)). Retrieve `DER-31662` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Resolved by DER-31662 (missing_adapter). Recovered claim (low value): Seven witness roles; all 42 off-diagonal role coercions refuse with SCOPE_VIOLATION without a declared adapter Read in dag/derivations/06_wdp/tfq_0539_wdp_seven_witness_roles.md (sha256 169dbc197dec), 1.2, 1.5. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-31662`
  - **Lean verification receipt**: `see discharging node(s) `DER-31662``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-31662`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/tfq_0539_wdp_seven_witness_roles.md`, `dag/derivations/integration/agent2_grade_one_remaining/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31662`. Retrieve `DER-31662` for its exact statement, terms, and evidence.

---

### `OWE-4069` · For any closed edge path gamma, the circulation <gamma, d0 f> is zero (telescoping)

- **Code**: `INTAKE-4069` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-31772` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Resolved by DER-31772 (closed_path). Recovered claim (low value): For any closed edge path gamma, the circulation <gamma, d0 f> is zero (telescoping) Read in dag/derivations/06_wdp/tfq_0542_wdp_graph_cochain_host.md (sha256 f784420b77b2), 1.2, 1.5. The reader could not decide whether a node carries it (generic telescoping in DER-31 (Path.vertexBoundary_telescopes); not the listed Lean). Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `TFQ-0542` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to TFQ-0542.*
  - `DER-31772` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-31772 (closed_path).*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31772` (`DER-31772` (`Reasoning.ElementaryGradeOne`: `sum_scaled`, `cluster_factor`, `meron_vanishes`, `no_merons`)). Retrieve `DER-31772` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Resolved by DER-31772 (closed_path). Recovered claim (low value): For any closed edge path gamma, the circulation <gamma, d0 f> is zero (telescoping) Read in dag/derivations/06_wdp/tfq_0542_wdp_graph_cochain_host.md (sha256 f784420b77b2), 1.2, 1.5. The reader could not decide whether a node carries it (generic telescoping in DER-31 (Path.vertexBoundary_telescopes); not the listed Lean). Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-31772`
  - **Lean verification receipt**: `see discharging node(s) `DER-31772``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-31772`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/tfq_0542_wdp_graph_cochain_host.md`, `dag/derivations/integration/agent2_grade_one_remaining/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31772`. Retrieve `DER-31772` for its exact statement, terms, and evidence.

---

### `OWE-4070` · If C2 = {0} every 1-cochain is closed, so Gamma2 = ||d1 delta||_1 vanishes and obstruction detection needs …

- **Code**: `INTAKE-4070` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-31772` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Resolved by DER-31772 (empty_faces). Recovered claim (low value): If C2 = {0} every 1-cochain is closed, so Gamma2 = ||d1 delta||_1 vanishes and obstruction detection needs degree-2 cells Read in dag/derivations/06_wdp/tfq_0545_wdp_closure_needs_degree.md (sha256 0dd369f983cb), 1.2, 1.5. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `TFQ-0545` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to TFQ-0545.*
  - `DER-31772` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-31772 (empty_faces).*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31772` (`DER-31772` (`Reasoning.ElementaryGradeOne`: `sum_scaled`, `cluster_factor`, `meron_vanishes`, `no_merons`)). Retrieve `DER-31772` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Resolved by DER-31772 (empty_faces). Recovered claim (low value): If C2 = {0} every 1-cochain is closed, so Gamma2 = ||d1 delta||_1 vanishes and obstruction detection needs degree-2 cells Read in dag/derivations/06_wdp/tfq_0545_wdp_closure_needs_degree.md (sha256 0dd369f983cb), 1.2, 1.5. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-31772`
  - **Lean verification receipt**: `see discharging node(s) `DER-31772``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-31772`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/tfq_0545_wdp_closure_needs_degree.md`, `dag/derivations/integration/agent2_grade_one_remaining/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31772`. Retrieve `DER-31772` for its exact statement, terms, and evidence.

---

### `OWE-4071` · Succession reachability is irreflexive iff the directed event graph has no directed cycle; Tarjan …

- **Code**: `INTAKE-4071` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Succession reachability is irreflexive iff the directed event graph has no directed cycle; Tarjan condensation yields an acyclic poset of SCCs Read in dag/derivations/06_wdp/tfq_0550_wdp_succession_strict_order.md (sha256 5af4787f54e0), 1.2, 1.5. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `TFQ-0550` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to TFQ-0550.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Succession reachability is irreflexive iff the directed event graph has no directed cycle; Tarjan condensation yields an acyclic poset of SCCs Read in dag/derivations/06_wdp/tfq_0550_wdp_succession_strict_order.md (sha256 5af4787f54e0), 1.2, 1.5. Found only in prose, Python or a legacy copy; no Lean in lean4/ and no Rust in code/rust states it. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/tfq_0550_wdp_succession_strict_order.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `OWE-4072` · Affine multi-stage calibration radius recurrence r_{k+1} = (|a_k|+alpha_k) r_k + alpha_k |x_k| + beta_k + …

- **Code**: `INTAKE-4072` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-31918` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Resolved by DER-31918 (affine_stages). Recovered claim (low value): Affine multi-stage calibration radius recurrence r_{k+1} = (|a_k|+alpha_k) r_k + alpha_k |x_k| + beta_k + eta_k (evaluated as declared; soundness not shown) Read in dag/derivations/06_wdp/tfq_0590_wdp_ch13_measurement_typed_extension_calibration.md (sha256 e22b8c889fa6), 1.2. A check exists (code/rust/src/wdp/chapters/ch13_measurement_extension.rs) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `TFQ-0590` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to TFQ-0590.*
  - `DER-31918` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-31918 (affine_stages).*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31918` (`DER-31918` (`Reasoning.ExactRationalReplays`: `clock_witness`, `neville_moments`, `affine_stages`, `weighted_sum_zero`)). Retrieve `DER-31918` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Resolved by DER-31918 (affine_stages). Recovered claim (low value): Affine multi-stage calibration radius recurrence r_{k+1} = (|a_k|+alpha_k) r_k + alpha_k |x_k| + beta_k + eta_k (evaluated as declared; soundness not shown) Read in dag/derivations/06_wdp/tfq_0590_wdp_ch13_measurement_typed_extension_calibration.md (sha256 e22b8c889fa6), 1.2. A check exists (code/rust/src/wdp/chapters/ch13_measurement_extension.rs) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-31918`
  - **Lean verification receipt**: `see discharging node(s) `DER-31918``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-31918`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/tfq_0590_wdp_ch13_measurement_typed_extension_calibration.md`, `dag/derivations/integration/agent2_grade_one_remaining/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31918`. Retrieve `DER-31918` for its exact statement, terms, and evidence.

---

### `OWE-4073` · On Q>=0, a finite sum of weights is zero iff every term is zero (zero-sum-free semiring, no destructive …

- **Code**: `INTAKE-4073` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-31918` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Resolved by DER-31918 (weighted_sum_zero). Recovered claim (low value): On Q>=0, a finite sum of weights is zero iff every term is zero (zero-sum-free semiring, no destructive interference) Read in dag/derivations/06_wdp/tfq_0594_wdp_ch17_finite_weighted_histories_grothendieck.md (sha256 093cd4ba47c4), 1.2, 1.5. The reader could not decide whether a node carries it (integer analogue fm/lean/Math/WitnessedDifference/ShadowPhaseBlindDescent.lean:fsum_eq_zero_iff; rational check in code/rust/src/wdp/chapters/ch17_weighted_histories.rs; not in TFQ-0594 statement). Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `TFQ-0594` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to TFQ-0594.*
  - `DER-31918` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Resolved by DER-31918 (weighted_sum_zero).*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31918` (`DER-31918` (`Reasoning.ExactRationalReplays`: `clock_witness`, `neville_moments`, `affine_stages`, `weighted_sum_zero`)). Retrieve `DER-31918` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Resolved by DER-31918 (weighted_sum_zero). Recovered claim (low value): On Q>=0, a finite sum of weights is zero iff every term is zero (zero-sum-free semiring, no destructive interference) Read in dag/derivations/06_wdp/tfq_0594_wdp_ch17_finite_weighted_histories_grothendieck.md (sha256 093cd4ba47c4), 1.2, 1.5. The reader could not decide whether a node carries it (integer analogue fm/lean/Math/WitnessedDifference/ShadowPhaseBlindDescent.lean:fsum_eq_zero_iff; rational check in code/rust/src/wdp/chapters/ch17_weighted_histories.rs; not in TFQ-0594 statement). Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-31918`
  - **Lean verification receipt**: `see discharging node(s) `DER-31918``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-31918`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/tfq_0594_wdp_ch17_finite_weighted_histories_grothendieck.md`, `dag/derivations/integration/agent2_grade_one_remaining/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`recovered_claim_intake_2026_11_16`) by `DER-31918`. Retrieve `DER-31918` for its exact statement, terms, and evidence.

---

### `OWE-4074` · Every query evaluates to exactly one of five statuses; the five statuses partition the query set.

- **Code**: `INTAKE-4074` · **Bucket**: `OWED` · **Status Detail**: `OPEN_PROOF_OBLIGATION` · **Holds On (`holds_on`)**: `recovered_claim_intake_2026_11_16`
- **1. Statement and Terms (`holds_on`)**:
  Recovered claim (low value): Every query evaluates to exactly one of five statuses; the five statuses partition the query set. Read in dag/derivations/06_wdp/tfq_0597_wdp_ch20_relative_completeness_observer_indexing.md (sha256 33c137be89fa), sec. 1.2. A check exists (code/rust/src/wdp/chapters/ch20_relative_completeness.rs:QueryStatus/evaluate_ch20) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
  *Terms required*: `recovered_claim_intake_2026_11_16`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-3000` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Registered by the claim intake of 2026-11-16.*
  - `TFQ-0597` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Recovered claim that belongs next to TFQ-0597.*
- **3. Argument, Construction, or Counterexample**:
  Open proof obligation (`status_detail: OPEN_PROOF_OBLIGATION`). The statement specifies the exact mathematical or operational target still at issue and the terms (`recovered_claim_intake_2026_11_16`) required to resolve it: Recovered claim (low value): Every query evaluates to exactly one of five statuses; the five statuses partition the query set. Read in dag/derivations/06_wdp/tfq_0597_wdp_ch20_relative_completeness_observer_indexing.md (sha256 33c137be89fa), sec. 1.2. A check exists (code/rust/src/wdp/chapters/ch20_relative_completeness.rs:QueryStatus/evaluate_ch20) but no node states this result. Owed: state it in Lean or Rust and register it, or record why it is not needed.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none (Rust-only, prose, or open obligation)
  - **Lean verification receipt**: `none`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/tfq_0597_wdp_ch20_relative_completeness_observer_indexing.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Remains open (`bucket: OWED`, `status_detail: OPEN_PROOF_OBLIGATION`). Requires a constructive Lean 4.33.0 proof or exact finite countermodel on terms (`recovered_claim_intake_2026_11_16`) plus a source-bound verification receipt.

---

### `DER-12200` · Maps test, first run: which readouts descend along which reductions in the Z/n family

- **Code**: `MAPS-TEST-ZMOD-READOUT-DESCENT` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In fm/lean/Math/OmegaCodex/ReadoutDescent.lean, on DER-600's vocabulary: a readout r descends along a report q when q x = q y forces r x = r y (Descends). A factor through q gives descent, one pair with equal report and unequal readout refutes it, and with a section s of q given as data a descended readout has the explicit factor r o s (factor_of_descends, descends_iff_factor); a DER-600 compression is exactly an action-commuting map with a section along which the observer descends (Compression.observe_descends, compression_of_descends). On Fin N with report x mod m and readout x mod d: with the terms m | N and d | N, descent holds iff d | m, refuted by the pair (0, m) (mod_descends_iff); with no divisibility terms, descent holds iff d | m or N <= m (mod_descends_iff_general); the control N = m = 4, d = 3 shows mod_descends_iff needs d | N or m < N. For the cyclic presentation (Z/N, step, mod d) and the same terms, some compression onto (Z/m, step, mod d) exists iff d | m, and when d does not divide m no carrier map at all is a compression (compression_exists_iff, no_compression). The Rust checker code/rust/src/presentation/maps_test.rs validates a typed packet (presentations, maps, readouts, terms, a lookup budget, a Lean binding per claim, at least one negative control), decides each claim from the tables (descent with r_bar built on the report image and r = r_bar o q re-checked; compression squares; exhaustive existence search, budget exhaustion unresolved), and compares the packet's expectations with the outcomes. First execution, n <= 24 (existence n <= 12): run 001, 5146 claims, 0 disagreements, 259 retained counterexamples; off the terms 216 descents with d not dividing m, all at m = n, which led to the general theorem; run 002, 5673 claims, 0 disagreements, 43 off-terms compressions found, all the identity at m = n. The general existence statement off the terms is DER-12202, which discharges OWE-10201. Not claimed: other number families (OWE-10200), or any verdict on the working hypothesis that the world is nothing but maps.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Uses the constructive host, the supplied finite carriers, step, report and readout tables, and the divisibility terms m | N and d | N where stated.*
  - `DER-600` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Uses DER-600's Presentation, Compression and run; the maps test asks which observers descend along which compressions.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `OmegaCodex.ReadoutDescent` (`fm/lean/Math/OmegaCodex/ReadoutDescent.lean`) and Rust implementation `code/rust/src/presentation/maps_test.rs`, `code/rust/src/checks/checks_g07/src/run_maps_test.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In fm/lean/Math/OmegaCodex/ReadoutDescent.lean, on DER-600's vocabulary: a readout r descends along a report q when q x = q y forces r x = r y (Descends). A factor through q gives descent, one pair with equal report and unequal readout refutes it, and with a section s of q given as data a descended readout has the explicit factor r o s (factor_of_descends, descends_iff_factor); a DER-600 compression is exactly an action-commuting map with a section along which the observer descends (Compression.observe_descends, compression_of_descends). On Fin N with report x mod m and readout x mod d: with the terms m | N and d | N, descent holds iff d | m, refuted by the pair (0, m) (mod_descends_iff); with no divisibility terms, descent holds iff d | m or N <= m (mod_descends_iff_general); the control N = m = 4, d = 3 shows mod_descends_iff needs d | N or m < N. For the cyclic presentation (Z/N, step, mod d) and the same terms, some compression onto (Z/m, step, mod d) exists iff d | m, and when d does not divide m no carrier map at all is a compression (compression_exists_iff, no_compression). The Rust checker code/rust/src/presentation/maps_test.rs validates a typed packet (presentations, maps, readouts, terms, a lookup budget, a Lean binding per claim, at least one negative control), decides each claim from the tables (descent with r_bar built on the report image and r = r_bar o q re-checked; compression squares; exhaustive existence search, budget exhaustion unresolved), and compares the packet's expectations with the outcomes. First execution, n <= 24 (existence n <= 12): run 001, 5146 claims, 0 disagreements, 259 retained counterexamples; off the terms 216 descents with d not dividing m, all at m = n, which led to the general theorem; run 002, 5673 claims, 0 disagreements, 43 off-terms compressions found, all the identity at m = n. The general existence statement off the terms is DER-12202, which discharges OWE-10201. Not claimed: other number families (OWE-10200), or any verdict on the working hypothesis that the world is nothing but maps.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (16)**: `descends_of_factor`, `not_descends_of_pair`, `factor_of_descends`, `descends_iff_factor`, `Compression.observe_descends`, `mod_descends_of_dvd`, `lt_of_dvd_of_not_dvd`, `mod_not_descends`, `mod_descends_iff`, `mod_descends_iff_general`, `mod_descends_without_dvd_N`, `run_replicate`, `no_compression`, `compression_exists_iff`, `fixture_twelve_four_two`, `fixture_twelve_four_three`
  - **Lean verification receipt**: `dag/derivations/06_wdp/maps_test/evidence/lean.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g07/tests/test_maps_test.rs`, `code/rust/src/checks/checks_g09/tests/test_readout_descent_mutations.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/maps_test/README.md`, `dag/derivations/06_wdp/maps_test/evidence/zmod_run_001.json`, `dag/derivations/06_wdp/maps_test/evidence/zmod_run_002.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/OmegaCodex/ReadoutDescent.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `OWE-10200` · Maps test on the other number families: Z[zeta_N], Z[sqrt2], Q and the dyadic tower

- **Code**: `MAPS-TEST-OTHER-NUMBER-FAMILIES` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-16220` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  DER-12200 runs the maps test on Z/n with reduction maps, and DER-12201 on phase histograms with the reports Z[x]/(Phi_p) and F_l, including PR #293's Z[zeta_5] against F_11 pair. Still owed, per Milestone 2 sub-derivations 1 and 2: typed inclusions and Galois maps for Z[zeta_N] (with ring structure, not only the normal form), Z[sqrt2], Q and the dyadic tower, with their divisibility and root-relation terms, which readouts descend along each, and DER-41, DER-118 and DER-600 in one statement. A characteristic-zero host is not interchangeable with a finite field. Reconstruction: The derivation records the mathematical argument, its domain, and the remaining formal requirements. Reconstruction: DER-16220 checks the following result. Integral polynomial charts are commutative rings. Divisibility and unit-exponent substitution give ring maps with root-lifting and modular-inverse terms. A primitive eighth root in a domain yields an exact square root of two. Rational scalar extension and dyadic inclusions are typed. On the common map the descent, certified-answer transport and equality of finite-word emissions specialize to the Galois automorphisms. The complex realization and root lifts are specified in the derivation.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host for the other number families.*
  - `DER-12200` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *The maps test is run only on Z/n; the other families of Milestone 2 stay owed.*
  - `DER-12201` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Settles the cyclotomic against finite-field piece for histograms; Galois maps, Z[sqrt2], Q and the dyadic tower stay owed.*
  - `DER-16220` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *Cyclotomic and real-quadratic chart maps and common readout transport on the stated carrier.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`S0_lean_core_host`) by `DER-16220` (`DER-16220` (`FiniteToContinuum.CyclotomicCharts`: `eval_sub`, `eval_power`, `eqChart`, `pull_ring`)). Retrieve `DER-16220` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: DER-12200 runs the maps test on Z/n with reduction maps, and DER-12201 on phase histograms with the reports Z[x]/(Phi_p) and F_l, including PR #293's Z[zeta_5] against F_11 pair. Still owed, per Milestone 2 sub-derivations 1 and 2: typed inclusions and Galois maps for Z[zeta_N] (with ring structure, not only the normal form), Z[sqrt2], Q and the dyadic tower, with their divisibility and root-relation terms, which readouts descend along each, and DER-41, DER-118 and DER-600 in one statement. A characteristic-zero host is not interchangeable with a finite field. Reconstruction: The derivation records the mathematical argument, its domain, and the remaining formal requirements. Reconstruction: DER-16220 checks the following result. Integral polynomial charts are commutative rings. Divisibility and unit-exponent substitution give ring maps with root-lifting and modular-inverse terms. A primitive eighth root in a domain yields an exact square root of two. Rational scalar extension and dyadic inclusions are typed. On the common map the descent, certified-answer transport and equality of finite-word emissions specialize to the Galois automorphisms. The complex realization and root lifts are specified in the derivation.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-16220`
  - **Lean verification receipt**: `see discharging node(s) `DER-16220``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-16220`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/maps_test/README.md`, `dag/derivations/08_spine/milestones/top_ten_milestones.md`, `dag/derivations/08_spine/obligation_derivations/algebra.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`S0_lean_core_host`) by `DER-16220`. Retrieve `DER-16220` for its exact statement, terms, and evidence.

---

### `OWE-10201` · Existence of a compression of the cyclic presentation without the divisibility terms

- **Code**: `MAPS-TEST-ZMOD-EXISTENCE-OFF-TERMS` · **Bucket**: `OWED` · **Status Detail**: `DISCHARGED_PROOF_OBLIGATION` · **Discharged By**: `DER-12202` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Discharged by DER-12202. compression_exists_iff in DER-12200 needs m | N and d | N. Run 002 searched every carrier map for n <= 12 and all 1 <= m, d <= n off those terms and found a compression (Z/N, step, mod d) -> (Z/m, step, mod d) only for the identity at m = N (43 cases, 484 refuted). DER-12202 checks, for all N, m, d, the statement conjectured from that finite run: a compression exists iff m | N and (d | m or m = N). Finite runs are evidence for the cases run only.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean core host for the existence statement off the terms.*
  - `DER-12200` (`DERIVED`) via `motivates_bridge` (supplies an upstream derivation or boundary that motivates this bridge or obligation) — *Run 002 found only identity compressions off the terms; DER-12202 discharges the general statement.*
  - `DER-12202` (`DERIVED`) via `extends_to` (provides an upstream formulation or theorem that discharges, generalizes, or extends the obligation on the stated domain) — *The receipt on the derived result discharges this obligation.*
- **3. Argument, Construction, or Counterexample**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`S0_lean_core_host`) by `DER-12202` (`DER-12202` (`OmegaCodex.ReadoutDescent`: `dvd_of_compression`, `compression_exists_iff_general`, `fixture_six_four_none`, `fixture_four_four_three`)). Retrieve `DER-12202` for the active formal proof, exact theorem statement, terms, and verification receipt. Record summary: Discharged by DER-12202. compression_exists_iff in DER-12200 needs m | N and d | N. Run 002 searched every carrier map for n <= 12 and all 1 <= m, d <= n off those terms and found a compression (Z/N, step, mod d) -> (Z/m, step, mod d) only for the identity at m = N (43 cases, 484 refuted). DER-12202 checks, for all N, m, d, the statement conjectured from that finite run: a compression exists iff m | N and (d | m or m = N). Finite runs are evidence for the cases run only.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (0)**: none on historical obligation node; see discharging node(s) `DER-12202`
  - **Lean verification receipt**: `see discharging node(s) `DER-12202``
  - **Executable Rust checks (0)**: see discharging node(s) `DER-12202`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/maps_test/README.md`, `dag/derivations/06_wdp/maps_test/evidence/zmod_run_002.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Historical obligation (`bucket: OWED`, `status_detail: DISCHARGED_PROOF_OBLIGATION`), discharged on the stated terms (`S0_lean_core_host`) by `DER-12202`. Retrieve `DER-12202` for its exact statement, terms, and evidence.

---

### `DER-12201` · Maps test, run 003: the Flat readout of a phase histogram descends to Z[x]/(Phi_p) and not to F_11

- **Code**: `MAPS-TEST-HISTOGRAM-CYCLOTOMIC-VS-FINITE-FIELD` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In fm/lean/OmegaCodex/HistogramDescent.lean (core only, no imports): a histogram is a list of integer counts c j for the phases j < p, 0 < p; the readout Flat says every count equals the first. The characteristic-zero report is the normal form nf c j = c j - c (p-1) of sum c j x^j modulo Phi = 1 + x + ... + x^(p-1) (Z[zeta_p] for prime p; read as that presentation, no ring structure built). Flat descends along nf (flat_descends_nf). The finite-field report is ev_z(c) mod l; it factors through nf on every histogram iff l divides Phi(z) (ev_factors_through_nf, root_of_factors, ev_factors_iff_root). Phi_5(3) = 121 = 11 * 11, and the histograms (0,0,0,2,3) and 0 have equal F_11 reports at z = 3, different normal forms and different Flat readouts (phi_five_at_three, flat_not_descends_f11), so Flat descends along the map to Z[x]/(Phi_5) and not along its composite with the reduction x -> 3 to F_11 (reduction_loses_the_fibre); this is PR #293's finite_field_breaks_the_histogram_converse as a descent statement. The Rust checker runs the packet for (p, k) = (3, 4), (5, 3), (7, 2), every prime l < 50 and every z in 2..l: run 003, 933 claims, 0 disagreements; ev mod l factors through nf in all 36 cases with the root relation and in none of the 858 without, which led to root_of_factors; with the root relation Flat fails to descend in 28 of 36 cases with retained pairs and holds within the count bound in 8 (p = 3, l in 19, 31, 37, 43), which is not claimed beyond that bound. Not claimed: Galois maps, Z[sqrt2], Q and the dyadic tower (OWE-10200), any statement for all l, or a verdict on the working hypothesis.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Uses the constructive host, the supplied count vectors, the normal-form reading of Z[x]/(Phi_p) and the root relation where stated.*
  - `DER-12200` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Same Descends question and the same Rust checker, asked of a characteristic-zero host and its reductions to finite fields.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `OmegaCodex.HistogramDescent` (`fm/lean/OmegaCodex/HistogramDescent.lean`) and Rust implementation `code/rust/src/presentation/maps_test.rs`, `code/rust/src/checks/checks_g07/src/run_maps_test.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In fm/lean/OmegaCodex/HistogramDescent.lean (core only, no imports): a histogram is a list of integer counts c j for the phases j < p, 0 < p; the readout Flat says every count equals the first. The characteristic-zero report is the normal form nf c j = c j - c (p-1) of sum c j x^j modulo Phi = 1 + x + ... + x^(p-1) (Z[zeta_p] for prime p; read as that presentation, no ring structure built). Flat descends along nf (flat_descends_nf). The finite-field report is ev_z(c) mod l; it factors through nf on every histogram iff l divides Phi(z) (ev_factors_through_nf, root_of_factors, ev_factors_iff_root). Phi_5(3) = 121 = 11 * 11, and the histograms (0,0,0,2,3) and 0 have equal F_11 reports at z = 3, different normal forms and different Flat readouts (phi_five_at_three, flat_not_descends_f11), so Flat descends along the map to Z[x]/(Phi_5) and not along its composite with the reduction x -> 3 to F_11 (reduction_loses_the_fibre); this is PR #293's finite_field_breaks_the_histogram_converse as a descent statement. The Rust checker runs the packet for (p, k) = (3, 4), (5, 3), (7, 2), every prime l < 50 and every z in 2..l: run 003, 933 claims, 0 disagreements; ev mod l factors through nf in all 36 cases with the root relation and in none of the 858 without, which led to root_of_factors; with the root relation Flat fails to descend in 28 of 36 cases with retained pairs and holds within the count bound in 8 (p = 3, l in 19, 31, 37, 43), which is not claimed beyond that bound. Not claimed: Galois maps, Z[sqrt2], Q and the dyadic tower (OWE-10200), any statement for all l, or a verdict on the working hypothesis.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (10)**: `flat_descends_nf`, `ev_sub_const`, `ev_factors_through_nf`, `sumTo_zero`, `ev_zero`, `root_of_factors`, `ev_factors_iff_root`, `phi_five_at_three`, `flat_not_descends_f11`, `reduction_loses_the_fibre`
  - **Lean verification receipt**: `dag/derivations/06_wdp/maps_test/evidence/histogram_lean.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g07/tests/test_maps_test.rs`, `code/rust/src/checks/checks_g09/tests/test_histogram_descent_mutations.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/maps_test/README.md`, `dag/derivations/06_wdp/maps_test/evidence/histogram_run_003.json`, `code/rust/src/spine/information/phase_kernels/place_cost_p5.rs`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/OmegaCodex/HistogramDescent.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-12202` · A compression of (Z/N, step, mod d) onto (Z/m, step, mod d) exists iff m | N and (d | m or m = N)

- **Code**: `MAPS-TEST-ZMOD-COMPRESSION-EXISTS-IFF` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In fm/lean/Math/OmegaCodex/ReadoutDescent.lean, with no divisibility terms: for 0 < N and 0 < m, some compression of (Z/N, step, mod d) onto (Z/m, step, mod d) exists iff m | N and (d | m or m = N). dvd_of_compression: N steps return every point of Z/N to itself, so a compression onto Z/m forces m | N. compression_exists_iff_general is that biconditional. fixture_six_four_none: Z/6 onto Z/4 has no compression for any readout, since 4 does not divide 6. fixture_four_four_three: Z/4 onto Z/4 with readout mod 3 has the identity compression, although 3 does not divide 4. The Rust checker code/rust/src/presentation/maps_test.rs ran the existence search with no divisibility terms as run 004 (zmod_run_004.json), n <= 24 and all 1 <= m, d <= n: 4900 claims, 0 disagreements; 216 compressions where m = n and d does not divide m, each the identity; 3704 refuted where m does not divide n; 777 refuted where m divides n, m < n and d does not divide m; 203 where m | n and d | m. Three tests in test_maps_test.rs re-check the packet against a fresh run. Thirteen statement mutations of the Lean module fail to compile, four of them on these four statements. This discharges OWE-10201. Not claimed: other number families (OWE-10200), or any verdict on the working hypothesis that the world is nothing but maps. Finite runs are evidence for the cases run only.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Uses the constructive host and the supplied finite carriers, step and readout, with no divisibility terms.*
  - `DER-12200` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Same cyclic presentation and the same compression squares; this node drops the divisibility terms m | N and d | N.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `OmegaCodex.ReadoutDescent` (`fm/lean/Math/OmegaCodex/ReadoutDescent.lean`) and Rust implementation `code/rust/src/presentation/maps_test.rs`, `code/rust/src/checks/checks_g07/src/run_maps_test.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In fm/lean/Math/OmegaCodex/ReadoutDescent.lean, with no divisibility terms: for 0 < N and 0 < m, some compression of (Z/N, step, mod d) onto (Z/m, step, mod d) exists iff m | N and (d | m or m = N). dvd_of_compression: N steps return every point of Z/N to itself, so a compression onto Z/m forces m | N. compression_exists_iff_general is that biconditional. fixture_six_four_none: Z/6 onto Z/4 has no compression for any readout, since 4 does not divide 6. fixture_four_four_three: Z/4 onto Z/4 with readout mod 3 has the identity compression, although 3 does not divide 4. The Rust checker code/rust/src/presentation/maps_test.rs ran the existence search with no divisibility terms as run 004 (zmod_run_004.json), n <= 24 and all 1 <= m, d <= n: 4900 claims, 0 disagreements; 216 compressions where m = n and d does not divide m, each the identity; 3704 refuted where m does not divide n; 777 refuted where m divides n, m < n and d does not divide m; 203 where m | n and d | m. Three tests in test_maps_test.rs re-check the packet against a fresh run. Thirteen statement mutations of the Lean module fail to compile, four of them on these four statements. This discharges OWE-10201. Not claimed: other number families (OWE-10200), or any verdict on the working hypothesis that the world is nothing but maps. Finite runs are evidence for the cases run only.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (4)**: `dvd_of_compression`, `compression_exists_iff_general`, `fixture_six_four_none`, `fixture_four_four_three`
  - **Lean verification receipt**: `dag/derivations/06_wdp/maps_test/evidence/lean.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g07/tests/test_maps_test.rs`, `code/rust/src/checks/checks_g09/tests/test_readout_descent_mutations.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/maps_test/README.md`, `dag/derivations/06_wdp/maps_test/evidence/zmod_run_004.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/OmegaCodex/ReadoutDescent.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-12101` · Elaborated-Expression Floor Dependency Census and Ten-Rule Closed-Former At-Most-One Closure

- **Code**: `WDP-FLOOR-DEPENDENCY-LEDGER-AND-FORMER-CLOSURE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In fm/lean/WitnessedDifference/FloorDependencyLedger.lean and dag/derivations/06_wdp/floor_dependency_ledger/elaborated_expr_census.json, extends the type-former closure of DER-401 to the ten-rule ClosedFormer grammar (atom, unit, empty, prod, arrow, subtype, quot, sigma, pi, proofLift: closedFormer_atMostOne, closedFormer_no_twoness, code_in_closedFormer) and inventories the elaborated Lean 4.33 Environment dependencies (Prop Sort 0, Eq, forall/arrow, Quot, inductive families, and imported modules) across DER-401 and DER-800 through DER-804 within propext and Quot.sound. Cross-signature comparison OWE-201 stays open.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core is the host logic (S0_lean_core_host).*
  - `DER-401` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *FloorDependencyLedger imports TwonessSupply and extends Code to ClosedFormer.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.FloorDependencyLedger` (`fm/lean/WitnessedDifference/FloorDependencyLedger.lean`) and Rust implementation `code/rust/src/spine/floor_dependency_ledger.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In fm/lean/WitnessedDifference/FloorDependencyLedger.lean and dag/derivations/06_wdp/floor_dependency_ledger/elaborated_expr_census.json, extends the type-former closure of DER-401 to the ten-rule ClosedFormer grammar (atom, unit, empty, prod, arrow, subtype, quot, sigma, pi, proofLift: closedFormer_atMostOne, closedFormer_no_twoness, code_in_closedFormer) and inventories the elaborated Lean 4.33 Environment dependencies (Prop Sort 0, Eq, forall/arrow, Quot, inductive families, and imported modules) across DER-401 and DER-800 through DER-804 within propext and Quot.sound. Cross-signature comparison OWE-201 stays open.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (3)**: `closedFormer_atMostOne`, `closedFormer_no_twoness`, `code_in_closedFormer`
  - **Lean verification receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_floor_dependency_ledger_verification.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`, `code/rust/src/checks/checks_g07/tests/test_floor_dependency_ledger.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/08_spine/der_12101_floor_dependency_ledger.md`, `dag/derivations/06_wdp/floor_dependency_ledger/elaborated_expr_census.json`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/WitnessedDifference/FloorDependencyLedger.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-12102` · Odd-Carrier Partner vs Free-Involution Obstruction on Fin 3 and Proof-Lift Collapse

- **Code**: `WDP-ODD-CARRIER-INV-OBSTRUCTION-AND-PROOF-LIFT-COLLAPSE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In fm/lean/WitnessedDifference/FloorDependencyLedger.lean, shows on Fin 3 that a symmetric irreflexive full-support partner relation exists while no endomap is a fixed-point-free involution (three_point_no_free_involution) and no partner selector commutes with all permutations of Fin 3 (no_automorphism_invariant_selector_fin3); also separates proof inhabitants in PLift P (proof_carrier_atMostOne) and propositional extensionality collapse on equivalent propositions (propext_collapses_equivalent) from Prop two-ness.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core is the host logic (S0_lean_core_host).*
  - `DER-401` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Separates Fin 3 partner relations from free involutions and PLift inhabitants from Prop two-ness.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.FloorDependencyLedger` (`fm/lean/WitnessedDifference/FloorDependencyLedger.lean`) and Rust implementation `code/rust/src/spine/floor_dependency_ledger.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In fm/lean/WitnessedDifference/FloorDependencyLedger.lean, shows on Fin 3 that a symmetric irreflexive full-support partner relation exists while no endomap is a fixed-point-free involution (three_point_no_free_involution) and no partner selector commutes with all permutations of Fin 3 (no_automorphism_invariant_selector_fin3); also separates proof inhabitants in PLift P (proof_carrier_atMostOne) and propositional extensionality collapse on equivalent propositions (propext_collapses_equivalent) from Prop two-ness.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (4)**: `three_point_no_free_involution`, `no_automorphism_invariant_selector_fin3`, `proof_carrier_atMostOne`, `propext_collapses_equivalent`
  - **Lean verification receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_floor_dependency_ledger_verification.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`, `code/rust/src/checks/checks_g07/tests/test_floor_dependency_ledger.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/08_spine/der_12101_floor_dependency_ledger.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/WitnessedDifference/FloorDependencyLedger.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-12310` · Sylvester Hadamard Weight-Keeping Classifies Rational PSD Binary Quadratic Forms on Z[i]; Quarter-Turn Invariance Selects the Square

- **Code**: `WDP-SYLVESTER-PSD-QUADRATIC-SELECTOR-AND-QUARTER-TURN-GAP` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In fm/lean/Math/WitnessedDifference/GaussianQuadraticSelector.lean, establishes for every k >= 1 (covering N = 2, 4, 8) that an anchored nonnegative nontrivial separable readout sum_j u_j(z_j) on Z[i]^(2^k) keeps total weight under recursive Sylvester Hadamard mixing iff the multiplier is c = 2^k and every sector map u_j equals one nonzero rational positive-semidefinite binary quadratic form A m^2 + 2 B m n + C n^2 (separable_sylvester_iff_psd, anisotropic_witnesses_keep_weight). Quarter-turn invariance q(i z) = q(z) (OWE-10301) selects A = C and B = 0 (quarter_turn_iff_isotropic), and for every finite list of test pairs an explicit anisotropic PSD form keeps weight everywhere while agreeing with an isotropic multiple on axis inputs (no_finite_pair_list_forces_square).
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core is the host logic (S0_lean_core_host).*
  - `TFQ-0617` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *GaussianQuadraticSelector imports FiniteHermitianization rational arithmetic.*
  - `DER-12301` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Extends Gaussian-integer PSD readout classification to all recursive Sylvester Hadamard powers 2^k and finite-pair-list non-forcing.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.GaussianQuadraticSelector` (`fm/lean/Math/WitnessedDifference/GaussianQuadraticSelector.lean`) and Rust implementation `code/rust/src/spine/information/gaussian_quadratic_selector.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In fm/lean/Math/WitnessedDifference/GaussianQuadraticSelector.lean, establishes for every k >= 1 (covering N = 2, 4, 8) that an anchored nonnegative nontrivial separable readout sum_j u_j(z_j) on Z[i]^(2^k) keeps total weight under recursive Sylvester Hadamard mixing iff the multiplier is c = 2^k and every sector map u_j equals one nonzero rational positive-semidefinite binary quadratic form A m^2 + 2 B m n + C n^2 (separable_sylvester_iff_psd, anisotropic_witnesses_keep_weight). Quarter-turn invariance q(i z) = q(z) (OWE-10301) selects A = C and B = 0 (quarter_turn_iff_isotropic), and for every finite list of test pairs an explicit anisotropic PSD form keeps weight everywhere while agreeing with an isotropic multiple on axis inputs (no_finite_pair_list_forces_square).
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (59)**: `gneg_gneg`, `gturn_gturn`, `gneg_gturn`, `gsub_gneg`, `gadd_gneg`, `gi_basis_decomp`, `rat_ofInt_add`, `rat_ofInt_neg`, `rat_ofInt_sub`, `rat_ofInt_mul`, `rat_ofInt_pos`, `rat_ofInt_nonneg`, `rat_eq_zero_of_antisymm`, `rat_cancel_pos_left`, `rat_le_refl`, `rat_nonneg_of_pos_mul`, `rat_lt_or_le_zero`, `rat_le_of_lt`, `rat_pos_add_nonneg`, `rat_lt_of_lt_of_le`, `pow2_pos`, `pow2_sub_one_pos`, `sSum_add`, `sSum_sub`, `sSum_smul`, ... (59 total declarations)
  - **Lean verification receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_gaussian_quadratic_selector_verification.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`, `code/rust/src/checks/checks_g07/tests/test_gaussian_born_and_ladder.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/08_l1_to_l2/der_12310_gaussian_quadratic_selector.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/GaussianQuadraticSelector.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-12311` · Four-Sector Cyclic DFT Mixing Forces Multiplier 4 and Isotropic Norm Readout Without Extra Quarter-Turn Terms

- **Code**: `WDP-CYCLIC-C4-MIXING-FORCES-ISOTROPIC-NORM` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In fm/lean/Math/WitnessedDifference/GaussianQuadraticSelector.lean, establishes that under the four-sector cyclic discrete Fourier mixer c4Mix on Z[i]^4, separable anchored nonnegative nontrivial weight-keeping holds iff c = 4 and all four sector readouts equal A (m^2 + n^2) with A > 0 (cyclic_c4_forces_isotropic), because c4Mix embeds the quarter turn i inside its odd frequency rows.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core is the host logic (S0_lean_core_host).*
  - `DER-12310` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Cyclic C_4 DFT mixing embeds the quarter turn and selects A(m^2 + n^2) with multiplier 4.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.GaussianQuadraticSelector` (`fm/lean/Math/WitnessedDifference/GaussianQuadraticSelector.lean`) and Rust implementation `code/rust/src/spine/information/gaussian_quadratic_selector.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In fm/lean/Math/WitnessedDifference/GaussianQuadraticSelector.lean, establishes that under the four-sector cyclic discrete Fourier mixer c4Mix on Z[i]^4, separable anchored nonnegative nontrivial weight-keeping holds iff c = 4 and all four sector readouts equal A (m^2 + n^2) with A > 0 (cyclic_c4_forces_isotropic), because c4Mix embeds the quarter turn i inside its odd frequency rows.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (4)**: `add_congr`, `sub_congr`, `four_sub_two`, `cyclic_c4_forces_isotropic`
  - **Lean verification receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_gaussian_quadratic_selector_verification.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`, `code/rust/src/checks/checks_g07/tests/test_gaussian_born_and_ladder.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/08_l1_to_l2/der_12310_gaussian_quadratic_selector.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/GaussianQuadraticSelector.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-12312` · Non-Separable H_2 Weight-Keepers Peel by Seed Orbits, Realize Every Nonnegative Multiplier, and Separate from Axis Sums

- **Code**: `WDP-NONSEPARABLE-H2-SEED-ORBITS-AND-SEPARABILITY-CRITERIA` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  In fm/lean/Math/WitnessedDifference/GaussianQuadraticSelector.lean, decomposes every nonzero pair in Z[i] x Z[i] uniquely into H_2^depth(seed) with seed outside Im(H_2) (orbitDecomp_spec, general_h2_uniqueness), constructs anchored nonnegative H_2 weight-keepers realizing every rational multiplier c >= 0 (every_nonneg_multiplier_realized), characterizes separability by R(a, b) = R(a, 0) + R(0, b) (separable_iff_axis_sum), and gives both a positive quadratic non-separable witness 3 x^2 + 2 x y + y^2 at c = 2 (positive_quadratic_nonseparable_witness) and a swap-and-sign-symmetric non-separable witness at c = 2 (symmetric_nonseparable_witness).
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core is the host logic (S0_lean_core_host).*
  - `DER-12310` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Classifies non-separable H_2 readouts by seed orbits outside Im(H_2) and tests axis-sum separability.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.GaussianQuadraticSelector` (`fm/lean/Math/WitnessedDifference/GaussianQuadraticSelector.lean`) and Rust implementation `code/rust/src/spine/information/gaussian_quadratic_selector.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: In fm/lean/Math/WitnessedDifference/GaussianQuadraticSelector.lean, decomposes every nonzero pair in Z[i] x Z[i] uniquely into H_2^depth(seed) with seed outside Im(H_2) (orbitDecomp_spec, general_h2_uniqueness), constructs anchored nonnegative H_2 weight-keepers realizing every rational multiplier c >= 0 (every_nonneg_multiplier_realized), characterizes separability by R(a, b) = R(a, 0) + R(0, b) (separable_iff_axis_sum), and gives both a positive quadratic non-separable witness 3 x^2 + 2 x y + y^2 at c = 2 (positive_quadratic_nonseparable_witness) and a swap-and-sign-symmetric non-separable witness at c = 2 (symmetric_nonseparable_witness).
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (23)**: `pairEnergy_pos`, `pairEnergy_h2`, `h2Mix_parent`, `inH2Image_h2Mix`, `h2Parent_h2Mix`, `h2Mix_ne_zero`, `pairEnergy_parent_lt`, `orbitDecompAux_zero_arg`, `orbitDecompAux_eq_of_ge`, `orbitDecomp_unfold_image`, `orbitDecomp_zero`, `orbitDecomp_seed`, `orbitDecomp_step`, `orbitDecomp_spec_aux`, `orbitDecomp_spec`, `powRat_nonneg`, `seedReadout_keeps_weight`, `every_nonneg_multiplier_realized`, `general_h2_uniqueness_aux`, `general_h2_uniqueness`, `separable_iff_axis_sum`, `positive_quadratic_nonseparable_witness`, `symmetric_nonseparable_witness`
  - **Lean verification receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_gaussian_quadratic_selector_verification.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`, `code/rust/src/checks/checks_g07/tests/test_gaussian_born_and_ladder.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/08_l1_to_l2/der_12310_gaussian_quadratic_selector.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/GaussianQuadraticSelector.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-12410` · Born Quadratic Readout on Z[i], Phase-Erasure One-Step Ambiguity, and Mermin-Peres Contextuality Obstruction on Z[i]^4

- **Code**: `WDP-BORN-PRESENTATION-BRIDGE-AND-MERMIN-PERES-SQUARE` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_AND_RUST_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`, `quarter_turn_invariance_terms`
- **1. Statement and Terms (`holds_on`)**:
  In fm/lean/Math/WitnessedDifference/BornPresentationBridge.lean, checks on quarter-turn terms (OWE-10301) that the Born weight readout (a1, a2) -> a1^2 + a2^2 satisfies the c = 2 Parseval balance under H_2 while erasing relative sign needed to predict the next interference step, and constructs the nine 4 x 4 Hermitian involutions of the Mermin-Peres 3 x 3 square over Z[i], showing row/column pairwise commutativity, row products +I, column products +I, +I, -I, and refuting all 512 context-independent {+1, -1} value assignments.
  *Terms required*: `S0_lean_core_host`, `quarter_turn_invariance_terms`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Lean 4.33 core is the host logic (S0_lean_core_host).*
  - `OWE-10301` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Isotropic Born norm readout uses quarter_turn_invariance_terms.*
  - `DER-12310` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *BornPresentationBridge instantiates the isotropic c = 2 readout and tests phase erasure and Mermin-Peres contextuality.*
  - `DER-12400` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Pairs the Z[i] diagonal dephasing retraction with one-step phase-erasure ambiguity and Z[i]^4 Mermin-Peres contextuality.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.BornPresentationBridge` (`fm/lean/Math/WitnessedDifference/BornPresentationBridge.lean`) and Rust implementation `code/rust/src/spine/information/born_presentation_bridge.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`, `quarter_turn_invariance_terms`) and upstream inputs without `Classical.choice` or `sorryAx`: In fm/lean/Math/WitnessedDifference/BornPresentationBridge.lean, checks on quarter-turn terms (OWE-10301) that the Born weight readout (a1, a2) -> a1^2 + a2^2 satisfies the c = 2 Parseval balance under H_2 while erasing relative sign needed to predict the next interference step, and constructs the nine 4 x 4 Hermitian involutions of the Mermin-Peres 3 x 3 square over Z[i], showing row/column pairwise commutativity, row products +I, column products +I, +I, -I, and refuting all 512 context-independent {+1, -1} value assignments.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (14)**: `int_sq_nonneg`, `gnormSq_nonneg`, `intAbs_of_nonneg`, `l1_of_population_eq_born_total`, `mask_partition_born_total`, `no_population_step_commutes_with_h2`, `l1_amplitude_gauge_fails_h2_descent`, `parseval_two_qubit_frames`, `mermin_peres_operators_commute_and_multiply`, `bell_basis_column2_joint_eigenstates`, `mermin_peres_no_global_assignment`, `mermin_peres_512_census_zero_valid`, `listSum_nonneg`, `mermin_peres_no_noncontextual_l1_joint`
  - **Lean verification receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/wdp_born_presentation_bridge_verification.json`
  - **Executable Rust checks (2)**: `code/rust/src/checks/checks_g02/src/bin/check_primitive_difference.rs`, `code/rust/src/checks/checks_g07/tests/test_gaussian_born_and_ladder.rs`
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/08_l1_to_l2/der_12410_born_presentation_bridge.md`, `dag/derivations/integration/grade_one_agent_1/paired/README.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_AND_RUST_VERIFIED`, audit classification `PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`, `OWE-10301`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/BornPresentationBridge.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-16113` · Closed-ring Fisher variation, density slope and continuum stencil bounds

- **Code**: `CYCLIC-FISHER` · **Bucket**: `DERIVED` · **Status Detail**: `DERIVED_CONDITIONALLY` · **Holds On (`holds_on`)**: `S0_lean_core_host`, `real_analysis_host_terms`
- **1. Statement and Terms (`holds_on`)**:
  Lean checks cyclic Fisher variation and the exact mixed-pair term lost when both particle indices are restricted to the horizon. The restriction is exact iff there are no exterior indices or the visible sum of squares is zero. The literal continuum integral (27) with (29) has a different scaling from (30), even at constant density, and a density-dependent leading term in dimension one. A smooth periodic quantile sample gives an explicit Fisher term and order-N^(-2) correction on its stated sampling law.
  *Terms required*: `S0_lean_core_host`, `real_analysis_host_terms`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Host and model terms used by the checked statement.*
  - `OWE-46` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Host and model terms used by the checked statement.*
  - `DER-336` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *DER-336 supplies the carrier, definition or earlier bound used in this derivation.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.CyclicFisher` (`fm/lean/Math/WitnessedDifference/CyclicFisher.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`, `real_analysis_host_terms`) and upstream inputs without `Classical.choice` or `sorryAx`: Lean checks cyclic Fisher variation and the exact mixed-pair term lost when both particle indices are restricted to the horizon. The restriction is exact iff there are no exterior indices or the visible sum of squares is zero. The literal continuum integral (27) with (29) has a different scaling from (30), even at constant density, and a density-dependent leading term in dimension one. A smooth periodic quantile sample gives an explicit Fisher term and order-N^(-2) correction on its stated sampling law.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (16)**: `chain_snoc`, `ring_rotate`, `ring_step`, `slope_iff`, `positive_site_slope`, `zero_site_ambiguous`, `row_moments`, `two_list_moments`, `particle_variance`, `two_neighbour_column`, `gap_walk_sum`, `two_neighbour_ring`, `column_permutation`, `outside_horizon_correction`, `annulus_restriction_exact_iff`, `one_visible_one_outside`
  - **Lean verification receipt**: `dag/derivations/08_spine/evidence/lean_receipts/der_16113.json`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/08_spine/ready_obligations_2026_11_20.md`, `dag/derivations/06_wdp/notes/wdp_discrete_fisher.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: DERIVED_CONDITIONALLY`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`, `OWE-46`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/CyclicFisher.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-16039` · Stake readings, label-map cost and demand transport

- **Code**: `STAKE-MENU-TRANSPORT` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The pinned E2, E5, E6, E7 and E9 verdict functions induce apart and same readings. Cardinalities of finite well-formed marked-context profiles, orbit membership and class count are preserved by regime isomorphisms, giving reading_carried for every rule on every in-range pair. Adding the verdict function to the observable list distinguishes E3/E4 and E2/E7. For declaring an engine among the 144 members of allEngines, the least refined capability count is seven, attained by minEngineE1. A stake constant on increasing pairs transports HasDemand in both directions under every regime isomorphism. Apart on increasing pairs and Free otherwise is a concrete nonuniform stake satisfying that transport.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Supplies the pinned Lean core used in the constructive receipt.*
  - `DER-135` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Imports WitnessedDifference.GenesisIsoTransport in WitnessedDifference.StakeMenuTransport.*
  - `DER-14851` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Imports WitnessedDifference.RungDemandAndClassCount in WitnessedDifference.StakeMenuTransport.*
  - `DER-74` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Imports WitnessedDifference.WdpBatch12 in WitnessedDifference.StakeMenuTransport.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.StakeMenuTransport` (`fm/lean/WitnessedDifference/StakeMenuTransport.lean`) and Rust implementation `code/rust/src/checks/checks_g07/src/bin/check_obligation_models.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: The pinned E2, E5, E6, E7 and E9 verdict functions induce apart and same readings. Cardinalities of finite well-formed marked-context profiles, orbit membership and class count are preserved by regime isomorphisms, giving reading_carried for every rule on every in-range pair. Adding the verdict function to the observable list distinguishes E3/E4 and E2/E7. For declaring an engine among the 144 members of allEngines, the least refined capability count is seven, attained by minEngineE1. A stake constant on increasing pairs transports HasDemand in both directions under every regime isomorphism. Apart on increasing pairs and Free otherwise is a concrete nonuniform stake satisfying that transport.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (11)**: `unique_spec`, `mem_profile`, `profile_le`, `profile_card_iso`, `observe_iso`, `readsLabel_agrees`, `reading_carried`, `label_maps_separate`, `refined_minimum`, `transport_increasing`, `uniform_not_necessary`
  - **Lean verification receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/stake_menu_transport_verification.json`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/stake_menu_and_demand.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/WitnessedDifference/StakeMenuTransport.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-16040` · Visible trace indistinguishability and the logical strength of component gluing

- **Code**: `TRACE-AND-GLUING` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  The sheet and trivial lifts have identical visible traces for every initial state and horizon, so no trace predicate classifies hidden two-step irreflexivity. Three overlapping three-slot probes and a separate anchor fit in six slots. Independent Boolean writes to the nine probe positions and anchor are equivalent to slot injectivity and require at least ten slots. Endogenous terms forcing the hidden distinction and independent allocation remain open. For arbitrary HFamily, unrestricted gluing selects representatives of every setoid and entails excluded middle. The three-element Heyting chain separates weak excluded middle from excluded middle at the propositional level. A choice operation suffices for unrestricted gluing, and ClassicalComponentGluing supplies a checked classical host instance. DER-14502 gives the exact WLEM equivalence for sign families. No equivalence between unrestricted gluing and excluded middle is asserted.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Supplies the pinned Lean core used in the constructive receipt.*
  - `DER-56` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Imports WitnessedDifference.BridgeObligationReductions in WitnessedDifference.TraceAndGluing.*
  - `DER-361` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Imports WitnessedDifference.ComponentHolonomy in WitnessedDifference.TraceAndGluing.*
  - `DER-14851` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Imports WitnessedDifference.RungDemandAndClassCount in WitnessedDifference.TraceAndGluing.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.TraceAndGluing` (`fm/lean/WitnessedDifference/TraceAndGluing.lean`) and Rust implementation none. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: The sheet and trivial lifts have identical visible traces for every initial state and horizon, so no trace predicate classifies hidden two-step irreflexivity. Three overlapping three-slot probes and a separate anchor fit in six slots. Independent Boolean writes to the nine probe positions and anchor are equivalent to slot injectivity and require at least ten slots. Endogenous terms forcing the hidden distinction and independent allocation remain open. For arbitrary HFamily, unrestricted gluing selects representatives of every setoid and entails excluded middle. The three-element Heyting chain separates weak excluded middle from excluded middle at the propositional level. A choice operation suffices for unrestricted gluing, and ClassicalComponentGluing supplies a checked classical host instance. DER-14502 gives the exact WLEM equivalence for sign families. No equivalence between unrestricted gluing and excluded middle is asserted.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (10)**: `no_trace_classifier`, `overlapping_allocation`, `independent_iff_disjoint`, `independent_ten_slot_floor`, `unrestricted_gluing_of_choice`, `forget_transport`, `classFamily_local`, `gluing_selects_classes`, `unrestricted_gluing_implies_em`, `chain_separates_wlem_em`
  - **Lean verification receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/trace_and_gluing_verification.json`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/visible_trace_and_component_gluing.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/WitnessedDifference/TraceAndGluing.lean`; no unconstructed continuum or external physical closure is claimed.

---

### `DER-16041` · Marked graph component extension, finite search and extremal variety

- **Code**: `MARKED-GRAPH-BOUNDS` · **Bucket**: `DERIVED` · **Status Detail**: `LEAN4_VERIFIED` · **Holds On (`holds_on`)**: `S0_lean_core_host`
- **1. Statement and Terms (`holds_on`)**:
  Barbour and Smolin v1, section 4, specifies the connections between vertices in the marked ball. The source note pairs all five definitions with text or equation (5), and identifies the graph extension of the ring terminology. On the triangle-tail example Lean computes both induced and traversed-edge readings, giving first distinctions at one and two. Every reachable vertex is within n−1 steps. Any common covering radius bounds K. The certified markedDecision enumerates b^(a−1) assignments on balls of sizes a,b, fixes the mark and reconstructs an inverse by scanning the source ball. Component isomorphisms at radius n−1 extend to automorphisms by acting inside a component or interchanging two components and fixing the rest. Rigidity and being told apart are equivalent on every finite simple graph. For the deterministic DER-39 action increasing the radius and reading cumulative ball size, discreteness of behavioral equivalence on the initial vertex states implies every distinct pair is told apart. The exact reciprocal-radius score lies between n/(n−1) and n. A connected maximizer exists for every n≥6 and the maximum at six is six. The static finite action is the score. The other variety is represented by powers of the adjacency table and a list of exact square-root radicands, evaluated on the three-vertex path.
  *Terms required*: `S0_lean_core_host`.
- **2. Input Nodes and Typed Edges**:
  - `OWE-01` (`OWED`) via `supplies_terms` (supplies an explicit term or model condition that must hold between the parties for the target result to count) — *Supplies the pinned Lean core used in the constructive receipt.*
  - `DER-332` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Imports WitnessedDifference.LeibnizianGraph in WitnessedDifference.MarkedGraphBounds.*
  - `DER-39` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Imports WitnessedDifference.BehavioralQuotient in WitnessedDifference.MarkedGraphBounds.*
  - `DER-106` (`DERIVED`) via `derives` (provides a verified upstream theorem or finite construction used as a premise in the derivation) — *Imports WitnessedDifference.RungIso in WitnessedDifference.MarkedGraphBounds.*
- **3. Argument, Construction, or Counterexample**:
  Constructed and checked in Lean module `WitnessedDifference.MarkedGraphBounds` (`fm/lean/Math/WitnessedDifference/MarkedGraphBounds.lean`) and Rust implementation `code/rust/src/checks/checks_g07/src/bin/check_obligation_models.rs`. The derivation proceeds constructively from the stated `holds_on` terms (`S0_lean_core_host`) and upstream inputs without `Classical.choice` or `sorryAx`: Barbour and Smolin v1, section 4, specifies the connections between vertices in the marked ball. The source note pairs all five definitions with text or equation (5), and identifies the graph extension of the ring terminology. On the triangle-tail example Lean computes both induced and traversed-edge readings, giving first distinctions at one and two. Every reachable vertex is within n−1 steps. Any common covering radius bounds K. The certified markedDecision enumerates b^(a−1) assignments on balls of sizes a,b, fixes the mark and reconstructs an inverse by scanning the source ball. Component isomorphisms at radius n−1 extend to automorphisms by acting inside a component or interchanging two components and fixing the rest. Rigidity and being told apart are equivalent on every finite simple graph. For the deterministic DER-39 action increasing the radius and reading cumulative ball size, discreteness of behavioral equivalence on the initial vertex states implies every distinct pair is told apart. The exact reciprocal-radius score lies between n/(n−1) and n. A connected maximizer exists for every n≥6 and the maximum at six is six. The static finite action is the score. The other variety is represented by powers of the adjacency table and a list of exact square-root radicands, evaluated on the three-vertex path.
- **4. Named Theorems, Executable Checks, and Receipts**:
  - **Lean 4.33.0 declarations (38)**: `mem_ball`, `self_within`, `stable`, `ball_growth`, `within_bound`, `isK_le_cover`, `isK_le_pred`, `assignment_complete`, `inverse_unique`, `markedDecision_correct`, `reach_step`, `reach_trans`, `reach_symm`, `side`, `component_patch`, `component_iso_extends`, `asymmetric_iff_told_apart`, `aut_count`, `discrete_reach_readout_implies_told_apart`, `isK_le_component`, `harm_lower`, `variety_envelope`, `two_edge_readings`, `path_first_variety`, `vectors_complete`, ... (38 total declarations)
  - **Lean verification receipt**: `dag/derivations/06_wdp/evidence/lean_receipts/marked_graph_bounds_verification.json`
  - **Executable Rust checks (0)**: none
  - **Gated execution status & receipt**: `NONE` (none (ungated or no gated suite))
  - **Dossier / source references**: `dag/derivations/06_wdp/marked_graph_obligations.md`
- **5. Conditional, Unverified, or Owed Scope**:
  Holds conditionally (`status_detail: LEAN4_VERIFIED`, audit classification `NON_PERFECTED`, gap classes: none (`ZERO_GAP`)) on upstream `OWED` terms/bridges `OWE-01`. All formal statements are scoped to the finite/constructive models checked in `fm/lean/Math/WitnessedDifference/MarkedGraphBounds.lean`; no unconstructed continuum or external physical closure is claimed.
