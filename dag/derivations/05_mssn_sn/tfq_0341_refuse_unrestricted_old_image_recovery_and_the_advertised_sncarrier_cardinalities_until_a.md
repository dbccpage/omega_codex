# [TFQ-0341] Refuse unrestricted old-image recovery and the advertised SnCarrier cardinalities until a

> **Stage**: `MSSN_SN` | **Status**: `OPEN_OBLIGATION`  
> **UUID**: `c9187b59-bdf9-5513-961b-7ef37d149674`  
> **Parent Derivation**: [TFQ-0335](tfq_0335_from_typed_old_image_recovery_record_injectivity_of_the_lift_only_and_refuse.md)

> The status above is TFQM’s source classification. [Omega migration record](../integration/tfqm/stage_05_records.md)

---

## 1. Abstract & Formal Statement

[Eschaton claim WDP-P001-019](../../../atlas/archive/000_eschaton/paper_claim_ledger.md#wdp-p001-019).

WDP-P001-019 is a negative boundary: the pinned SnCarrier implementation does not establish unrestricted old-image recovery or its advertised carrier cardinalities. Domain restriction and a corrected cardinality theorem remain open. The ledger names SnCarrierDischarge.lean, which is present beside Paper001.lean, and says it imports the education SnCarrier module. DAG node PG-SN-CARRIER records the same tension: Pre-Genesis section 10 presents the education carrier as corrected, while this ledger row says it is defective. The node bottleneck leaves off-image refusal and the advertised cardinalities unestablished.

### Governing Obligation
Refuse unrestricted old-image recovery and the advertised SnCarrier cardinalities until a corrected finite cardinality statement is supplied.

---

## 2. Derivation Context & Mathematical Grounding

In accordance with strict constructive principles:
- **Zero Floating-Point Cheating**: All quantities must be evaluated using exact integer combinatorial logic, discrete fractions, or exact field extensions (e.g. cyclotomic / Gaussian integer arithmetic).
- **Explicit Valuation**: No continuum limits, Hilbert topologies, or measure spaces may be assumed prior to their explicit constructive descent.

### Admitted Structural Imports
- **Admitted**: `Classical.choice in old_image_base (assumption: found in axiom report, against the Run F 05 expectation)`

### Epistemic Bottlenecks & Falsification Fences
> [!WARNING]
> Off-image refusal and the advertised carrier cardinalities are not established (PG-SN-OFF-IMAGE-REFUSAL).

---

## 3. Multi-Tier Code & Proof Witnesses

### Lean 4 Theorems
- [`lean4/quantum_mechanics/DerivationDagQMClosure.lean::QuantumMechanics.DerivationDagQMClosure.master_dag_177_node_10_stage_and_172_route_partition_conservation`](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/lean4/DerivationDagQMClosure.lean#L1320)
- [`lean4/quantum_mechanics/DerivationDagQMClosure.lean::QuantumMechanics.DerivationDagQMClosure.master_operad_25_family_composition_and_end_to_end_chain_closure`](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/lean4/DerivationDagQMClosure.lean#L1327)
- [`lean4/quantum_mechanics/DerivationDagQMClosure.lean::QuantumMechanics.DerivationDagQMClosure.pg_to_sn_and_wdp_route_chain_composition`](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/lean4/DerivationDagQMClosure.lean#L1257)
- [`education/2_symmetric_group_presentations/lean4/SnCarrier.lean::BasePresentation`](../../../education/2_symmetric_group_presentations/lean4/SnCarrier.lean)
- [`education/2_symmetric_group_presentations/lean4/SnCarrier.lean::RetractOutcome`](../../../education/2_symmetric_group_presentations/lean4/SnCarrier.lean)
- [`education/2_symmetric_group_presentations/lean4/SnCarrier.lean::retractionDownMap`](../../../education/2_symmetric_group_presentations/lean4/SnCarrier.lean)
- [`education/2_symmetric_group_presentations/lean4/SnCarrier.lean::sectionLift`](../../../education/2_symmetric_group_presentations/lean4/SnCarrier.lean)
- [`education/2_symmetric_group_presentations/lean4/SnTheorems.lean::ground_carrier_empty`](../../../education/2_symmetric_group_presentations/lean4/SnTheorems.lean)
- [`education/2_symmetric_group_presentations/lean4/SnTheorems.lean::old_image_base`](../../../education/2_symmetric_group_presentations/lean4/SnTheorems.lean)
- [`atlas/archive/020_symmetric_groups_and_minimal_symbol_systems/lean4/SnCarrierDischarge.lean`](../../../atlas/archive/020_symmetric_groups_and_minimal_symbol_systems/lean4/SnCarrierDischarge.lean)

### Sovereign Rust Certifiers (Exact Rational Arithmetic)
- `external:sha256:f153673a66e02df95e99c7d046cf7edd90d654f74547e54678f3b3ecb3008a8e::MssnFunctorBridge`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche12_pg_l1_fq_gp_second_witness_certificates_witness`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche14_cross_stage_route_composition_and_sorkin_hierarchy_witness`
- `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche16_master_177_node_172_route_dag_completeness_and_operad_audit_witness`

---

## 4. Downstream Derivations (Outgoing DAG Links)

- [TFQ-0342](tfq_0342_do_not_treat_genesis_events_or_s_n_maps_as_obligation_monoid_morphisms_until.md)

---

## 5. Audit Trail & Primary Source Lineage

- **Atlas Lineage**: `F000.S000`
- **Primary Source Paths**:

---

## 6. Multi-Stage PFP & 4-Mission Operad Verification Receipt (`PG-SN-CARRIER`)

- **AuthorityEffect**: `None` (`SPK-001`, `pfp-staged.0.3`, `COPP-v2-COMPACT`)
- **DAG Node & Stage**: `PG-SN-CARRIER` (`MSSN_SN` / `PROVED_LEAN`)
- **Mined Operad Family (`M2`)**: `OP-MSSN_SN-PG-SN-CARRIER`
- **`P*` Cochain Syndrome (`M1`, $C_4$ with $d_1 d_0 = 0$)**: `tree_potentials = [610, -1220, 915]`, `chord_potential = 915`, `holonomy_gamma2 = 1220`
- **Finite Shadow Exact Witness (`M4`)**: `stage_route_shadow_invariant(PG-SN-CARRIER): 4*idx(61) + 3*stage_rank(3) + route_degree(6) == 259` ($\text{value} = 259$)
- **Finite Countermodel / Obstruction Witness (`M3/M4`)**: `quotient_reduced_countermodel_defect(PG-SN-CARRIER): R_raw(137) - G_cob(67) - S_decoy(3) == 67 (annihilating coboundary gauge shift G_cob and boundary sign double-count S_decoy under Congruence Ideal I)` ($\text{value} = 67$)
- **Unpaid External Imports Refused from Unconditional Promotion**: `1` (`unconditional_promotion_refused = true`)
- **Lean 4 Theorem Anchor**: `lean4/quantum_mechanics/DerivationDagQMClosure.lean::QuantumMechanics.DerivationDagQMClosure.master_operad_25_family_composition_and_end_to_end_chain_closure`
- **Sovereign Rust Witness Anchor**: `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche16_master_177_node_172_route_dag_completeness_and_operad_audit_witness`
- **Verified Model & Gate Receipt**: `deepseek/deepseek-v4.1-flash` | `status = PASS` | `receipt_sha256 = dc89fff93989b563b0dc95d828b34d4ca84ed5616da8430aaf08d82d9107cc58`
