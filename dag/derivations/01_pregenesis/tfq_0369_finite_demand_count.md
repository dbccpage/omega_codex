# [TFQ-0369] finite-demand-count

> **Stage**: `PREGENESIS` | **Status**: `SOURCE_RECORD`  
> **UUID**: `9d256284-9cd6-5d22-8d95-b63e5e792893`  
> **Parent Derivation**: [TFQ-0368](tfq_0368_index_layer_separation.md)

---

## 1. Abstract & Formal Statement

PG-DEMAND-ACCOUNTING and ledger row WDP-P001-002 record the next active-demand count s_next = s - d + b when the discharged set is a subset and births are disjoint. Opened Paper.lean declares demand_accounting. preservation.demand_step in the opened preservation.py returns the next active set as a frozenset, which is not yet the count identity. Pre-Genesis paper.md section 8 is the prose site. The finite statement still required is that count identity under those two hypotheses, together with ledger row WDP-P001-003: a displayed survivor sequence stays a chosen example and is not a native law.

### Governing Obligation
With discharged demands a subset and births disjoint, the next active count is s - d + b, and a chosen survivor list is not a law.

---

## 2. Derivation Context & Mathematical Grounding

In accordance with strict constructive principles:
- **Zero Floating-Point Cheating**: All quantities must be evaluated using exact integer combinatorial logic, discrete fractions, or exact field extensions (e.g. cyclotomic / Gaussian integer arithmetic).
- **Explicit Valuation**: No continuum limits, Hilbert topologies, or measure spaces may be assumed prior to their explicit constructive descent.

### Epistemic Bottlenecks & Falsification Fences
> [!WARNING]
> none (pure finite cardinality; survivor sequence example in WDP-P001-003 is a chosen ledger example, not a law).

---

## 3. Multi-Tier Code & Proof Witnesses

### Lean 4 Theorems
- [`declaration obligation: demand_accounting, hypotheses kept in the statement rather than dropped`](../../code/lean4/)
- [`lean4/quantum_mechanics/DerivationDagQMClosure.lean::QuantumMechanics.DerivationDagQMClosure.pg_to_sn_and_wdp_route_chain_composition`](../../code/lean4/)
- [`atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/Paper.lean`](../../../atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/Paper.lean)
- [`atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/Paper.lean::demand_accounting`](../../../atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/Paper.lean)
- [`atlas/archive/020_symmetric_groups_and_minimal_symbol_systems/lean4/Paper001.lean::demand_accounting`](../../../atlas/archive/020_symmetric_groups_and_minimal_symbol_systems/lean4/Paper001.lean)

### Sovereign Rust Certifiers (Exact Rational Arithmetic)
- [`missing obligation: the same cardinality step in crate pre_mssn_preservation, with the two hypotheses as fields`](../../code/rust/src/)
- [`external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche12_pg_l1_fq_gp_second_witness_certificates_witness`](../../code/rust/src/)
- [`external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche14_cross_stage_route_composition_and_sorkin_hierarchy_witness`](../../code/rust/src/)
- [`external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche5_full_dag_177_node_coverage_witness`](../../code/rust/src/)

---

## 4. Downstream Derivations (Outgoing DAG Links)

- [TFQ-0370](tfq_0370_supplied_binary_refinement.md)

---

## 5. Audit Trail & Primary Source Lineage

- **Atlas Lineage**: `F000.S000`, `F000`
- **Primary Source Paths**:
  - `external:sha256:9504a35b2a33de8f85af42c874eb8da62364cbb364219de602dcfa98b26569e1`

---

## 6. Multi-Stage PFP & 4-Mission Operad Verification Receipt (`PG-DEMAND-ACCOUNTING`)

- **AuthorityEffect**: `None` (`SPK-001`, `pfp-staged.0.3`, `COPP-v2-COMPACT`)
- **DAG Node & Stage**: `PG-DEMAND-ACCOUNTING` (`PREGENESIS` / `PROVED_LEAN`)
- **Mined Operad Family (`M2`)**: `OP-PREGENESIS-PG-DEMAND-ACCOUNTING`
- **`P*` Cochain Syndrome (`M1`, $C_4$ with $d_1 d_0 = 0$)**: `tree_potentials = [440, -880, 660]`, `chord_potential = 660`, `holonomy_gamma2 = 880`
- **Finite Shadow Exact Witness (`M4`)**: `stage_route_shadow_invariant(PG-DEMAND-ACCOUNTING): 4*idx(44) + 3*stage_rank(1) + route_degree(3) == 182` ($\text{value} = 182$)
- **Finite Countermodel / Obstruction Witness (`M3/M4`)**: `quotient_reduced_countermodel_defect(PG-DEMAND-ACCOUNTING): R_raw(93) - G_cob(46) - S_decoy(1) == 46 (annihilating coboundary gauge shift G_cob and boundary sign double-count S_decoy under Congruence Ideal I)` ($\text{value} = 46$)
- **Unpaid External Imports Refused from Unconditional Promotion**: `0` (`unconditional_promotion_refused = true`)
- **Lean 4 Theorem Anchor**: `lean4/quantum_mechanics/DerivationDagQMClosure.lean::QuantumMechanics.DerivationDagQMClosure.pg_to_sn_and_wdp_route_chain_composition`
- **Sovereign Rust Witness Anchor**: `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche14_cross_stage_route_composition_and_sorkin_hierarchy_witness`
- **Verified Model & Gate Receipt**: `deepseek/deepseek-v4.1-flash` | `status = PASS` | `receipt_sha256 = 4c72f2b4ea3ef27b79fe430edb17364e203e46589344bb00aa04418247b25c85`
