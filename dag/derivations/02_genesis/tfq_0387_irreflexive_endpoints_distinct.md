# [TFQ-0387] irreflexive-endpoints-distinct

> **Stage**: `GENESIS` | **Status**: `SOURCE_RECORD`  
> **UUID**: `3fd4ae74-d8c2-5043-a117-cd20fc33b12d`  
> **Parent Derivation**: [TFQ-0378](tfq_0378_regime_tuple_and_events.md)

---

## 1. Abstract & Formal Statement

PG-GEN-IRREFLEXIVE-DISTINCT records that the two given names are distinct because the seed bans xrx, and that bra is not obtained from that ban. Opened H3V7N5QF/Basic.lean declares given_distinct: a legal relation sends related terms to distinct terms. Pre-Genesis Paper.lean declares irreflexive_endpoints. Ongoing claim_ledger.md rows D1, N1, and N2 say a and b are two terms, while neither bra nor its negation follows. Ledger row WDP-P000-010 adds a unique endpoint-preserving map for an oriented two-point witness, which need not preserve non-edges. The finite statement still required keeps that ban as a given.

### Governing Obligation
From the given ban on xrx and the assertion arb, a and b are distinct terms, and bra neither follows nor is refuted.

---

## 2. Derivation Context & Mathematical Grounding

In accordance with strict constructive principles:
- **Zero Floating-Point Cheating**: All quantities must be evaluated using exact integer combinatorial logic, discrete fractions, or exact field extensions (e.g. cyclotomic / Gaussian integer arithmetic).
- **Explicit Valuation**: No continuum limits, Hilbert topologies, or measure spaces may be assumed prior to their explicit constructive descent.

### Admitted Structural Imports
- **Admitted**: `Ban on xrx (assumption: a stated part of the seed)`

### Epistemic Bottlenecks & Falsification Fences
> [!WARNING]
> The distinctness rests on the ban on xrx being given; when the ban is struck (17th derivation) it is re-derived only under the obstruction rule.

---

## 3. Multi-Tier Code & Proof Witnesses

### Lean 4 Theorems
- [`declaration obligation: given_distinct and irreflexive_endpoints, with bra left undecided`](../../code/lean4/)
- [`atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/Paper.lean`](../../../atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/Paper.lean)
- [`atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/Paper.lean::irreflexive_endpoints`](../../../atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/Paper.lean)
- [`atlas/finite_obstruction_calculus/genesis_ongoing/lean4/H3V7N5QF/Basic.lean`](../../code/lean4/)
- [`atlas/finite_obstruction_calculus/genesis_ongoing/lean4/H3V7N5QF/Basic.lean::bra_not_derived`](../../code/lean4/)
- [`atlas/finite_obstruction_calculus/genesis_ongoing/lean4/H3V7N5QF/Basic.lean::given_distinct`](../../code/lean4/)

### Sovereign Rust Certifiers (Exact Rational Arithmetic)
- [`missing obligation: no Rust seed module was listed under 001_genesis_ongoing_h3v7n5qf; the ban on xrx still needs a carrier there or an explicit absence`](../../code/rust/src/)
- [`external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche12_pg_l1_fq_gp_second_witness_certificates_witness`](../../code/rust/src/)
- [`external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche5_full_dag_177_node_coverage_witness`](../../code/rust/src/)

---

## 4. Downstream Derivations (Outgoing DAG Links)

- [TFQ-0388](tfq_0388_ongoing_obstruction_answers.md)

---

## 5. Audit Trail & Primary Source Lineage

- **Atlas Lineage**: `F000.S000`, `F000.S000:000_from_primitive_difference_to_finite_obstruction_calculus`
- **Primary Source Paths**:
  - `external:sha256:07724476310fc38ea18d221fb21dde8539d81abdf022c569173d1b10f9085473`

---

## 6. Multi-Stage PFP & 4-Mission Operad Verification Receipt (`PG-GEN-IRREFLEXIVE-DISTINCT`)

- **AuthorityEffect**: `None` (`SPK-001`, `pfp-staged.0.3`, `COPP-v2-COMPACT`)
- **DAG Node & Stage**: `PG-GEN-IRREFLEXIVE-DISTINCT` (`GENESIS` / `PROVED_LEAN`)
- **Mined Operad Family (`M2`)**: `OP-GENESIS-PG-GEN-IRREFLEXIVE-DISTINCT`
- **`P*` Cochain Syndrome (`M1`, $C_4$ with $d_1 d_0 = 0$)**: `tree_potentials = [560, -1120, 840]`, `chord_potential = 840`, `holonomy_gamma2 = 1120`
- **Finite Shadow Exact Witness (`M4`)**: `stage_route_shadow_invariant(PG-GEN-IRREFLEXIVE-DISTINCT): 4*idx(56) + 3*stage_rank(2) + route_degree(3) == 233` ($\text{value} = 233$)
- **Finite Countermodel / Obstruction Witness (`M3/M4`)**: `quotient_reduced_countermodel_defect(PG-GEN-IRREFLEXIVE-DISTINCT): R_raw(122) - G_cob(60) - S_decoy(2) == 60 (annihilating coboundary gauge shift G_cob and boundary sign double-count S_decoy under Congruence Ideal I)` ($\text{value} = 60$)
- **Unpaid External Imports Refused from Unconditional Promotion**: `1` (`unconditional_promotion_refused = true`)
- **Lean 4 Theorem Anchor**: `atlas/archive/010_pregenesis_to_minimal_symbol_systems/lean4/Paper.lean::irreflexive_endpoints`
- **Sovereign Rust Witness Anchor**: `external:sha256:63dc3909386d4a32498607106a9027513733615c73a0d0bc7985b4cf48f1c7f4::verify_tranche12_pg_l1_fq_gp_second_witness_certificates_witness`
- **Verified Model & Gate Receipt**: `deepseek/deepseek-v4.1-flash` | `status = PASS` | `receipt_sha256 = 8f1cffbc0186add7276a30f822a9178f627251412b13baf6210a8daa2bffaae3`
