# [TFQ-0511] sn0-ground-inertia

> **Stage**: `MSSN_SN` | **Status**: `PROVED_LEAN`  
> **UUID**: `59269d06-9e1f-5766-aa4a-9f8e5c5c9024`  
> **Parent Derivation**: [TFQ-0510](tfq_0510_sn_two_boxed_laws.md)

> The status above is TFQM’s source classification. [Omega migration record](../integration/tfqm/stage_05_records.md)

---

## 1. Abstract & Formal Statement

[Eschaton claim SN-C02](../../../atlas/archive/000_genesis/paper/paper_claim_ledger.md#sn-c02).

S(0) supplies the literal <> as one opaque token: one presentation-token slot and two ASCII bytes, and neither count is the number of admitted data. In the sealed Genesis model nothing is derivable at genesis (genesis_underivable) and a bare supply leaves every regime unchanged (supply_no_op). The sealed Challenge 0 computation records admitted data empty in reading L and the single opaque datum in reading F, with no internal observables in either reading. The local S(n) Lean model has carrierCard 0 = 0 beside the two-character wire form of the ground token (ground_presentation_vs_carrier), and Carrier 0 has no inhabitant (ground_carrier_empty).

### Governing Obligation
Keep the two-byte, one-token presentation <> apart from the admitted carrier: at S(0) nothing is derivable, supply changes no admitted state, and the declared index-0 carrier has no element.

---

## 2. Derivation Context & Mathematical Grounding

In accordance with strict constructive principles:
- **Zero Floating-Point Cheating**: All quantities must be evaluated using exact integer combinatorial logic, discrete fractions, or exact field extensions (e.g. cyclotomic / Gaussian integer arithmetic).
- **Explicit Valuation**: No continuum limits, Hilbert topologies, or measure spaces may be assumed prior to their explicit constructive descent.

### Admitted Structural Imports
- **Admitted**: `Declared S(n) example carrier table carrierCard in SnCarrier.lean, chosen and not derived from 19L57G1 (assumption)`

### Epistemic Bottlenecks & Falsification Fences
> [!WARNING]
> Zero admitted data is the reading-L and initial-regime statement; in reading F the inscription <> is the single admitted datum after its admission event, so the education phrase does not cover reading F. ground_carrier_empty concerns the declared example carrier, not a source replay.

---

## 3. Multi-Tier Code & Proof Witnesses

### Lean 4 Theorems
- [`lean4/Imported/GenesisDerivation/Derivation/Inertia.lean::genesis_underivable`](../../../atlas/archive/000_genesis/003_u1_genesis/lean4/Derivation/Inertia.lean)
- [`lean4/Imported/GenesisDerivation/Derivation/Inertia.lean::supply_no_op`](../../../atlas/archive/000_genesis/003_u1_genesis/lean4/Derivation/Inertia.lean)
- [`lean4/Imported/SymmetricGroupPresentations/SnTheorems.lean::ground_carrier_empty`](../../../atlas/archive/000_genesis/001_pregenesis_mssn/lean4/SnTheorems.lean)
- [`lean4/Imported/SymmetricGroupPresentations/SnTheorems.lean::ground_presentation_vs_carrier`](../../../atlas/archive/000_genesis/001_pregenesis_mssn/lean4/SnTheorems.lean)

### Sovereign Rust Certifiers (Exact Rational Arithmetic)
- `missing obligation: no Rust check of the S(0) ground in the S(n) strand`

---

## 4. Downstream Derivations (Outgoing DAG Links)

- [TFQ-0512](tfq_0512_sn1_supply_not_admission.md)

---

## 5. Audit Trail & Primary Source Lineage

- **Cited Source Lines**:
  - `atlas/archive/000_genesis/003_u1_genesis/docs/sources/genesis_source.txt:218-221`
  - `external:sha256:46be6e64c1b376af4f99e0cf78752dbf88d38bac87e33e5d82079c639f54b582:19-22`
  - `external:sha256:7cd90f66662c2628f0fcc5d8fb3154cfa6b0c4274de439fb73be21b2eb5673f7:44-45`
