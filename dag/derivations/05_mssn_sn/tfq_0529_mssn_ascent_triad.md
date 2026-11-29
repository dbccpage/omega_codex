# [TFQ-0529] mssn-ascent-triad

> **Stage**: `MSSN_SN` | **Status**: `DEFINITION`  
> **UUID**: `55982e66-1ae2-5efc-b96e-a260555bef51`  
> **Parent Derivation**: [TFQ-0528](tfq_0528_mssn_atlas_not_derivation.md)

> The status above is TFQM’s source classification. [Omega migration record](../integration/tfqm/stage_05_records.md)

---

## 1. Abstract & Formal Statement

MSS-N separates three evidence states: declared successor ≠ candidate lift ≠ licensed lift. A declared successor is a research obligation stated by an atlas row; a candidate lift is submitted data, a proposed pair of maps with repair witnesses; a licensed lift has exhausted repairs, a minimized extension, a verified retraction and a passing host replay. Every atlas row is a declared successor specification, and its successor rationale stays unproved until an accepted lift record is attested.

### Governing Obligation
Tag each MSS transition as declared successor, candidate lift or licensed lift, and grant licensed only with exhausted repairs, a minimized extension, a verified retraction and a passing host replay.

---

## 2. Derivation Context & Mathematical Grounding

In accordance with strict constructive principles:
- **Zero Floating-Point Cheating**: All quantities must be evaluated using exact integer combinatorial logic, discrete fractions, or exact field extensions (e.g. cyclotomic / Gaussian integer arithmetic).
- **Explicit Valuation**: No continuum limits, Hilbert topologies, or measure spaces may be assumed prior to their explicit constructive descent.

### Epistemic Bottlenecks & Falsification Fences
> [!WARNING]
> The levels catalogue sets lift_status unlicensed; a PASS LiftReceipt from evaluate_two_boxed_laws_gate consumes supplied flags and is a candidate check, not a licensed lift, and the CandidateLift record shape is metadata only.

---

## 3. Multi-Tier Code & Proof Witnesses

### Lean 4 Theorems
- `missing obligation: no Lean statement of the ascent triad; candidateLiftCondition is recorded under TFQ-0534`

### Sovereign Rust Certifiers (Exact Rational Arithmetic)
- `education/000_eschaton/minimal_symbol_systems/code/rust/src/obstruction_detector.rs::CandidateLift` (private upstream source, not in this repository)

---

## 4. Downstream Derivations (Outgoing DAG Links)

- [TFQ-0530](tfq_0530_mssn_alphabet_declarations.md)

---

## 5. Audit Trail & Primary Source Lineage

- **Cited Source Lines**:
  - [Source-edition lines 703–705](https://github.com/dbccpage/omega_codex/blob/290860dae46550b83032aef2add49f019ffae328/atlas/archive/010_pregenesis_to_minimal_symbol_systems/paper.md#L703-L705)
  - `external:sha256:6313c51659873eb093e3ef4171a13eac33217dd96e168a97416623d6248005b9:51-53`
  - `external:sha256:ea610e33827464418f0f2786ff65c9af072659bf2884a9411900e07d482e9740:29-31`
