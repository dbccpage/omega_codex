---
id: "TFQ-0536"
code: "PGW-WDP-FAILED-SAMENESS"
title: "wdp-failed-sameness"
stage: "06_wdp"
status: "SOURCE_RECORD"
uuid: "61c77f02-bd23-5f87-afe7-7d7010ba31b3"
parents:
  - "OWE-01"
  - "TFQ-0557"
children:
  - "TFQ-0547"
ledger_rows:
  - "WDP-CH01-P01"
lean_module: "WitnessedDifference.WdpBatch2"
lean_theorems:
  - "WitnessedDifference.WdpBatch2.failed_sameness_not_interchangeable"
rust_oracle: "code/rust/src/wdp/sameness_and_refinement.rs"
test_tiers:
  unit: "code/rust/tests/port/wdp/modules.rs"
  integration: "code/rust/tests/port/wdp.rs"
  e2e: "code/rust/tests/port/wdp.rs"
  mutation: "code/rust/tests/port/wdp/mutations.rs"
claim_hygiene: "STRICT_COMPLIANT"
---

# TFQ-0536 · Failed sameness under a reflexive comparison

The [Atlas claim](../../../atlas/atlas_claim_ledger.md#tfq-0536) corresponds
to node TFQ-0536 in the [DAG JSON](../../derivation_dag.json). The archived
source is WDP-CH01-P01 in the [claim ledger](../../../atlas/archive/020_finite_obstruction_calculus/070_witnessed_difference_programme/witnessed_difference_programme_claim_ledger.md)
and [Chapter 1, §1.2](../../../atlas/archive/020_finite_obstruction_calculus/070_witnessed_difference_programme/witnessed_difference_programme.md#chapter-01)
at Omega Codex revision `a3bf192c1471f4ac98f5b65a3b144a76bce3c269`.

## §1. Mathematical Statement

Let `P : Type` and let `SameK : P → P → Bool` be supplied with
`∀ x, SameK x x = true`. Interchangeability of `p` and `q` means that for
each `r : P`, both `SameK p r = SameK q r` and
`SameK r p = SameK r q`. If `SameK p q = false`, interchangeability
would equate that value with `SameK q q = true` by taking `r = q`.
If `p = q`, substituting would also make the failed comparison diagonal.
Thus the pair is non-interchangeable under the supplied comparison and
`p ≠ q`. Reflexivity is a theorem hypothesis. The archived prose supplies
the local claim, and the reconstruction makes this hypothesis explicit.

## §2. Formal Proof Correspondence

[Lean](../../../lean4/WitnessedDifference/WdpBatch2.lean) establishes the conjunction
as `WitnessedDifference.WdpBatch2.failed_sameness_not_interchangeable`.
The [receipt](../../../dag/derivations/06_wdp/lean_receipts/wdp_batch2_verification.json) lists no axioms
for this declaration. Other declarations share the module's batch receipt.

## §3. Computational Complexity / Mechanics

[The Rust implementation](../../../code/rust/src/wdp/sameness_and_refinement.rs)
compares left and right profiles over the supplied carrier. The
[failed-sameness test](../../../code/rust/tests/port/wdp/modules.rs) in
the `port_wdp` target uses equality and a reflexive asymmetric comparison.

## §4. Falsification Criteria / Negative Controls

The constant-false control shows that comparison failure without reflexivity
is compatible with identical profiles for distinct inputs and also with
a failed self-comparison.

```powershell
cargo test --offline --manifest-path code/rust/Cargo.toml -p omega_codex_kernels --test port_wdp modules::failed_sameness_not_interchangeable -- --exact
cargo run --offline --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module WitnessedDifference.WdpBatch2 --verify-receipt
```
