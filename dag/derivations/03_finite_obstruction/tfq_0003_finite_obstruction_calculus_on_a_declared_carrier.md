---
id: "TFQ-0003"
code: "PGW-FO-CARRIER-SIGNATURE"
title: "Finite obstruction on two declared complexes"
stage: "03_finite_obstruction"
status: "DERIVED"
status_detail: "LEAN4_AND_RUST_VERIFIED"
uuid: "da17a26b-624d-5a88-9183-1ef5a3ddf622"
parents:
  - "DER-09"
children:
  - "TFQ-0319"
  - "TFQ-0600"
ledger_rows:
  - "FO-S000-01"
lean_module: "ProjectionObstruction.DualWitness.ZeroGap.TwoComplexes"
lean_file: "fm/lean/Math/ProjectionObstruction/DualWitness/ZeroGap/TwoComplexes.lean"
lean_theorems:
  - "FiniteObstructionTwoComplexes.phi1_lower"
  - "FiniteObstructionTwoComplexes.phi1_attained"
  - "FiniteObstructionTwoComplexes.sample_phi1"
  - "FiniteObstructionTwoComplexes.phi1Cycle_lower"
  - "FiniteObstructionTwoComplexes.phi1Cycle_attained"
  - "FiniteObstructionTwoComplexes.cycle_signature"
rust_oracle: "code/rust/po/dual_certifier.rs"
rust_checks:
  - "code/rust/tests/port/po/finite_signature.rs"
---

<!-- markdownlint-configure-file { "MD013": false, "MD025": {"front_matter_title": ""} } -->

# TFQ-0003: Finite obstruction on two declared complexes

- **Statement** For unit edge weights and integer vertex gauges, the least residual mass is 2 on the filled triangle with edges (01,12,02) and cochain (1,1,0), and 1 on the unfilled cycle with edges (01,12,23,30) and cochain (1,0,0,0). Both minima are attained. The exact rational Rust fixture checks a zero-gap certificate for each complex.
- **Holds On (Terms)** `S0_lean_core_host` and the two supplied oriented complexes, integer edge cochains and vertex gauges, and unit edge weights. The cost is the sum of the absolute values of the edge residuals after subtracting the gauge coboundary. The Rust comparison uses the same complexes and defects in its edge order, over rational gauges.
- **Discharges / Extends** A fixed absolute face charge gives the triangle's lower bound and a gauge that clears the first two edges attains it. A fixed absolute circulation gives the unfilled cycle's lower bound and a gauge that clears the first three edges attains it. The face charges are 2 and 0 respectively. Rust recomputes the residual and verifies both primal and dual evidence by exact arithmetic.
- **Counterexamples / Excluded Scope** The indicated masses depend on both the oriented carrier and the supplied cochain. The corresponding topology supplies no construction from Genesis regime events or a theorem for arbitrary weights and complexes.
- **Lean / Rust / Receipt Pointers** [Two-complex proof](../../../fm/lean/Math/ProjectionObstruction/DualWitness/ZeroGap/TwoComplexes.lean) · [Native Lean receipt](../../v2/receipts/genesis_evidence_review/two_complexes_lean.json) · [Exact Rust fixture](../../../code/rust/tests/port/po/finite_signature.rs) · [Rust certificate verifier](../../../code/rust/po/dual_certifier.rs#L362)

countermodel: On the same filled triangle, the zero cochain with the zero vertex gauge has residual mass 0. The cochain (1,1,0) on those same oriented edges has minimum 2.

obstructs: The choice of the filled triangle, its edge orientation, and the unit weights alone do not determine the minimum residual mass.

## Separate triangle certificate

The earlier `ZeroGap` module checks the oriented cycle (01,12,20) with cochain
(1,0,0) and unit weights. Its zero gauge and constant dual witness (1,1,1)
give primal and dual value 1. The declaration `triangle_certificate_optimal`
proves that every integer vertex gauge has cost at least 1 in that instance.
Its certificate interface supplies the weak-duality inequality and
primal–dual equality for `certificate_optimality`. [Earlier Lean source](../../../fm/lean/Math/ProjectionObstruction/DualWitness/ZeroGap.lean) ·
[Earlier ZeroGap receipt](evidence/lean_receipts/po_dual_witness_zero_gap_verification.json)

## Historical source and replay

The imported TFQM dossier preserves the original `OPEN_OBLIGATION` grade
for the broader finite-obstruction program. The recorded two-complex replay
preserves the original source path, toolchain, axiom reports and explicit
evaluations. [Imported source dossier](../tfqm/derivations/03_finite_obstruction/tfq_0003_finite_obstruction_calculus_on_a_declared_carrier.md) ·
[Recorded two-complex replay](../integration/tfqm/two_complexes_replay.json) ·
[Stage 03 source comparison](../integration/tfqm/stage_03_finite_obstruction.md)
