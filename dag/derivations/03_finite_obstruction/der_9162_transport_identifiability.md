---
id: "DER-9162"
code: "TRANSPORT-IDENTIFIABILITY"
lean_module: "WitnessedDifference.TransportIdentifiability"
lean_theorems:
  - "generator_freedom"
  - "generator_determines_transport"
  - "relative_transport"
  - "calibrated_branches"
  - "no_first_history_decoder"
  - "both_components_determine_transport"
  - "passive_reflection_preserves_readout"
rust_oracle: "code/rust/checks/checks_g09/tests/test_transport_identifiability.rs"
test_tiers:
  unit: "code/rust/checks/checks_g09/tests/test_transport_identifiability.rs"
  integration: "code/rust/checks/checks_g09/tests/test_transport_identifiability.rs"
  e2e: "code/rust/checks/checks_g09/tests/test_transport_identifiability.rs"
  mutation: "code/rust/checks/checks_g09/tests/test_transport_identifiability.rs"
---

# Generator freedom and calibrated transport identifiability

## §1. Mathematical Statement

[Atlas DER-9162](../../../atlas/atlas_claim_ledger.md#der-9162) and the [DAG](../../derivation_dag.json) bind this audit entry to the [full derivation](transport_identifiability/README.md). Rational carriers, proper orthogonal transport, composition, integer label binding and calibrated references are supplied. OWE-05 and IMG-03 stay open. AuthorityEffect: None.

## §2. Formal Proof Correspondence

The full derivation constructs integer powers, obtains recurrence uniqueness and the addition law, identifies the free generator, and distinguishes the two calibrated branches by the second signed component. The source-bound Lean receipt covers every named theorem and its axiom dependencies. The first-component history is identical at every integer for the two branches.

## §3. Computational Complexity / Mechanics

One domain-specific Rust target contains the unit arithmetic, integrated representation/overlap checks, held-out square/cube prediction checks and assumption-weakening controls. The four tier references intentionally identify this same target; they do not claim four independent implementations or automated source mutation. It covers 52,870 matrices, 972 relative/overlap cases and 2,704 ordered two-component comparisons, alongside the named countermodels.

## §4. Falsification Criteria / Negative Controls

The [source manifest](transport_identifiability/sources/manifest.json), [Lean receipt](transport_identifiability/evidence/lean.json) and [validation](transport_identifiability/evidence/validation.json) separate supplied source evidence from native execution. No physical preparation, calibration, detector, Born rule or carrier selection is obtained. A passive reflection carries the references; no absolute orientation is selected. The broader phase-to-probability bridge remains outside this slice.
