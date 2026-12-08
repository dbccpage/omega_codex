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

# DER-9162: Generator freedom and calibrated transport identifiability

- **Statement** Under supplied rational carriers, proper orthogonal transport, composition, integer label binding, and calibrated references, integer powers satisfy recurrence uniqueness and addition laws, identifying the free generator and distinguishing the two calibrated branches by the second signed component (`calibrated_branches`, `both_components_determine_transport`), while passive reflection preserves readout (`passive_reflection_preserves_readout`) and first-component histories agree identically across branches (`no_first_history_decoder`).

- **Holds On (Terms)** Registered terms are `S0_lean_core_host` (`OWE-01`) with supplied rational carriers, proper orthogonal generators, calibrated initial references, and integer label binding. Both `OWE-05` and `IMG-03` stay open.

- **Discharges / Extends** Establishes exact branch identifiability from two-component calibrated history while cleanly keeping carrier selection, physical preparation, Born rule, and occurrence licensing (`OWE-05`, `IMG-03`) outside scope.

- **Counterexamples / Excluded Scope** Any decoder reading only the first-component integer sequence returns identical outputs on both conjugate calibrated branches (`no_first_history_decoder`), and passive reflection preserves all readouts without selecting an absolute orientation (`passive_reflection_preserves_readout`).

- **Lean / Rust / Receipt Pointers** [TransportIdentifiability Lean](../../../fm/lean/Math/WitnessedDifference/TransportIdentifiability.lean) · [Lean receipt](transport_identifiability/evidence/lean.json) · [Validation receipt](transport_identifiability/evidence/validation.json) · [Rust transport tests](../../../code/rust/checks/checks_g09/tests/test_transport_identifiability.rs) · [Full derivation](transport_identifiability/README.md)

countermodel: The two conjugate calibrated orthogonal branches match at every integer step along the first component (`no_first_history_decoder`), while passive reflection reverses relative chirality and keeps every scalar readout identical (`passive_reflection_preserves_readout`).

obstructs: First-component scalar histories alone cannot distinguish conjugate transport branches, and scalar invariance cannot fix an absolute orientation.

## §1. Mathematical Statement

Historical `atlas/atlas_claim_ledger.md#der-9162` and the [DAG](../../derivation_dag.json) bind this audit entry to the [full derivation](transport_identifiability/README.md). Rational carriers, proper orthogonal transport, composition, integer label binding and calibrated references are supplied. OWE-05 and IMG-03 stay open. AuthorityEffect: None.

## §2. Formal Proof Correspondence

The full derivation constructs integer powers, obtains recurrence uniqueness and the addition law, identifies the free generator, and distinguishes the two calibrated branches by the second signed component. The source-bound Lean receipt covers every named theorem and its axiom dependencies. The first-component history is identical at every integer for the two branches.

## §3. Computational Complexity / Mechanics

One domain-specific Rust target contains the unit arithmetic, integrated representation/overlap checks, held-out square/cube prediction checks and assumption-weakening controls. The four tier references intentionally identify this same target; they do not claim four independent implementations or automated source mutation. It covers 52,870 matrices, 972 relative/overlap cases and 2,704 ordered two-component comparisons, alongside the named countermodels.

## §4. Falsification Criteria / Negative Controls

The [source manifest](transport_identifiability/sources/manifest.json), [Lean receipt](transport_identifiability/evidence/lean.json) and [validation](transport_identifiability/evidence/validation.json) separate supplied source evidence from native execution. No physical preparation, calibration, detector, Born rule or carrier selection is obtained. A passive reflection carries the references; no absolute orientation is selected. The broader phase-to-probability bridge remains outside this slice.
