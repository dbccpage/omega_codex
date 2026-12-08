---
id: "DER-9163"
code: "RECONSTRUCTION-CERTIFICATE-SOUNDNESS"
lean_module: "WitnessedDifference.ReconstructionCertificate"
lean_theorems:
  - "certificate_sound"
  - "accepted_shift_invariant"
  - "nonsymmetric_rejected"
  - "nonsymmetric_negative_control"
  - "positive_example_accepted"
  - "indefinite_example_accepted"
rust_oracle: "code/rust/src/reconstruction_certificate.rs"
test_tiers:
  unit: "code/rust/tests/port/reconstruction_certificate.rs"
  integration: "code/rust/tests/port/reconstruction_certificate.rs"
  e2e: "code/rust/tests/port/reconstruction_certificate.rs"
  mutation: "code/rust/tests/port/reconstruction_certificate.rs"
---

# DER-9163: Finite reconstruction certificate soundness

- **Statement** Accepted finite reconstruction certificates yield a symmetric nondegenerate rational bilinear form and a linear isometric spanning orbit reproducing every supplied receipt (`certificate_sound`), with shift invariance within the observed window (`accepted_shift_invariant`). The independent symmetry guard rejects nonsymmetric tables that passed naive arithmetic checks (`nonsymmetric_rejected`, `nonsymmetric_negative_control`), while positive `A` and indefinite `I3` are accepted examples (`positive_example_accepted`, `indefinite_example_accepted`).

- **Holds On (Terms)** Registered terms are `S0_lean_core_host` (`OWE-01`) with supplied rational carriers, explicit finite basis/transport/inverse/receipt checks, and exact `BigRational` validation in Rust. `OWE-05` and `IMG-03` stay open; no completeness, uniqueness, rank stabilization, or physical continuation is claimed.

- **Discharges / Extends** Pins finite certificate soundness across both positive-definite and indefinite signatures while verifying symmetry, singularity, and malformed-input rejection in Lean (`ReconstructionCertificate`) and Rust (`reconstruction_certificate.rs`).

- **Counterexamples / Excluded Scope** Nonsymmetric table `[[1, 1, -1], [-1, 1, 1], [-1, -1, 1]]` satisfies naive arithmetic checks yet fails the independent symmetry guard (`nonsymmetric_negative_control`); nonlinear continuation of `A` produces `+2` where linear prediction gives `-2`. Singular metrics, mismatched receipts, and invalid transport are refused.

- **Lean / Rust / Receipt Pointers** [ReconstructionCertificate Lean](../../../fm/lean/Math/WitnessedDifference/ReconstructionCertificate.lean) · [Lean receipt](reconstruction_certificate/evidence/lean.json) · [Validation receipt](reconstruction_certificate/evidence/validation.json) · [Rust certificate oracle](../../../code/rust/reconstruction_certificate.rs) · [Rust certificate tests](../../../code/rust/tests/port/reconstruction_certificate.rs) · [Full derivation](reconstruction_certificate/README.md)

countermodel: The nonsymmetric table `[[1, 1, -1], [-1, 1, 1], [-1, -1, 1]]` passes arithmetic checks without symmetry while being refused by `nonsymmetric_rejected`; outside the observed finite window, a nonlinear continuation of `A` diverges (`+2` vs linear `-2`).

obstructs: Finite arithmetic checks lacking an independent symmetry guard admit nonsymmetric witnesses, and finite-window isometric certificates cannot rule out nonlinear divergences beyond observed steps.

## §1. Mathematical Statement

Historical `atlas/atlas_claim_ledger.md#der-9163` → [DAG](../../derivation_dag.json) → [full derivation](reconstruction_certificate/README.md). Accepted finite certificates yield a symmetric nondegenerate rational bilinear form and a linear isometric spanning orbit reproducing every supplied receipt. Shift invariance follows within the observed window. Rational carriers and the interpretation of comparisons remain supplied. OWE-05 and IMG-03 stay open. AuthorityEffect: None.

## §2. Formal Proof Correspondence

The [Lean source](../../../fm/lean/Math/WitnessedDifference/ReconstructionCertificate.lean) derives its realization from finite symmetry, inverse, transport, basis and receipt checks. Its general nonsymmetric rejection theorem covers every candidate witness. Positive A and indefinite I3 are accepted explicit examples. The [source-bound receipt](reconstruction_certificate/evidence/lean.json) records every named theorem and actual axiom dependencies. No completeness, rank-stabilization, uniqueness, positivity or physical continuation result is asserted here.

## §3. Computational Complexity / Mechanics

The Rust kernel validates dynamic array shape and canonical rational scalars before matrix operations. It generates an inverse witness and checks that witness independently. Exact BigRational arithmetic avoids fixed-width overflow. The finite tests compare 3,125 two-dimensional certificates with direct scalar equations, reproduce seven supplied cases, reject 22 cell/coefficient mutations and exercise malformed boundaries. All four tier references intentionally designate the same domain-specific test target; the kernel additionally contains the arithmetic-pass/symmetry-fail regression.

## §4. Falsification Criteria / Negative Controls

The nonsymmetric table [[1,1,-1],[-1,1,1],[-1,-1,1]] satisfies the old arithmetic checks but fails the new independent symmetry guard. Singular metrics, invalid transport, mismatched receipts and invalid raw rationals are refused. A nonlinear continuation of A gives +2 where the modeled next comparison is -2. Original supplied bytes are retained in the [source manifest](reconstruction_certificate/sources/manifest.json), distinct from the native results in [validation](reconstruction_certificate/evidence/validation.json).
