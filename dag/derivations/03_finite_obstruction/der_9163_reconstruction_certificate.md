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

# Finite reconstruction certificate soundness

## §1. Mathematical Statement

[Atlas DER-9163](../../../atlas/atlas_claim_ledger.md#der-9163) → [DAG](../../derivation_dag.json) → [full derivation](reconstruction_certificate/README.md). Accepted finite certificates yield a symmetric nondegenerate rational bilinear form and a linear isometric spanning orbit reproducing every supplied receipt. Shift invariance follows within the observed window. Rational carriers and the interpretation of comparisons remain supplied. OWE-05 and IMG-03 stay open. AuthorityEffect: None.

## §2. Formal Proof Correspondence

The [Lean source](../../../lean4/WitnessedDifference/ReconstructionCertificate.lean) derives its realization from finite symmetry, inverse, transport, basis and receipt checks. Its general nonsymmetric rejection theorem covers every candidate witness. Positive A and indefinite I3 are accepted explicit examples. The [source-bound receipt](reconstruction_certificate/evidence/lean.json) records every named theorem and actual axiom dependencies. No completeness, rank-stabilization, uniqueness, positivity or physical continuation result is asserted here.

## §3. Computational Complexity / Mechanics

The Rust kernel validates dynamic array shape and canonical rational scalars before matrix operations. It generates an inverse witness and checks that witness independently. Exact BigRational arithmetic avoids fixed-width overflow. The finite tests compare 3,125 two-dimensional certificates with direct scalar equations, reproduce seven supplied cases, reject 22 cell/coefficient mutations and exercise malformed boundaries. All four tier references intentionally designate the same domain-specific test target; the kernel additionally contains the arithmetic-pass/symmetry-fail regression.

## §4. Falsification Criteria / Negative Controls

The nonsymmetric table [[1,1,-1],[-1,1,1],[-1,-1,1]] satisfies the old arithmetic checks but fails the new independent symmetry guard. Singular metrics, invalid transport, mismatched receipts and invalid raw rationals are refused. A nonlinear continuation of A gives +2 where the modeled next comparison is -2. Original supplied bytes are retained in the [source manifest](reconstruction_certificate/sources/manifest.json), distinct from the native results in [validation](reconstruction_certificate/evidence/validation.json).
