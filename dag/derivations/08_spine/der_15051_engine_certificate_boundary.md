# DER-15051: Bounded Independent Certificate Validation

This review repair extends [DER-15050](der_15050_engine_obstruction_gate.md).
The [campaign review](hypothesis_h_review/README.md) records provenance, checks,
remaining questions and proposed extensions.

Source: Omega Codex `b381b3499cc818bb23add4ed9c2cee9e34e3a144`, the
Hypothesis H Wave 2 worktree whose PR #345 merged at
`3133ab2abc94473f341c7bdaed04e60379fb6135`. The supplied Gemini inventory is
preserved byte for byte in `hypothesis_h_review/gemini_inventory_original.md`.

Terms: `S0_lean_core_host`, with the finite table, decidable equality and resource
capacity explicit theorem inputs. No new catalog term and no OWE closure.
The cap of 4,096 records is an executable resource policy; it is not a lower
bound on a physical or mathematical system.

The Lean module is
[`WitnessedDifference.EngineCertificateBoundary`](../../../lean4/WitnessedDifference/EngineCertificateBoundary.lean).
It imports only `WitnessedDifference.EngineObstructionGate`. Its statements are:

- `rowsValid_to_factor` and `factor_to_rowsValid`: a finite rows contract
  (distinct keys, exact hits, observed keys only) is equivalent to the existing
  image-scoped `Factor` contract for those rows.
- `checkFactorRows_iff`: Boolean acceptance is equivalent to the input and
  certificate row bounds together with a `Factor` having exactly those rows.
- `checkFactorRows_over_capacity` and
  `checkFactorRows_certificate_over_capacity`: the checker rejects a table or
  certificate exceeding its supplied capacity.
- `checkMinResidue_sound` and `checkMinResidue_complete`: the bounded Boolean
  collision checker constructs exactly the existing lex-first `MinResidue` at
  the supplied finite indices. The soundness result also returns the capacity
  bound.
- `checkMinResidue_over_capacity`: over-capacity tables are rejected.
- `accepted_certificates_exclusive`: positive and negative certificates cannot
  both pass on the same table and capacity.

The Rust change makes `verify_factor_witness` and
`verify_min_residue_witness` reject oversized report/readout tables before
traversal. It also caps forged factor row lists. Previously `decide_table`
enforced this limit while the independent verifiers could accept oversized
certificates. The regression was observed failing before the repair and passing
after it. Malformed in-domain witnesses remain `Ok(false)`; resource refusals
are typed `Refused::DomainBound` errors.

The checks include all 341 binary report/readout tables of lengths 0 through 4,
an actual Lean execution compared with Rust decision kind, lex-first index pair
and certificate acceptance, a smaller Lean cap of 2, three malformed certificate
controls (duplicate keys, an unseen key and a substituted readout), and two
removed-input-capacity mutants plus a duplicate-key mutant rejected by Lean
after the original compiles. This is bounded executable
correspondence, not a proof of the Rust compiler or a general Lean/Rust
refinement theorem. Lean finite indices supply index validity; Rust checks raw
indices and the stored report/readout fields independently.

The new source-bound Lean receipt records all nine theorem dependencies.
`checkMinResidue_sound` and `checkMinResidue_complete` use no kernel axioms;
`checkMinResidue_over_capacity` uses `propext`; the other six use
`propext` and `Quot.sound`. No `Classical.choice` or proof placeholder is used.
Historical DER-15050 Lean source and receipts remain unchanged. No foreign
runtime was built or executed in this review. The local provenance comparator
still compares recorded metadata; it does not authenticate the foreign test
counts, re-read foreign artifacts, or establish current PR/deployment status.

The clean execution receipt is
`dag/derivations/integration/verification/evidence/gated_execution_receipts/current/test_engine_certificate_boundary.json`.
It records three passed tests and zero skips/failures at source commit
`479fea01b95e5edde722f5d11f9255056ebd9a01`. Its Git binding matches the check,
Lean receipt, module and import sources. The broader tested Rust kernel and
workspace source hashes are recorded in the review's publication verification.
The audit's `PERFECTED` label records its scoped policy criteria; it is not a
general Rust/Lean refinement or foreign-runtime certificate.

Commands, from the H worktree:

```powershell
lake build WitnessedDifference.EngineCertificateBoundary
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module WitnessedDifference.EngineCertificateBoundary --verify-receipt
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g07 --test test_engine_obstruction_gate
$env:OMEGA_TEST_LEAN_MUTATIONS='1'
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g09 --test test_engine_certificate_boundary -- --nocapture --test-threads=1
```
