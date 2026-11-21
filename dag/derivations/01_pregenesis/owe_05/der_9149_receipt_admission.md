# DER-9149 · Scoped receipt and a two-ended occurrence

DER-9148 gives exact receipt of the frame `3C 3E`. To interpret the mark in a supplied carrier `X`, use a total report `X → Bool` with one occupant in each fiber. The receipt and report must carry the same supplied scope identifier. The host supplies the binding between that identifier and the intended presentation, including the completeness of any indexed carrier table. Equal identifiers check agreement under that binding.

The two report values separate the two fiber witnesses. Every occupant lies in one of the two fibers and hence is one of those witnesses. DER-9143 then gives a unique unordered occurrence with the literal denotation. Complementing the report preserves licensing by exchanging the fiber witnesses. Both reports denote the unique occurrence in the same carrier. The construction asserts existence and uniqueness in `Prop`. Executable partner data would additionally require witnesses supplied as data.

In Lean, `licensed_iff_received_scope_and_unique_fibers` uses the exact byte theorem and has no axiom dependencies. `licensed_has_unique_occurrence` and `flip_preserves_license` have `Quot.sound`. `check_indexed_iff_licensed` has `propext` and `Quot.sound`. It checks the contract on `Fin table.length` using an actual decision procedure for the two fibers.

Rust compares 31 tables on zero through four indexed positions, four choices of scope-ID pairs, and six frames, for 744 cases. It matches the two length-two tables against independent fiber counts and the Lean checker. Exactly four cases pass. Complementing each table preserves the answer. The tests include a missing report, a singleton, a third occupant with a duplicate report, and a valid report in a different scope. The separate DER-9148 test retains the 65,793-frame census.

The result specifies a sufficient admission policy over supplied data. Framing, arrival, carrier, report, and trustworthy scope binding enter as inputs. OWE-05 remains open for a license to supply the occurrence starting from the mark itself.

```powershell
lake build +WitnessedDifference.ReceiptAdmission:olean
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module WitnessedDifference.ReceiptAdmission --verify-receipt
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g07 --test test_receipt_admission --test test_boundary_receipt
```

[Atlas](../../../../atlas/atlas_claim_ledger.md#der-9149) · [DAG](../../../derivation_dag.json) · [Lean](../../../../lean4/WitnessedDifference/ReceiptAdmission.lean) · [Lean receipt](../evidence/lean_receipts/receipt_admission_verification.json) · [Rust checker](../../../../code/rust/checks/checks_g07/src/check_admission_replay.rs) · [Rust tests](../../../../code/rust/checks/checks_g07/tests/test_receipt_admission.rs) · [DER-9143](der_9143_first_things.md) · [DER-9148](der_9148_boundary_receipt.md).
