# DER-9148 · Exact boundary receipt and replay preservation

The boundary supplies one framed byte list. Receipt recognizes the exact bytes `3C 3E` and emits the existing DER-33 event `.supply "<>"`. Each other frame is refused and emits no event. Framing and the fact of arrival are premises of the comparison. Receipt records the mark from outside a system without outsides at the presentation boundary.

In Lean, `receive_exact` and `received_event_exact` split on equality with the two-byte list. `refused_frame_emits_nothing` gives the absent event on the unequal branch. These three declarations have empty axiom dependency lists. `receipt_prefixed_replay` unfolds DER-33's `presentedStep`. The supply event returns the initial state, so prefixing the event preserves the result for any initial `Regime4` and any suffix of presented events, including a refusal. Lean reports `propext` as its sole axiom dependency.

The Rust integration tests enumerate all 65,793 byte strings of length zero through two and compare each classification with both a direct literal oracle and the Lean classification. Exactly one frame is accepted. The five longer controls cover trailing space, NUL, newline, a repeated mark, and leading space. The separate replay comparison checks the receipt alone and then prefixes it to the 365 bounded suffixes and 13 named fixtures. The Rust replay uses the independent DER-33 step oracle for the suffixes. The bounded set includes 97 accepted and 268 refused suffixes.

The audit still requires a supplied boundary interface and frame. Licensing the association of the received mark with a supplied two-ended carrier or Unpointed remains OWE-05. DER-9143 specifies the conditional interpretation once that occurrence is supplied.

```powershell
lake build +WitnessedDifference.BoundaryReceipt:olean
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module WitnessedDifference.BoundaryReceipt --verify-receipt
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g07 --test test_boundary_receipt -- --nocapture
```

[Atlas claim](../../../../atlas/atlas_claim_ledger.md#der-9148) · [DAG](../../../derivation_dag.json) · [Lean](../../../../lean4/WitnessedDifference/BoundaryReceipt.lean) · [Lean receipt](../evidence/lean_receipts/boundary_receipt_verification.json) · [Rust receiver](../../../../code/rust/checks/checks_g07/check_admission_replay.rs) · [Rust checks](../../../../code/rust/checks/checks_g07/tests/test_boundary_receipt.rs) · [DER-33](../../06_wdp/der_33_omega_admission_replay_wdp_bridge.md) · [DER-9143](der_9143_first_things.md).
