# Admission replay research package

The seven files moved here from `research/route/` retain the bytes from the [previous layout at the relocation base](https://github.com/dbccpage/omega_codex/tree/34ed28a8659b2d51a5d2eba4b553fa0d5657a7dd/research/route). Use that revision to follow the original repository-relative links in the archived prose.

- [Finite reconstruction plan](2026-11-06-mark-to-cosmos-plan.md), [source inventory](evidence/2026-11-06-mark-to-cosmos-sources.json), and [finite route snapshot](evidence/2026-11-06-finite-route.json)
- [Implementation report](2026-11-06-admission-replay-report.md), [historical verification record](evidence/2026-11-06-admission-replay-verification.json), and [recorded Lean walk](evidence/2026-11-06-admission-replay-run.json)
- [Source custody manifest](evidence/2026-11-06-admission-replay-source-custody.json) used by the current Rust checker

The current DAG registers the [Lean receipt](../evidence/lean_receipts/admission_replay_verification.json) for [AdmissionReplay.lean](../../../../fm/lean/Derivations/Studies/AdmissionReplay.lean). The archived verification record describes the original 25-theorem run. The current checker reads the relocated custody manifest, verifies the source hashes and blob IDs of the two imported Lean modules, then writes its embedded Lean driver to a temporary file and runs it against the Rust oracle. The Rust checker source binds the driver in fresh reports.

The archived walk matches the hash in the historical verification record. At the package's first commit, `6f99648f`, 12 of the 13 source hashes match after mapping the recorded `lean4/` paths to their former `lean/` paths. The recorded `lakefile.toml` hash differs from that commit, so the complete historical source set remains unverified.

The current claims are [DER-31](../../../../atlas/documentation/claims_and_dag/atlas_claim_ledger.md#der-31), [DER-32](../../../../atlas/documentation/claims_and_dag/atlas_claim_ledger.md#der-32), and [DER-33](../../../../atlas/documentation/claims_and_dag/atlas_claim_ledger.md#der-33).

Run from the repository root:

```text
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g07 --bin check_admission_replay
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g07 --test test_admission_replay
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module AdmissionReplay --verify-receipt
```

Pass `--report PATH --walk PATH` after `--` to save fresh replay outputs outside this package.
