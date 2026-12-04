# Omega Engine evidence and resource derivations

The batch is ordered by the consequence for a current Anomalon consumer. The first five concern whether a run can be treated as complete, may dispatch, or may activate a learned guard. The other five cover replay, dependency integrity, attestation expiry and the limits of current telemetry. All ten reconstruct finite contracts or algebraic consequences of those contracts.

| Rank | DAG node | Result | Engine use and source |
| --- | --- | --- | --- |
| 1 | [DER-373](der_373/README.md) | External journal pins reject shorter histories | Detect a valid but truncated history before presenting a run as complete. [Source](https://github.com/dbccpage/the_symbol_game/blob/c0ac0291be644635dec1797549cefd1d6b4a145f/omega_engine/crates_rs/omega_replay/src/append_log.rs) |
| 2 | [DER-374](der_374/README.md) | Single-segment journal recovery separates an unacknowledged tail | Separate a recoverable append from a completed or unverifiable run. [Source](https://github.com/dbccpage/the_symbol_game/blob/c0ac0291be644635dec1797549cefd1d6b4a145f/omega_engine/crates_rs/omega_replay/src/record_log.rs) |
| 3 | [DER-375](der_375/README.md) | Accepted dispatch reservations preserve three resource limits | Keep provider admission within all three declared limits. [Source](https://github.com/dbccpage/the_symbol_game/blob/c0ac0291be644635dec1797549cefd1d6b4a145f/omega_engine/crates_rs/omega_woland/src/research_loop/budget.rs) |
| 4 | [DER-376](der_376/README.md) | Pending charges and settlement without overrun | Keep unresolved usage charged through recovery and distinguish measured overruns. [Source](https://github.com/dbccpage/the_symbol_game/blob/c0ac0291be644635dec1797549cefd1d6b4a145f/omega_engine/crates_rs/omega_woland/src/research_loop/budget.rs) |
| 5 | [DER-377](der_377/README.md) | Learned guard activation requires scoped host evidence | Keep learned findings from substituting for external admission or current health. [Source](https://github.com/dbccpage/the_symbol_game/blob/c0ac0291be644635dec1797549cefd1d6b4a145f/omega_engine_epistemic_immune_system/use_cases/guard_activation.py) |
| 6 | [DER-378](der_378/README.md) | Acknowledged requests replay the stored outcome | Keep acknowledged effects from being executed again during replay. [Source](https://github.com/dbccpage/the_symbol_game/blob/c0ac0291be644635dec1797549cefd1d6b4a145f/omega_engine/crates_rs/omega_replay/src/record_log.rs) |
| 7 | [DER-379](der_379/README.md) | Child receipts require every bound parent | Invalidate downstream evidence when a parent receipt changes. [Source](https://github.com/dbccpage/the_symbol_game/blob/c0ac0291be644635dec1797549cefd1d6b4a145f/omega_engine/crates_rs/omega_state/src/witness_receipt_dag.rs) |
| 8 | [DER-380](der_380/README.md) | Expired attestations remain expired as time advances | Prevent an expired report from becoming usable again as the verifier clock advances. [Source](https://github.com/dbccpage/the_symbol_game/blob/c0ac0291be644635dec1797549cefd1d6b4a145f/omega_engine/crates_rs/omega_epistemic_immune_system/src/authenticated.rs) |
| 9 | [DER-381](der_381/README.md) | False-positive rates require true-negative counts | State exactly which rate the current telemetry can support. [Source](https://github.com/dbccpage/the_symbol_game/blob/c0ac0291be644635dec1797549cefd1d6b4a145f/omega_engine/crates_rs/omega_epistemic_immune_system/src/regulation.rs) |
| 10 | [DER-382](der_382/README.md) | Pooling preserves a shared false-discovery bound | Combine compatible telemetry without averaging proportions or rounding across a threshold. [Source](https://github.com/dbccpage/the_symbol_game/blob/c0ac0291be644635dec1797549cefd1d6b4a145f/omega_engine/crates_rs/omega_epistemic_immune_system/src/regulation.rs) |

Sources are pinned to Anomalon `c0ac0291be644635dec1797549cefd1d6b4a145f`. The proofs assume an already validated chain prefix, opaque identity and digest tokens, an acknowledged lookup in log order, exact nonnegative resource counts and a supplied verifier clock. For activation, the model receives the results of the external admission, suspension and health ports. The dependent-wire, cryptographic and database checks remain the responsibility of Anomalon.

Recovery covers the current segment and one appended record. Reservation covers fresh additions and uses naturals, while the Rust mirror checks overflow before addition. The settlement result applies per token or cost coordinate when actual usage fits the reservation. Acknowledged replay says nothing about delivery when execution happened before an acknowledgement was made durable. The expiry result covers the time predicate and leaves key validity and signature verification to the verifier. Pooling is the exact arithmetic law for the same threshold and comparably scoped counts. The minimum sample requirement and detector identity checks still apply when using the Engine's regulation policy.

These derivations leave the broader institutional, sensor and model-coverage questions in OWE-121 open. They also leave durable pin custody, distributed or concurrent recovery, deployment measurements and production rate estimation open. AuthorityEffect is None.

```powershell
lake env lean fm/lean/WitnessedDifference/EngineEvidence.lean
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module WitnessedDifference.EngineEvidence --verify-receipt
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g08 --test test_engine_evidence
```

The [Lean receipt](evidence/lean_receipts/engine_evidence.json) reports all 12 theorem dependencies. The [Rust receipt](evidence/rust_verification.json) records the finite controls and binds the sources used to run them. The Rust target is an independent finite model check of the stated results.
