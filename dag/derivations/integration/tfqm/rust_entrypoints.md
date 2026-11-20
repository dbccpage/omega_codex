# TFQM aggregate Rust package

The [Cargo manifest](../../../../code/rust/tfqm/Cargo.toml) builds the public `theory_of_finite_qm` library, `finite_cli` and `entropy_cli`. The library restores the five TFQM root modules, the package re-exports for the imported math and physics crates, and the root inventory check. The aggregate package has its own one-member Cargo workspace. Its 43 local packages, including the root, resolve through paths in Omega. All 144 registry packages in its lockfile retain the versions and checksums from the [pinned TFQM lockfile](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/code/rust/Cargo.lock).

## Reproduce

From the Omega repository root, run the full root suite and the two programs.

```text
cargo test --offline --locked --jobs 1 --manifest-path code/rust/tfqm/Cargo.toml -- --test-threads=1
cargo run --offline --locked --jobs 1 --manifest-path code/rust/tfqm/Cargo.toml --bin finite_cli
cargo run --offline --locked --jobs 1 --manifest-path code/rust/tfqm/Cargo.toml --bin entropy_cli
```

The suite passed 1272 tests with 0 ignored. It exercised the library, both binary targets, all 44 original top-level integration targets, the additional MUB normalized-triples target and the library documentation examples. The suite ran from an export of the proposed sources on the question-atlas revision `cfa7cb2`. The migration checked 2279 local compiler inputs and manifests against the proposed tree. It ran zero Lean builds.

The default finite CLI reports `SCOPED_RESULTS_WITH_OPEN_OBLIGATIONS`. The primitive-difference target reports its identity, antisymmetry and cocycle checks. The QM122 target returns 66 claims. An unknown target exits with status 2. The entropy CLI reports eight matched systems and the same receipt fingerprint as the [pinned input](../../../../code/rust/src/tfqm_import/qm/data/c750_b01_parity_receipt.json).

## Source and evidence

- The library entry point, DAG witness implementation and both CLI sources retain their TFQM bytes. The [question atlas](question_atlas.md) supplies the 65 questions and their local symbol bindings.
- The integration harness now finds the Omega root from its Cargo package. The MUB reader and its normalized-triples test use the relocated fixture and implementation. WDP's compiled-source report retains its historical keys and fingerprints the active aggregate lockfile for the workspace lock entry. All six hashes returned by the compiled WDP library matched the corresponding proposed files.
- The [build hook](../../../../code/rust/tfqm/build.rs) checks both the package and the imported source directory. The run used the contract checker's default warning mode. Its root summaries were `contract governance: checked 45: 0 pass, 0 grandfathered, 0 boilerplate, 45 failed` and `contract governance: checked 373: 0 pass, 0 grandfathered, 0 boilerplate, 373 failed`. Those findings remain open. The copied source contracts record the pinned TFQM artifacts. The SHA-256 recorded in the historical Cargo contract differs from the digest of the pinned manifest. The archived build-hook and normalized-triples contracts match their original source blobs.

The [Stage 08 readout tests](stage_08_readout_laws.md) exercise the aggregate library on the original sector and transition-law examples.
