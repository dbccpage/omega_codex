# Appendix numerical replay rebuilt from source

The unchanged Rust replay and its full dependency crates were compiled in an initially empty Cargo target directory. All three existing replay tests passed. The resulting report, including all 39 rational interval rows, is **byte-for-byte identical** to the earlier report: SHA-256 `f7286758f3a03b327e423d53e67a3379cf0caba6b21375cf75ad8ec06ccd9d15`.

This closes the earlier reliance on cached dependency libraries for this replay. It changes no mathematical assessment or supplied measurement comparison.

## What was built

The temporary package pointed its binary target directly at the existing [replay_gauge_appendix.rs](../../../../code/rust/src/wdp/examples/replay_gauge_appendix.rs). It used the existing engine_kernel and engine_quantum_physics crates by path, together with the adapter's numerical and JSON dependencies. No Rust implementation was copied or replaced.

Cargo recorded 161 compiler-artifact events across 105 packages; every event reported `fresh: false`. The output directory was absent before the build. The full resolved dependency graph has 125 packages, including platform-specific or otherwise uncompiled packages. These counts describe different things and should not be conflated.

The [input record](calibration_source_build_inputs.json) contains the exact temporary manifest, lockfile, Cargo metadata, tool versions and 4,611 Rust-source/manifest hashes. Those hashes were checked again after compilation and none changed. The [build receipt](calibration_source_build_receipt.json) retains compiler events, build/test output, executable and library hashes, build-script output, 900 additional declared build-input hashes and generated-output hashes. The additional build-input hashes were recorded after compilation; they are not described as a pre-build snapshot.

The [fresh report](calibration_appendix_source_replay.json) and [original report](calibration_appendix_numeric_replay.json) have identical bytes. The [original cached-library receipt](calibration_appendix_rust_receipt.json) remains preserved as historical evidence.

## Why a temporary Cargo package was used

The earlier workspace command encountered stale paths in the machine-local code/rust/.cargo/config.toml. The required vendored dependency closure is present in this repository. A temporary package under tmp/gauge_appendix_source_build selected the unchanged executable and complete dependency crates while leaving the existing workspace configuration untouched.

Dependency resolution and compilation ran offline. The final resolution is pinned in the retained lockfile; it is not claimed to reproduce the unknown dependency-source provenance of the old cached libraries. It independently reproduces their numerical output from the recorded current sources.

## Reproduction

Restore the `manifest_utf8` and `cargo_lock_utf8` fields from calibration_source_build_inputs.json as Cargo.toml and Cargo.lock inside tmp/gauge_appendix_source_build. The relative source paths assume that exact location. Verify the recorded source hashes before comparing a later build to this receipt. Use a new, empty target directory.

From that temporary package, the recorded commands are:

```text
cargo build --offline --locked --bin replay_gauge_appendix --jobs 2 --message-format=json
cargo test --offline --locked --bin replay_gauge_appendix --jobs 2 -- --test-threads=1
```

CARGO_INCREMENTAL was 0 and CARGO_TARGET_DIR pointed to the temporary package's target directory. Development and test profiles disabled debug information and incremental compilation. Run target/debug/replay_gauge_appendix.exe and compare its complete standard output with calibration_appendix_numeric_replay.json.

The three tests exercise signed and extreme interval compaction, very small square roots and negative exponential/logarithm round trips, domain-error refusals, and an independent sine identity with a disjoint negative control. They do not exhaustively verify the numerical libraries.

## What remains outside this result

- The compiler, standard library, native toolchain and operating system remain trusted.
- Full formal proofs of the numerical owners and all manuscript formulas remain separate work.
- The formulas and reference measurements remain supplied inputs. Reproducibility does not establish the proposed physical derivation, uncertainty model or experimental agreement.
- Existing contract-audit warnings are retained in the build receipt. Compilation does not complete the repository's engineering assessment.
- This does not repair or certify the main Rust workspace's machine-local configuration.

The temporary package and all compiled outputs are removed after retaining the evidence. The original source, original numerical report, claim ledger and graph remain unchanged.
