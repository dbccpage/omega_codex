# Rust numerical verification programs (`code/rust/`)

Authority status: `None`. These standalone Rust binaries are numerical cross-checks accompanying sections 6.4 and 7.8.1 of the `PO-000` manuscript.

## Files

- `entropy_taylor.rs` (SHA-256 `e9c4749bf0a0a1b8a0982b64ef86b156a881797bac3fc23f1edb6a7dedb22be`): evaluates the two-qubit linear-entropy model across 24 relative detunings and 8,192 grid points per detuning (`196,608` points total), comparing dense $4 \times 4$ Hermitian eigendecomposition against the closed-form formula and recording first $1\%$ crossing indices. Writes CSV matching [`../../docs/republication_evidence/entropy_sweep.csv`](../../docs/republication_evidence/entropy_sweep.csv).
- `graph_state_timing.rs` (SHA-256 `ff3c444be33d8443a61264530c7b57daa30d7ddb26fed3fdb39b4dfa806f9f0b`): performs direct state-vector summation, partial trace, and $4 \times 4$ Hermitian eigendecomposition across triangle-free graphs up to 12 qubits (`560` edge cases, `308` star expectations, plus a 3-qubit triangle out-of-domain control) and evaluates written formulas for larger degrees. Writes CSV matching [`../../docs/republication_evidence/graph_state_timing.csv`](../../docs/republication_evidence/graph_state_timing.csv) and binds to [`../../docs/republication_evidence/graph_state_timing_receipt.json`](../../docs/republication_evidence/graph_state_timing_receipt.json).

## External crate dependency

Both programs depend on `linear_algebra` from `anomalon/omega_engine/crates_rs/omega_linear_algebra`:

- Recorded git commit: `a3303b18e23ca76ee95bdb864c8292b19657eda5`
- Pinned `hermitian_eigen.rs` SHA-256: `b5a6ee9d3c125eeac4780294020d6e5808eae0f64355f238f0064cc329b05b6b`

## Build and reproduction

From a sibling checkout where `ANOMALON_CRATES_TOML` points to `anomalon/omega_engine/crates_rs/Cargo.toml` and `TMP_TARGET` is a scratch directory outside the paper package:

```sh
cargo build --manifest-path "$ANOMALON_CRATES_TOML" --locked --offline -p linear_algebra --lib --target-dir "$TMP_TARGET"
rustc --edition 2021 -O code/rust/entropy_taylor.rs --extern linear_algebra="$TMP_TARGET/debug/deps/liblinear_algebra-*.rlib" -L dependency="$TMP_TARGET/debug/deps" -o "$TMP_TARGET/entropy_taylor"
rustc --edition 2021 -O code/rust/graph_state_timing.rs --extern linear_algebra="$TMP_TARGET/debug/deps/liblinear_algebra-*.rlib" -L dependency="$TMP_TARGET/debug/deps" -o "$TMP_TARGET/graph_state_timing"
"$TMP_TARGET/entropy_taylor" > "$TMP_TARGET/entropy_sweep.csv"
"$TMP_TARGET/graph_state_timing" > "$TMP_TARGET/graph_state_timing.csv"
```

Note on deterministic packaging: source byte hashes of `.rs` files remain unchanged when moved from `docs/republication_evidence/` so historical SHA-256 receipts remain directly verifiable. On Windows shells, redirect output with LF normalization (`\r\n` -> `\n`) when comparing byte-for-byte against the archived LF CSV files.

## Scope

- **What this supports:** Reproduces the finite IEEE-754 double-precision CSV tables shipped in `docs/republication_evidence/` when compiled against the pinned `linear_algebra` crate (`entropy_sweep.csv` 25 lines; `graph_state_timing.csv` 72 lines).
- **What this does not support:** Finite floating-point checks do not replace general analytical arguments, exact rational certificates (`code/republication/critical_window.py`), Lean modules (`lean4/`), or hardware experiments.
- **Narrowest defensible claim:** Compiled against the matching `linear_algebra` crate (`hermitian_eigen.rs` SHA-256 `b5a6ee9d...`), both Rust binaries match the archived CSV reference data on the checked finite parameter grids.
- **Next verification step:** Standalone verification without a sibling `anomalon` Rust checkout checks source SHA-256 digests and invariants via `python -I -B code/republication/verify_evidence.py`. When an `anomalon` checkout and `cargo`/`rustc` are available, rebuild and diff stdout against both CSV files.
