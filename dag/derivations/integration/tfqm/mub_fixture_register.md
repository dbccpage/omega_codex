# TFQM Rust quality tools and the MUB(6) fixture register

The fixture validator and both source observers run from the [test manifest](../../../../code/rust/tests/Cargo.toml). The [active lockfile](../../../../code/rust/tests/Cargo.lock) retains all registry versions and checksums from both original packages. The fixture observer uses `syn` 2 and the category and homology metrics use `syn` 3. The original manifest and lockfile pairs carry the prefixes `fixture_register.` and `rust_metrics.` in [the test directory](../../../../code/rust/tests). The [migration manifest](mub_fixture_register.rust-workspace.json) maps the pinned TFQM inputs and source contracts to their Omega paths. [Pinned TFQM quality directory](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/tree/be848a5c3858ec1babe9201464bfc3cb66a2413a/code/rust/quality)

## Fixture custody

The [current register](../../../../code/rust/tests/mub/fixture_receipt_register_current.json) identifies 20 MUB(6) fixture receipts. Six record literal values, one records a value fixed by construction, five assume constants and eight have no recorded producer. The validator read and hashed 442,314 bytes across those receipts. It also resolved every named fixture-value file. The migration separately matched the 20 distinct value files to their pinned Git blobs under Omega's existing Rust import.

The [historical register](../../../../code/rust/tests/mub/fixture_receipt_register.json) has earlier hashes for four receipts. The [transition record](../../../../code/rust/tests/mub/fixture_receipt_transitions.rust-workspace.json) gives both SHA-256 values and the three warning fields added to each receipt. Removing exactly those fields recovers each historical JSON value. All other receipt records retain their original values. The separate `fixture_receipts.json` contains unresolved historical paths and is retained as a source artifact. Use the current register for replay.

For example, the A10 receipt records a margin of 37249/90000. The candidate box requires a squared entry of at least 81/100, while an unbiased basis requires 1/6. The exact margin measures that separation. It leaves the MUB(6) existence question open. [A10 receipt](../../../../atlas/archive/papers/core/mub6/artifacts/mub_target_a10_global_cover_receipt.json)

The package compiles the [validator used by the MUB tests](../../../../code/rust/tests/mub/fixture_receipts.rs). It resolves the historical Anomalon and TFQM spellings for fixture inputs to the same Omega location. The integration tests locate the checkout relative to the Cargo manifest and verify the corrected Atlas archive path. They exercise the actual register, the warning transitions, bad hashes, missing files, ambiguous paths and read limits. All 15 tests passed on Windows. The source observer also parsed the compiled validator and reported 28 functions and methods.

## Category theory and homology source metrics

The [metrics executable](../../../../code/rust/tests/rust_metrics.rs) parses Rust syntax with its pinned version of `syn`. It measures decisions and nesting under the definitions in its source, excludes test modules and reports opaque macros. All eight tests passed, including hand-counted controls and rejection of malformed Rust. The CLI gave identical function reports on the pinned and migrated copies of two Engine modules, covering 34 functions and methods in finite categories and 11 in homology boundaries. These observations carry no engineering grade. [Finite categories](../../../../code/rust/src/category_theory/src/finite_category.rs) · [Homology boundaries](../../../../code/rust/src/homology/src/boundary.rs)

Run from the repository root.

```text
cargo test --offline --locked --jobs 1 --manifest-path code/rust/tests/Cargo.toml -- --test-threads=1
cargo run --offline --locked --manifest-path code/rust/tests/Cargo.toml --bin observe -- code/rust/tests/mub/fixture_receipts.rs
cargo run --offline --locked --manifest-path code/rust/tests/Cargo.toml --bin tfqm_rust_metrics -- code/rust/src/category_theory/src/finite_category.rs code/rust/src/homology/src/boundary.rs
```

The original contracts for the adapted validator, adapted test suite and historical register path are archived with the manifest. Their digests identify the TFQM inputs. The migration ran the Rust checks above and used zero Lean builds.
