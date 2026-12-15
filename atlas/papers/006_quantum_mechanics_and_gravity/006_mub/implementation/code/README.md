# Standalone Rust package

All Rust sources and test entry points live directly under [`rust/`](rust) and are byte-for-byte identical to `code/rust/math/mub/src/`. The single-package [Cargo manifest](Cargo.toml) exposes the `omega_mub` library (`[package] name = "omega_mub_math"`), `n6_cover`, `omega_comparison`, all six CLI binaries, and the four standalone integration tests. Fixtures live under [`tests/fixtures/`](tests/fixtures). The source map records repository paths at [`sources.yaml`](sources.yaml).

Run `cargo test --offline --locked` from `implementation/code/` to exercise the standalone math verifiers, `n6_cover`, and `omega_comparison`. Run `python3 -B implementation/code/python/check_parity.py` from `atlas/papers/006_quantum_mechanics_and_gravity/006_mub/` to compare the Python reference implementations against the Rust CLI.
