# Standalone Lean packages

The collection includes all 198 Lean sources from the canonical `fm/lean/MUB` tree. The standalone packages use 40 of those sources. The additional 158 retain the original imports and can depend on other Omega packages. [Reference sources](reference/README.md)

From this directory, run `lake build MUB` with the pinned Lean 4.33.0 toolchain. The library registers the same 20 roots as Omega. Lake also builds the canonical Szöllősi pairing implementation and its compatibility import.

From the `MUB` subdirectory, run `lake build MUBFullBridge MUBN6Full` with the pinned Lean 4.36.0 toolchain. The two targets share the locked Mathlib revision and core sources. The compact-cover loader reads its registered JSON file beside the source. The two Dita torus files supply the corresponding Rust cover and reflected Lean slice.

From an Omega checkout, `python3 -B experiments/mub_derivations/inventory/check_dual_home_parity.py` compares sources, package declarations and data against the canonical packages. Use `--write` to refresh the mirrors. The quaternionic quartet source retains Erlwein's deposited SHA-256. [Attribution](../attribution_and_licenses.md) · [Apache-2.0 license](../kits/LICENSE-APACHE-2.0)
