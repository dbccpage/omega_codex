# Engine crates

**AuthorityEffect:** None. These crates are an imported dependency of `code/rust`. They add no result.

`code/rust` links these 35 Rust crates through path dependencies, so the workspace builds from a clean checkout without private sources. They were kept under `vendor/engine` until 2026-11-16 and now live here, so that all Rust in the repository is under `code/rust/src`. They stay outside the governed population (`governance/policy.json` excludes `code/rust/src/engine/**`), so the contract-score floor in [`governance/`](../../../../governance/README.md) does not apply to them and they carry no companions or baseline entries.

## Relocation, 2026-11-16

- The crates are members of the `code/rust` workspace and share its `Cargo.lock`; the separate engine workspace manifest and lock were removed. `version` and `license` are written in each crate manifest instead of inherited.
- Upstream integration tests (`[[test]]` targets and about 620 files under `tests/`) were deleted. `tests/` keeps only the fixtures and support files that library code reads with `include_bytes!`, `include_str!` or `#[path]`.
- Each crate's `[lib]` sets `test = false` and `doctest = false`, and auto-discovered examples and binaries are off: the upstream unit tests were never built by `code/rust` and several no longer compile. Run them upstream.
- Paths that walked up to the repository root were deepened by two levels; strings naming `vendor/engine/` now name `code/rust/src/engine/`.

## Provenance

The tree is a mixed snapshot of an upstream engine workspace.

- **Port, 2026-10-28.** Every crate was first copied from upstream commit `4c8143035817782907c1023b6ff95949843abcb2`.
- **Refresh, 2026-11-13.** Seven crates were brought forward to upstream commit `29db3b20124edcb6184355d1b7fbd83675939941`: `engine_certifiers`, `engine_homology`, `engine_lifts`, `engine_operad_theory`, `engine_policy`, `engine_state` and `engine_symbol_host_runtime`, with their test directories and the shared `jcs_subset.rs`. Each file was merged three ways: base upstream `e02d7077e20f62133f50b22227772783f787eef7` (a descendant of the port commit, from the port's day) with the port's renames applied, theirs upstream `29db3b20` with the same renames, ours this tree. A crate was kept only if `cargo check --workspace --lib` here and `cargo check --workspace --all-targets` in `code/rust` still passed after a clean rebuild.
- **Left at the port commit on purpose.** All other crates. `engine_kernel`, `engine_types`, `engine_functional`, `engine_solvers`, `engine_replay`, `engine_runtime`, `engine_prompt_evolution` and `engine_wdp` form one upstream chain (private `StackRational` fields, exact `engine_functional`) that the `code/rust` mub crate's float checks do not build against. `engine_contracts` upstream needs governance files outside the crate tree.

Each directory below names its upstream crate directory by the first 12 hex digits of the SHA-256 of its upstream path.

| Crate directory | Upstream crate |
| --- | --- |
| `constants` | `upstream:sha256:f289cda5fc5e` |
| `engine_category_theory` | `upstream:sha256:1246209de165` |
| `engine_certifiers` | `upstream:sha256:8de04daf813f` |
| `engine_combinatorics` | `upstream:sha256:2784b7434a4d` |
| `engine_contracts` | `upstream:sha256:d73c387ac13a` |
| `engine_finite_probability` | `upstream:sha256:b66ac5e4336d` |
| `engine_functional` | `upstream:sha256:ea33f5dc3230` |
| `engine_fusion_categories` | `upstream:sha256:fd211d10b5b2` |
| `engine_general_relativity` | `upstream:sha256:47a873b6e952` |
| `engine_holonomy` | `upstream:sha256:c2e1e74c132f` |
| `engine_homology` | `upstream:sha256:1fca423dacdb` |
| `engine_homotopy_type_theory` | `upstream:sha256:f4a594dc9ded` |
| `engine_kernel` | `upstream:sha256:7db13328d5ba` |
| `engine_lie_theory` | `upstream:sha256:d63ba5b81a64` |
| `engine_lifts` | `upstream:sha256:c41c460d9d60` |
| `engine_local_green_global_red_lggr` | `upstream:sha256:41ff14e6ea4f` |
| `engine_majorana` | `upstream:sha256:ec61e75305f3` |
| `engine_measurement` | `upstream:sha256:2c8c946a95f2` |
| `engine_number_theory` | `upstream:sha256:07fbae171e50` |
| `engine_operad_theory` | `upstream:sha256:b6f3d836aa6d` |
| `engine_pipelines` | `upstream:sha256:21bf937cc80b` |
| `engine_policy` | `upstream:sha256:4d349d31dc6a` |
| `engine_prompt_evolution` | `upstream:sha256:5a146f093cfb` |
| `engine_quantum_physics` | `upstream:sha256:0f215ffd5d44` |
| `engine_replay` | `upstream:sha256:1506e46e658c` |
| `engine_runtime` | `upstream:sha256:50f19d545841` |
| `engine_solvers` | `upstream:sha256:f32ef28a74bc` |
| `engine_state` | `upstream:sha256:5fb98272739b` |
| `engine_symbol_host_runtime` | `upstream:sha256:109aa0e4899c` |
| `engine_types` | `upstream:sha256:cb668ba60424` |
| `engine_wdp` | `upstream:sha256:3b389bc5656d` |
| `engine_wire_primitives` | `upstream:sha256:28c2492731fd` |
| `linear_algebra` | `upstream:sha256:60d055f3b030` |
The package in `engine_local_green_global_red_lggr` is named `engine_epk`.

## License

These crates keep their upstream license, the PolyForm Noncommercial License 1.0.0 ([`LICENSE`](LICENSE), SPDX `PolyForm-Noncommercial-1.0.0`). They are **not** covered by the repository's Apache-2.0 license. Noncommercial use is free; commercial use needs a separate licence from the copyright holder named in `LICENSE`.

## Local changes

The copies differ from upstream as follows. Items 1 to 3 are mechanical; item 4 changes behaviour.

1. **Names.** Crate names lost the upstream prefix and now start with `engine_` (`constants` and `linear_algebra` keep their names); four crates got descriptive names (`engine_runtime`, `engine_symbol_host_runtime`, `engine_wire_primitives`, `engine_prompt_evolution`). Directory names equal crate names.
2. **Paths.** Paths that pointed into the upstream repository now point into this tree: the contract corpus read by the `engine_contracts` build script (`engine_contracts/corpus`), its test fixtures (`engine_contracts/fixtures`) and the pinned PO-000 receipt (`engine_wire_primitives/receipts`). The `engine_state` custody records keep their upstream storage paths byte-exact; one helper (`storage_location` in `tests/engine_state/support/upstream_history.rs`) maps them to this tree.
3. **Naming clean-up.** Persona and product names in code and comments were replaced by neutral ones (for example coordinator, sealed residual, symbol host, wire, fold engine), and 11 files were renamed to match. Only names declared as types, functions, modules or constants were renamed; serialized enum variants, struct fields and string literals were left unchanged so that wire formats, schema ids and hashed fixtures stay byte-exact. Repository links and absolute paths naming private sources were replaced by hash markers.
4. **Semantic fixes made here (2026-11-13/14, PR #643 review), not upstream.**
   - `engine_homology::tree_cochain::spanning_tree` counts chords as edge occurrences, so a parallel copy of a tree edge is its own chord and `chords.len() == cycle_rank()`. Seven `multi` cases of the frozen Python goldens encoded the old behaviour; they are corrected and keep the Python answer as `python_expected`.
   - `engine_lifts::level_engine::ladder`: checked key count (refused above 2^20 keys instead of wrapping), `universe_size` returns a result, and `explore` refuses negative fuel, fuel above 1024 (fuel is the recursion depth) and more than 2^16 leaves.
   - `engine_symbol_host_runtime::driver::step_with_replay` refuses a replay with no or blank applied code and an all-zero receipt digest, and classifies an admitted defect-only descent as `D`; an accepted transition is never recorded as `M`.
   - `tests/engine_operad_theory/colour_catalog_pins.rs`: the catalog digest pin is re-pinned for the renamed `owner` paths.

## Building and testing

```
cd code/rust/src/engine
cargo build --workspace
cargo test --workspace --no-fail-fast
```

**Historical (2026-10-28 port, before the refresh).** Against the upstream workspace at the port commit (488 test binaries, run one by one):

| | passed | failed |
| --- | --- | --- |
| upstream | 8,626 | 24 |
| vendored here | 8,604 | 46 |

The same eight test targets fail to compile in both (they read upstream files outside the crates or use APIs that have since changed). The 22 extra failures are all repository self-audits that read the upstream repository layout or its contract corpus, which names the upstream crates: `engine_contracts` (`binding_audit`, `certificate_promotion_firewall`, `contract_projections`, `ddc_file_contract_gate`, `functional_boundary`, `governance_validator`, `math_contract_gate`, `rust_file_contract_gate`), `engine_certifiers` (`paper_claim_traceability`, `phi1_conformance`) and `engine_functional` (`dependency_boundary`). One timing test in `engine_solvers` (`bounded_l1_allocation`) failed once under parallel load and passes when rerun. No mathematical test changed outcome.

**Refreshed crates (2026-11-14).** `cargo test -p <crate>` for the seven refreshed crates. The remaining failures are the same kind of layout self-audit as above, not mathematical tests: `engine_symbol_host_runtime` `canonical_parity` (golden vectors outside the crate tree), `engine_certifiers` `mechanized_requires_an_existing_declaration` (looks for upstream Lean files), four `engine_state` `coda4_transition_coverage` tests (these three targets fail the same way at the port revision), and two `engine_operad_theory` `colour_catalog_pins` tests that read upstream pattern files absent here.
