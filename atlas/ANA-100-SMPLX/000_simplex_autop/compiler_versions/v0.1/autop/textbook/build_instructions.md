--- yaml
title: build_instructions
file_name: build_instructions.md
file_location: ~/anomalon_kernel/omega_core/docs/
status: Goo
invariance_level: Tier 8
logic_system: Unclassified
substrate: Markdown
content_hash: d491d7e3a152d5ed16702d19e61aeddddade838c2fab9204254e2e119b837f1a
version: 1
---
# omega_core Build Instructions

## Build Variants

omega_core supports three build configurations for different development stages.

### 1. Development Check (fastest iteration)

```bash
cd anomalon_kernel/omega_core
PYO3_USE_ABI3_FORWARD_COMPATIBILITY=1 cargo check
```

Compiles without codegen. Use this for rapid syntax/type checking during development.
Does NOT compile lambda engine tiers (they are behind the `lambdas` feature flag).

### 2. Test Build (full test suite)

```bash
cd anomalon_kernel/omega_core
PYO3_USE_ABI3_FORWARD_COMPATIBILITY=1 cargo test
```

Runs the default test suite (~2700 tests). Lambda tiers are excluded unless
the `lambdas` feature is enabled:

```bash
PYO3_USE_ABI3_FORWARD_COMPATIBILITY=1 cargo test --features lambdas
```

### 3. Python Binding (release build)

```bash
cd anomalon_kernel/omega_core
PYO3_USE_ABI3_FORWARD_COMPATIBILITY=1 cargo build --release --features extension-module
```

Produces `anomalon_core.so` (Linux/macOS) or `anomalon_core.pyd` (Windows) in
`target/release/`. The `extension-module` feature activates PyO3's shared library
mode, which is required for `import anomalon_core` from Python.

## Feature Flags

| Feature | Default | Purpose |
|---------|---------|---------|
| `extension-module` | off | Enables PyO3 shared library output (`cdylib`). Required for Python import. |
| `lambdas` | off | Compiles tier_0_lambdas, tier_2_lambdas, tier_3_lambdas, tier_5_lambdas modules. These are domain lambda stubs and add significant compilation time. |
| `sql` | off | Enables `sqlx` dependency for direct PostgreSQL/SQLite access from Rust. |

## Python Version Compatibility

| Python Version | Status | Notes |
|----------------|--------|-------|
| 3.11 | Supported | CI-tested, fully compatible |
| 3.12 | Supported | CI-tested, fully compatible |
| 3.13 | Supported | Maximum version natively supported by PyO3 0.25 |
| 3.14+ | Compatible | Requires `PYO3_USE_ABI3_FORWARD_COMPATIBILITY=1` env var |

### Python 3.14+ Workaround

PyO3 0.25 officially supports up to Python 3.13. For Python 3.14 and later,
set the ABI3 forward compatibility flag before any cargo command:

```bash
export PYO3_USE_ABI3_FORWARD_COMPATIBILITY=1
```

Or prefix each command:

```bash
PYO3_USE_ABI3_FORWARD_COMPATIBILITY=1 cargo build --release --features extension-module
```

This flag tells PyO3 to use the stable ABI (abi3), which provides forward
compatibility across Python minor versions without recompilation.

## Crate Output Types

omega_core produces two library types (configured in Cargo.toml):

- `cdylib` -- Shared library for Python (via PyO3). Only active when `extension-module` is enabled.
- `rlib` -- Static Rust library for use by other Rust crates and binaries.

Additionally, four binaries are defined:

| Binary | Entry Point | Purpose |
|--------|-------------|---------|
| `governance_checker` | `src/governance_checker/main.rs` | Sovereign header validation |
| `run_reactor` | `src/bin/run_reactor.rs` | Reactor engine CLI |
| `run_conformal` | `src/bin/run_conformal.rs` | Conformal field theory CLI |
| `run_codegen` | `src/bin/run_codegen.rs` | Code generation engine CLI |

## Dependencies

Key runtime dependencies:

| Crate | Version | Purpose |
|-------|---------|---------|
| `pyo3` | 0.25 | Python FFI bridge |
| `serde` + `serde_json` | 1.0 | JSON serialization at FFI boundary |
| `nalgebra` | 0.33 | Linear algebra (density matrices) |
| `rayon` | 1.10 | Parallel iteration |
| `rand` | 0.10 | Random number generation |
| `thiserror` | 2 | Domain error types |
| `blake3` | 1.8 | Content hashing |

Dev-only dependencies:

| Crate | Version | Purpose |
|-------|---------|---------|
| `proptest` | 1.10 | Property-based testing |

## Troubleshooting

### Windows: Build Lock Contention

If `cargo check` hangs with "Blocking waiting for file lock on build directory":

```powershell
Get-Process -Name "cargo","rustc","rust-analyzer" -ErrorAction SilentlyContinue | Stop-Process -Force
Remove-Item -Path "target\.cargo-lock" -Force -ErrorAction SilentlyContinue
cargo check
```

### rand 0.10 API Change

In rand 0.10+, use `rand::RngExt` (not `rand::Rng`) for the `random()` method:

```rust
use rand::RngExt;
let val: f64 = rng.random();
```
