# Exact Lie-theory crate and Anomalon tests

Omega can now run the tests for the imported `engine_lie_theory` crate directly. Its 19 library files match the pinned TFQM source blobs. Compared with Anomalon, the Rust source uses the imported crate names and updated origin comments. The package is a member of the Omega Rust workspace. Cargo discovers its unit tests and the 17 integration suites under `tests/`. The [workspace lockfile](../../../../code/rust/Cargo.lock) controls current builds. The [original package lockfile](../../../../code/rust/src/engine_lie_theory/Cargo.lock) preserves the dependency versions used for the standalone run recorded below. [Cargo manifest](../../../../code/rust/src/engine_lie_theory/Cargo.toml) · [Pinned TFQM crate](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/tree/be848a5c3858ec1babe9201464bfc3cb66a2413a/code/rust/src/engine/engine_lie_theory)

The integration suites are the complete set registered by the Anomalon crate at revision `f5c0b4c52e1c809aa97f8998efbc88df8fbebab2`. The source test-directory tree is `3f254718775623a50f54c883fddf686b6567bfb0`. The port changes crate qualifiers to the Omega names and normalizes line endings. The fixtures, expected values and test bodies otherwise preserve the upstream text. [Original test manifest](https://github.com/dbccpage/anomalon/blob/f5c0b4c52e1c809aa97f8998efbc88df8fbebab2/omega_engine/crates_rs/omega_lie_theory/Cargo.toml) · [Original suites](https://github.com/dbccpage/anomalon/tree/f5c0b4c52e1c809aa97f8998efbc88df8fbebab2/omega_engine/crates_rs/tests/omega_lie_theory)

## Reproduction

```text
cargo test --offline --locked --jobs 1 --manifest-path code/rust/src/engine_lie_theory/Cargo.toml -- --test-threads=1
```

The Windows run passed all 39 unit tests and all 180 integration tests, with zero ignored or filtered. The executed names matched the individual source declarations. Verification also compared the sources listed by Rust and the six local package manifests against the proposed tree. The existing quantum-physics integration package resolved the library with its own lockfile. The run used zero Lean builds.

| Integration suites | Cases |
| --- | ---: |
| Finite groups, finite groupoid algebras, finite path algebras and twisted abelian algebras | 49 |
| Rotations, rotation groups, SU(2) and SU(N) | 47 |
| Lorentz transformations, Lorentz boosts and boost composition | 35 |
| Cayley transforms, Clifford regressions and unitary-generator checks | 23 |
| Heisenberg groups, Lie algebras and Weyl intertwiners | 26 |

The tests check concrete constructions and refusals under each API's input terms. Examples include the rational spinor-norm lift test, polar decomposition of exact Lorentz matrices, a dimension-six Weyl intertwiner and rejection of a bracket violating the Jacobi identity. The scope of this replay is the Rust crate and the cases above.
