# Rust checks

Package `mark_witness_checks`. No dependencies and no floating point.

The library names the finite relations. The tests in `tests/finite_claims.rs` recompute the same carriers and assignments. A pass is "checked on that scope": `Fin 2`, four poles, and the 64 Boolean assignments of the propositional skeleton.

From the repository root:

```powershell
cargo test --offline --manifest-path dag/derivations/integration/mark_i_mark_ii_witness/code/Cargo.toml
```

This package is not a member of `code/rust`. It does not discharge a DAG node.
