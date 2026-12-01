# Rust math crates

The seven crates here are members of the [Rust workspace](../Cargo.toml). For example, run `cargo test --offline --locked -p engine_sheaf_theory --lib` from `code/rust` to test the sheaf library.

| Subject | Cargo package |
| --- | --- |
| [Finite probability](finite_probability/) | `engine_finite_probability` |
| [Homology](homology/) | `engine_homology` |
| [Homotopy type theory](homotopy_type_theory/) | `engine_homotopy_type_theory` |
| [Lie theory](lie_theory/) | `engine_lie_theory` |
| [Linear algebra](linear_algebra/) | `linear_algebra` |
| [Operad theory](operad_theory/) | `engine_operad_theory` |
| [Sheaf theory](sheaf_theory/) | `engine_sheaf_theory` |

Each directory includes the applications, bridges, fixtures and tests shipped by its package. For ownership of individual operations and recorded duplication, consult the [math ownership ledger](../../../governance/rust/math_ownership/README.md) at the revision cited by the relevant record.

[Number theory](../number_theory/) and [higher category theory](../higher_category_theory/) also provide mathematical code. The [Zed solver adapter](../solvers/zed/) lives with the solver that consumes it.
