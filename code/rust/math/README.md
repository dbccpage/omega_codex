# Rust math crates

The crates listed here are members of the [Rust workspace](../Cargo.toml). For example, run `cargo test --offline --locked -p engine_sheaf_theory --lib` from `code/rust` to test the sheaf library.

| Subject | Cargo package |
| --- | --- |
| [Algebraic fields](algebraic_fields/) | `algebraic_fields` |
| [Category theory](category_theory/) | `engine_category_theory` |
| [Combinatorics](combinatorics/) | `engine_combinatorics` |
| [Finite probability](finite_probability/) | `engine_finite_probability` |
| [Fusion categories](fusion_categories/) | `engine_fusion_categories` |
| [Higher category theory](higher_category_theory/) | `engine_higher_category_theory` |
| [Holonomy](holonomy/) | `engine_holonomy` |
| [Homology](homology/) | `engine_homology` |
| [Homotopy type theory](homotopy_type_theory/) | `engine_homotopy_type_theory` |
| [Lie theory](lie_theory/) | `engine_lie_theory` |
| [Linear algebra](linear_algebra/) | `linear_algebra` |
| [Mutually unbiased bases](mub/) | `omega_mub_math` |
| [Number theory](number_theory/) | `engine_number_theory` |
| [Operad theory](operad_theory/) | `engine_operad_theory` |
| [Sheaf theory](sheaf_theory/) | `engine_sheaf_theory` |

Each directory includes the applications, bridges, fixtures and tests shipped by its package. For ownership of individual operations and recorded duplication, consult the [math ownership ledger](../../../governance/rust/math_ownership/README.md) at the revision cited by the relevant record.

[Information theory](information_theory/) contains the information, succession, and other spine modules of `omega_codex_kernels`. Import them through `omega_codex_kernels::information_theory` or the existing `omega_codex_kernels::spine` alias. The [Zed solver adapter](../solvers/zed/) lives with the solver that consumes it.
