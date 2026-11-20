# Finite fermion-sign checks

This crate runs the TFQM fermion-sign checks against the original Rust sources and the two exact scaling fixtures. Run the following from the Omega repository root in PowerShell.

```powershell
$env:TFQM_GOVERNANCE = 'enforce'
cargo test --offline --locked -j 1 --manifest-path code/rust/src/fsp/Cargo.toml -- --test-threads=1
```

| Suite | Tests | Scope |
|---|---:|---|
| Library | 22 | Fock signs, rational determinants, scaling fixtures, normal forms and the crate invariants |
| Euler paths | 2 | Six unpairable negative paths on the free triangle and 32 negative paths with equal-weight partners on the four-site ring |
| Hinge lineon | 13 | Ordering and collision constraints, exact matrix and quaternion algebra, and counterexamples on the supplied fixtures |
| Jordan–Wigner | 1 | Hop parity on all 64 occupation masks and all ordered mode pairs of the six-mode fixture |

The hinge tests concern the specified lineon models. Deriving a fermionic path expansion for the hinge remains a separate obligation. The finite path counts also leave the general sampling complexity open. [TFQM paper and claim ledger](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/tree/be848a5c3858ec1babe9201464bfc3cb66a2413a/atlas/archive/fermion_sign_on_finite_graphs)

## Source and build

The source pin is `be848a5c3858ec1babe9201464bfc3cb66a2413a`. The library, package tests, fixtures, build hook and Rust source companions retain their TFQM bytes and paths. The build hook uses Omega's existing copy of the TFQM governance crate and policy. The Cargo manifest adds a package-local workspace and registers the two integration suites. The original manifest and its historical assessment are in the earlier source import. [TFQM crate](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/tree/be848a5c3858ec1babe9201464bfc3cb66a2413a/code/rust/src/fsp) · [Imported manifest and assessment](../tfqm_import/fsp/) · [Build policy](../../../../governance/README.md)

The Euler-path and hinge tests came from TFQM's top-level `code/rust/tests`. Their sources and companion records retain their bytes under Omega's `code/rust/tests/tfqm_fsp`. Their historical assessments refer to the TFQM paths. The package build hook scans files under the package directory. For these two external test targets the migration verified each source digest against its original companion and ran the tests through Cargo. [Euler-path test](../../tests/tfqm_fsp/fsp_euler_paths.rs) · [Hinge test](../../tests/tfqm_fsp/foliated_fracton_lineon_test.rs)
