# FermionicLean

Erickson Tjoa, *FermionicLean*, Apache-2.0, <https://github.com/etjoa002/FermionicLean>. Copyright 2026 Erickson Tjoa. He is not a coauthor of the Majorana paper.

`FermionicLean/` and `FermionicLean.lean` are an unmodified copy of those paths from `_ow/FermionicLean-main`. `LICENSE`, `NOTICE`, `lean-toolchain`, and `lake-manifest.json` travel with that copy. This `lakefile.toml` builds the library only. On 15 December 2026 the `_ow/FermionicLean-main` snapshot, including `verify/` and `checks/`, was removed.

This package is not a root of `MajoranaPaper`. `MajoranaPaper` stays Lean 4.33.0 with no Mathlib. This package is `leanprover/lean4:v4.35.0-rc3` and Mathlib `c55e6e786f49471c72fbddbec5415808896aec1e`.

The lecture notes were condensed into the series [Covariance matrices](../../docs/01_covariance_matrices.md), [Fock space and Gaussian states](../../docs/02_fock_gaussian_states.md), and [Finite diagnostics](../../docs/03_finite_diagnostics.md).

From this directory:

```powershell
lake build FermionicLean
```

The build that exited 0 was run from `_ow/FermionicLean-main` on these sources. This copy was not rebuilt when it was placed here.
