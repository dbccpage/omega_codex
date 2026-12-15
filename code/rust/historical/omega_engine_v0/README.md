# Omega Engine v0.0.0 Rust copies

Byte copies from
`_ow/omega_engine_archive-main/omega_engine_v0.0.0`.
SHA-256, size, and line count are in `MANIFEST.tsv`.
The archive originals are unchanged.

This directory is not a Cargo package and not a workspace member.
The files still import `super::` paths from the v0 crate.
Nothing here is declared from `engine_category_theory`.

The live Kan extension is still
`math/category_theory/limits_colimits/kan_extension.rs`.
That file stores labels on `KanExtension`.
The finite algorithm is `omega_core/src/catkit/kan_finite.rs`.
`left_kan` quotients a coend with union-find.
`right_kan` enumerates tuples.
A missing tuple index becomes 0.
These copies are not a check of the Kan universal property.

## Named files

- `omega_core/src/catkit/kan_finite.rs` (4 lift): `left_kan`, `right_kan`
- `omega_core/src/catkit/presheaf.rs` (4 lift): sieve closure, Heyting operations
- `omega_core/src/catkit/category_laws.rs` (4 lift): `validate_category`
- `omega_core/src/catkit/dsl_gen.rs` (4 lift): `FreeDsl::flat_map`
- `omega_core/src/catkit/fock_compress.rs` (4 lift): `QuotientDifferential::apply`
- `omega_core/src/catkit/zx.rs` (4 lift): `fuse_spiders`
- `omega_core/src/catkit/session.rs` (4 lift): `HasDual`
- `omega_core/src/catkit/gauge_operad.rs` (4 lift): `gauge_is_valid`
- `omega_core/src/engines/spectral_sequence.rs` (4 lift): `build_d0_and_run`
- `omega_core/src/ascent/orbit_reduction.rs` (5 keep): `compute_orbit_reduction`

## Types copied with them

These three files are the local types the named files import.

- `omega_core/src/catkit/category.rs` (3 history): `FiniteCategory`, `Obj`, `Mor`
- `omega_core/src/catkit/heyting.rs` (4 lift): `HeytingAlgebra` for `presheaf.rs`
- `omega_core/src/catkit/grassmann.rs` (4 lift): `Parity`

`Parity` is the import used by `fock_compress.rs` and `gauge_operad.rs`.

## Left in the archive

`ascent/mod.rs` defines `FspProblem`, which `orbit_reduction.rs` imports.
That module is the Meta-11 through Meta-20 stack.
It is not part of this copy.

`catkit/derived_verdict.rs` defines `SpectralSnapshot`.
`spectral_sequence.rs` also imports `pyo3`.

`engines/zx_calculus.rs` is a different file from `catkit/zx.rs`.

`habit_crystallizer.rs` stays in the archive.
It counts repeated pairs and emits `ReadyToHarden`.
It does not register an operation.

## Fences that still apply

- `kan_finite.rs`: a missing tuple index becomes 0.
- `presheaf.rs`: the naturality check returns true.
  Heyting top and bottom are unreachable.
- `fock_compress.rs`: magnitudes are floats.
- `zx.rs`: the magic-state step zeroes a phase and deletes a node
  without reconnecting its neighbors.
- `gauge_operad.rs`: the U(1) descent obstruction is a sum of windings,
  not a cohomology class.
- `spectral_sequence.rs`: page 1 deletes image labels.
  Higher differentials are zero.
- `orbit_reduction.rs`: a missing edge image becomes index 0.
  `beta_1` above 63 yields a zero action.
  The large-group branch is not Burnside.

Ratings are the file inventory's reading judgments.
They are not certificates.
