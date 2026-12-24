# TFQM Ravera dressing-field import

Source revision `f80d98a507de34edfb3e77527ffd59ffc73ae73b`.
The [TFQM Atlas row](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/f80d98a507de34edfb3e77527ffd59ffc73ae73b/atlas/atlas.md#L2493)
links [TFQ-1100](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/f80d98a507de34edfb3e77527ffd59ffc73ae73b/dag/derivations/24_dressing_field/tfq_1100_dfm_tree_chord_coordinates.md)
to the matrix witness in `fm/lean/Sciences/Physics/Quantum/Gauge/RaveraDfmFiniteToContinuum.lean`.
The source Lean blob is `4d711dfd1fae8ce2288c2543351e17800b6d2e4b`.

## Lean terms and result

[`RaveraDfmTree`](../../../../fm/lean/Math/LinearAlgebra/RaveraDfmTree.lean) treats one triangle
with tree edges 01 and 12, chord 02, and its root gauge fixed to the identity.
It uses rational 2-by-2 link and gauge matrices. The two tree links and the two
non-root gauge matrices each come with a supplied right inverse. Tree dressing
sends both gauged tree links to the identity and leaves the chord equal to
`U02 * (U12_inv * U01_inv)`. The order of the factors is part of the result.

The port retains the source factorization calculation. It uses the Codex's
constructive rational quotient `FiniteHermitianization.Q` for the entries
because the pinned Lean toolchain's standard `Rat` algebra lemmas use
`Classical.choice`. Coordinate expansion proves the two matrix algebra lemmas
using the Codex rational laws.
DER-15102 registers the three theorems and their
[source-bound receipt](evidence/ravera_dfm_tree_verification.json).
Lean 4.33.0 replayed all three with dependencies limited to
`propext` and `Quot.sound`. TFQ-0617 provides the rational arithmetic laws.
The general coordinate bijection for arbitrary graphs and groups is outside
this slice.

DER-64 supplies a separate result on marked gauge transport over rooted
spanning trees and integral cycle gains. The triangle proof uses matrix
multiplication and its supplied inverses. Both developments have independent
evidence and consumers.

## Rust replay and custody

The [TFQM crate](../../../../code/rust/sciences/physics/quantum_physics/field_theory/dressing_field_method/Cargo.toml) contains the
original library, executable and integration tests. Its standalone Cargo
workspace gives the original JSON insertion order its own feature and lockfile.
The source governance hook and score sidecars stay in TFQM.

| Preserved file | TFQM Git blob |
| --- | --- |
| [Library](../../../../code/rust/sciences/physics/quantum_physics/field_theory/dressing_field_method/lib.rs) | `8da99076ccfdb7c28498a6d51de8a06e10f9ff2a` |
| [Executable entry point](../../../../code/rust/sciences/physics/quantum_physics/field_theory/dressing_field_method/main.rs) | `412fe895c6087249731b00695208aa61eb28da7b` |
| [Tests](../../../../code/rust/tests/tfqm/ravera_dfm/dossier.rs) | `2023b113ff50eaf0c1ef2aa8377df6e0fa9c4d8d` |
| [Dossier fixture](../../evidence/ravera_dfm/dossier.json) | `9fb050e493376f13db331846ac5a9d2de21d111e` |

The original Rust tests replay the nine finite dossier calculations. The
`SU(3)` case compares dressed cotree holonomies under a supplied gauge change
on the diamond graph, using exact inputs. This is executable evidence on that
graph. The Lean result concerns the separately specified rational triangle.
All seven retained tests pass with the standalone lockfile. The executable
emits the same bytes as the pinned dossier fixture.

TFQM's Lake configuration still lists the full source module. Anomalon at
`a2d11a64453d27c19afc604aa11b6cd1c3484f9c` declares and publicly re-exports
its overlapping `ravera_dfm_finite_to_continuum` module from
`omega_quantum_physics::quantum_import_finite_maps`. The engine module has its
own matrix types and tests and remains on the engine's public API.
The three report entry points are exercised by the module's tests, as checked
in the engine tree at `03fe5a67c5357ff6728833a317b72cd4ace8bcf9`.
[Engine source](https://github.com/dbccpage/anomalon/blob/a2d11a64453d27c19afc604aa11b6cd1c3484f9c/omega_engine/crates_rs/omega_quantum_physics/src/quantum_import_finite_maps/ravera_dfm_finite_to_continuum.rs)

## Replay

```powershell
cargo test --offline --locked --manifest-path code/rust/sciences/physics/quantum_physics/field_theory/dressing_field_method/Cargo.toml
cargo run --offline --locked --manifest-path code/rust/sciences/physics/quantum_physics/field_theory/dressing_field_method/Cargo.toml --bin ravera_dfm
cargo run --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g02 --bin check_primitive_difference -- --module RaveraDfmTree --verify-receipt
```
