# Finite carriers, Born readout and dynamics

The two author-review papers and their companions come from [TFQM revision be848a5](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/tree/be848a5c3858ec1babe9201464bfc3cb66a2413a). The paper texts are byte-identical to the source. The companions now link individual claims to a [local record index](readout_and_dynamics_records.md). The [migration manifest](readout_and_dynamics_sources.json) records both versions of each companion and the destinations of its original links.

| Paper | Companion | Checked source coverage |
| --- | --- | --- |
| [Finite carriers to Born readout](../../../../atlas/archive/finite_carriers_to_born/finite_carriers_to_born.md) | [Readout references and controls](../../../../atlas/archive/finite_carriers_to_born/references.md) | All 105 nodes of L1 emergence, L1 to L2, finite QM core and finite Hilbert |
| [Finite dynamics and action](../../../../atlas/archive/finite_dynamics_and_action/finite_dynamics_and_action.md) | [Dynamics references and controls](../../../../atlas/archive/finite_dynamics_and_action/references.md) | All 70 nodes of finite QM dynamics and the continuum interface, cited across 71 table rows |

Each table row matches its source node and status. The dynamics companion's 70 historical node-page paths are absent at the migration pin. Each now opens the matching identifier, statement and bottleneck in the local index. Its statuses also match the earlier source revision named by its author. The source labels include open questions about the finite-to-continuum passage and the selection of a quadratic readout.

## Born controls

The archived Rust checker reads the two lists of Gaussian vectors from the pinned Lean source as data. It checks orthogonality, identifies proportional rays, counts frames and searches for a zero-or-one assignment with exactly one selected ray per frame. It found 49 box rays, 50 completion rays and 108 frames. The 26 distinct frames inside the box admit an assignment. The full list does not.

The remaining controls separate quadratic and quartic readouts at (1, 2), exhibit a normalized valuation with an irrational value, check the feasibility condition on an optimality certificate, and separate identity from conjugation on an imaginary coordinate. Run from the repository root with the [companion commands](../../../../atlas/archive/finite_carriers_to_born/references.md#review-controls).

The [Lean project](../../../../lean4/tfqm_born_readout/lakefile.toml) includes the model and all 15 local imports under the pinned TFQM toolchain and Mathlib revision. All 16 files match the archived replay's before-and-after input hashes and the audit specification. The audit names 398 declarations in the model. For example, `ksFramesList_valid` says that every listed triple is a frame. Its recorded axioms are `propext`, `Classical.choice` and `Quot.sound`. The migration ran the finite Rust checker and verified the archived compiler output. It ran zero Lean builds. [Historical replay](../../evidence/lean_receipts/gleason_lean_audit_replay_2026_11_17b/replay.json)

## Dynamics controls

The Rust replay uses Omega's exact rational-complex matrix kernel. For the paper's non-skew generator with square minus identity, the Cayley and Euler images of the first basis vector have squared norms 2 and 5. For each of the two skew generators, the Cayley matrix is orthogonal at all three sampled times. The two scalar-history examples give decoherence trace and total pairs of (1/2, 1) and (1, 49/25). All three Rust tests and the original exact rational reference calculation passed.

```text
cargo test --offline --locked --jobs 1 --manifest-path code/rust/tests/tfqm_dynamics_review/Cargo.toml
```
