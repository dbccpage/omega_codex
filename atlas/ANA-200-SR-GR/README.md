# General relativity

Read the [integrated section](paper.md#two-ships-and-the-limits-of-reconstruction), the [Two Ships crosswalk](docs/two_ships/consolidation_crosswalk.md) and the [finite QM and computing replay](../010_theory_of_finite_quantum_mechanics/ALEPH_PHYSICS.md).

[**What a Repair Must Preserve**](paper.md) is the consolidated monograph by Jeremy H. Carroll. The [reading route](paper.md#a-reading-route-from-comparisons-to-geometry) starts with paired observations, follows finite repair and metric hinge transport to an action with fixed boundary, and ends with the [quantum construction question](paper.md#111-what-would-a-quantum-construction-have-to-preserve).

The [claim ledger](paper_claim_ledger.md#24-statement-level-alignment) links P01–P29 to their exact statements, formal counterparts, executable checks, and remaining gaps. The [source inventory](paper_claim_ledger.md#7-source-inventory-and-edition-fingerprints) preserves the 18 original inputs. The standalone edition adds [Hector’s Bucket 001](ideas/hectors_bucket_001_comparison_of_comparisons.md), [Carlo Rovelli’s paper](ideas/sources/partial_observables.pdf), and [source-level provenance](evidence/standalone_sources.json). [Venkatesa Chandrasekaran’s paper](algebraic_quantization_of_gravity_from_the_null_cone/3_paper.pdf) supplies the physical construction in [§9.3](paper.md#null-cone). The chapter follows the optical clock and quantum state preparation to the two-boundary overlap in v1 equation (5.71).

[PO-035, zero-container relational spacetime](ideas/po035_zero_container_relational_spacetime.md) records the ideas from [`090_zero_container_relational_spacetime_and_witness_holonomy`](090_zero_container_relational_spacetime_and_witness_holonomy/). The four master rows stay at `REQUIRES_CORRECTION` in [ledger §10](paper_claim_ledger.md#10-sourced-po-035-rows). R02-RELATIONAL-SPINE stays a formal specification. Finite repair results in the monograph remain on the supplied terms of [Definition 1](paper.md#p01). The zero-container posture stays in the note.

## Rust companion for the null-cone paper

The [Rust guide](rust/null_cone_replay/README.md) covers the original Omega Codex reconstruction, its 41 checks, and the new complex overlap calculation. The [input file](rust/null_cone_replay/fixtures/boundary_gluing.json) allows two independent descriptions of each filling. With the supplied data the overlap matrices differ by one hidden direction. The guide gives the one-coordinate change per filling that restores agreement.

To build a portable source archive with the Rust crate, its license, the Python reference and the pinned Lean audit, run the following from this folder.

```sh
python algebraic_quantization_of_gravity_from_the_null_cone/scripts/package_rust_replay.py null-cone-rust-companion.zip
```

## Replay from a checkout

Keep this paper in its repository checkout so Lake can find the shared Aleph package under `fm/lean`. Start with Python 3.12, a Rust toolchain with Cargo and a native linker, and Elan. From this directory, install the pinned Python dependencies, install Lean, and fetch the locked Cargo dependencies once.

```sh
python -m pip install -r requirements-replay.txt
elan toolchain install leanprover/lean4:v4.35.0
cargo fetch --locked --manifest-path rust/Cargo.toml
```

Then run the check. The verification itself works offline.

```sh
python scripts/verify_monograph.py
```

The command prints progress on standard error and a JSON receipt on standard output. It checks the source and statement links, elaborates the cited Lean declarations and reports their axioms, runs the original finite replay and selected Python tests, rebuilds the Regge fixture for comparison with Python, compares the null-cone Rust values with Python, and exercises both outcomes of the boundary experiment. A failed or skipped required check exits with an error. The recorded extraction run is `evidence/standalone_replay.json`. It includes all 41 cited Lean declarations and their axioms, 39 tests from the null-cone crate, the independent Python comparison of its 41 result rows, and both complex overlap matrices. The reproducible source archive is `evidence/null-cone-rust-companion.zip`. [Recorded results and source archive](evidence)

The closed 4D fixture tests finite geometry. The [open obligations](paper_claim_ledger.md#5-active-construction-obligations) identify what remains to connect metric transport, stationarity, spin lifts and boundary predictions to a classical or quantum theory of gravity.
