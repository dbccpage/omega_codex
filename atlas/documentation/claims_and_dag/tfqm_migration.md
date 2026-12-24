# TFQM migration

The [complete Atlas and DAG landing](../../../dag/derivations/integration/tfqm/atlas_landing/README.md) accounts for all 5,372 source entries, the integrated Atlas texts and the TFQM section of the canonical graph.

The integrated [TFQM Atlas](atlas.md#tfqm-edition) and [claim ledger](atlas_claim_ledger.md#tfqm-edition) index the original 36 stages and retain the route and claim registers. The archive copies under `archive/tfqm/` are removed.

Omega Codex is the intended home for the Rust derivations and formal proofs.
Anomalon owns the Omega Engine runtime and the applications that consume it.

- [Everett measurement and printable classroom sheets](../../../dag/derivations/integration/tfqm/everett_measurement_archive.md) connects the papers to the finite dephasing, record-reversal and conjugate-weight checks.
- The CHSH comparison connects three norm geometries to the original Lean module and the enforced Rust replay. [Bounds, witnesses and evidence](../../../dag/derivations/integration/tfqm/chsh_norm_geometry.md)
- [Finite carriers, Born readout and dynamics](../../../dag/derivations/integration/tfqm/readout_and_dynamics_archive.md) collects the two papers, their 175 cited records and the exact Rust controls.
- [The fermion sign on finite graphs](../../../dag/derivations/integration/tfqm/fermion_sign_archive.md) archives the seven-file TFQM paper and its 26-check Rust replay.

- [Stage 08 records and routes](../../../dag/derivations/integration/tfqm/l1_to_l2_records.md) preserves the L1-to-L2 registry and replays a population report that loses the update.
- [Conditional finite Hilbert lift](../../../dag/derivations/integration/tfqm/conditional_hilbert_lift.md) connects TFQ-0006 to the seven extra terms and the finite Gaussian matrix checks.
- [Finite Hilbert records](../../../dag/derivations/integration/tfqm/finite_hilbert.md) preserves 15 registry records and replays the finite operator and density examples in Rust.
- [Stage 03 finite obstruction](../../../dag/derivations/integration/tfqm/stage_03_finite_obstruction.md)
  carries the two-complex signature, the two-mark receipt witness, and the
  projection-fiber proofs. The crosswalk accounts for the source and destination
  statements of all nine shared Stage 03 identifiers.
- [Tensor composition](../../../dag/derivations/integration/tfqm/tensor_composition.md)
  carries the Rust witness crate and reconstructs the controlled shift on
  finite indices in Lean.
- [Computation, complexity and quantum circuits](../../../dag/derivations/integration/tfqm/computation.md) follows the C1–C8 rewriting chain, its finite Rust census and the open complexity and circuit questions.
- [Authorization proofs](../../../dag/derivations/integration/tfqm/authorization_formal.md) include the concrete computable halting obstruction and its Omega comparison on report, quotient and reduction terms.
- [Graph variety](../../../dag/derivations/integration/tfqm/variety_graph.md) brings
  over the labelled-graph census and registers the small-graph proofs in
  DER-15100. The Lean port checks that TFQM and DER-332 use equivalent
  marked-neighbourhood isomorphism predicates.
- [MUB fixture custody and Rust quality tools](../dag/derivations/integration/tfqm/mub_fixture_register.md) verifies 20 historical receipts and runs the original Rust source-metrics package.
- [TFQM Rust library and command-line programs](../../../dag/derivations/integration/tfqm/rust_entrypoints.md) restores the aggregate package and its original root test suites.
- [Q01–Q65 question and proof atlas](../../../dag/derivations/integration/tfqm/question_atlas.md) connects the original questions to their exact Rust, Lean and manuscript sources.
- [Exact Lie-theory crate](../../../dag/derivations/integration/tfqm/engine_lie_theory.md) runs the native unit tests and all 17 Anomalon integration suites.
- [Stage 07 L1 emergence](../dag/derivations/integration/tfqm/l1_emergence.md) maps the two-coordinate gauge and replica results to their proofs, historical receipts and Rust checks.
- [Stage 05 demand, tags and recovery](../../../dag/derivations/integration/tfqm/stage_05_demand_and_recovery.md) connects TFQ-0333 through TFQ-0335 to the existing Paper 001 proofs.
- [Classical-action waves](../../../dag/derivations/integration/tfqm/classical_action_wave.md)
  brings over the exact Laurent-polynomial engine and registers its accompanying
  Lean finite branch-sum identities in DER-15101.
- [Ravera dressing field](../../../dag/derivations/integration/tfqm/ravera_dfm_tree.md)
  brings over the exact Rust dossier and registers the rooted rational
  matrix triangle proof in DER-15102.
- [Authorization replay](../../../dag/derivations/integration/tfqm/authorization_replay.md) checks the four-configuration packet, its open terminal and the four unselected carrier candidates.
- [Majorana parity and pairing](../dag/derivations/28_majorana/README.md) connects 46 Stage 28 records to the paper, proof sources and historical replays.
- [Noisy computation and repair](../dag/derivations/integration/tfqm/computation_viability.md) connects the 14 viability records to their historical proof evidence and executable Rust examples.
- [Finite fermion-sign checks](../../../code/rust/sciences/physics/quantum_physics/fermion_sign_problem/README.md) cover the FSP library and its Euler-path, hinge and Jordan–Wigner tests.

## Source inventory

The November 20 inventory pins TFQM at `be848a5c3858ec1babe9201464bfc3cb66a2413a`.
The following refresh uses Omega `c9665e6c62639af8194830772e49c2aa2526c7df`,
before adding the two-complex proof. Each row counts source paths. The last
column counts source paths absent at that location in Omega whose blob exists
elsewhere in the destination. A byte match alone gives no claim correspondence.

| Source tree | Tracked paths | Same path and bytes | Same path, different bytes | Matching bytes elsewhere with no same path |
|---|---:|---:|---:|---:|
| Atlas | 1,025 | 0 | 3 | 29 |
| DAG | 4,347 | 24 | 49 | 134 |
| Lean | 3,110 | 0 | 3 | 4 |
| Rust | 5,657 | 12 | 9 | 8 |

All 188 previously recorded file transfers still match their source and
destination blobs. The 163 Genesis records use their historical source pin
`f80d98a5`. The 21 scoped transfers and four classical-action archive
documents also match TFQM at `be848a5c`. For the remaining slices, start
with the nine Stage 03 claims above, compare the authorization obligations
before their consumers, then take Rust and Lean together where they check
the same statement. Review the 1,020 archive paths with their referrers
before relocating each collection. Identify Anomalon dependencies per crate
from manifests, features, build scripts and actual callers.

### Earlier comparison

TFQM is pinned at [`f80d98a507de34edfb3e77527ffd59ffc73ae73b`](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/tree/f80d98a507de34edfb3e77527ffd59ffc73ae73b).
The comparison uses Omega Codex baseline `daa9cec2eb58801d859bf38ee8b737960dd1c066`.
Counts are tracked Git blobs in the four requested directories. Shared paths
use Windows case-insensitive matching. Each of the 49 shared paths has different bytes.

| TFQM path | Source tree | Tracked files | Shared paths | First slice |
| --- | --- | ---: | ---: | --- |
| `atlas` | `5680c3b33d3d7ef5880ae4d0b76caaf868e4c132` | 1,032 | 3 | Crosswalk from the source tensor-composition Atlas and ledger entries |
| `code/rust` | `998f891c85b8bb99c807f865ad202630b0b1881c` | 5,657 | 6 | `tfqm_tensor_composition` library and retained test suite |
| `lean4` | `d2e4181866fd91606ba94e55da1aae02786d05f2` | 3,110 | 1 | Core reconstruction of the controlled shift on basis indices |
| `dag` | `4fe61da5ba1df962cb73a97b77f0dc747d015b61` | 4,504 | 39 | Tensor source crosswalk attached to existing Codex nodes |

TFQM has 1,026 DAG nodes and the Codex baseline has 3,566. Nine IDs occur
in both graphs: `TFQ-0003` and `TFQ-0319` through `TFQ-0326`. ID matching
finds literal overlaps. The tensor slice also demonstrates overlap under
different IDs, so compare the statement, terms, layer, and supporting artifacts
before deciding whether two records can share evidence.

## Build and ownership boundaries

- **TFQM Rust.** Move crates with their tests and trace any build hooks, fixture
  paths and sibling dependencies before adapting them. The first crate uses
  only three numeric dependencies already in the Codex lockfile. Larger TFQM
  crates can depend on the TFQM engine tree and governance policies.
- **TFQM Lean.** TFQM uses Lean 4.35.0 and Mathlib. The Codex uses Lean 4.33.0
  and core libraries. Keep the source statements and receipts together when
  evaluating a port. A proof of a restricted statement has its own scope and
  dependency record.
- **Atlas and DAG.** Preserve source statuses and IDs at the pinned revision.
  Use the destination links to record how each result is carried locally.
  Check fixtures, cross-references and consumers before any source retirement.
- **Anomalon.** The reviewed source pin is
  [`df5dacccb5290cf636686ef58484dcc72fbd69d1`](https://github.com/dbccpage/anomalon/tree/df5dacccb5290cf636686ef58484dcc72fbd69d1).
  `omega_quantum_physics` already contains composition, tomography, and MUB
  code that uses Engine types. Its consumer surface needs an API comparison
  before a dependency switch. The Lean retirement map records earlier transfers
  from Anomalon to TFQM, including native-history modules, and is a source for
  checking ownership before importing overlapping Lean files.
  [Engine quantum crate](https://github.com/dbccpage/anomalon/tree/df5dacccb5290cf636686ef58484dcc72fbd69d1/omega_engine/crates_rs/omega_quantum_physics/src)
  · [Lean retirement map](https://github.com/dbccpage/anomalon/blob/df5dacccb5290cf636686ef58484dcc72fbd69d1/lean4/retired_to_home_repos.json)

## Workspace verification

Registering the three workspace crates changes the Cargo manifest used by the
kernel and firmware checks. The four kernel suites passed all 11 tests in both
debug and release. The S3 and S4 replays retained the same theorem and axiom
records. The Arm firmware was rebuilt and its UF2 fingerprint checked offline.
[Kernel receipt](../../../dag/derivations/integration/verification/rust_kernels_verification.json) · [S3, S4 and firmware receipts](../../../dag/derivations/integration/omega_products_2026-11-13/s4/review/tfqm_migration/)
