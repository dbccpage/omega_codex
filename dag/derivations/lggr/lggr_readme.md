# Local Green, Global Red

LGGR studies when passing local checks fails to establish a declared global property. This repository retains published research, Lean proofs, exact Rust derivation checks and historical evidence while mathematical recovery in Omega Codex proceeds.

The root Python application has been retired. [Retained mathematics and source disposition](dag/derivations/12_python_retirement/README.md) explain the Rust replacements and the remaining replay gaps.

## Research and evidence

- [Atlas](atlas/documentation/claims_and_dag/atlas.md) and [claim ledger](atlas/documentation/claims_and_dag/atlas_claim_ledger.md): claim scopes, proof status and evidence.
- [Derivation DAG](dag/derivation_dag.json): 662 source/claim records; these are not 662 independent theorems.
- [Published papers](atlas/archive/papers/README.md): preserved source editions, including their original companion code and receipts.
- [Archive review](dag/derivations/11_archive_papers/README.md), [Volume I correspondence](dag/derivations/11_archive_papers/volume_i/README.md), and [historical Omega recovery checkpoints](dag/derivations/11_archive_papers/omega_recovery/README.md).
- [Migration contract](dag/derivations/11_archive_papers/migration_contract.md): full destination recovery and preservation are required before published material can leave LGGR.
- [Original input](atlas/archive/source/research_response.txt).

## Execute the retained derivations

From the repository root, with the locked Rust dependencies available locally:

```console
cargo test --offline --locked --manifest-path code/rust/Cargo.toml
cargo run --offline --locked --manifest-path code/rust/Cargo.toml --bin lggr_derive
cargo run --offline --locked --manifest-path code/rust/Cargo.toml --bin practitioner
```

The [Rust crate](code/rust/README.md) checks finite supplied data using exact integer/rational arithmetic. It covers decoder/collision, evaluator defects, history and budget conditions, cochain certificates, chain retractions, finite minimax and contextual examples, and retained graph/geometry calculations. Computational agreement is not a general Lean theorem.

Build the root Lean package from `lean4/` with `lake build`. [CI](.github/workflows/derivations.yml) also checks the axiom census and theorem signatures against the DAG. No Lean proof scope is promoted by the Python retirement.

## Historical artifacts and replay limits

[Descent, history, cochain and transport fixtures](dag/derivations/01_descent/) and [recorded receipts](dag/derivations/08_recorded_receipts/README.md) retain their mathematical inputs and historical outputs. The archived papers and workflow evidence are unchanged. Paths, timestamps and run results inside original evidence remain historical.

Some preserved workflow runners depend on the retired Python package and require a separate checkout of [the pre-retirement revision](https://github.com/dbccpage/local_green_global_red_lggr/tree/c3d1ee80c5f902dfe55d0f20a9ea5190bdabf035) for historical replay. The grok swarm laboratory has its own preserved vendor copy. See the [consumer inventory and limitations](dag/derivations/12_python_retirement/README.md#preserved-workflow-dependencies). Current main does not provide the former Python CLI, live benchmark clients or streaming application APIs.

LGGR-O05 remains open: the full code-swarm mathematical/runtime replay is not replaced by selected Rust kernels. No current generalization, statistical claim or full Omega import follows from historical finite experiments.

The [test-retirement record](dag/derivations/07_host_and_evidence/test_retirement.md), [component-retirement record](dag/derivations/07_host_and_evidence/component_retirement.md), and [cleanup preservation audit](dag/derivations/07_host_and_evidence/cleanup_preservation.json) record earlier cleanup boundaries. Those records describe their own dated changes.

AuthorityEffect: None. License: [Apache 2.0](LICENSE).
