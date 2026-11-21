# `code/rust`: LGGR derivation kernels

**AuthorityEffect: None.**

Exact integer and rational kernels that re-derive every `TESTED_RUST` claim in the
[claim ledger](../../../../atlas/atlas_claim_ledger.md) and check the
[derivation DAG](../../../../dag/derivations/lggr/derivation_dag.json). The derivation path depends only on
this crate and the Lean package in `lean4/`. It does not call or import the Python `lggr` app,
which has been retired. See [source disposition and replay gaps](../../../../dag/derivations/lggr/12_python_retirement/README.md).

```console
cd code/rust
cargo test -p lggr_derivations   # claims, examples, receipts, event chains, boundary regressions, DAG integrity
cargo run -p lggr_derivations --bin lggr_derive      # re-derive the verdict of every layer fixture under dag/derivations/
```

| Module | Re-derives (Python origin, not imported) |
|---|---|
| `descent` | decoder-or-collision, evaluator defect (`lggr/descent.py`) |
| `history` | telescoping, endpoint vs every-prefix, witness audit (`lggr/witnesses.py`) |
| `linear` | weighted-l1 certificates and cochain classes using exact `linear_algebra` solves (`lggr/linear.py`) |
| `transport` | commuting squares and chain retractions (`lggr/transport.py`) |
| `streaming` | online fiber, prefix and cycle-closure monitors (`lggr/streaming.py`; practitioner fixtures in `src/practitioner.rs`) |
| `minimax` | observer-fiber floor |
| `bell` | CHSH, odd cycles, Mermin–Peres by exhaustive enumeration |
| [evaluation](evaluation/lib.rs) | Named directed graphs from homology, matrix transport from holonomy, and path-kernel diagnostics |
| [recovery](recovery/mod.rs) | Batch 01 finite witnesses, shared with `omega_codex_kernels::lggr_recovery` |
| `selectors` | host elimination rule (`atlas/retired_code/operations_swarm/selectors.py`) |
| `chain`, `canon` | canonical JSON, SHA-256 and hash-chained event logs (`atlas/retired_code/operations_swarm/hashing.py`) |

| Test file | Checks |
|---|---|
| `tests/derivations.rs` | one test per claim (`cNN_*`, cited by name in the DAG) |
| `tests/examples.rs` | all 13 layer fixtures, 11 `dag/derivations/08_recorded_receipts/`, cookbook instances, and the workflow event-chain rule |
| `tests/boundary.rs` | malformed or ill-typed input is rejected, never truncated into evidence |
| `tests/dag.rs` | DAG ids, edges, acyclicity, status evidence, cited Lean theorems and Rust tests exist, ledger agreement |

`cargo run -p lggr_derivations --bin lean_census -- emit|check|emit-types|check-types` runs the Lean axiom census and theorem-statement check used in CI (see `.github/workflows/derivations.yml`).

No floats, solver or tolerance. A passing test describes the supplied finite instances only.

The finite cases retained from the retired teaching and merge-guard applications live in `src/finite_cases.rs`; exact finite check selection lives in `src/selectors.rs`. Both are bound to existing DAG nodes and Atlas claim IDs. See the [source disposition](../../../../dag/derivations/lggr/07_host_and_evidence/component_retirement.md) for the retained mathematics and removed application responsibilities.

The root Python application suite has been retired. Selected additional exact checks live in
`tests/retained_boundaries.rs`, `tests/stopped_tree.rs` and `tests/rounding_witness.rs`.
See [coverage disposition](../../../../dag/derivations/lggr/07_host_and_evidence/test_retirement.md) for claim bindings and retired coverage.
The rounding tests remain an unadmitted proposal; the stopping census does not broaden its cited Lean theorem.

Retained source kernels: `src/graph_repair.rs` (C14/C17 certificate-checked graph repair), `src/finite_geometry.rs` (existing Hodge, Gram and realizable-soundness inventory claims), and `src/stopped_tree.rs` (existing optional-stopping inventory claim). Historical Python paths in the module table are provenance and resolve at the pinned source revision in the disposition record. `tests/python_retirement.rs` compares source arithmetic and independently verifies certificates and identities; it is not a full application API port.
