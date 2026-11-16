# Python application retirement

AuthorityEffect: None. The root lggr application, its setuptools entry point and standalone zipapp are retired. Published paper packages, original receipts, workflows and Lean proofs are preserved. The [source inventory](source_inventory.json) binds all ten Python files and two distribution files to pre-removal SHA-256 values and permanent Git links at c3d1ee80c5f902dfe55d0f20a9ea5190bdabf035. Its 305 top-level declarations include 123 streaming classes; this is a source census, not a count of independent derivations.

## Retained mathematics

| Python source | Active Rust implementation | Existing DAG / Atlas identifiers |
|---|---|---|
| descent.py | descent.rs: finite decoder/collision and Boolean defect | LGGR-C01–C05, O01 (still open general Lean goal) |
| witnesses.py, common.py | history.rs, canon.rs: finite history audit, bounds and digest replay | LGGR-C06–C13 |
| linear.py, transport.py | linear.rs, transport.rs: exact elimination, cochain classification, supplied primal/dual and chain-map certificates | LGGR-C14–C20 |
| StreamingFiberMonitor, StreamingAuditMonitor, basic cochain monitor | streaming.rs and existing finite_cases.rs/practitioner.rs | LGGR-C10, C11, C17, C18 |
| Global graph L1 repair | graph_repair.rs: exact circulation/cut descent; returns only independently verified matching primal/dual certificates, or an error | LGGR-C14, C17 |
| Hodge decomposition and Gram energy | finite_geometry.rs: rational projection components, Gram energies and nullspace | LGGR-L-LggrVIII-discrete_hodge_harmonic_orthogonality_and_decomposition; centered_gram_kernel_nullspace_obstruction; hodge_laplacian_energy_sum_of_squares_kernel |
| Realizable defect soundness | finite_geometry.rs: rank criterion and normalized stealth assignment | LGGR-L-LggrVIII-realizable_defect_soundness_kernel_intersection |
| Two-step stopping expectation and terminal loss | stopped_tree.rs: calculation moved out of the existing Rust test helper | LGGR-L-LggrVIII-optional_stopping_expectation_conservation_vs_skew |

All Rust paths above are under code/rust/src. The new geometry functions use the existing exact linear kernel. Global repair retains the source circulation/cut mechanism but starts at zero potentials and has an explicit pivot limit; exhaustion is an error, never an optimum. It does not preserve the source optimizer's initialization, pivot counts or receipt API. Generalized termination/complexity, graph acyclicity and full monitor equivalence are not asserted. The Rust rational domains do not broaden the existing narrower Lean theorems.

[Source oracle](source_oracle.json) was captured offline before deletion: 31 graph cases, seven Hodge cases and five soundness cases, bound to the original streaming.py hash. Rust tests compare their mathematical outputs, independently check primal/dual certificates and small primal grids, verify Hodge reconstruction/orthogonality/kernel/energy identities, and enumerate Gram/nullspace controls. The existing 11,664-case stopping census now calls its source kernel. No Python is needed to replay these tests.

## Retired applications and unported scope

CLI parsing, credential loading, network benchmarking, dynamic module execution, receipt-building services, interactive monitor objects and package exports are removed. The 123 streaming classes are inventoried individually; most are orchestration, wrappers or application-specific experiments. Their generalized operational APIs are not reimplemented. Higher-level mathematics (for example Shapley, DFA, contextual, Kraus, scheduling and policy-relaxation monitor generalizations) is not certified as fully recovered by these selected kernels; original Lean instance proofs, published sources and historical results remain, and original implementation bytes are recoverable at the pinned commit. Source docstring theorem numbers are provenance, not verified equivalences.

LGGR-O05 remains OPEN for unported code-swarm mathematics/runtime replay. No DAG node, edge, proof status or Lean theorem binding is removed or promoted. This application retirement does not certify an Omega import or authorize removal of published sources.

## Preserved workflow dependencies

The live_five_agent_swarm client/domain/provider tool and concurrent_code_engineering_swarm domain/runner import the removed root package. Their preserved historical runners are not executable against current main without their historical dependency. Replay them in a separate checkout of [the pre-retirement revision](https://github.com/dbccpage/local_green_global_red_lggr/tree/c3d1ee80c5f902dfe55d0f20a9ea5190bdabf035), with its original lggr package and environment. Do not patch recorded source freezes or point old receipts at the new Rust APIs and call them equivalent.

The grok_swarm_lab/current package prepends its own vendor directory and preserves its frozen vendor/lggr copy; it does not require the retired root package for those imports. All workflow bytes remain unchanged. No live model/network experiment was rerun.

Current replay:

```console
cargo test --offline --locked --manifest-path code/rust/Cargo.toml
cargo run --offline --locked --manifest-path code/rust/Cargo.toml --bin lggr_derive
```
