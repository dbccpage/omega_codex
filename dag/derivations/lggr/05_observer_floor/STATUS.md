# Rounding witness: unadmitted candidate

The [original proposal](README.md) and [unfilled provenance template](provenance_manifest.json)
were relocated intact from the proposals directory. They are retained as research
questions, not active proof evidence or a completed LGGR derivation.

The motivating source result is existing DAG/Atlas record **LGGR-P003-C6** in
[Representation Abundance](../../../atlas/archive/papers/003_representation_abundance_is_not_physical_authority/).
Its scalar cycle bound does not prove the proposal's orthogonal Jacobian identity,
finite-angle bound, or remainder estimate. No dependency edge or new DAG node is added.

The retained finite checks now live in [rounding_witness.rs](../../../code/rust/tests/rounding_witness.rs).
They replay [tree_fixtures.json](tree_fixtures.json): the original seeded 300 fresh-tree inputs and 50 repeated-child negative controls, plus exact quarter-turn fixtures. Outputs are recomputed with rational arithmetic in Rust. The input corpus was extracted before retiring the Python tests; no Python runtime is required.

There is no Lean proof for the proposed general claims. These tests do not establish the finite-angle or remainder claims or validate external score rows with incomplete provenance. The original README retains historical Python paths as part of byte custody.

For original byte custody see [evidence_relocation.json](../07_host_and_evidence/evidence_relocation.json).
