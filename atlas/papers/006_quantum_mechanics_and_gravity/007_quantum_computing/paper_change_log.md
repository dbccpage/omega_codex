# 007_quantum_computing Change Log

**AuthorityEffect:** None.

| Date | Change | Source |
| --- | --- | --- |
| `2026-12-13` | Initialized the layout and the empty stubs. | Antigravity |
| `2026-12-14` | Replaced the stub manuscript with the finite checks in `code/qc_computation.py` and `code/tests/test_qc_computation.py`. Statuses come from `evaluate_nodes`. Open DAG gates were not relabeled. `QC-ROOT-02`, `QC-H3A-02`, and `QC-H3B-01` were not run. | This derivation pass |
| `2026-12-14` | Review fixes. `QC-H1-GATE` is `OPEN` only when `quarter` is dominated and `sixteenth` is not. The query status uses `enumeration_matches_counting_bound` for each \(n=1..6\). `QC-H2-01` requires the returned value 3 at \(M=3\). One matrix \(K\) and one \(2\times 2\) product compute the Hadamard image, \(K^\top K\), and \(KXK\). The factoring detail stores the value `factoring_in_p` returned. Barrier names live in `BARRIER_NAMES`. The MUB sub-check stays `NOT_DERIVED`; DAG node `QC-ROOT-01` stays `ESTABLISHED_ON_DECLARED_TERMS`. | Review of this pass |
| `2026-12-15` | Added the `lean4` package (package `QuantumComputingPaper`, Core Lean v4.33.0, zero Mathlib): `HadamardGate.lean`, `UniqueMarkQuery.lean`, and `UnorderedPairs.lean`, with `lakefile.toml`, `lean-toolchain`, and a README. They are Track A reconstructions from the vendored `fm/lean/External/LeanQuantum-main` under the external-library intake policy. `searchWins_matches_counting_criterion` proves the miss-only recursion matches the counting criterion for every domain size, so the enumeration ceiling of the Python check is a module boundary, not a theorem boundary. The Hadamard gate identities, the Born pairs, and the unordered-pair values are closed `decide` proofs. The claim ledger Lean column names these declarations. No `evaluate_nodes` status changed and no DAG node was relabeled. | This derivation pass |
