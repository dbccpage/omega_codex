# CHSH bounds for three norm geometries

For two vectors in the unit ball of a real normed space and two contractive linear effects, the absolute CHSH value is at most 4. Supplying the parallelogram law gives the sharper bound of 2√2. The finite examples attain 4 in the ℓ₁ and ℓ∞ planes and 2√2 in the Euclidean plane. A separate bound of 2 uses a nonnegative joint mixture of deterministic signs. Each bound depends on the terms supplied to its model. [TFQM derivation at the migration revision](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/be848a5c3858ec1babe9201464bfc3cb66a2413a/dag/derivations/10_finite_qm_core/tfq_2621_chsh_norm_admission_comparison.md) · [Source DAG node](../../evidence/chsh_norm_admission/tfqm_node.json)

The historical verification receipt binds the Lean module by SHA-256. It records axiom lists for 100 named theorems. Of these, 99 list `propext`, `Classical.choice` and `Quot.sound`. The Landau commutator identity lists only `propext`. The same module also declares `hexagonBJ_symm`, which has no entry in this receipt's axiom table. The earlier DAG status note reports 28 anchors. The isolated Lake target uses TFQM's Lean 4.35.0 and pinned Mathlib. This migration checked the source and historical output without compiling Lean. [Lean module](../../../../lean4/CHSHNormAdmission.lean) · [Lake target](../../../../lean4/tfqm_chsh_norm/lakefile.toml) · [Historical verification](../../evidence/chsh_norm_admission/verification.json)

The Rust library computes the finite witnesses over ℚ(√2). Its integration suite checks the response tables, signed-weight and signalling counterexamples, and equality with the entire historical finite replay. Run the following commands from the repository root with `TFQM_GOVERNANCE=enforce` set in the environment.

```text
cargo test --locked --offline --jobs 1 --manifest-path code/rust/src/tfqm_import/chsh_norm_admission/Cargo.toml
cargo run --locked --offline --jobs 1 --manifest-path code/rust/src/tfqm_import/chsh_norm_admission/Cargo.toml --bin chsh_norm_admission_replay
```

The library and CLI have their original TFQM bytes. The test changes one fixture path. Each companion retains the earlier assessment records and adds a current entry binding the Omega path, source digest, and evidence. The original mutation receipt records 22 of 22 hand-written mutants killed. That campaign was run in TFQM. [Rust integration tests](../../../../code/rust/src/tfqm_import/chsh_norm_admission/tests/replay.rs) · [Historical mutation receipt](../../evidence/chsh_norm_admission_rust/mutation_receipt.json) · [TFQM scoring rubric](../../../../governance/tfqm/SCORING.md)
