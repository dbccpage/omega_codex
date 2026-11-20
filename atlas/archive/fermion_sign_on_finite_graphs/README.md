# The fermion sign on finite graphs

Draft 0.1.0, 2026-11-17, for the author's review.

- [fermion_sign_on_finite_graphs.md](fermion_sign_on_finite_graphs.md): the paper. It names no file; every claim is tagged Derived, Witnessed, Supplied, Open or Refuted.
- [fermion_sign_on_finite_graphs_claim_ledger.md](fermion_sign_on_finite_graphs_claim_ledger.md): one row per claim, with its record and evidence, and two questions for the author.
- [fermion_sign_on_finite_graphs_change_log.md](fermion_sign_on_finite_graphs_change_log.md): what changed.
- [references.md](references.md): every record of the stage with its proof-checker declarations and Rust checks, how to reproduce, sources and literature.
- [code/sign_controls.rs](code/sign_controls.rs): exact Rust replay, no dependencies.
- [lean4/FermionSignOrbits.lean](lean4/FermionSignOrbits.lean): the two summation steps, core Lean only.

Reproduce from the repository root:

```text
rustc --edition 2021 -O atlas/archive/fermion_sign_on_finite_graphs/code/sign_controls.rs -o sign_controls && ./sign_controls
lean atlas/archive/fermion_sign_on_finite_graphs/lean4/FermionSignOrbits.lean
```
