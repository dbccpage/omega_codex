# TFQM tensor-composition import

Source revision `f80d98a507de34edfb3e77527ffd59ffc73ae73b`.
The [TFQM Atlas entries](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/f80d98a507de34edfb3e77527ffd59ffc73ae73b/atlas/atlas.md#L2473-L2479)
index TFQ-0410 through TFQ-0416. The [source DAG](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/f80d98a507de34edfb3e77527ffd59ffc73ae73b/dag/derivation_dag.json)
records seven `TENSOR-*` nodes for the stage.

| TFQM record | Omega Codex evidence and limits |
| --- | --- |
| TFQ-0410, tomographic coordinates | Rust replays the projector and product-basis ranks at the retained dimensions. DER-259 already covers selected finite tomography cases. OWE-3880 records the wider recovered claim. |
| TFQ-0411, cone orbit kernel | Rust replays a two-qubit cone-separation witness. The general cone kernel remains in the source formalization. |
| TFQ-0412, controlled shift | Lean checks the index permutation and diagonal seed transport. Rust replays exact unitarity and seed calculations at retained dimensions. OWE-3906 records the broader conditional reconstruction under product preparations and tests, local tomography, and full reversible gate calibration. |
| TFQ-0413, terms and countermodels | Rust replays basis-truth-table agreement and coherent-calibration separation for twisted and dephased variants. DER-259 carries overlapping Lean witnesses. OWE-3905 records the recovered countermodel claims. |
| TFQ-0414 through TFQ-0416, effect cone, binary interval and POVMs | The source receipt covers these separately. OWE-3906 keeps the effect and measurement conclusions open in the Codex. |

The [Stage 27 transfer](tensor_stage.md) brings the seven source records, their Mathlib modules and historical proof receipts into Omega. It also connects the two entanglement test files cited by QM-071 to the imported Rust engine.

## Rust custody

The TFQM package name and both implementation files are preserved.
`Cargo.toml` was adapted for the Omega workspace, whose existing lockfile
supplies the three numeric dependencies. TFQM's governance hook and its score
sidecars stay with the TFQM source.

| TFQM path under `code/rust/src/tensor_composition/` | Git blob | Codex path |
| --- | --- | --- |
| `lib.rs` | `526ab967449d7fcab6b3eaa32c995a617c072822` | [library](../../../../code/rust/sciences/physics/quantum_physics/states/tensor_composition/lib.rs) |
| `tests/witnesses.rs` | `21da74949582040a2209a380ab66962f50de7923` | [tests](../../../../code/rust/sciences/physics/quantum_physics/states/tensor_composition/tests/witnesses.rs) |

The tests include two controls that accept a classical truth table while
failing coherent calibration. The API inherits unchecked size arithmetic and
`q` requires a nonzero denominator. An Engine-facing API would need to account
for those input boundaries before exposing the crate to callers.

## Lean reconstruction

[`TfqmTensorShift`](../../../../fm/lean/Math/Tensor/TfqmTensorShift.lean) reconstructs the index
part of `shift` and `controlledShift_seed` in
[TFQM's TensorReachability](https://github.com/dbccpage/theory_of_finite_quantum_mechanics/blob/f80d98a507de34edfb3e77527ffd59ffc73ae73b/lean4/TensorReachability.lean#L42-L64).
Its terms are `n ≤ m` and `m ≠ 0`. The two inverse laws show that
`(a,b) ↦ (a,b+a mod m)` is a permutation. For any coefficient type with a
supplied zero, pulling a seed supported at `b = 0` back along the inverse
puts its coefficient at `b = a` in the target. The matrix unitarity proof,
Schmidt decomposition, cone equality, and measurement theorems retain their
source dependency closure and are outside this Lean build.

Lean 4.33.0 built the target. `#print axioms` returned `propext` and
`Quot.sound` for each of `unshift_shift`, `shift_unshift`, and `shift_seed`.
The checked Lean source SHA-256 is
`79b2828cfc6f6a844fffbd5ee95491875c370d95bd2bdf86c461bd3babf33ea3`.
The Rust suite passed all ten retained tests. DAG validation passed with
3,566 nodes and 8,063 edges. The Atlas ledger check reports the same DER-52
mismatch on the baseline and on this slice. Replay the slice from the root.

```powershell
lake build TfqmTensorShift
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p tfqm_tensor_composition
```
