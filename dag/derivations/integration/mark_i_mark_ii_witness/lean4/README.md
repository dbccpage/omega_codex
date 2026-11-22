# Lean 4

Pinned toolchain: `leanprover/lean4:v4.33.0`, the repository pin.

`../../../../../lean4/DerivationSources/integration/mark_i_mark_ii_witness/lean4/MarkWitnessFinite.lean` holds the finite relation claims.
`../../../../../lean4/DerivationSources/integration/mark_i_mark_ii_witness/lean4/ConditionalBookkeeping.lean` holds the propositional skeletons.

From this directory:

```powershell
lake build
```

The modules import Lean core only. There is no `sorry` and no `Float`.
The axiom check for this pass is recorded in `../docs/run.md`.
These files restate finite claims for this paper. They do not add a node to `dag/derivation_dag.json`.
