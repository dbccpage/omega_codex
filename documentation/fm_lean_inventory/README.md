# fm/lean inventory

This directory is a map of every `.lean` file under `fm/lean` at `d5b7f308cdf10f889c389ff1f351779a9722848a`.
That tree is the 193547 files at `e9f29c7600506a662d9020fa9dd61ab14e22c810` plus three files added in the same revision:

- `fm/lean/MUB/FourierQuantitativeFourBases.lean`
- `fm/lean/MUB/QuartetCover.lean`
- `fm/lean/MUB/TaoS6Collar.lean`

It lists 193550 files, 193511 unique git blobs, 24 byte-identical groups, and 432 logic-repeat groups. 553 files are foolish repeats: the same import and declaration reading as another file, and not the survivor of that reading.

The logic reading is imports in source order plus declaration names. It is not Lean kernel equality. Comments, attributes, and proof bodies are outside the reading.

## Homes

Every file has one proposed home under `fm/lean`. None is the bare directory `fm/lean`. A file that already sits below a subject folder keeps that parent, including when its bytes match a file in another folder. `Math/` keeps Mathlib's folders. `Archive/` and `ProofChecks/` stay custody trees.

A file directly in `fm/lean/` is scatter. If the same blob already exists on a nested path, its home is that byte-survivor's directory. Otherwise the home follows the outermost namespace family: OAI, BornFinite, Derivation, ProjectionObstruction, WitnessedDifference, OmegaCodex, OmegaCodexEschaton, Reasoning, UnnamedStructure, or Tensor when the file name starts with Tensor. A namespace outside those families uses `fm/lean/Project/Singletons/<head>`. A file with no namespace uses `fm/lean/Project/Unnamespaced`. A different blob of the same file name already in the chosen directory uses the `fm/lean/Project/...` fallback.

The five flat `TensorCountermodelCones`, `TensorCountermodelEmbeddings`, `TensorCountermodelWitnesses`, `TensorHiddenCoordinates`, and `TensorPartialTranspose` sources differ in bytes and imports from `fm/lean/Math/Tensor/`. Their homes stay `fm/lean/Project/Tensor`. The Math copies stay `fm/lean/Math/Tensor`.

This map does not move, delete, or rewrite any Lean source.

## Files

`index.yaml` holds the revision, counts, logic-reading rules, and taxonomy. `files/part-NNN.yaml` holds the file records in order. GitHub rejects a single file over 100MB, so the records are split. Read the shards in name order and concatenate their `files` lists.
