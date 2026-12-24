# Five matches for the passage and triangle contracts

The retirement intake records the AONF and BQNF declarations at simplex-normal-forms revision `32cd93e9082e0e7b522d0b7183e3fa5b5d654625`. The proof file below restates the five obligations using the local state, step and integer cochain definitions. The DAG points to the existing owners and their source-bound receipts. [AONF contract](../../../omega_engine_normal_forms/nf.derivation.aonf.yaml) · [BQNF contract](../../../omega_engine_normal_forms/nf.mssn.bqnf.yaml) · [Lean proofs and counterexamples](../../../atlas/ANA-005-SMPLX/000_normal_forms/lean4/SnfRetirement/PassageAndFaceContracts.lean)

| Target | Owner | What Lean checks |
| --- | --- | --- |
| OWE-7100 | DER-250 | For an obstructed pair of distinct indices with the first index in bounds, the repair family is nonempty or it is empty and the extension family is nonempty. In the empty repair case, `two_rule` supplies the particular proposal `[i]`. |
| OWE-7101 | DER-250 | A concrete state proposes two funded extension sequences. For every unlicensed state, adding any column leaves the state equal. Funding that example still leaves the pair obstructed. |
| OWE-7102 | DER-250 | In a live, licensed state with positive budget, executing a valid column that separates the pair clears the obstruction on that pair. |
| OWE-7103 | DER-250 | Refusal preserves occurrences, witnesses, protection, observations, budget and the halt bit. An accepted refusal can change the log. Every event after an explicit halt leaves the halted state equal. |
| OWE-7302 | DER-10003 | For any integer potential on any vertex type, three oriented arrows that join cyclically give `d1 (d0 potential) face = 0`. If the last join is dropped, the supplied three-arrow example gives one. |

DER-250 reconstructs the passage rules from 19L57G1 revision `45bb09864f9b52ed5ecf66e977ca81f0ed623de7`. DER-10003 supplies the three-arrow instance cited by section 13.3 of the BQNF contract. These five proofs concern the specified state transitions and the declared triangle. [Passage module](../../../lean4/WitnessedDifference/PrimitivePassage.lean) · [Passage receipt](../08_succession/evidence/lean_receipts/wdp_primitive_passage_verification.json) · [Triangle module](../../../atlas/ANA-005-SMPLX/000_normal_forms/lean4/SnfRetirement/BqnfSlice.lean) · [Triangle receipt](evidence/lean_receipts/bqnf_slice_verification.json)

## Replay

Run from the repository root using its pinned Lean 4.33.0. A clean output directory keeps this replay independent of Lake's existing build products.

```sh
out=$(mktemp -d)
mkdir -p "$out/WitnessedDifference" "$out/SnfRetirement"
export LEAN_PATH="$out"
lean -o "$out/PrimitiveDifference.olean" fm/lean/PrimitiveDifference.lean
lean -o "$out/WitnessedDifference/PrimitivePassage.olean" fm/lean/WitnessedDifference/PrimitivePassage.lean
lean -o "$out/SnfRetirement/BqnfSlice.olean" atlas/ANA-005-SMPLX/000_normal_forms/lean4/SnfRetirement/BqnfSlice.lean
lean atlas/ANA-005-SMPLX/000_normal_forms/lean4/SnfRetirement/PassageAndFaceContracts.lean
```

Each of the five contract theorems uses `propext` and `Quot.sound` in the pinned toolchain. The three finite counterexamples reduce by `decide`.
