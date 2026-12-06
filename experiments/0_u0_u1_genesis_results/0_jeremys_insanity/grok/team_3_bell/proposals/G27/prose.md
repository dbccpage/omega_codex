# G27

AuthorityEffect: None. Reader 2, Team 3. A side draft. The constant loss is not a correlator tuple.

## What the parties can check

`isotropic` is the table built by `fromLoss` from the constant loss `fun _ _ => 3/20`. The archived score of that table is `14/5`. The loss record used to build the table is the constant sequence

```text
(3/20, 3/20, 3/20, 3/20).
```

The Q2 correlator tuple is a different sequence,

```text
(3/5, 3/5, 4/5, −4/5).
```

The parties can check that these sequences differ. Already `3/20 ≠ 3/5`, since `3 * 5 ≠ 20 * 3`. The fourth Q2 entry `−4/5` is negative, and `3/20` is not. A later Python assertion that the sequences differ is a check of this distinction. It is not a new table.

The other two correlator tuples are also not this loss. Section 19.11 is `(4/5, 4/5, 4/5, −2/5)`. The Wigner record is `(3/5, 4/5, 4/5, −3/5)`. Each can share the number `14/5` with `score isotropic` and still fail to match `(3/20, 3/20, 3/20, 3/20)`. Three correlator tuples plus one constant-loss score are four objects. The constant is not any of the three tuples.

This packet does not multiply Pauli matrices. It does not reinterpret `3/20` as an expectation value of an operator. The loss is the argument of `fromLoss`. The score is `score isotropic`, a single rational, not a 4-tuple of correlators.

## Terms

The parties share the definition of `isotropic` as that constant loss, the recorded equality `score isotropic = 14/5`, and the Q2 4-tuple as stored in the receipt. Sequence equality is coordinatewise equality of ordered lists of the same length. A scalar score is not a sequence.

## What the check does not support

`score isotropic = 14/5` does not make the loss tuple equal to Q2, to section 19.11, or to the Wigner tuple. It does not make `14 * 14 < 8 * 25` into a density matrix, and it does not make `chsh(1, 1, 1, −1) = 4` the quantum bound. The score is not Tsirelson attainment. The gluing file's local-score bound `score ≤ 2` for a local table is a different statement from the archived score of this non-local constant-loss table; citing `14/5` does not rerun that bound.

`fromLoss` maps a loss on the four settings to a sixteen-cell table. This packet does not claim that map produces the Q2 probabilities in the receipt. Those probabilities are a different record.

## Sources opened

- `fm/lean/Archive/RationalChshGluing.lean`, lines 175–180 (`fromLoss`, `isotropic` at constant loss `3/20`) and lines 293–294 (`score isotropic = 14/5`).
- `atlas/archive/001_witnessed_difference_programme/evidence/q2_reconstruction_package_receipt.json`, lines 15–20.
- `documentation/grok_passes/grok_passes_5_plus_results.md`, line 22 (constant-loss `isotropic` listed apart from the Q2 correlators).
