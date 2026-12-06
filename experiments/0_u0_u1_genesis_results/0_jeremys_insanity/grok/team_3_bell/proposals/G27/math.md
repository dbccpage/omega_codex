# G27

AuthorityEffect: None. The constant loss and the Q2 tuple are different sequences. They may be mentioned next to the same sum. That does not identify them.

## Statement

Let

```text
Loss = (3/20, 3/20, 3/20, 3/20)
Q2   = (3/5,  3/5,  4/5,  −4/5).
```

Then `Loss ≠ Q2`.

The same separation holds against the other two correlator tuples:

```text
S19    = (4/5, 4/5, 4/5, −2/5)
Wigner = (3/5, 4/5, 4/5, −3/5).
```

`Loss ≠ S19` and `Loss ≠ Wigner`. The three correlator tuples remain different from each other, and each differs from `Loss`. Any of those four objects can sit beside the number `14/5`: `S(Q2) = S(S19) = S(Wigner) = 14/5`, and the archived score of the table built from this constant loss is also `14/5`. A shared number is not sequence equality.

## Hypotheses

- `3/20` is the constant passed to `fromLoss` in the definition of `isotropic`. The four-place list `Loss` is that constant written once per CHSH setting. It is not an output of a trace.
- `Q2`, `S19`, and `Wigner` are the three recorded correlator tuples.
- Two lists differ when some index carries unequal rationals.
- `score isotropic = 14/5` is the archived scalar. It is not a fourth correlator tuple and not a rewriting of `Loss`.

## Countermodel where a stronger reading fails

Stronger reading: the isotropic score `14/5` is the Q2 correlator tuple, or the constant loss `3/20` is one of those correlators.

Countermodel: compare coordinates.

- Index 0: `3/20 ≠ 3/5`, because `3 * 5 = 15` and `20 * 3 = 60`.
- Index 3: `3/20 > 0` and `−4/5 < 0`.

So `Loss ≠ Q2` while both the score and `S(Q2)` equal `14/5`.

The same constant fails the other tuples at index 0: `3/20 ≠ 4/5` and `3/20 ≠ 3/5`. Equality of one rational score cannot repair four unequal coordinates.

A second false reading would replace `Loss` by a 4-tuple of equal correlators and still call it Q2. Q2 is not constant: `3/5 ≠ 4/5`. No constant 4-tuple equals `Q2`.
