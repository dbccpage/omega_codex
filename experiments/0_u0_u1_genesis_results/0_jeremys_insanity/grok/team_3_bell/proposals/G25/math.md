# G25. Statement, hypotheses, countermodel

AuthorityEffect: None. One rational sum and one tuple comparison. No operator product.

## Statement

In the rationals,

`3/5 + 4/5 + 4/5 - (-3/5) = 14/5`.

And, as ordered 4-tuples,

`(3/5, 3/5, 4/5, -4/5) ≠ (3/5, 4/5, 4/5, -3/5)`.

## Hypotheses

- Both rows are data, in setting order `(E00, E01, E10, E11)`.
- The combination subtracts the fourth component.
- The common denominator `5` is positive, so the cleared numerator identity `3 + 4 + 4 + 3 = 14` is the same sum.
- Tuple equality means equality of all four coordinates in order. No hypothesis says that every coordinate differs.
- No hypothesis supplies the operators named in the Rust block or in the Q2 note. Those files are provenance for the stored row, not a multiplication performed here.

## Countermodel

The stronger reading "equal CHSH sums identify the two models" is the claim this statement obstructs. Both combinations equal `14/5`:

- Q2: `3/5 + 3/5 + 4/5 - (-4/5) = 14/5`.
- Wigner: `3/5 + 4/5 + 4/5 - (-3/5) = 14/5`.

The second coordinates are `3/5` and `4/5`. The rows differ. The first coordinates are both `3/5`, so the obstruction is not "every coordinate differs." One shared coordinate and one shared sum still leave two rows.

The stronger reading "the Wigner sum was obtained here by multiplying `B1 = (4/5) Z - (3/5) X` on a four-qubit state" fails because this sheet never forms that product. Citing the trace block as if it had been rerun would claim a product that was not multiplied.

The stronger reading "either row attains `2√2`" fails because both results are the rational `14/5`, and no square root is in the statement.
