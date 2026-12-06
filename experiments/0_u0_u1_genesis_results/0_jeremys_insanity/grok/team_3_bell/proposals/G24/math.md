# G24. Statement, hypotheses, countermodel

AuthorityEffect: None. Addition of four given rationals. No operator product.

## Statement

In the rationals,

`3/5 + 3/5 + 4/5 - (-4/5) = 14/5`.

Equivalently, with the positive denominator cleared,

`3 + 3 + 4 - (-4) = 14`.

The ordered inputs are `(3/5, 3/5, 4/5, -4/5)`.

## Hypotheses

- The four summands are data, in setting order `(E00, E01, E10, E11)`.
- The combination is `E00 + E01 + E10 - E11`, so the last term enters with a minus and the stored value `-4/5` contributes `+4/5`.
- The common denominator `5` is positive.
- No hypothesis supplies a matrix, a vector, or a trace. The receipt and the Q2 note are the provenance of the four strings, not a multiplication performed here.

## Countermodel

The stronger reading "any four rationals that combine to `14/5` are the Q2 row" fails on the §19.11 row `(4/5, 4/5, 4/5, -2/5)`:

`4/5 + 4/5 + 4/5 - (-2/5) = 12/5 + 2/5 = 14/5`,

while the first components differ: `4/5 ≠ 3/5`.

The same reading fails on the Wigner row `(3/5, 4/5, 4/5, -3/5)`, which combines to `14/5` and differs at the second component: `4/5 ≠ 3/5`. The two rows do share the first component `3/5`. Tuple inequality is not inequality of every coordinate. Either way, one shared sum is not one shared row.

The stronger reading "this sum is the integer comparison `14 * 14 < 8 * (5 * 5)`" fails because a rational equality is not that strict inequality. The stronger reading "this sum attains `2√2`" fails because `14/5 = 14/5` was all that was proved, and no square root was introduced.
