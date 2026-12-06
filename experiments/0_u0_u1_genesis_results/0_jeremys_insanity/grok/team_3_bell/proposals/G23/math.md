# G23. Statement, hypotheses, countermodel

AuthorityEffect: None. One integer comparison. No operator product.

## Statement

`(14 : integer) > 2 * 5`.

The right-hand side is `10`.

## Hypotheses

- The carrier is the integers, with the usual product and the usual order.
- The three numerals are `14`, `2`, and `5`.
- If a rational reading is wanted, the denominator `5` is positive, so `14/5 > 2` is the same comparison as `14 > 10`.
- No hypothesis names a correlator tuple, a table of weights, or a square root.

## Countermodel

The stronger reading "every integer greater than `10` also satisfies `(n * n) < 8 * (5 * 5)`" fails at `n = 15`:

`15 > 2 * 5` holds, and `15 * 15 = 225` is not strictly below `8 * 25 = 200`.

So G23's shape does not yield G22's shape. The opposite direction already fails at numerator `0`: `0 < 200` holds and `0 > 10` fails. The two comparisons are not one statement.

The stronger reading "14 > 10 is the classical-bound theorem for nonnegative global sections" fails because that theorem quantifies over weights on the CHSH cover, and this comparison quantifies over nothing. The numeral `14` is not a weight.

The stronger reading "14 > 10 selects the Q2 tuple" fails because `(4/5, 4/5, 4/5, -2/5)` is a different row whose own combination is also `14/5`, which is also greater than `2`. One gap above `2` does not identify the row.
