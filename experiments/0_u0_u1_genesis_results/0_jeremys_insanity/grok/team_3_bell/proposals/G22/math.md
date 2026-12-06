# G22. Statement, hypotheses, countermodel

AuthorityEffect: None. One integer comparison. No square root and no operator product.

## Statement

`(14 : integer) * 14 < 8 * (5 * 5)`.

Both sides are `196` and `200`.

## Hypotheses

- The carrier is the integers, with the usual product and the usual order.
- The factors `14`, `8`, and `5` are those numerals, not entries of a correlator tuple.
- If a rational reading is wanted, the denominator `25` is positive, so `196/25 < 200/25` is the same comparison as `196 < 200`. That is `(14/5)^2 < 8`.
- No hypothesis supplies a square root, a state, or a trace.

## Countermodel

The stronger reading "this comparison is the same statement as `14 > 2*5`" fails on a different pair of numerals. Take numerator `0` and denominator `5`:

`0 * 0 < 8 * (5 * 5)` is `0 < 200`, which holds, while `0 > 2 * 5` is `0 > 10`, which fails.

So a squared gap of this shape does not force a gap above `2`. The converse shape fails the other way: numerator `15` and denominator `5` has `15 > 10`, while `15 * 15 = 225` is not strictly below `200`.

The stronger reading "196 < 200 is the Q2 correlator tuple" fails because the comparison contains no 4-tuple. The row `(3/5, 3/5, 4/5, -4/5)` is not the proposition `196 < 200`.

The stronger reading "196 < 200 attains Tsirelson's bound" fails because the statement does not mention `2√2`, does not assert equality with anything, and does not exhibit a model. The integer gap `196 < 200` is not attainment.
