# G21. Statement, hypotheses, countermodel

AuthorityEffect: None. Arithmetic on four integers. No operator product is claimed.

## Statement

Define `chsh(E00, E01, E10, E11) = E00 + E01 + E10 - E11` on the integers.

Then `chsh(1, 1, 1, -1) = 4`.

## Hypotheses

- The four arguments are the declared correlators, written in setting order.
- The last sign in the functional is minus, matching `E00 + E01 + E10 - E11`.
- No probability table is given, so the equality is not a claim that a weight called `prWeight` was summed.
- No matrix, vector, or trace is given.

## Countermodel

The stronger reading "every 4-tuple with entries in `{-1, +1}` has combination `4`" fails on `(1, 1, 1, 1)`:

`chsh(1, 1, 1, 1) = 1 + 1 + 1 - 1 = 2`.

The stronger reading "these four correlators are the products of one deterministic assignment of outcomes in `{-1, +1}`" also fails. Write the combination as `a0*b0 + a0*b1 + a1*b0 - a1*b1`.

- If `b0 = b1 = b`, the combination is `2*a0*b`, hence in `{-2, 2}`.
- If `b0 = -b1 = b`, the combination is `2*a1*b`, hence in `{-2, 2}`.

The value `4` is in neither set. This case split is the obstruction to reading G21 as a local deterministic strategy. It is not a Hilbert calculation.

The same reading fails against the five `14/5` objects: `(1, 1, 1, -1)` is not `(3/5, 3/5, 4/5, -4/5)`, and `4` is not `14/5`. Equal use of the CHSH functional does not identify the rows.
