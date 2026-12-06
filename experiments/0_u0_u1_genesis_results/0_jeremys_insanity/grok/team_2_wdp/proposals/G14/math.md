# G14 — statement

For every natural number `N` and all integers `cellWidth`, `eps`, and `L`, if

`cellWidth ≤ 2*eps`, `L ≤ (N : Int) * cellWidth`, and `0 ≤ (N : Int)`,

then

`L ≤ (N : Int) * (2*eps)`.

No ceiling occurs in the hypotheses or the conclusion. The statement does not mention `c0` or `c1`.

## Hypotheses

1. Width: `cellWidth ≤ 2*eps`.
2. Given cover: `L ≤ (N : Int) * cellWidth`.
3. Nonnegative scalar: `0 ≤ (N : Int)`, which holds for every `N : Nat` and is the hypothesis the multiplication step uses.

`eps` may be zero or negative. The implication does not divide by `eps`.

## Countermodel

Stronger reading: the number of cells is bounded by `2 + ceil((c1 - c0) / ε)`.

Take `eps = 1`, `cellWidth = 2`, `L = 0`, `N = 100`, and, for the ceiling expression only, `c0 = 0`, `c1 = 1`.

The three hypotheses hold: `2 ≤ 2*1`, `0 ≤ 100 * 2`, and `0 ≤ 100`. The conclusion holds: `0 ≤ 100 * 2`.

The ceiling expression is `2 + ceil((1 - 0) / 1) = 3`. The numeral `100` is not at most `3`. The proved implication is true for this `N`, so it does not entail `N ≤ 2 + ceil((c1 - c0) / ε)`.

The same obstruction appears at `eps = 0`, `cellWidth = 0`, `L = 0`, and any `N ≥ 0`: the inequality holds, and `(c1 - c0) / eps` is not a term.

## What the countermodel obstructs

It obstructs the inference from `L ≤ N*(2*eps)` to a ceiling on `N` computed from two centers. `N` is a hypothesis, not an output. A cover inequality with no `c0` and no `c1` does not become a count of dyadic intervals.
