# G33 — statement, hypotheses, countermodel

## Statement

Let the vertices be `{0, 1, 2}`. For every function `g` from the vertices to the integers, and for all vertices `x`, `y`, and `z`,

```text
(g(x) − g(y)) + (g(y) − g(z)) + (g(z) − g(x)) = 0,
```

and `g(x) − g(x) = 0`.

Let `e` be the integer table with `e(0, 0) = 1` and `e(x, y) = 0` for every other ordered pair. Then `e(0, 1) + e(1, 2) + e(2, 0) = 0`, and the same holds for every triple of distinct vertices. There is no integer-valued `g` with `e(x, y) = g(x) − g(y)` for every ordered pair, because that would require `e(0, 0) = 0`.

The vanishing coboundary sum and the loop excess of `1` are separate facts. The second is not an integer repair of the first shape.

## Hypotheses

The carrier, the ordered pairs, and the marks stay fixed. Subtraction and addition are the integer operations. A repair is equality with `g(x) − g(y)` on every ordered pair, not merely on distinct vertices. No antisymmetry premise is added. No rational extension, quotient name, or carrier-changing step is a term.

## Countermodel

countermodel: keep `e(0, 0) = 1` and the zero entries elsewhere. Every distinct-vertex triangle sum is zero. Declare that table an integer coboundary because those sums vanish.

obstructs: the inference from "the coboundary-shaped sum around distinct vertices is zero" to "the table is `g(x) − g(y)` for some integer `g`." The loop excess meets the distinct-vertex sum test and fails the diagonal test. Vanishing of the sum is not the repair.
