# G34 — statement, hypotheses, countermodel

## Statement

Let `V = {0, 1, 2}`. Let the unfilled edge list be `(01, 12, 02)` and the unfilled face list be empty. Let the filled edge list be the same three edges, and let the filled face list be `(012)`. Then the unfilled edge count is 3, the unfilled face count is 0, the filled edge count is 3, and the filled face count is 1.

The count changes by one written face. The statement does not mention homology.

## Hypotheses

The parties use these lists and ordinary finite cardinality. An edge is one entry of the edge list. A face is one entry of the face list. Filling is the addition of the single name `012` to the face list. No orientation sign, no boundary operator, and no field of coefficients is a term. The written Betti pair in the cited construction note is not a hypothesis of this count.

## Countermodel

countermodel: from the filled counts 3 and 1, conclude that the first rational Betti number changed from 1 to 0, or that a Lean file has proved that rank change.

obstructs: the inference from "the face list gained one entry" to "the homology rank is the rank written beside the construction." The four numbers are list lengths. A rank claim needs a kernel and an image, which this statement does not supply.
