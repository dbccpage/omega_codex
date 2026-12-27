# Why do the corners cancel?

Write the ordered triangle **[0,1,2]**. Delete one entry at a time. Give the three deletions the signs **+, −, +** in that order. Now do the same to each surviving edge. Before adding, predict the total at vertex 0.

| Route to vertex 0 | Sign from the triangle | Sign from the edge | Contribution |
| --- | ---: | ---: | ---: |
| Delete 1, then 2 from [0,2] | − | − | +1 |
| Delete 2, then 1 from [0,1] | + | − | −1 |

The total is zero. If both deletions always carry a plus sign, the same two routes give **2**. This is the signed boundary of a boundary. For every list of vertices, each pair of positions can be deleted in either order. The two routes leave the same list and have opposite signs. Repeated vertex labels still cancel; they can give more routes to the same surviving face.

### Give each cell a weight

Keep a separate integer total for each possible surviving list. In `OmegaCodex.Core` this is a *staging*, a function from a supplied set of labels to integers. Multiply a cell's contributions by its signed weight and add totals entry by entry. Every finite list of weighted cells has zero total after two boundaries. The proof works for negative weights and repeated cells. It uses supplied integers, multiplication and addition. Rational quantities in the core convention are represented after clearing denominators. The theorem itself quantifies over integer weights.

`HigherStructure` exhibits two different triangle boundary conventions that both pass the cancellation check. `LadderGeneral` checks concrete higher-dimensional cell constructions; a missing event in its fixture leaves the dimension-four store empty. `BoundaryCancellation` proves the deletion identity for arbitrary list length. `RenamingStructure` shows that equal family sizes or equal cost alone cannot supply a renaming law.

### What disappears when you keep only squares?

Compare inputs **(1,1)** and **(1,−1)**. Each coordinate has the same square on both sheets. Add the coordinates, then square the answer. You get **4** on one sheet and **0** on the other. For the integer readout *ax+by*, Lean proves that its square is determined by the two input squares for all inputs exactly when *ab=0*.

The weight-profile construction uses another rule. On a finite list with positive totals, two natural-valued assignments have the same normalized profile exactly when positive integer multipliers make the assignments equal on that list. This expresses a rational scale ratio by cross multiplication. At zero total the same equations can hold vacuously. A signed square and a normalized count profile answer different questions.

### Does balancing minimize the bill?

Assign integer potentials to the vertices of a directed graph. On each edge subtract the potential difference from its stated claim. The task is to make the **sum of the absolute residuals** as small as possible among **all integer vertex potentials**, for the fixed claims in each row.

| Fixed fixture | Balanced residual cost | Least attainable cost |
| --- | ---: | ---: |
| Three-cycle, claims (3,0,0) | 3 | 3 |
| Two triangles sharing their claimed edge, claims (4,0,0,0,0) | 6 | 4 |

For the shared-edge fixture, the balanced residual is (2,1,1,1,1). Setting all potentials to zero leaves (4,0,0,0,0). The lower bound holds against every integer potential. Scale the listed claims by any integer *c* and the gap is exactly *2|c|*. The triangle example shows why a conclusion drawn from one graph can fail on the next.

### What happens to a recorded history?

`TransitionAlphabet` counts thirteen distinct signatures in a declared one-step codebook. `TraceAlgebra` supplies a rewrite system for event lists. Normalizing a list preserves its final state on every starting sheet. Set the budget to 1 and then to 2. Setting it directly to 2 has the same final effect on every sheet, yet these two lists have different normal forms. Describing the endpoint forgets a distinction the rewrite system retains.

Lean bridge (`../../../../lean4/OmegaCodexEschaton/BoundaryWeights.lean`, historical path, not in current tree) · Compiler receipt (`primitives__omega_codex_eschaton__verification__boundary_weights.json`, historical path, not in current tree) · Prior graph-growth lesson (`primitives__omega_codex_eschaton__passage_attachment.md`, historical path, not in current tree)
