# G14 — covering inequality, no ceiling

AuthorityEffect: None. This note checks one inequality. It does not restore a ceiling, and it does not edit the active card.

The parties share `thickened_affine_dyadic_covering_bound` at `fm/lean/WitnessedDifference/WdpBatch6.lean`, lines 126–132, which this reader opened. The Terms are `N : Nat`, integers `cellWidth`, `eps`, and `L`, and the three hypotheses `cellWidth ≤ 2*eps`, `L ≤ (N : Int) * cellWidth`, and `0 ≤ (N : Int)`. The conclusion is `L ≤ (N : Int) * (2*eps)`. The opened proof multiplies the width inequality by the nonnegative coercion of `N` and then uses transitivity of `≤`. There is no ceiling function, no `c0`, and no `c1` in the statement.

`N` is an input. The inequality does not choose `N`, does not cap `N`, and does not say that `N` cells are required. The comment at lines 123–125, which speaks of bounding a number of cell-membership queries, is not the theorem.

The covering statement has no ceiling. The killed sentence `2 + ceil((c1 - c0) / ε)` is not a consequence of these hypotheses. The slice note `documentation/grok_passes/slice_1_tfq_0581_covering_bound.md`, lines 16–28 and 39–42, records that deletion. The active card's line 45, opened in this pass, already states `L ≤ N · (2ε)` under the same three hypotheses. This packet does not reopen that sentence and does not add `k > 1`, Lebesgue measure, or a Gaussian tail. Section 1.3 of the card admits only rational 1D intervals and dyadic subdivision bounds; the Lean carrier of this theorem remains `Int`.

`hN` is written out even though a coercion of `Nat` is nonnegative. The proof uses that nonnegativity. Dropping the width hypothesis is a different implication and is false: `cellWidth` may exceed `2*eps` while `L ≤ N*cellWidth` still holds.

What the check does not support:

- An upper bound on `N` of the form `2 + ceil((c1 - c0) / ε)`, or any other expression in `c0` and `c1`.
- A minimum number of cells. No task, comparison class, or cost measure for such a minimum is among the Terms. The conclusion is an upper bound on `L`.
- Division by `eps`. The theorem is stated when `eps = 0`, where a ceiling quotient by `eps` is not defined.
- A classifier verdict. Covering does not call `classifyThickenedAffine`.
