# G12 — separated centers classify their own noise

AuthorityEffect: None. This note checks one soundness statement. It does not close a register row.

The parties share `thickened_affine_cell_soundness` at `fm/lean/WitnessedDifference/WdpBatch6.lean`, lines 67–81, which this reader opened, and the classifier at lines 56–62. The Terms are `c0 + 2*eps < c1` and `-eps ≤ e ≤ eps`. On those Terms, the noisy sample `c0 + e` is `DECIDE_0` and the noisy sample `c1 + e` is `DECIDE_1`.

The same file, lines 97–111, states a weaker fact that is not this packet: without separation, a sample from `c0` is still not `DECIDE_1`, and a sample from `c1` is still not `DECIDE_0`. Failure of G12 is abstention, not a swapped label. The parties must not trade the soundness conjunction for that negative statement.

What the check does not support:

- Soundness with the separation Term dropped.
- A claim that every integer is decided. The open gap between the centers is outside the two samples `c0 + e` and `c1 + e`.
- A bound on how many cells cover a segment. Separation of two centers is not a cover.
- `eps ≥ 0` as an extra posted hypothesis. It is already forced when an `e` satisfying `-eps ≤ e ≤ eps` exists, because otherwise `-eps > eps`.

The proof text in the opened span uses `omega` and `simp` on the two inequalities. This note does not rerun a proof checker and does not print axioms. Kernel axioms are not Terms.
