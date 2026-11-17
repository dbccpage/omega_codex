# Minimax recovery by overlap layers after complete erasure

Let fine rows \(p_t\) have common mass \(M>0\). A constant report leaves one recovered law, represented by nonnegative masses \(q_x\) of sum \(M\). The positive residual mass of row \(t\) is

\[
E_t(q)=M-\sum_x\min(q_x,p_t(x)).
\]

Dividing by \(M\) gives total variation because the recovered and target rows have equal mass. The [fixed-prior construction](../prior_erasure_marginals/README.md) decomposes this overlap into layers. For minimax recovery, use every distinct positive target mass, since every row enters the objective.

## Exact layer LP

At coordinate \(x\), let the breakpoints be zero and the distinct positive values \(p_t(x)\) in increasing order. For each adjacent interval \((a,b]\), introduce a fill \(z_{xb}\) between zero and its width \(b-a\). Minimize \(h\ge0\) subject to

\[
\sum_{x,b}z_{xb}=M,\qquad
\sum_x\sum_{b\le p_t(x)}z_{xb}+h\ge M\quad\text{for every }t.
\]

The optimal uniform deficiency is \(h/M\).

To obtain a feasible layer allocation from a recovered law, first cap each coordinate at its largest target mass. The sum of the caps is at least \(M\), since the caps dominate any whole target row. Apply the [proportional refill construction](../uniform_support_erasure/README.md) with these coordinate-specific caps. It restores the removed mass and leaves each coordinate at least its clipped value. Clipping above all target values and then refilling cannot decrease any target overlap. Fill each coordinate's layers in prefix order to represent the resulting law. By telescoping the filled widths, the sum of fills up to any target breakpoint is exactly the minimum of the recovered mass and that breakpoint. The original worst-row error therefore gives a feasible allowance.

Conversely, any feasible layer allocation yields \(q_x=\sum_b z_{xb}\). For each target breakpoint, the fills it counts are at most \(q_x\) by nonnegativity and at most \(p_t(x)\) by the layer capacities. Reconstructing \(q\) therefore gives actual overlap at least the overlap recorded in every LP row, even if the original fills had gaps. This proves both inequalities between the optima and justifies replaying the recovered law with the LP allowance.

With \(L\) positive-width layers and \(m\) parameters, the standard-form LP has \(2L+m+1\) columns and \(L+m+1\) equalities. It is compact when many target masses coincide. The full deficiency formulation remains available when it fits a smaller tableau.

## Evidence

[Lean](../../../lean4/BoundedLoss.lean) checks the row error identity, clipping and refill overlap comparison, and the inequality for arbitrary layer fills. The complete reduction and normalization are given above.

[Rust](../../../code/rust/src/deficiency_lp/support_erasure.rs) solves the layer LP with the shared exact simplex, verifies its primal and dual certificate, and replays the actual row errors before returning the recovered law. It returns an empty result for a nonconstant report.

The [tests](../../../code/rust/tests/task_compression.rs) compare with the full deficiency LP on all 63 nonempty subfamilies of six mixed and point-mass rows. An erased three-point experiment has exact error \(2/3\) and a fractional optimal law. The layer formulation fits its 144-cell tableau limit, while the full formulation exceeds it.
