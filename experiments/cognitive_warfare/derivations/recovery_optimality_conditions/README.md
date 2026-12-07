# Optimal recovery kernels from a matching decision certificate

Let \(P\) be the report experiment and \(Q\) the fine experiment. Fix a validated recovery certificate with prior \(\pi\), payoff \(u_t(a)\in[0,1]\), and decision gap \(G\) equal to the worst-row error of its certified kernel. Thus \(G\) is the minimum worst-row error. Fix a fine Bayes rule \(a(i)\), and put
\[
M_y=\max_a\sum_t\pi_tP_t(y)u_t(a),\qquad
v_{yi}=\sum_t\pi_tP_t(y)u_t(a(i)).
\]
For a stochastic candidate \(K\), let \(d_{ti}=Q_t(i)-(PK)_t(i)\) and \(e_t=\sum_i(d_{ti})_+\). Equal row mass makes \(e_t\) the row total variation even with this choice of residual sign. The payoff loss \(H=\sum_{ti}\pi_t d_{ti}u_t(a(i))\) satisfies
\[
G\le H\le\sum_t\pi_t e_t\le\max_t e_t .
\]

The first slack is the loss incurred by composing the fine rule with \(K\) on the report experiment. Since each row of \(K\) sums to one, it is \(H-G=\sum_{yi}K_{yi}(M_y-v_{yi})\). All terms are nonnegative. This slack vanishes exactly when \(K_{yi}>0\) implies \(v_{yi}=M_y\). Ties are allowed. A report with zero mass under the prior gives all actions score zero.

The second slack has nonnegative summands \(\pi_t[(d_{ti})_+-d_{ti}u_t(a(i))]\). For \(\pi_t>0\), a positive residual requires payoff one and a negative residual requires payoff zero. At zero residual either implication is vacuous. Thus intermediate payoffs require a zero residual. With scaled payoffs \(b_{ti}=\pi_tu_t(a(i))\), the same implications are \(d_{ti}>0\Rightarrow b_{ti}=\pi_t\) and \(d_{ti}<0\Rightarrow b_{ti}=0\); both hold automatically on a zero-prior row.

A candidate is minimax exactly when these support and residual conditions hold, \(e_t\le G\) for every row, and \(e_t=G\) on positive-prior rows. For necessity its worst error equals \(G\), so all intermediate inequalities are equalities. The last slack forces every prior-supported row to attain \(G\). For sufficiency the first two slacks vanish, the weighted error equals \(G\), and the row caps give worst error at most \(G\). In fact the row caps alone suffice once the lower bound \(G\) has been established. The additional conditions provide explicit restrictions on every minimax kernel before comparing worst errors.

For the grid fixture the fine rows are \((1/2,0,1/2,0)\) and \((0,1,0,0)\), reports group coordinates \((0,1)\) and \((2,3)\), and the prior is \((2/3,1/3)\) with two parameter-classification actions. At the first report the actions tie. The second report has only parameter-one mass and forbids output 1, using zero-based output indices. The exact minimax error is \(1/3\). The fixture tests all 400 two-row kernels with denominator three, including six distinct minimax kernels, by direct total variation and by replaying the matching decision bound.

[Lean](../../../lean4/BoundedLoss.lean) checks the equality chain, the support implication, the coordinate equivalence, and localization of a zero global variation slack. The displayed payoff identity and the finite-experiment argument connect these statements to the optimal set. [Rust](../../../code/rust/src/deficiency_lp/compression.rs) compiles the support restriction, weighted payoffs, and row bound from independently checked input. The resulting membership check uses exact integer residuals and rational bounds. [Tests](../../../code/rust/tests/task_compression.rs).
