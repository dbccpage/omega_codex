# Bounding the value of cross-fiber recovery

Consider finite fine rows \(p_t(x)\) of common mass \(M>0\) and deterministic report masses \(r_{tj}\). Write \(D_F\) for the optimum uniform error of recovery confined to the report fibers and \(D\) for the unrestricted optimum, both in probability units. A verified solution of the [restricted overlap LP](../minimax_fiber_recovery/README.md) gives a fiber-preserving kernel and a dual certificate with the same objective.

Use the restricted dual's normalization caps \(c_j=-\lambda_j\), recovery and target cap prices \(a_{tx},b_{tx}\ge0\), and budget prices \(w_t\ge0\) with sum \(W\le1\). For zero target cells take \(a_{tx}=b_{tx}=0\) and omit their overlap variables. On a recovery column \((j,x)\), the unrestricted score is \(s_{jx}=\sum_t r_{tj}a_{tx}\). The restricted dual guarantees \(s_{j(x),x}\le c_{j(x)}\). Repair the other columns by increasing each normalization cap to

\[
c'_j=c_j+\max_x(s_{jx}-c_j)_+.
\]

This is the smallest increase for each report with the remaining prices fixed. Every unrestricted column now satisfies its dual inequality. The overlap, slack, and error inequalities are unchanged because the normalization price appears only in the recovery columns. The objective of the repaired dual is the restricted optimum in mass units minus \(\sum_j(c'_j-c_j)\). Weak duality therefore gives

\[
\max\left(0,D_F-\frac{\sum_j(c'_j-c_j)}{M}\right)\le D\le D_F .
\]

The upper bound uses the original restricted kernel, which is also allowed in the unrestricted problem. If the penalty is zero, the same kernel attains the unrestricted optimum. A positive penalty measures the loss in this dual certificate. The bound applies to the supplied dual optimum, and it can leave an interval even when some other dual optimum would certify equality.

[Lean](../../../lean4/BoundedLoss.lean) checks the minimal column repair and the overlap price bound for any unrestricted stochastic recovery with the repaired caps. [Rust](../../../code/rust/src/deficiency_lp/compression.rs) checks the restricted LP certificate, expands its recovery column coefficients using exact integers, and returns the resulting interval. Its [tests](../../../code/rust/tests/task_compression.rs) compare the interval with independently solved full LPs on all 31 subfamilies of five rows and verify cases with a positive exact certificate and with a strict gap.
