# Minimax recovery within report fibers

Let \(p_t(x)\) be fine rows of common mass \(M>0\), with report fibers \(F_j\), masses \(r_{tj}\), and report map \(j(x)\). A fiber-preserving recovery is determined by \(k_x\ge0\) with \(\sum_{x\in F_j} k_x=1\). Its recovered row has masses \(r_{t,j(x)}k_x\).

Introduce overlap variables \(o_{tx}\ge0\), omitting target cells of mass zero. Minimize the common error allowance \(h\ge0\) under

\[
o_{tx}\le r_{t,j(x)}k_x,\qquad o_{tx}\le p_t(x),\qquad
\sum_x o_{tx}+h\ge M\quad\text{for each }t.
\]

The optimum probability error is \(h/M\). For any feasible kernel, choosing actual overlaps \(o_{tx}=\min(r_{t,j(x)}k_x,p_t(x))\) realizes its worst-row error as a feasible allowance. Conversely, each feasible recorded overlap is at most the actual overlap, so the reconstructed law has worst-row error at most \(h/M\). Equality at the optimum follows from the two comparisons.

## A prior certifying the restricted optimum

Add nonnegative slack variables to write the overlap caps as equalities, with slack coefficients \(+1\), and the budget rows as equalities with surplus coefficients \(-1\). Write \(-a_{tx},-b_{tx}\) for the dual prices of the two caps, \(\lambda_j\) for the fiber normalization prices, and \(w_t\) for the budget prices. The slack and error columns give \(a,b,w\ge0\) and \(W=\sum_t w_t\le1\). The overlap columns require \(w_t\le a_{tx}+b_{tx}\), and the recovery columns require \(\sum_t r_{t,j(x)}a_{tx}\le-\lambda_{j(x)}\).

For any fiber-preserving kernel, multiply the first column inequality by actual overlap, then bound each term by its corresponding cap. Summing the terms with \(a_{tx}\) and using the fiber normalization shows that total weighted overlap is at most \(-\sum_j\lambda_j+\sum_{t,x} b_{tx}p_t(x)\). Subtracting from \(MW\) gives the dual objective, a lower bound on weighted error in row-mass units. Pad any missing weight onto the first parameter. Row errors are nonnegative, so the lower bound persists. A verified zero duality gap and the minimax kernel's upper bound give equality under the padded prior. This prior is least favorable among priors for the fiber-preserving problem.

## A strict gap with unrestricted recovery

Use the [two-row experiment](../prior_fiber_recovery/README.md) with fine rows \((0,1,0,2)\), \((1,1,1,0)\) and report fibers \(\{0,1\}\), \(\{2,3\}\). Let \(x,y\) be recovery probabilities assigned to points zero and two by their respective report rows. The two errors in row-mass units are \(e_0=x+2y\) and \(e_1=|2x-1|+1-y\). Then \(e_0+2e_1=x+2|2x-1|+2\ge5/2\). Choosing \(x=1/2,y=1/6\) gives \(e_0=e_1=5/6\), hence restricted error \(5/18\). The unrestricted recovery from the earlier example attains worst-row error \(2/9\). Its equal-prior LP certificate provides the matching lower bound.

[Lean](../../../lean4/BoundedLoss.lean) checks reconstruction from a feasible overlap allowance and the coordinate and fiber inequalities used in the dual bound. The LP construction and normalization are given above. [Rust](../../../code/rust/src/deficiency_lp/compression.rs) checks the exact primal and dual certificate, replays the kernel on the original experiment, and independently solves the extracted prior with the fixed-prior fiber allocator. The [tests](../../../code/rust/tests/task_compression.rs) check the strict gap and compare the restricted result with direct grid enumeration on 15 subfamilies, including an unseen singleton report.
