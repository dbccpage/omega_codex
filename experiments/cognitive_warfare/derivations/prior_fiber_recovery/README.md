# Fixed-prior recovery within report fibers

Let \(p_t(x)\) be fine rows of common mass \(M>0\). A deterministic report partitions the fine alphabet into nonempty fibers \(F_j\), with report masses \(r_{tj}=\sum_{x\in F_j}p_t(x)\). Let the prior weights \(w_t\) be nonnegative with sum \(W>0\). Restrict recovery row \(k_j\) to a probability law on \(F_j\).

For \(x\in F_j\), the recovered mass in parameter row \(t\) is \(r_{tj}k_j(x)\). When \(r_{tj}=0\), the target and recovered mass on the fiber are both zero. Otherwise put \(p_{tj}(x)=p_t(x)/r_{tj}\). Both restricted rows have mass \(r_{tj}\), so variation scales by \(r_{tj}\) and adds over the disjoint fibers. The prior-weighted error is

\[
\frac1{MW}\sum_j\sum_{t:r_{tj}>0}w_t r_{tj}\,\operatorname{TV}(k_j,p_{tj}).
\]

Each \(k_j\) appears only in its own summand. The minimum is the sum of the fiber minima, attained by combining their minimizing rows. In each positively weighted fiber, the [fixed-prior marginal allocator](../prior_erasure_marginals/README.md) applies with conditional targets \(p_{tj}\) and prior numerators \(w_t r_{tj}\). A fiber that is unvisited under the prior contributes zero for every choice of its recovery row.

This value is an upper bound for unrestricted fixed-prior deficiency. The inequality can be strict. Report the pairs \(\{0,1\}\) and \(\{2,3\}\) for fine rows \((0,1,0,2)\) and \((1,1,1,0)\) under equal prior weights. The two fiber minima in weighted row-mass units are \(1/2\) and \(1\), giving restricted error \(1/4\). Unrestricted recovery rows \((1/2,1/3,1/6,0)\) and \((0,1/3,0,2/3)\) give row errors \(2/9\) each. The full weighted LP independently certifies optimality of \(2/9\) in this example.

[Lean](../../../lean4/BoundedLoss.lean) checks residual scaling, interchange of the two finite sums, and attainability of the sum of minima for independently minimizing fiber rows. [Rust](../../../code/rust/src/deficiency_lp/compression.rs) computes the restricted optimum with exact rational arithmetic and returns its kernel. It uses the same marginal allocator as complete erasure. The [tests](../../../code/rust/tests/task_compression.rs) compare the result against exhaustive grid search at all relevant conditional breakpoints for a two-fiber fixture with an additional unseen report. They replay the full weighted error and independently solve the unrestricted counterexample.
