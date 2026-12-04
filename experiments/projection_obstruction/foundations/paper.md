# Reports, repair, and presentation change

**Statement** Report fibers determine which answers descend, and a repair depends on its allowed transformations and cost.

**Holds On (Terms)** A fixed record set, report, target answer, repair class and cost measure. The triangle uses real residuals and a weighted maximum.

**Discharges / Extends** The triangle calculation establishes the stated $1/2$ minimum. The original package records the solver replay.

**Counterexamples / Excluded Scope** countermodel: the source solver returns maximum $2/3$ on that triangle while a legal repair attains $1/2$. obstructs: treating its least-squares answer as the weighted-maximum optimum.

**Lean / Rust / Receipt Pointers** [Source review and runnable fixture](../sources/README.md#first-experiment--which-repair-minimizes-the-largest-edge-error) · [report descent Lean](../../../fm/lean/ReportDescent.lean).

A report compresses an underlying record. Let $q:X\to Y$ be the report and $a:X\to A$ the answer a participant needs. An answer on the attained reports exists exactly when $q(x)=q(x')$ implies $a(x)=a(x')$. If two records share a report but require different answers, they witness failure of that report for that task. The records, report, answer and comparison class are part of the terms. This common test connects the source packages while leaving their different models visible. [Report descent](../../../fm/lean/ReportDescent.lean)

## Local data and global differences

In the dashboard example, two joint distributions have identical one-node marginals but different correlations. The source review gives an exact residual vector $(1,-1,-1,1)/8$ for the non-product distribution, with absolute sum $1/2$ and total variation $1/4$. The product distribution gives zero. A dashboard retaining only those marginals therefore cannot answer every question about the joint distribution. Which residual is relevant depends on the chosen task and weights. [PO-002](../sources/002_projection_residuals_ai_governance/projection_residuals_ai_governance.md) · [Review](../sources/README.md#other-comparisons-worth-running)

A cochain model makes repair explicit. Given a defect $\omega$ and a coboundary $d_0s$, compare $\omega$ with $\omega-d_0s$ under a declared norm and allowed set of repairs. A closed but non-exact defect supplies an obstruction to eliminating it by such a repair. An optimizer, a score, and an equivalence class are distinct pieces of data.

For the oriented triangle with defects $(1,0,0)$ and weights $(1,2,2)$, all attainable residuals have sum one. The supplied solver minimizes a weighted squared error and returns approximately $(2/3,1/6,1/6)$, whose largest weighted component is $2/3$. The residual $(1/2,1/4,1/4)$ gives maximum $1/2$. Conversely, if each weighted absolute error is at most $M$, the unweighted residuals sum to at most $M+M/2+M/2=2M$. Their sum is one, so $M\ge1/2$. This establishes the optimum for the stated weighted maximum task and obstructs treating that solver as a solver for it. A finite experiment alone does not establish the behavior of every growing family. [PO-014](../sources/014_finite_and_infinite_as_observer_relative_regimes_of_obstruction/finite_and_infinite_as_observer_relative_regimes_of_obstruction.md) · [Reproduction and counterexample](../sources/README.md#first-experiment--which-repair-minimizes-the-largest-edge-error)

## Retraction and changed presentations

For chain maps $i:D\to C$ and $r:C\to D$ with $ri=1_D$, the endomorphism $ir$ is idempotent and $\epsilon=1_C-ir$ is a chain map. A homotopy $h$ satisfying $\epsilon=dh+hd$ supplies a deformation-retract witness. A split retraction alone leaves that witness open. Compare a discarded two-term summand with identity differential to one with zero differential. In the latter, $dh+hd=0$ for every $h$, so it cannot equal the identity. [PO-017](../sources/017_retraction_obstruction_calculus/retraction_obstruction_calculus.md)

A change of presentation can change the obstruction being reported. For the map $[2]$, the integer equation $2x=1$ has no solution, while the rational equation does. A report that an obstruction vanished must retain the change of coefficients. Gauge change, degree change, carrier change, coefficient change, and norm change have different terms and require separate comparison maps. [PO-018](../sources/018_presentation_change_calculus/presentation_change_calculus.md)

The original packages retain further statements, ledgers and proposed checks. Their presence here records the source; it does not add a new Lean proof or a new claim about physical observations.
