# Projection Obstruction: Combined Mathematical Ideas

This note synthesizes the core mathematical ideas, identities, counterexamples, and scope terms across the dynamics/quantum, foundations/repair, and observation/computation lines on projection obstructions.

## 1. Unifying Principle: Report Fibers, Descent, and Terms

A projection or report $q : X \to Y$ compresses an underlying state or record space $X$ while a participant asks a target question $a : X \to A$.

- **Exact descent criterion.** A decoder on the attained reports exists if and only if $a$ is constant on every fiber of $q$:
  $$q(x) = q(x') \implies a(x) = a(x').$$
  Two records $x, x' \in X$ with $q(x) = q(x')$ and $a(x) \neq a(x')$ witness failure of $q$ for task $a$.
- **Cost separation.** Fiber constancy establishes existence of a decoder on attained reports, not its computational cost. The identity report $q = \mathrm{id}_X$ preserves every answer while leaving the full computation to the decoder. Any claimed improvement requires specifying an encoding, a uniform algorithm, an input family, and a total cost bound (including failed searches and verification).
- **Explicit terms.** Every obstruction or descent claim holds on declared terms: the record set $X$, report $q$, target answer $a$, dynamics or transition semantics, allowed repair or comparison class, coefficient/norm structure, and cost measure.

---

## 2. Dynamics and Quantum Leakage

A projection can discard information that governs future evolution even when the retained initial state is identical.

### 2.1 Retraction Memory Curvature
Let $P$ be a retraction and $\Phi_t$ a full evolution. Comparing $P\Phi_{t+s}$ with $P\Phi_t P\Phi_s$ tests whether resetting to the retained state at intermediate time $t$ alters the final outcome.
- For a parabola retraction under rotation at equal steps $h \in \{0.01, 0.0001\}$, $(P\Phi_{2h} - P\Phi_h P\Phi_h)/h^2$ approaches $(-3, -6)$ numerically, witnessing nonzero retraction memory curvature; independent variation of $t$ and $s$ is needed away from the diagonal $t = s$.

### 2.2 Finite Hilbert Leakage Identity
On a finite-dimensional Hilbert space with an orthogonal projector $P$ and a self-adjoint operator $A$, direct algebraic expansion gives:
$$PA^2P - (PAP)^2 = PA(1 - P)AP = \bigl((1 - P)AP\bigr)^*\bigl((1 - P)AP\bigr) \succeq 0.$$
The right-hand side is positive semidefinite and measures leakage out of the retained subspace under $A$.
- **Countermodel.** In $\mathbb{C}^2$, let $P$ project onto the first coordinate and let $A$ swap the two coordinates. Then $PAP = 0$ while $PA^2P = P$. This obstructs recovering the square of the projected operator (or higher moments of the compressed dynamics) from the compressed operator $PAP$ alone.
- **Scope.** Extending this identity to infinite-dimensional operators requires explicit domain and boundedness terms.

### 2.3 Correlation, Matching Disjointness, Sheaf Coboundaries, and Indefinite Metrics
- **Extensive correlation bounds.** Adding local edge information over a matching requires explicit disjointness of edges as a term, together with a finite matching witness and declared quantum-host hypotheses.
- **Sheaf residuals and orientation.** On a triangle with identity restriction maps and cyclic orientation, the edge vector $(1, 1, -2)$ is exact—it is the coboundary of vertex values $(0, 1, 2)$—whereas $(1, 1, 1)$ has nonzero circulation and acts as a separating control. Interpreting any residual requires specifying both restriction maps and orientations.
- **Indefinite supermetrics.** In an indefinite inner-product space (such as DeWitt superspace), a subspace can intersect its own orthogonal complement, as illustrated by a null line in two-dimensional Minkowski space; distinguishing a quotient from a chosen horizontal section requires checking the relevant geometric and functional setting.

---

## 3. Marginal Loss, Cochain Repair, and Presentation Change

### 3.1 Identical Marginals with Distinct Correlations
Two joint distributions can share identical single-node marginals while differing in joint correlations:
- A non-product joint distribution can have exact residual $(1, -1, -1, 1)/8$ relative to the product distribution (with $\ell_1$ residual sum $1/2$ and total variation distance $1/4$), whereas the product distribution has zero residual. A marginal-only summary cannot answer joint correlation questions.

### 3.2 Cochain Repair vs. Optimizer Mismatch
Given a defect $\omega$ and allowed repairs $d_0 s$, compare $\omega$ with $\omega - d_0 s$ under a declared norm and repair set. A closed but non-exact defect is an obstruction to elimination within that repair class; the optimizer, objective norm, and equivalence class are distinct pieces of data.
- **Weighted-maximum counterexample.** On an oriented triangle with defect $(1, 0, 0)$ and edge weights $(1, 2, 2)$, every attainable residual $(r_1, r_2, r_3)$ satisfies $r_1 + r_2 + r_3 = 1$. If the weighted maximum error is at most $M$, then $|r_1| + |r_2| + |r_3| \le M + M/2 + M/2 = 2M$, forcing $M \ge 1/2$. The residual $(1/2, 1/4, 1/4)$ attains this exact minimum $M = 1/2$, whereas a weighted least-squares solver returns approximately $(2/3, 1/6, 1/6)$ with weighted maximum $2/3$. This obstructs treating a least-squares optimizer as optimal for a weighted-maximum task. (Finite checks do not by themselves determine behavior across growing families.)

### 3.3 Chain Retractions and Coefficient / Presentation Changes
- **Retractions without deformation retracts.** For chain maps $i : D \to C$ and $r : C \to D$ with $r i = 1_D$, $ir$ is idempotent and $\epsilon = 1_C - ir$ is a chain map, but a homotopy witness $h$ satisfying $\epsilon = dh + hd$ is an additional datum. On a discarded two-term summand with zero differential ($d = 0$), $dh + hd = 0$ for every $h$, so $\epsilon$ cannot equal $dh + hd$.
- **Presentation dependence.** Changing coefficients, gauge, degree, carrier, or norm can make an obstruction disappear: for multiplication by $2$, the equation $2x = 1$ has no solution over $\mathbb{Z}$ yet is solvable over $\mathbb{Q}$. Reporting that an obstruction vanished must record the change of presentation and its comparison map.

---

## 4. Computational Execution Reports and Non-Faithful Quotients

### 4.1 Execution States and Prefix Limits
A finite-presentation operational model separates distinct behaviors—completion, refusal, resource exhaustion, awaiting input, quiescence, cycling, and productive continuation—each requiring concrete transition semantics. Finite prefixes describe potential extensions, while establishing productive infinite behavior requires an extension law or witness beyond any single finite prefix.

### 4.2 Halting Bit as a Non-Faithful Quotient
Mapping full runs to a binary stopping observation collapses distinct operational answers on the same fiber:
- **Stopped fiber.** A completed run and a refused run both report “stopped,” yet differ on whether a valid result was produced.
- **Non-stopping fiber.** A cycling run and a productive non-stopping run share the “not stopped” report, yet differ on whether productive progress occurs.

Thus the stopping bit alone obstructs recovering either operational answer. Moreover, distinguishing types of non-stopping behavior does not by itself yield a new undecidability result: that requires an effective reduction, explicit encodings of inputs and outcomes, and verification that the reduction preserves the decision question.
