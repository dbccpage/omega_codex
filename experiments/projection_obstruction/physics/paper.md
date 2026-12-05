# Projection in dynamics and quantum models

**Statement** A projected model can lose components relevant to later dynamics. The finite Hilbert leakage identity identifies one such component.

**Holds On (Terms)** A finite Hilbert space, orthogonal projector and self-adjoint operator for the leakage identity. Other examples have their own stated models.

**Discharges / Extends** Algebraic expansion proves the displayed finite identity. Source review records a numerical retraction example.

**Counterexamples / Excluded Scope** countermodel: projection onto one coordinate and a swap operator have zero compressed operator and nonzero leakage. obstructs: recovering the projected square from the square of the compressed operator.

**Lean / Rust / Receipt Pointers** [Finite lift source and ledger](../sources/020_finite_hilbert_lift_adequacy/finite_hilbert_lift_adequacy_claim_ledger.md) · [Source review](../sources/README.md). No new Lean proof is claimed.

A projection can discard information that matters later, even when the retained initial state is identical. The answer depends on the chosen state space, dynamics, readout and cost. This paper collects the source packages on memory, correlation, quantum truncation, predictive coding, and gravitational configuration space.

## Memory after a retraction

Let $P$ be a retraction and $\Phi_t$ a full evolution. Comparing $P\Phi_{t+s}$ with $P\Phi_t P\Phi_s$ asks whether resetting to the retained state at the intermediate time changes the outcome. The source review evaluates a parabola retraction under rotation. For equal steps $0.01$ and $0.0001$, the direct-minus-split difference divided by the step squared approaches $(-3,-6)$. This is a finite numerical check of that example. Independent variation of the two steps is needed to check the stated two-variable remainder away from the diagonal. [PO-005](../sources/005_projection_memory_curvature/projection_memory_curvature.md) · [Review](../sources/README.md#other-comparisons-worth-running)

## Correlation and discarded Hilbert components

The correlation package asks when local edge information can be added over a matching of disjoint edges. Disjointness is a term of the proposed extensive bound. The source's supplied numeric Lean skeleton does not itself construct such a matching. A finite matching witness and the quantum-host hypotheses remain separate obligations. [PO-004](../sources/004_extensive_correlation_information/extensive_correlation_information.md)

For a finite Hilbert space, an orthogonal projector $P$, and a self-adjoint operator $A$, direct expansion gives

$$PA^2P-(PAP)^2=PA(1-P)AP=((1-P)AP)^*((1-P)AP).$$

The right side is positive semidefinite. It records leakage from the retained subspace under $A$. Take $P$ onto the first coordinate in $\mathbb C^2$ and let $A$ swap the coordinates. Then $PAP=0$ while $PA^2P=P$. This counterexample obstructs inferring the square of the compressed dynamics from the compressed operator alone. Extending the identity to an infinite-dimensional operator requires domain and boundedness terms. [PO-020](../sources/020_finite_hilbert_lift_adequacy/finite_hilbert_lift_adequacy.md)

## Modeling comparisons

The predictive-coding paper proposes a sheaf comparison. Its worked triangle labels $(1,1,-2)$ non-exact, but with identity restrictions and cyclic orientation it is the coboundary of vertex values $(0,1,2)$. The vector $(1,1,1)$ has nonzero circulation and is a separating control. Explicit restriction maps and orientations are required before interpreting a residual. The source's general claims about networks and quantum channels require their own proofs and hypotheses. [PO-010](../sources/010_sheaf_predictive_coding_and_quantum_monotone_metrics/sheaf_predictive_coding_and_quantum_monotone_metrics.md) · [Review](../sources/README.md#other-comparisons-worth-running)

The DeWitt paper considers the indefinite supermetric and the distinction between a quotient and a chosen horizontal section. An indefinite form can have a subspace that meets its orthogonal complement, as a null line in two-dimensional Minkowski space shows. Whether a particular gravitational configuration has the asserted degeneracy requires the relevant geometry and functional setting. [PO-021](../sources/021_dewitt_superspace_case_study/dewitt_superspace_case_study.md)
