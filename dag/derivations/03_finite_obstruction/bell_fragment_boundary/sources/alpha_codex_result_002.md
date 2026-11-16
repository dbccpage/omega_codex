### RESULT 002 — Composition determines feasibility; selection needs an admission

**1. System and theorem.** The constraint calculus uses rational coefficients. An open system has finite boundary coordinates \(b\), private coordinates \(i\), rational matrices and vectors, and constraints
\[
Eb+Fi=e,\qquad Gb+Hi\ge g;\qquad
R_S=\{b:\exists i,\ Eb+Fi=e,\ Gb+Hi\ge g\}.
\]
Coordinate sets are finite; their value sets can be infinite. Give the system a question type **Behavior** or **Reconstruction(target, records, receipt)**. Both types admit feasibility predicates and witness requests. A failed reconstruction test concerns its declared target.

For matching interfaces \(Y\), rename private coordinates apart and form the fiber product, then hide \(Y\):
\[
R_{T\circ S}(x,z)\iff\exists y,\ R_S(x,y)\land R_T(y,z).
\]
An interface receipt supplies any permitted coordinate isomorphism. Independent composition is Cartesian product. Associativity follows because either bracketing expands to
\(\exists y,z,\ R_S(x,y)\land R_T(y,z)\land R_U(z,w)\).
Renaming hidden variables gives the declared isomorphism. Only the identified interface variables are shared.

Permit finite networks built from these operations and rational affine constraints, with feasibility as the Boolean observation. **Two systems with the same question and boundary types are interchangeable in every such network iff their boundary relations agree.** Equality is preserved by product, conjunction and existential elimination. Conversely, a rational point in their symmetric difference gives a singleton probe \(b=b_*\) that distinguishes them.

This is relative minimality for answering all permitted feasibility tests: every sufficient summary must distinguish unequal relations. The comparison order is information loss by factorization, with no claim about encoding length. If contexts are restricted to unconstrained caps, products, coordinate permutations and forgetting, \(\{0\}\) and \(\{1\}\) become indistinguishable. Integrality constraints fall outside this rational linear language. Restricting final probes to integers alone is insufficient if rational affine contexts remain: \(u=3b\) followed by \(u=1\) detects \(b=1/3\). Product probes include singletons and retain completeness.

**2. Explicit gluing.** On the supplied square, write \((s,u,t,v)=(A_0,B_0,A_1,B_1)\). The two potential-reconstruction fragments have
\[
u-s=1,\ t-u=1;\qquad v-s=1,\ t-v=2.
\]
Elimination gives \(R_1=\{(s,t):t-s=2\}\) and \(R_2=\{(s,t):t-s=3\}\). Each is feasible; identifying both endpoint potentials gives an empty relation. The actual path totals remain 2 and 3.

Noisy Bell also has a two-fragment failure. Admit a *candidate* shared \(B_0B_1\) distribution \((1+rb_0b_1)/4\), with uniform marginals and correlation \(r\). One fragment reconstructs the contexts involving \(A_0\), the other those involving \(A_1\). Nonnegative triple weights give the exact boundary intervals
\[
R_0=[2c-1,1],\qquad R_1=[-1,1-2c].
\]
Necessity follows from the pointwise inequalities
\(a(b_0+b_1)-b_0b_1\le1\) and
\(a(b_0-b_1)+b_0b_1\le1\), respectively, and \(|r|\le1\).
Sufficiency is witnessed by
\[
q_\pm(a,b_0,b_1)=\frac{1+ca(b_0\pm b_1)+rb_0b_1}{8}.
\]
Here \(a,b_0,b_1\in\{-1,1\}\) label the eight weights. They have the required marginals and are nonnegative exactly on the respective intervals. Thus at \(c=3/5\) the intervals \([1/5,1]\) and \([-1,-1/5]\) are disjoint. A 2+2 context split suffices even with full support. The shared pair is explicitly a reconstruction interface.

| Test | Retained physical behavior | Reconstruction | Separate diagnostic |
|---|---|---|---|
| Clock square | Both path records | No common endpoint potential | \(z=(1,1,-1,-1),\ z^Td=0,\ z^Tw=-1\) |
| Bell \(c=3/5\) | Four normalized tables, uniform overlaps | No positive assignment joint | Deterministic CHSH \(\le2\), observed \(12/5\) |
| Product of these tests | The independent records and tables | Empty | Both typed certificates |

Emptiness retains the Boolean infeasibility answer and loses its cause. Further conjunction-based gluing stays infeasible. Store a separate record *(question, input identity, coefficient domain, matrix, right-hand side, certificate)* for each test. Composition carries these records with origin labels and rechecks their equations against the retained inputs. The relation alone cannot recover them.

**3. Allowed behavior family.** Use all finite rational non-signalling conditional tables \(\mathcal N_{\mathbb Q}\). Relabellings biject local inputs and outputs. Refinements duplicate inputs and split outcomes through local rational stochastic kernels whose declared forgetting map recovers the old outcome. Clock refinements subdivide edges with increments summing to the old increment. Admit rational Bell mixtures on a fixed clock interface using input-independent shared randomness, and independent resource products. Operations respect the separate clock and Bell types.

A wiring has finitely many one-use boxes in a declared acyclic dependency order. Each side chooses each input and its final output using its own external input, earlier local outputs and admitted randomness. There is no communication or postselection. Extra shared resources require their joint law; independence cannot be inferred from separate marginals.

For product resources, a transcript probability is a product of conditional table entries. Summing Bob's outcomes in reverse dependency order replaces each factor by its Alice marginal, independent of Bob's inputs. Iteration proves no signalling to Alice; interchange the sides for the converse. Nonnegativity, normalization and rationality survive finite sums, products and mixtures. This proves closure of \(\mathcal N_{\mathbb Q}\) for this language.

The isotropic slice is smaller: discarding both outputs and returning \(+1,+1\) gives a biased deterministic table outside it. This also takes CHSH from 0 for \(p_0\) to 2, refuting unrestricted CHSH monotonicity.

Let \(\mathcal G_{\mathbb Q}\) contain finite rational path-labelled graphs, with vertex gluing by receipts, disjoint union and edge subdivision. Then \(\mathcal G_{\mathbb Q}\times\mathcal N_{\mathbb Q}\) is a closed countermodel containing the fixed holonomy \(-1\), every \(p_c\), and PR \(p_1\). Closure cannot exclude an admitted generator.

A second comparison family uses finite-dimensional quantum preparations and local instruments over \(\mathbb C\), with tensor products and the trace probability rule explicitly supplied, retaining rational output tables. It is closed under these operations by tensoring preparations, conditionally composing local instruments and averaging preparations.
For a finite realization, set
\[
Z=\operatorname{diag}(1,-1),\ X=\begin{pmatrix}0&1\\1&0\end{pmatrix},
\quad \rho=(|00\rangle+|11\rangle)(\langle00|+\langle11|)/2.
\]
Alice measures \(Z,X\); Bob uses effects \([I\pm c(Z+(-1)^yX)]/2\). Their determinant is \((1-2c^2)/4\); they are positive when \(2c^2\le1\). The trace rule gives \(p_c\) exactly. At \(3/5\) all matrix entries are rational, the determinant is \(7/100\), and CHSH is \(12/5\).

**4. One proposed operational admission.** Require information causality (IC) for every finite protocol: independent uniform bits \(D_0,\ldots,D_{N-1}\), an independent requested index \(K\), resources independent of these inputs, and a classical message \(M\in\{0,1\}^m\) from Alice to Bob, with no return channel, satisfy
\[
\sum_i I(D_i:G\mid K=i)\le m.
\]
This bounds recoverable information by communication capacity. It admits classical message channels, independence assumptions, real logarithms and an unbounded schema of finite tasks. These communication channels extend the preceding wiring language.

PR violates it finitely. With bits \(\alpha\oplus\beta=xy\), choose \(x=D_0\oplus D_1,\ y=K\), send \(M=D_0\oplus\alpha\), and output \(G=M\oplus\beta=D_K\). The sum is \(2>1\).

Quantum resources satisfy IC: defer Bob's local processing; data processing and the entropy chain rule give
\(\sum_i I(D_i:G\mid K=i)\le I(D:MB)\le H(M)\le m\);
the second inequality uses \(I(D:B)=0\) and a classical message. Thus the displayed quantum violation survives. The PR countermodel proves IC is an additional restriction. [Primary proof](https://arxiv.org/abs/0905.2292)

The two closed comparison families therefore disagree on PR while retaining \(p_{3/5}\) and the fixed clock. The rules underdetermine physical admissibility. Quantum-family uniqueness from IC remains unproved here; empirical justification of IC is a further obligation. The product admissions let \(c\) vary with \(w\) fixed, so no clock–Bell coupling is selected.

| Ledger | Content |
|---|---|
| SUPPLIED | Rational constraints, typed interfaces and probes; independent resources and causal wiring rules; the quantum comparison model; proposed IC |
| DERIVED | Compositional completeness, explicit empty gluings, full-family closure, PR countermodel, rational quantum realization, finite IC violation |
| INTERPRETED | Boundary relations answer feasibility; separate certificates explain particular failures; IC constrains communication tasks |
| CONJECTURED | No conjecture is needed for these deductions; physical selection and any clock–Bell coupling remain open |

The bottom appendix records the checked Lean kernel and bounded arithmetic checks; the general wiring and quantum entropy arguments above are written proofs.

---

## PROMPT 001

What is the simplest calculus of witnessed differences, projection, retraction, and obstruction that can accommodate both unequal accumulated clock readings and Bell correlations?

Presuppose no ambient space, universal time, global state, external observer, or field. Every carrier and comparison must be explicitly admitted or constructed.

Give the minimal primitives, their composition rule, and a finite example. Explain whether the two phenomena involve the same obstruction or different ones. Identify exactly what must be added to obtain physical predictions.

Separate derived results, supplied assumptions, and conjectures. Maximum 500 tokens. No literature survey.

---
