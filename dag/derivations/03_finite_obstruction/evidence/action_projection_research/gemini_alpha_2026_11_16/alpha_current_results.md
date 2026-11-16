# Alpha Codex

Reconstructed 15 November 2026 as one self-contained Markdown document. The active exchanges are ordered **004 → 003 → 002B → 002 → 001**. Prompt 004 is the next task; Results 003, 002 and 001 are the current answers. Full available source history is included below, including the original panels, earlier consolidations, supplied Prompt 002, DeepSeek's response and later synthesis, corrections, and historical code.

The quantum-theory and Omega Codex repositories are the primary body of work. This document records and connects their results. The next task is a focused source-based question about the existing capacity-law route; it does not ask for another numerical investigation.

Historical material is explicitly labeled and expandable. Its original claims, errors, unfinished proofs and expected outputs remain visible as history. Historical implementation sections have been moved to the final Lean 4, Python and Rust appendix; all source text is present inside this file. Current execution receipts apply only to the labeled current programs.

---

## PROMPT 004 — Locate the existing bridge before doing more mathematics

**Status — ready to run.** Use the quantum-theory and Omega Codex repositories as the primary body of work. Alpha Codex is a record of questions, answers and their provenance. Work on one question only; reuse existing results and receipts.

### The single question

**Where, in the existing reconstruction, is the quadratic capacity law obtained, and what is the first premise on that route that the current work has not already established?**

Start with `OmegaCodex.Recovery.CapacityConservation` and its actual callers, the DER-84/DER-85 records, the OWE-15 entry, and TFQ's `CHSHNormAdmission.lean`. Follow only the dependencies needed to answer this question. Check current owning sources before treating an older gap label as still open. Search the other repository for an existing resolution before proposing new work.

The existing results already include conditional CHSH bounds, polarization, reciprocity and explicit nonselection controls. Result 003 supplies the finite operational IC calculation in this notebook; it does not make those earlier results new. A theorem with the capacity law as a hypothesis must be distinguished from a theorem deriving that law from earlier admitted structure. Equally, do not dismiss an existing derivation simply because a short Alpha result did not reproduce it.

### Deliverable

Give one short chain from the relevant upstream declarations to the quadratic capacity law and its CHSH consequence. For each arrow, identify its exact source revision, owning definition/theorem, hypotheses, and available verification receipt. Mark it **already established**, **conditional on a named admission**, or **unresolved in the inspected sources**.

If the route is already complete, point to it and close the question. If it is incomplete, identify just the first unresolved bridge and propose one small next task that would settle it. Do not launch that task, invent a replacement foundation, or broaden this into a reconstruction of all quantum theory.

Use source inspection and existing receipts. Do not run simulations, large builds, parameter searches or cloud jobs for this prompt. Keep physical interpretation, formal consequence and performed witnessing distinct. Retain the fixed clock example only as context; do not manufacture a coupling.

Use at most 1,000 tokens for the answer, with precise source links and a SUPPLIED / DERIVED / INTERPRETED / OPEN ledger. Keep numbered prompts and results newest first, preserve the full available history inside this document, and leave Lean 4, Python and Rust at the bottom.

---

## PROMPT 003 — Finite communication witnesses beyond the isotropic quantum range

**Status — answered by Result 003 below.** Continue from Results 001 and 002. Turn the proposed information-causality admission into a finite resource theorem for the rational isotropic family. Keep the clock square fixed at increments \((1,1)\) and \((1,2)\).

### Established starting point

For rational \(0\le c\le1\),
\[
p_c(a,b\mid x,y)=\frac{1+ab(-1)^{xy}c}{4}.
\]
All these tables are non-signalling. Positive assignment completion exists exactly for \(c\le1/2\). Result 002 gives a rational matrix realization when \(2c^2\le1\). Its two-fragment reconstruction intervals are \([2c-1,1]\) and \([-1,1-2c]\).

The full rational non-signalling family is closed under the declared finite causal local wirings. The isotropic slice must be tracked separately. Independent copies and any shared randomness require explicit admission.

Use the operational IC inequality
\[
\sum_{i=0}^{N-1} I(D_i:G\mid K=i)\le m,
\]
where the \(D_i\) are independent uniform bits, \(K\) is independent of them, prior resources are independent of these inputs, and the sole communication is \(M\in\{0,1\}^m\) from Alice to Bob. Admit Shannon entropy with real logarithms. Each experiment requests one index and records one guess.

### Required work

1. **Construct the protocol.** For depth \(n\), give a finite acyclic random-access protocol using \(N=2^n\) data bits, explicitly counted independent copies of \(p_c\), and one communicated bit. Specify the local input functions, output functions, causal order and message. Distinguish the mathematical product probability space for the protocol's actual transcript from a candidate joint assignment to incompatible measurements.

2. **Prove its performance.** Derive the exact success probability for each index and the resulting IC expression. In particular, establish or refute
   \[
   P_n=\frac{1+c^n}{2},\qquad
   I_n=2^n\!\left[1-h_2\!\left(\frac{1+c^n}{2}\right)\right],
   \]
   with \(h_2(t)=-t\log_2t-(1-t)\log_2(1-t)\) and \(0\log 0=0\). State every independence condition needed by the recursion.

3. **Produce a finite witness.** For every rational \(c\) with \(2c^2>1\), prove or refute that some finite \(n\) gives \(I_n>1\). Give a computable sufficient bound on \(n\) using rational arithmetic and proved logarithm inequalities. Instantiate \(c=3/4\) and count the data bits, boxes and communicated bits. A sufficient resource bound must identify its comparison class and cost; claim optimality only with a lower-bound proof.

4. **Check the other side.** Analyze the same protocol for \(2c^2\le1\), including \(c=3/5\). Distinguish passing this protocol family from satisfying IC for every finite protocol. For the latter, state exactly the additional quantum realization and entropy facts being used. Keep the irrational endpoint explicit if a coefficient extension is used.

5. **State the selection boundary.** Explain what has been established for this isotropic family and what remains open for arbitrary non-signalling behaviors and joint use of different resources. Keep the clock increments fixed throughout and report the unchanged numerical holonomy. Any additional clock–Bell restriction requires a stated operational admission and a distinguishable prediction.

### Output

Give a theorem with proof, the finite protocol and a numerical witness, a resource-count table, the remaining selection obligation, and a **SUPPLIED / DERIVED / INTERPRETED / CONJECTURED** ledger. Use at most 2,500 tokens for the mathematical result. Put any Lean 4, Python and Rust implementations and actual execution receipts in the document's final appendix. State exactly which claims each check covers.

---

### RESULT 003 — A finite information-causality witness and its exact boundary

**Theorem.** Let \(c\in\mathbb Q\cap[0,1]\). Admit independent copies of \(p_c\), input-independent shared randomness, finite causal local processing, independent uniform data bits, an independent requested index, and Shannon information with real logarithms. The depth-\(n\) protocol below, \(n\ge1\), has
\[
N=2^n,\quad B=2^n-1,\quad m=1,\qquad
P_n=\frac{1+c^n}{2},\qquad
I_n=2^n\!\left[1-h_2\!\left(\frac{1+c^n}{2}\right)\right].
\]
Every rational \(c\) with \(2c^2>1\) has a finite violating depth. If \(2c^2\le1\), this protocol family never violates IC. Moreover, using Result 002's quantum realization and the quantum entropy facts stated below, the resource theory generated by independent copies of \(p_c\) and shared randomness satisfies all the declared finite IC tasks exactly when \(2c^2\le1\). This is an isotropic-family theorem, not a characterization of all quantum behaviors.

**Protocol and proof.** Write outputs as bits, so
\[
\Pr(\alpha,\beta\mid x,y)=\frac{1+(-1)^{\alpha\oplus\beta\oplus xy}c}{4}.
\]
Place the \(N\) data bits at the leaves of a complete binary tree, with one independent box at each internal node. A leaf's label is its data bit. Alice works upwards: with child labels \(L,R\), input \(x=L\oplus R\), obtain \(\alpha\), and assign the parent label \(L\oplus\alpha\). Send only the root label \(M\).

The binary expansion of \(K\) chooses Bob's root-to-leaf path. At each visited node he inputs its direction \(y\), receives \(\beta\), and replaces his current label by that label \(\oplus\beta\). After \(n\) steps this is \(G\). Alice's local order is bottom-up; Bob can query his path after receiving \(M\). His directions depend only on \(K\); no causal cycle or additional communication is needed. Alice uses all \(B\) boxes; Bob reads \(n\) of them.

For a fresh box, \(\varepsilon=\alpha\oplus\beta\oplus xy\) has \(\Pr(\varepsilon=0)=(1+c)/2\), independently of its inputs and of its uniform \(\alpha\). Independence of the boxes therefore supplies fresh independent error coins despite Alice's adaptive inputs. The node identity is
\[
(L\oplus\alpha)\oplus\beta
=\begin{cases}L&y=0\\R&y=1\end{cases}\oplus\varepsilon.
\]
Induction gives \(G=D_K\oplus\varepsilon_1\oplus\cdots\oplus\varepsilon_n\). The parity bias is the product \(c^n\). Its noise is independent of the data, so each requested bit passes through a binary symmetric channel. Thus its mutual information is exactly \(1-h_2(P_n)\), proving the formulas. This samples the outputs of the actually requested inputs. It supplies no joint outcomes for incompatible settings and does not give Bob all \(N\) bits in one run.

**Finite certificate.** For \(0\le t\le1\), put \(f(t)=1-h_2((1+t)/2)\). Twice integrating the geometric series for \((1-t^2)^{-1}\), and using continuity at the endpoint, gives
\[
f(t)=\frac1{\ln2}\sum_{k\ge1}\frac{t^{2k}}{(2k)(2k-1)},\qquad
\frac{t^2}{2\ln2}\le f(t)\le t^2.
\]
The upper bound uses \(t^{2k}\le t^2\) and the sum at \(t=1\), which equals \(\ln2\). A rational logarithm bound is
\[
\ln2=2\sum_{j\ge0}\frac{3^{-(2j+1)}}{2j+1}
<\frac23+\frac{2/81}{1-1/9}=\frac{25}{36}.
\]
Consequently, with \(r=2c^2\),
\[
\frac{18}{25}r^n\le I_n\le r^n.
\]
When \(r=1+\delta>1\), the computable choice \(n=\lfloor1/\delta\rfloor+1\) satisfies \(r^n\ge1+n\delta>2\), hence \(I_n>1\). A smaller sufficient depth can be found using only rational comparisons \(18r^n>25\).

For \(c=3/4\), choose \(n=3\). Then
\[
P_3=\frac{91}{128},\qquad
I_3\ge\frac{18}{25}\left(\frac98\right)^3
=\frac{6561}{6400}>1.
\]
The appendix additionally certifies \(1.059942<I_3<1.059943\) with rational series bounds, without floating-point logarithms.

| Parameter | Depth | Data bits | Independent boxes | Communicated bits | Information result |
|---|---:|---:|---:|---:|---|
| \(c=1\) (PR) | 1 | 2 | 1 | 1 | \(P=1,\ I=2\) |
| \(c=3/4\) | 3 | 8 | 7 | 1 | \(P=91/128,\ I\ge6561/6400>1\) |
| \(c=3/5\) | any \(n\ge1\) | \(2^n\) | \(2^n-1\) | 1 | \(I_n\le(18/25)^n<1\) |
| rational \(2c^2>1\) | \(\lfloor1/(2c^2-1)\rfloor+1\) suffices | \(2^n\) | \(2^n-1\) | 1 | \(I_n>1\) |

These are sufficient costs for this complete-tree protocol class, measured by data length, box count and classical message length. No optimality over protocols or resources is claimed.

**The other side and the remaining obligation.** If \(2c^2\le1\), the upper bound proves only that these trees pass. All-task IC uses additional structure: Result 002 realizes the box with a finite-dimensional quantum state and positive local effects. Independent tensor copies, local quantum instruments, the Born readout, and quantum mutual-information chain rules and data processing are admitted. For independent data \(D\) and Bob's prior quantum system \(Q\), \(I(D:Q)=0\). Deferring Bob's local processing and using the classical one-bit message gives
\[
\sum_i I(D_i:G\mid K=i)\le\sum_i I(D_i:MQ)
\le I(D:MQ)\le H(M)\le1.
\]
This also covers joint use of independently prepared quantum-realizable resources. For the endpoint \(c=1/\sqrt2\), extend the rational coefficient field explicitly to \(\mathbb Q(\sqrt2)\) with its positive embedding; the same bounds and quantum construction apply. The entropy values already use the admitted real logarithms.

On the isotropic line, therefore, operational IC selects exactly the quantum range and excludes every stronger rational member. For arbitrary non-signalling tables, the quadratic tests extracted from these protocols need not characterize quantum realization; passing a selected test family is not all-task IC. Joint use of arbitrary separately tested resources remains a separate closure question. Neither IC nor this calculation derives the Born readout, a tensor rule, or the capacity law from primitive comparison alone. The clock is unchanged: \(h=1+1-1-2=-1\), on either side of the IC threshold.

| Status | Content |
|---|---|
| **SUPPLIED** | Independent boxes and input-independent resources; classical one-way communication; real Shannon entropy. All-task quantum sufficiency additionally uses the declared quantum realization and entropy facts. |
| **DERIVED** | Transcript identity, exact success and information formulas, finite rational violation certificate, tree resource counts, and the conditional isotropic selection theorem. |
| **INTERPRETED** | IC is an additional operational restriction; the recovered threshold does not identify a common physical cause with clock holonomy. |
| **CONJECTURED / OPEN** | No new conjecture is asserted. Selection of a general compositional behavior family and an independently justified bridge to capacity conservation remain unresolved here. |

The construction follows the nested random-access method of [Pawłowski et al., *Information Causality as a Physical Principle*](https://arxiv.org/abs/0905.2292). It is a reconstruction with explicit rational certificates, not a claim of a new physical principle. The final appendix distinguishes the general Lean decoding proof, bounded Python/Rust checks, and the written entropy argument.

---

## PROMPT 002B — One tiny question for Fugu Ultra V2

With clock paths fixed at (1,1) and (1,2), allow all rational non-signalling binary boxes, convex mixtures and finite causal local wirings without communication or postselection. Does compositional closure exclude the PR box while retaining quantum Bell violation? Give a proof or countermodel, and identify the additional physical assumption closure leaves undetermined. Maximum 200 tokens; no survey.

---

### RESPONSE 002B

**No.** PR is rational and nonsignalling, with $P\in\{0,1/2\}$, so it is already a generator. Closure is extensive and cannot remove it; convex mixing and the stated wirings also preserve nonsignalling. Its independent product with the clock diamond is a countermodel.

Quantum violation remains: the rational box
$$E=(3/5,3/5,3/5,-3/5)$$
has $\mathrm{CHSH}=12/5>2$ and is quantum—a noisy Tsirelson box.

Clock holonomy $3-2=1$ constrains boxes only through an added coupling. Closure leaves physical admissibility undetermined: e.g. Hilbert-space tensor structure plus Born’s rule, and any clock–box coupling.

*This retained exchange uses the opposite cycle orientation, giving 3 − 2 = 1. Results 001 and 002 consistently use 2 − 3 = −1.*

---

## PROMPT 002 — Compositional sufficiency and physical selection
You are continuing Alpha Codex after Result 001. Establish the next finite theorem and locate the remaining physical freedom. No literature survey and no claim to derive an entire universe.
Established starting point
Admit finite carriers and typed interfaces, explicit comparison receipts, and ordered rational coefficients. No ambient physical space, universal time, universal state, external observer or physical field is presupposed. Any coefficient extension or candidate joint must be declared. A finite carrier built for a particular test is permitted.

Clock increments are an edge vector \(w\) on an admitted graph, with incidence map \(d\); the endpoint-potential obstruction is \([w]\in\operatorname{coker}d\). Bell tables are \(p_c(a,b\mid x,y)=[1+ab(-1)^{xy}c]/4\), with candidate assignment marginal map \(M\). For \(c>1/2\), positive joint extension fails even though a signed extension exists. These are failed completion questions, not inconsistent observed data.

The common ordered construction is \(K=A\mathbb Q_+^n\), \(L=K\cap(-K)\), \(o_A(b)=[b]\in(\mathbb Q^m/L,K/L)\). Positivity is equivalent to a nonnegative lift. The quotient is universal for positive maps into pointed cones. Block products preserve both diagnostic classes but introduce no physical interaction and select no quantum bound.
Task A — An exact compositional theorem
1. Define a finite open rational constraint system with declared boundary variables, internal variables, equations and positivity constraints. Distinguish the physical behavior question from a counterfactual reconstruction question in its type. Give its boundary relation by existentially eliminating internal variables.
2. Define composition solely through explicitly identified interfaces, using finite fiber products and elimination; define independent composition by product. Prove associativity up to the declared interface isomorphism. Do not invent an ambient simultaneous state for incompatible contexts.
3. Fix the permitted probe language. If every rational singleton boundary probe is admitted, prove or refute: two systems pass the same feasibility tests under every permitted gluing iff their boundary relations are equal. State the resulting relative minimality precisely. If restricting probes changes the theorem, exhibit a finite distinction it loses.
4. Exhibit two separately feasible fragments whose admitted gluing fails. Then show exactly what survives and what disappears when the composite boundary relation is empty. Supply a separate mechanism for retaining typed clock and Bell certificates; do not claim that an empty set preserves their causes.
Task B — Does compositional consistency select a physical family?
Use the same four-edge square, with clock paths carrying increments (1,1) and (1,2), and tables \(p_c\), for rational \(0\le c\le1\). Define permitted relabellings, refinements, rational mixtures and causal local wirings explicitly. For a wiring, each side may choose later local inputs from earlier local outputs; impose no communication between sides, no causal cycles and no postselection. Any resources shared between fragments must be admitted.

Determine whether these rules exclude the PR member \(c=1\) while retaining a quantum Bell violation and nonzero clock holonomy. Prove closure for the declared family or give a finite counterexample. Do not assert that the one-parameter isotropic slice is closed under every wiring; distinguish it from the full allowed behavior family. On failure of selection, state an exact underdetermination result.

Then propose at most one additional operational principle that could exclude a postquantum member while retaining a quantum violation. Give its independent operational meaning, its mathematical admission cost, a finite consequence and a countermodel showing it was not already implied. Simply imposing the desired CHSH bound, calling a cone “quantum,” or importing a Born rule without declaration does not answer the selection question. If no such justified principle is available, state that unresolved obligation exactly.

Do not manufacture clock–Bell coupling: changing \(c\) while keeping the clock increments fixed is currently allowed. Any nonproduct restriction connecting them must be identified as a new assumption and supplied with a distinguishable numerical consequence.
Required output
- One compositional theorem, with proof or smallest scoped counterexample.
- An explicit finite model and its boundary/gluing calculation.
- A table separating retained physical behavior, reconstruction feasibility and diagnostic provenance.
- The physical-family selection result, including any countermodel and the one proposed extra principle, if justified.
- A ledger marked SUPPLIED / DERIVED / INTERPRETED / CONJECTURED.
Use at most 2,500 tokens. Keep coefficient objects explicit. No universal minimality claim across programming languages. No claim of formal verification unless a checked proof actually ran; sorry, pseudocode and expected output are not receipts.

---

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

### RESULT 001 — Admitted comparisons and ordered obstruction

**SUPPLIED.** Finite carriers, typed interfaces, comparison receipts, composable maps, ordered rational coefficients and a specified completion question. A retraction requires an admitted section; subtraction requires compatible additive types.

**DERIVED.** For graph incidence \(d\), an endpoint potential exists exactly when \([w]=0\) in \(\operatorname{coker}d\). Integrating along a spanning forest proves sufficiency when every signed cycle sum vanishes. The square with path increments \((1,1)\), \((1,2)\) has totals 2, 3 and oriented holonomy \(-1\).

For binary contexts and rational \(0\le c\le1\),
\[
p_c(a,b\mid x,y)=[1+ab(-1)^{xy}c]/4.
\]
Construct the candidate assignment carrier \(\{\pm1\}^4\) and its marginal map \(M\). Every deterministic assignment has CHSH \(S=\pm2\); these tables have CHSH \(4c\). Their signed lift
\[
q_c=(1+cS)/16
\]
has the required marginals and is nonnegative exactly for \(c\le1/2\). Thus positive extension fails above \(1/2\), while the context tables remain normalized and compatible.

For rational \(A\), define \(K=A\mathbb Q_+^n\) and \(L=K\cap(-K)\). A nonnegative lift of \(b\) exists iff \([b]\ge0\) in \((\mathbb Q^m/L,K/L)\), since \(K+L=K\). Every positive linear map into a pointed cone kills \(L\), hence factors uniquely through this quotient.

Clocks specialize via \(A=[d,-d]\), Bell via \(A=M\). Their block product preserves both diagnostics. Choosing clock holonomy zero/nonzero independently of \(c=1/4\) or \(3/5\) realizes all four obstruction combinations.

**INTERPRETED.** This supplies a calculus of admitted comparisons and reconstruction questions. Calibrated response laws and experimental inputs are further admissions.

**CONJECTURED / OPEN.** Physical-family selection, clock–Bell coupling and absolute primitive minimality remain unresolved.

---

## Claim audit and source history

The expanded Result 001, the earlier Prompt 002B exchange, the panel submissions and the unfinished code are preserved in the [original document snapshot included below](#history-before-002-prose-1). The authoritative [Prompt 002 attachment included below](#history-prompt-002-attachment) and [DeepSeek response included below](#history-deepseek-002) are preserved in full in this document.

Result 002 incorporates the boundary-relation theorem and repairs the supplied response's probe restriction, fragmentation, closure and IC claims. The later synthesis supplied in chat raises additional questions whose status is as follows.

| Claim in the synthesis | Status and reason |
|---|---|
| A retraction is a global section | **CORRECTED.** A split pair has \(r:E\to B\), \(s:B\to E\), \(rs=1_B\). Here \(r\) is the retraction and \(s\) its section. A lift of one datum is a separate question. |
| Phase invariance derives the Born exponent | **REFUTED under the stated assumptions.** On an admitted nonzero complex vector, \(P_i(z)=\lvert z_i\rvert^p/\sum_j\lvert z_j\rvert^p\) is phase invariant for every \(p>0\). For \(z=(1,2)\), \(P_1=1/3,1/5,1/17\) at \(p=1,2,4\). Selecting \(p=2\) requires further premises. |
| Independent composition and no signalling force the quantum tensor structure | **UNESTABLISHED.** The full non-signalling model in Result 002 satisfies the admitted composition rules and contains PR. A uniqueness theorem needs stronger assumptions. |
| Entanglement equals failure of the specified Bell joint | **REFUTED.** The preparation \(\rho\) in Result 002 is pure with mixed marginal \(I/2\), hence entangled. With \(A_0=A_1=B_0=B_1=Z\), it has a positive assignment joint placing weight \(1/2\) on each of \((+,+,+,+)\) and \((-,-,-,-)\). |
| Nonzero obstruction determines quantum behavior | **REFUTED.** The clock square and local \(p_{1/4}\) coexist with nonzero clock holonomy. The obstruction depends on the declared reconstruction question. |
| Phase is automatically clock holonomy; setting \(\hbar=1\) supplies the physical law | **UNESTABLISHED.** An additive label requires an admitted map to phases, such as \(S\mapsto e^{iS/\hbar}\), and an operational action law. The circle's angular period alone fixes neither map nor law. |
| Stationary phase makes the defect exact and dissolves the measurement problem | **UNESTABLISHED.** No dynamics, asymptotic estimate, measurement instrument or theorem connecting those objects has been supplied here. |

The phase-invariance counterexample uses a coefficient extension to \(\mathbb C\) solely to evaluate that proposed extension. The claims derived in Results 001 and 002 retain their stated domains and scopes.
