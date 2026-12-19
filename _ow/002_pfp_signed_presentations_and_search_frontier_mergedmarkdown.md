---
documentation_contract: symbol-game-documentation/v1
title: "Apartment 50: PFP II signed certificates and restricted obstructions"
kind: educational-companion
status: active
maturity: instructional
claim_status: scoped-exercises
authority_effect: "None"
source_paths:
  - atlas/coda_atlas/pfp/002_pfp_signed_presentations_and_search_frontier/paper.md
---

# Apartment 50: Paper 002

**AuthorityEffect:** None. This is fictional examination staging, not a historical quotation or a source of mathematical authority.

Examiner asks for the calculation and both directions of the proof. Adversary asks
which claim the checker can establish. Gauge Breaker changes an edge bit, rehashes a
false receipt, and asks whether anyone notices. Their task in this companion
is **signed certificates, honest search frontiers, and the restricted
integrated-path obstruction**.

Begin with the [study guide](study_guide.md), attempt the [quiz](quiz.md), and
only then open the separate [worked instructor key](instructor_key.md).
Levels 0-7 move from a declared sign equation to the all-length weight gap
and a publication evidence audit. A symbol names a role only after its
interpretation is declared. Walk arrows do not attach higher-dimensional
cells. A receipt binds its stated check and grants no authority to extend
Genesis or enlarge the physical claim.

The examiner's standard is a concrete calculation, an explicit counterexample,
or a precisely identified missing obligation. The [manuscript](../paper.md)
governs the answers. The staging is literary; the score is an instructional
convention.


# Paper 002 supplement: integration note

The current [manuscript](../paper.md) incorporates the finite signed-graph proof,
matrix adapter, presentation-key retrieval, resumable search protocol, and exact
Fock-path obstruction into one self-contained account.

The Fock checker is contained at
[`code/exact_fock_gap.py`](../code/exact_fock_gap.py)
to provide a fully self-contained package. It establishes the integrated individual-sequence
gap under the stated parameters. It does not rule out collective regrouping,
time-labelled maps, alternate bases, or all physical sign-free methods.

Historical notebook outputs, benchmark labels, and prior supplements do not
supply additional current validation. Use the reproduction commands and
evidence distinctions in the main paper.


---
documentation_contract: symbol-game-documentation/v1
title: "PFP II Examiner theoretical minimum: worked instructor key"
kind: educational-companion
status: active
maturity: instructional
claim_status: scoped-exercises
authority_effect: "None"
source_paths:
  - atlas/coda_atlas/pfp/002_pfp_signed_presentations_and_search_frontier/paper.md
---

# Worked instructor key: PFP II

**AuthorityEffect:** None. Attempt the [quiz](quiz.md) first. The key explains
the expected reasoning and a 100-point rubric. It is an educational companion
to the scoped proofs and implementation, not an additional publication claim.

## Q1. Declaration (6 points)

The carrier is the ordered finite vertices $(a,b,c)$ with the three
indexed undirected edges specified in the quiz. Coefficients are
$\mathbb Z_2$; allowed moves assign one sign to each vertex, equivalently
one bit $\alpha_v$. Acceptance requires
$\alpha_u\oplus\alpha_v=c_e$ on every edge.
Bit zero requires equal bits and bit one opposite bits.

A name or drawing supplies no face, orientation-dependent rational report,
or physical Hamiltonian. A bracket encoding needs an interpretation before
it denotes any of these objects.

**Credit:** carrier and edge identity 2; coefficients and moves 2;
acceptance equation and no undeclared structure 2.

## Q2. All gauges (6 points)

With $\alpha_a=0$, the first edge forces $\alpha_b=1$, and the second
forces $\alpha_c=0$. The closing edge checks $0\oplus0=0$.
The three equations are $0\oplus1=1$, $1\oplus0=1$, and $0\oplus0=0$.

Without root-fixing, the gauges are $010$ and $101$. XORing two valid
assignments gives a bit constant on each connected component, so these
are the only two on this connected graph. Each additional consistent
connected component supplies an independent global flip. In general a
consistent graph with $k$ components has $2^k$ gauges, including the
empty graph's one empty assignment.

**Credit:** rooted calculation and all edge checks 3; two gauges and
component freedom 3.

## Q3. Indexed obstructions (6 points)

For the modified triangle, use
`((0,a,b),(1,b,c),(2,c,a))`. It is continuous and closed, and its parity
is $1\oplus1\oplus1=1$. XORing the three endpoint equations would give
zero on the left and one on the right.

For one vertex $a$, a parity-one edge $a a$ has witness
`((0,a,a),)` and asks $\alpha_a\oplus\alpha_a=1$.
For two vertices, let edge 0 join $a,b$ with parity zero and edge 1
join them with parity one. The witness `((0,a,b),(1,b,a))` has parity one.
Distinct edge IDs are essential: the same undirected edge traversed out
and back contributes its bit twice and cannot be this obstruction.

Removing loops excludes a valid declared input and changes the grammar.

**Credit:** triangle witness and contradiction 2; loop 2; parallel-edge
witness and grammar distinction 2.

## Q4. Rational near miss (8 points)

The binary parity of $(1,1,0)$ is zero. Its rational cycle sum is two.
An exact potential would require
$$
(p_b-p_a)+(p_c-p_b)+(p_a-p_c)=0,
$$
so these rational reports are not exact.

If the changes are $\delta_0,\delta_1,\delta_2$, their sum must be $-2$.
The triangle inequality gives
$\sum_i|\delta_i|\geq|\sum_i\delta_i|=2$.
Change the closing report from zero to $-2$, leaving reports
$(1,1,-2)$. The potential $(p_a,p_b,p_c)=(0,1,2)$ attains this repair
with cost two. No two-dimensional filling was needed.

**Credit:** parity versus rational sum 2; telescoping obstruction 2;
lower bound 2; attaining reports and potential 2.

## Q5. Balance theorem and construction (10 points)

**Necessity.** XOR the endpoint equations around any closed walk, counting
occurrences with multiplicity. Every arrival matches a departure around
the closed walk, so the vertex terms cancel, including for a loop or a
repeated edge. The edge XOR must be zero.

**Sufficiency.** Choose a root in each component and set its bit to zero.
For each other vertex, define its bit as the parity of a root-to-vertex
path. Any two such paths give a closed walk by reversing the second, so
their parities agree. Append an edge $u v$ to a root-to-$u$ path;
path independence proves $\alpha_v=\alpha_u\oplus c_{uv}$.
This proves every edge equation. Isolated vertices are free; an odd loop
or disagreeing parallel edges contradict the premise directly.

Breadth-first construction stores adjacency, assigned bits, and tree
parents. Process each vertex and edge a bounded number of times. The
first conflicting edge plus the tree paths supplies a closed odd walk;
if none conflicts, return the assignment. Producing that one walk costs
at most linear extra work. Independent verifiers check the returned
witness. The resulting $O(|V|+|E|)$ algorithm is the baseline; enumerating
$2^{|V|}$ assignments exercises receipts rather than improving this
classification algorithm.

**Credit:** necessity 3; sufficiency with path independence and components 4;
constructive witnesses and linear versus exponential baseline 3.

## Q6. Matrix (8 points)

The graph bits for $a b,b c,c a$ are $1,1,0$, because the first two
matrix entries are positive and the third negative. Entrywise multiplication
gives
$$
DHD=\begin{pmatrix}0&-1&-1\\-1&0&-1\\-1&-1&0\end{pmatrix}.
$$
Multiplication by signs leaves zero unchanged, so a zero off-diagonal entry
imposes no constraint. The exact adapter refuses floats, nonsquare arrays,
and nonsymmetric arrays with an input-contract error; this is not an
odd-walk proof for a well-formed instance.

An all-positive triangle excludes diagonal vertex signs in the fixed basis.
It does not exclude an unrestricted global eigenbasis: every finite
Hermitian matrix has a unitary diagonalization. Finding and using that
basis can be computationally costly.

**Credit:** bits and computed matrix 4; zero and input refusals 2;
transformation boundary 2.

## Q7. Exponential (10 points)

Choose $a\geq\max_i H'_{ii}$. Then $B=aI-H'$ is entrywise
nonnegative: its off-diagonal entries are $-H'_{ij}\geq0$ and its
diagonal entries are $a-H'_{ii}\geq0$. Products of entrywise nonnegative
matrices remain entrywise nonnegative. Because $aI$ commutes with $B$,
$$
e^{-\beta H'}=e^{-\beta a}e^{\beta B}
=e^{-\beta a}\sum_{n=0}^{\infty}\frac{\beta^n B^n}{n!}.
$$
For $\beta\geq0$, all coefficients and the scalar factor are nonnegative.
In any submultiplicative matrix norm the terms are bounded by
$(\beta\|B\|)^n/n!$, whose sum converges. Thus the entrywise limit is
nonnegative. At $\beta=0$ it is the identity, so the statement is
nonnegativity, not strict positivity.

An efficiency claim needs a specified sampling procedure and its cost,
including relevant mixing or convergence behavior. Observable estimates
also require their preserved numerators and variance or error analysis.
Matrix-entry positivity alone supplies none of these guarantees.

**Credit:** correct shift and matrix powers 3; series identity and coefficients
3; convergence and beta-zero case 2; computational boundary 2.

## Q8. Two checks, then one (8 points)

| Call | Recorded candidate checks | Status | Witness | Remaining interval |
| --- | --- | --- | --- | --- |
| Initial budget 2 | `0:000 false; 1:001 false` | `UNKNOWN` | None | $[2,8)$ |
| Resume budget 1 | `2:010 true` | `GAUGE_VERIFIED` | Gauge $010$ | $[3,8)$ |

Candidate $000$ fails the first edge. Candidate $001$ also fails it;
it additionally disagrees with the closing parity. Candidate $010$
satisfies every edge equation. The resumed call starts at two and ends
at cursor three.

Verification of the second receipt requires the first UNKNOWN receipt,
bound to the same graph and key. Its earlier checks are replayed, and
the chain must begin at zero and reach the second start index without
gaps. The second segment is then checked, including its witness and digest.
A correct digest alone does not establish prior coverage.

**Credit:** initial trace 3; resumed trace 3; full prior-chain obligation 2.

## Q9. Continuation attacks (6 points)

Starting at two without prior receipts is refused: the verified prefix
cursor is zero. A caller-supplied count or frontier cannot supply coverage.
Flipping a verdict and rehashing is rejected when replay disagrees with
that verdict, even though the new digest matches the forged record.

Changing the basis changes the full presentation digest, so the old
receipt cannot certify continuation under the new key. Identical Hamiltonian
bytes are insufficient. The implementation also binds graph bytes and
checks checker version, transformation grammar, segment order, candidate
bits, verdicts, and frontier bounds.

A valid contiguous UNKNOWN chain beginning at zero supplies the prior
coverage. Retrieval compares the complete declared key but returns a
proposal; recheck its bits against the current graph. Neither successful
retrieval nor gauge verification proves that the declared physical adapter
preserves the Hamiltonian, measure, or observables.

**Credit:** missing prefix 2; rehashed false verdict 2; changed context and
retrieval/adapter boundary 2.

## Q10. Full batch and zero budget (6 points)

From zero with budget eight, the implementation completes all eight checks
in its first batch. The valid candidates are indices two ($010$) and five
($101$); it selects the first in canonical order, $010$. The status is
`GAUGE_VERIFIED`, cursor eight, and suffix $[8,8)$, an empty interval.
Finding a witness at index two does not make the cursor three for this call.

Workers one and four produce the same ordered checks, chosen witness, and
receipt. Scheduling does not enter the receipt's mathematical content.
Q8's smaller budgets limit its first batch to two checks and its next to
one, so its successful cursor is three.

An initial zero-budget call on this nonempty candidate space records no
checks, has no witness, returns UNKNOWN, and leaves $[0,8)$. It establishes
no negative result and supplies no advancing prefix for continuation.

**Credit:** witness, checks, and cursor 3; worker independence and Q8 contrast 2;
zero-budget limit 1.

## Q11. Pairing (4 points)

On a paired subset $P$, the map must take values in $P$ and satisfy
$I(I(x))=x$, $I(x)\ne x$, opposite signs, and equal magnitudes.
These give disjoint canceling two-element orbits; any unpaired survivors
must be assessed separately.

For $+2,-1,-1$, the total is zero but each negative magnitude is one
and the only positive magnitude is two. No required partner exists.
Regrouping both negative terms into a single contribution changes the
carrier and permitted operation.

For real finite beta and Hermitian $H$ on a nonzero finite-dimensional
space, $\operatorname{Tr}e^{-\beta H}=\sum_j e^{-\beta\lambda_j}>0$.
Pairing every term of an absolutely convergent expansion would instead
make its sum zero. Absolute convergence is needed to regroup infinitely
many terms this way.

**Credit:** map obligations 1; counterexample and regrouping boundary 2;
positive trace with convergence condition 1.

## Q12. Target path (8 points)

The modes are $(\uparrow0,\uparrow1,\uparrow2,\downarrow0,\downarrow1,
\downarrow2)$. Using zero-based mode indices:

| Hop | Changed modes | Occupied modes strictly between | Sign |
| --- | --- | --- | --- |
| `110;111 -> 101;111` | 1, 2 | 0 | $+1$ |
| `101;111 -> 011;111` | 0, 1 | 0 | $+1$ |
| `011;111 -> 110;111` | 0, 2 | 1 | $-1$ |

Each state has two doubly occupied sites, hence energy $2\cdot2=4$.
Including the final root again, the dwell times sum to $\beta$; the
integrand is the constant $e^{-4\beta}=e^{-1}$.
The ordered three-jump simplex has volume
$(1/4)^3/3!=1/384$. The sign product is negative, so the weight is
$-e^{-1}/384$.

There are 64 occupation states, but arbitrarily long closed hopping
sequences are possible. Repeating a nonzero two-hop out-and-back loop
already supplies unbounded lengths. Integrating times does not identify
these different state sequences.

**Credit:** hopping signs 3; energies and dwell-time integrand 2;
simplex and signed weight 2; finite states versus unbounded paths 1.

## Q13. All lengths (8 points)

For an $n$-hop sequence, $A$ is its positive time integral; each
nonzero hopping magnitude is one.

| Length | Bound or exclusion | Reason |
| --- | --- | --- |
| 0 | $A\geq e^{-3/2}$ | $E\leq6$, beta $1/4$ |
| 1 | No closed sequence | No diagonal hopping |
| 2 | $A\geq e^{-3/2}/32$ | Global energy bound and $\beta^2/2!=1/32$ |
| 3, positive | $A\geq e^{-1/2}/384$ | Enumerated positive paths have $E\leq2$ |
| $n\geq4$ | $A\leq\beta^n/n!\leq1/6144$ | $E\geq0$; ratio $\beta/(n+1)<1$ |

The target therefore satisfies
$$
\frac1{6144}<\frac{e^{-1}}{384}
<\frac{e^{-1/2}}{384},
\qquad
\frac{e^{-1}}{384}<\frac{e^{-3/2}}{32}<e^{-3/2}.
$$
The first lower comparison is $e^{-1}>1/16$; the short-path
comparisons follow from the stated strict rational enclosures, rather
than rounded decimal evaluations.

For $x\in[0,1]$, successive magnitudes in
$\sum_{k\geq0}(-x)^k/k!$ decrease and tend to zero. Odd truncations
bound $e^{-x}$ below; even truncations bound it above.
The checker encloses $e^{-1}$, $e^{-1/2}$, and $e^{-3/4}$.
Its positive lower bound for the last can be squared to bound
$e^{-3/2}$. Sufficiently tight rational bounds establish the strict
comparisons by fraction arithmetic.

This covers every length and excludes an individual positive path of
equal magnitude. It combines finite enumeration and analytic bounds.
The bound $1/6144$ concerns one sequence; multiplying by a sequence
count or proving convergence is required for a total-tail estimate.
Time-labelled maps, collective regroupings, other bases, and other
estimators require different arguments.

**Credit:** all five length classes and reasons 4; rational strict comparisons
and decreasing long bound 2; individual-path and representation boundaries 2.

## Q14. Audit (6 points)

One acceptable exact claim is: at the specified mode order and parameters,
the designated negative integrated rooted path has no positive individual
path of equal magnitude. Evidence is the Section 6 bounds plus
`code/exact_fock_gap.py` and
`code/tests/test_exact_fock_gap.py::test_exact_gap_covers_every_length_class`.
The execution receipt records what actually ran; neither test passage nor
the path obstruction classifies every physical representation.

| Proposed conclusion | Correct assessment |
| --- | --- |
| Two failures prove no gauge | UNKNOWN with the untested suffix; complete coverage or a directly verified odd walk is missing |
| The gap excludes every sign-free representation | It excludes the stated individual integrated-path pairing, under the fixed parameters |
| The manifest verifies mathematics | It checks hashes and file census; proofs and checkers address mathematical claims |
| Fallback verifies the native executable | It checks the Python route; native discovery may skip until a binary is built and exercised |

**Credit:** exact claim, domain, and named evidence 2; one point per corrected
conclusion 4. Retain the scoped result rather than demanding evidence for a
larger, unclaimed physical classification.


<div align="center">

# PFP II: Signed Certificates, Resumable Search, and a Restricted Path-Pairing Obstruction

Jeremy H. Carroll\
2026-10-02 · Version 0.1.0 · Research paper · Author-review revision

</div>

Code baseline: `e11c07ce90318309f058c8097ffd1c440a8ffb84`.

## Abstract

When a search fails to find a sign transformation, three explanations remain:
the transformation does not exist, the search has not finished, or the allowed
transformations were too restrictive. This paper gives a small implementation
in which those possibilities remain distinct. Within the Proposal Fidelity
Protocol (PFP, historically the Symbol Game), a finite signed graph admits
either an independently checkable vertex-sign assignment or an odd closed-walk
obstruction. An exact real symmetric matrix adapter supplies a complete
instance for diagonal sign changes in a fixed basis. A deterministic bounded
search records the unexamined suffix and requires replay of every earlier
segment before continuation. We also present an exact Fock-space example in
which one negative integrated hopping sequence has no positive sequence of
equal magnitude. That result rules out a specific pairing operation, not all
representations of the Hamiltonian. The contribution is a reproducible
certificate and evidence protocol joining established signed-graph reasoning
to honest incomplete search, with a worked physical example whose
representation boundary is explicit.

## 1. The question must include the presentation

Imagine changing the signs of rows and the corresponding columns of a symmetric
matrix. Can every nonzero off-diagonal entry become negative? This is a precise
finite question. It differs from asking whether an arbitrary change of basis,
a determinant identity, or a regrouping of paths can produce a useful
nonnegative simulation.

A *presentation* records the object, its representation, and the permitted
moves. A negative answer concerns that entire tuple. PFP stores this tuple
beside a candidate and asks the host to verify the candidate again; a retrieved
answer is a proposal until checked.

The running matrix is

\[
H=\begin{pmatrix}0&1&-1\\1&0&1\\-1&1&0\end{pmatrix}.
\]

The diagonal matrix \(D=\operatorname{diag}(1,-1,1)\) turns all three
off-diagonal pairs negative in \(DHD\). A reader can verify this by multiplying
each entry \(H_{ij}\) by \(D_{ii}D_{jj}\). Conversely, a triangle whose three
off-diagonal pairs are all positive cannot be repaired by these sign changes:
each of its three edges asks its endpoints to receive opposite signs.

These examples are small enough to inspect completely. Their value is the
clean boundary between an answer, a witness, and the larger scientific
question that motivated the matrix.

## 2. Signed graphs and a complete certificate pair

Let \(V\) be a finite ordered list of distinct vertex names and \(E\) a finite
list of undirected edges. Multiple edges and self-loops are allowed. Give
each edge \(e=uv\) a bit \(c_e\in\{0,1\}\). We seek bits \(\alpha_v\)
satisfying

\[
\alpha_u\mathbin{\oplus}\alpha_v=c_e
\quad\text{for every edge }e.
\]

Here \(\oplus\) is addition modulo two. An edge with bit one requires
opposite vertex bits; an edge with bit zero requires equal bits. Equivalently,
switching vertex signs should turn every edge sign \((-1)^{c_e}\) positive.

**Signed-graph criterion.** Such an assignment exists if and only if every
closed walk has total edge parity zero.

For necessity, XOR all edge equations around a closed walk. Every vertex
occurrence contributes twice, so the left side vanishes. For sufficiency,
choose a root in each component and set its bit to zero. Assign every other
vertex the XOR of edge bits along a path from the root. Two choices of path
form a closed walk, so the assumed condition makes this assignment independent
of the choice. Appending one edge establishes the required endpoint equation.

The proof yields two independently checkable witness types:

| Outcome | Witness | Host checks |
| --- | --- | --- |
| A gauge exists | One bit for every vertex in the declared order | Every endpoint equation |
| No gauge exists in this grammar | A nonempty closed walk with odd total parity | Edge identities, adjacency, closure, and XOR |

The implementation in [sign_graph.py](code/genesis_alpha/sign_graph.py)
constructs a spanning forest by breadth-first traversal. A conflicting edge
closes an odd walk through the tree. If there is no conflict, the assigned
bits form a gauge. Construction is linear in the graph's vertices and edges.
The separate witness verifiers do not trust the constructor's verdict.

For the running example, the edge bits on \(01,12,20\) are \(1,1,0\).
The assignment \((0,1,0)\) works. For the all-positive matrix, the edge bits
are \(1,1,1\), and the triangle itself witnesses parity one. A single
odd self-loop is the smallest obstruction because it requires
\(\alpha_v\oplus\alpha_v=1\).

This is the classical balance criterion for signed graphs (Harary, 1953),
presented here as a host-checkable protocol. We claim no new graph theorem.

The parity carrier must not be confused with the rational edge reports of the
companion paper PFP I (Carroll, 2026; see
[docs/references.md](docs/references.md)). Reports \((1,1,0)\) around an
oriented triangle have even parity but rational sum two. Their uniform-weight
rational repair cost is two.
The coefficient system and the allowed changes are part of the claim.

## 3. Exact matrices and the boundary of stoquasticity

Assume \(H\) is a finite real symmetric matrix with entries represented by
integers or exact fractions in a declared basis. For every nonzero
off-diagonal entry, assign

\[
c_{ij}=\mathbf{1}[H_{ij}>0],\qquad
D_{\alpha,ii}=(-1)^{\alpha_i}.
\]

Then

\[
(D_\alpha H D_\alpha)_{ij}
=(-1)^{\alpha_i+\alpha_j}H_{ij}.
\]

Therefore all its nonzero off-diagonal entries are negative exactly when
\(\alpha_i\oplus\alpha_j=c_{ij}\). Zero entries impose no equation.
The signed-graph checker completely decides this fixed-basis diagonal-sign
problem. It rejects floating-point, nonsquare, and nonsymmetric inputs rather
than silently changing the mathematical question.

A real symmetric matrix with nonpositive off-diagonal entries is called
*stoquastic* in that basis. If \(H'\) has this property and \(\beta\geq0\),
choose \(a\geq\max_i H'_{ii}\). Then \(B=aI-H'\) is entrywise nonnegative,
and

\[
e^{-\beta H'}=e^{-\beta a}\sum_{k=0}^{\infty}
\frac{\beta^kB^k}{k!}
\]

is entrywise nonnegative. In a submultiplicative matrix norm, the series is
bounded by \(\sum_k(\beta\|B\|)^k/k!=e^{\beta\|B\|}\), so it converges.
Each summand has nonnegative entries. This establishes a positivity statement for
this matrix expansion; it does not establish rapid sampling or a low-variance
estimator for every observable.

Other transformation grammars can answer different questions. Allowing an
unrestricted global eigenbasis makes any finite Hermitian matrix diagonal,
but obtaining that basis and expressing observables may be computationally
prohibitive. Local basis changes are more constrained and more general than
our diagonal signs. Klassen and Terhal (2019) analyze such changes for
two-local qubit Hamiltonians; their results are not supplied by our graph
checker.

## 4. Search that can stop without inventing an obstruction

The complete graph algorithm is already efficient. Why retain an exponential
candidate search? Its purpose is to exercise the protocol used when a future
candidate grammar lacks such a simple complete solver.

[frontier_search.py](code/genesis_alpha/frontier_search.py) enumerates the
\(2^{|V|}\) bit assignments in lexicographic order. It checks fixed batches
of at most eight, independent of worker count, and consumes completed results
in canonical order. Thread scheduling therefore cannot select a different
first witness or reorder the recorded checks. This is deterministic batch
enumeration; it has no Monte Carlo tree-search policy and makes no CPU
speedup claim.

A receipt records the presentation and graph digests, start index, budget,
ordered candidate checks, remaining suffix, witness if present, and a digest
of that record. Its statuses are:

- **GAUGE_VERIFIED:** a returned gauge passes the exact verifier.
- **UNKNOWN:** the tested segment failed and an unexamined suffix remains.
- **RESTRICTED_OBSTRUCTION:** the finite grammar is exhausted and the
  independent graph constructor supplies a verified odd walk.

In the running three-vertex example, indices zero and one represent
\(000\) and \(001\), both invalid. With a budget of two, the correct outcome
is UNKNOWN and the remaining interval is \([2,8)\). Resuming with a budget
of one examines \(010\), verifies it, and leaves the cursor at three.
This is a worked control trace, not a benchmark of search efficiency.

A nonzero starting cursor is accepted only when prior UNKNOWN receipts
replay as a contiguous chain beginning at zero. Each recorded bit vector and
verdict is checked again; a recomputed digest by itself is insufficient.
Skipping an earlier segment or importing a chain for a different graph
must fail. Completeness is therefore tied to verified coverage, rather than
to a caller's assertion that earlier work happened.

The presentation key includes Hamiltonian digest, basis, ensemble, filling,
boundary, representation, estimator, observables, inverse temperature,
parameters, transformation grammar, adapter digest, and checker version.
The index intersects all key fields and then tests full-key equality.
Even identical Hamiltonian bytes do not justify moving a gauge between
different declared representations. Matching a key still does not prove that
the claimed Hamiltonian-to-matrix adapter is scientifically correct.

## 5. What an equal-weight pairing must prove

For a finite signed sum

\[
Z=\sum_{x\in\Omega}\sigma(x)A(x),\qquad
\sigma(x)\in\{-1,1\},\quad A(x)>0,
\]

a cancellation certificate can specify a subset \(P\subseteq\Omega\) and a
map \(I:P\to P\). It must verify \(I(I(x))=x\), \(I(x)\neq x\),
\(\sigma(I(x))=-\sigma(x)\), and \(A(I(x))=A(x)\). The paired contribution
then cancels term by term. If all survivors have nonnegative contribution,
the remaining sum is nonnegative.

Checking only that the total is nonnegative is weaker. Contributions
\(+2,-1,-1\) sum to zero, but no negative term has a positive term of equal
magnitude. Pairing every term of a positive thermal partition function is also
obstructed: for a Hermitian Hamiltonian on a nonzero
finite-dimensional Hilbert space and real finite \(\beta\),
\(\operatorname{Tr}e^{-\beta H}>0\). A complete cancellation would give
zero. The same argument applies to an absolutely convergent expansion when
all terms are paired.

These observations motivate a sharply bounded physical example. Its
certificate excludes one operation on one carrier; it neither classifies
all algorithms nor rules out regrouping several terms together.

## 6. A restricted Fock-space obstruction with exact bounds

Use a three-site triangle with spin-up modes followed by spin-down modes in
the order

\[
(\uparrow0,\uparrow1,\uparrow2,\downarrow0,\downarrow1,\downarrow2).
\]

An occupation state is a six-bit string, so there are \(2^6=64\) states.
Set hopping amplitude \(t=1\), on-site repulsion \(U=2\), chemical potential
zero, and inverse temperature \(\beta=1/4\). The diagonal energy is

\[
E(x)=2\sum_{i=0}^{2}n_{\uparrow i}n_{\downarrow i}.
\]

The hopping matrix element of \(-H_{\mathrm{hop}}\) moves one particle
between two different sites of the same spin and is
\((-1)^q\), where \(q\) counts occupied modes strictly between the two
positions in the declared mode order.

Our carrier consists of rooted closed hopping sequences after their ordered
jump times have been integrated out. For a sequence with \(n\) jumps, its
weight is the product of hopping signs times

\[
\int_{0<\tau_1<\cdots<\tau_n<\beta}
\exp\!\left[-\sum_{j=0}^{n} E(x_j)(\tau_{j+1}-\tau_j)\right]
\,d\tau_1\cdots d\tau_n,
\]

where \(x_n=x_0\), \(\tau_0=0\), and \(\tau_{n+1}=\beta\).
Sequences at different lengths belong to this carrier; it is not a finite
set solely because its state space is finite.

The integrated expansion is nevertheless absolutely convergent. A spin
species occupying \(k\) of the three sites has \(k(3-k)\leq2\) allowed
hops, so each occupation state has at most four outgoing hops across both
spins. There are at most \(64\cdot4^n\) rooted closed \(n\)-hop sequences,
and each has magnitude at most \(\beta^n/n!\) because \(E\geq0\).
Thus the absolute sum is bounded by \(64e^{4\beta}\). This is a
convergence bound, not an equal-weight pairing or a sampling-cost result.

Consider the three-hop cycle

\[
110;111\ \longrightarrow\ 101;111\
\longrightarrow\ 011;111\ \longrightarrow\ 110;111.
\]

Its hopping-sign product is negative, every visited state has energy four,
and its integrated weight is exactly

\[
-W_\star=-e^{-1}\frac{(1/4)^3}{3!}
=-\frac{e^{-1}}{384}.
\]

The retained [exact checker](code/exact_fock_gap.py)
enumerates all rooted three-hop sequences. Its asserted finite facts are
192 sequences, evenly split into 96 positive and 96 negative, with every
positive three-hop sequence visiting only energies at most two. It also
checks the global energy range \(0\leq E\leq6\), absence of one-hop
closures, and symmetric unit-magnitude hopping.

These facts imply the following bounds for an individual positive sequence:

| Jump count | Positive integrated weight |
| --- | --- |
| 0 | At least \(e^{-3/2}\) |
| 1 | No closed sequence |
| 2 | At least \(e^{-3/2}/32\) |
| 3 | At least \(e^{-1/2}/384\) |
| \(n\geq4\) | At most \((1/4)^n/n!\leq1/6144\) |

The lower bounds use the maximum energy during the path and the simplex
volume \(\beta^n/n!\). The upper bound uses nonnegative energies and
unit-magnitude hopping. Its final expression decreases for \(n\geq4\).
It bounds one sequence, not the sum of all long sequences.

The strict separations

\[
\frac1{6144}<W_\star<
\frac{e^{-1/2}}{384},\qquad
W_\star<\frac{e^{-3/2}}{32}<e^{-3/2}
\]

exclude every possible positive partner on the declared carrier.
The checker establishes these inequalities with rational enclosures for
\(e^{-1}\), \(e^{-1/2}\), and \(e^{-3/4}\), squaring the last lower bound.
For \(0\leq x\leq1\), the alternating series for \(e^{-x}\) has decreasing
term magnitudes; odd partial sums are lower bounds and even partial sums
are upper bounds. Thus no floating-point comparison is needed.

The conclusion combines finite enumeration at length three with an analytic
bound covering every longer length. A sign-reversing equal-magnitude map that
covers this negative sequence does not exist on this carrier. Time-labelled
maps before integration, determinant identities, collective regroupings,
other bases, and other estimators remain outside the statement. Establishing
a useful sign-free simulation in any such representation requires its own
construction and observable-preservation argument.

## 7. Reproduction, custody, and negative controls

The four frozen finite-graph files were copied from the author's non-Git
Genesis workspace on 2026-09-23. The matrix snapshot repair of 2026-09-24
changed the search module and one regression test. The
[provenance record](code/PROVENANCE.md) retains both original and repaired
hashes and records later packaging changes with their current hashes. The
baseline named above identifies the repository snapshot inspected for this
review. The package manifests and
[current review receipt](docs/preprint_review_validation_2026_10_02.json)
bind the revised package bytes; historical source hashes retain their dates.

The repaired code snapshots matrix rows before validation, hashing, and
classification. Before that repair, a one-shot iterator could be consumed
during validation and subsequently interpreted as an empty matrix. This is
a concrete reason to bind checking and hashing to the same immutable input.

From the package root, run one test file per command. The commands use
`py -3.12`, the Windows launcher for Python 3.12; on other systems, substitute
a Python 3.12 interpreter.

~~~powershell
py -3.12 -m pytest code/tests/test_sign_graph.py -q
py -3.12 -m pytest code/tests/test_frontier_search.py -q
py -3.12 -m pytest code/tests/test_manuscript_examples.py -q
py -3.12 -m pytest code/tests/test_exact_fock_gap.py -q
py -3.12 -m pytest code/tests/test_native_sign_graph.py -q
py -3.12 -m pytest code/tests/test_native_refusals.py -q
py -3.12 code/exact_fock_gap.py
py -3.12 code/run_demos.py --all
~~~

The file `test_manuscript_examples.py` checks the worked examples of Sections 1,
2, and 4. The exact checker prints the 192, 96, and 96 path counts and the
rational bounds of Section 6. The dated review receipt for this revision
records the interpreter, each command, tool versions, exit statuses, and the
tested scope; see "Verification for this revision". Historical 18-test and
19-test receipts apply to their dated snapshots only. The package also contains
an optional native Rust implementation of the graph checker, described in the
[README](README.md); the statements of this paper rest on the proofs and the
Python checkers.

Useful negative controls include an odd self-loop, an all-positive triangle,
a malformed closed walk, floating-point matrix input, a changed presentation
key, a skipped frontier interval, and a one-shot matrix iterator. The
[notebook](jupyter_notebooks/signed_exchange_and_frontier.ipynb) illustrates
the finite checker; its saved outputs are not independent experimental data.

This package contains no machine-checked proof of the signed-graph
implementation. The small formal proofs accompanying the companion paper
PFP I, a pair-cancellation law and a triangle sign obstruction, concern their
own restricted types. Historical model conversations and their
terminal labels are also insufficient to establish physical preservation,
model success rates, or current runtime operation.

## 8. Related work and practical use

Harary's signed-graph balance result supplies the underlying parity
criterion. Our contribution is the explicit witness interface, the bounded
search record, and the separation of complete graph classification from
incomplete exploration. The classical graph algorithm is the right baseline
when this exact grammar is the entire problem.

Troyer and Wiese (2005) establish worst-case computational difficulty for a
generic solution of the fermion sign problem. That result does not certify
failure of an individual Hamiltonian, basis, or pairing proposal. Our Fock
example provides a different kind of evidence: a concrete obstruction
to a specifically defined operation.

The methods are useful for testing certificate interfaces, replaying bounded
search, and identifying where an adapter must supply new scientific evidence.
A physical application must pin its Hamiltonian, ensemble, basis, boundaries,
mode ordering, measure, observables, and transformation grammar. It must show
preservation of the partition function and observable numerators, then
analyze estimator cost if computational usefulness is claimed. This package
implements finite graph and matrix checks and the restricted path example.
It does not provide that general physical adapter.

## Verification for this revision

The package verifier (`verify_deposit.py`) checks the manifest and the two-way
file census; `tools/rebuild_release.py --check` checks the release archive. The
package tests, lint, and notebook source replay are executed by the dated review
receipt [included in this package](docs/preprint_review_validation_2026_10_02.json);
it lists the commands, tool versions, exit statuses, tested source hashes,
and any skips. The [publication review](docs/preprint_review_2026_10_02.md)
states the readiness judgment and evidence limits. Historical receipts in
this package keep their original dates and scope and are not current
execution evidence.

## References

- Carroll, Jeremy H. (2026). *PFP I: Exact Graph Repair and the Boundary
  Between a Proposal and a Certificate*. Version 0.1.0, author-review
  preprint, Paper 001 in this series. Repository path
  `atlas/coda_atlas/pfp/001_pfp_discrete_cochain_retraction_and_toy_involutions`.
- Harary, Frank (1953). “On the notion of balance of a signed graph.”
  *Michigan Mathematical Journal*, 2(2), 143–146.
  [doi:10.1307/mmj/1028989917](https://doi.org/10.1307/mmj/1028989917).
- Klassen, Joel, and Barbara M. Terhal (2019). “Two-local qubit Hamiltonians:
  when are they stoquastic?” *Quantum*, 3, article 139.
  [doi:10.22331/q-2019-05-06-139](https://doi.org/10.22331/q-2019-05-06-139);
  [author preprint, arXiv:1806.05405](https://arxiv.org/abs/1806.05405).
- Troyer, Matthias, and Uwe-Jens Wiese (2005). “Computational Complexity and
  Fundamental Limitations to Fermionic Quantum Monte Carlo Simulations.”
  *Physical Review Letters*, 94(17), article 170201.
  [doi:10.1103/PhysRevLett.94.170201](https://doi.org/10.1103/PhysRevLett.94.170201);
  [author preprint, arXiv:cond-mat/0408370](https://arxiv.org/abs/cond-mat/0408370).


# Paper 002 claim ledger

Initial author-review preprint, version 0.1.0, 2026-10-02. Repository snapshot
inspected for this review: e11c07ce90318309f058c8097ffd1c440a8ffb84.
The package manifests and
[current execution receipt](docs/preprint_review_validation_2026_10_02.json)
bind the revised sources. Earlier revision 1.1.0 remains historical.

"Proof" means the argument stated in the manuscript. A pytest node reference
(file, optional class, and function) names an executable check in
`code/tests/`. Whether a check passed for this revision is recorded by the
dated review receipt, not by this ledger.

| ID | Claim | Evidence and hypotheses | Boundary or falsifier |
| --- | --- | --- | --- |
| PFP002-01 | A finite signed graph admits a vertex gauge iff every closed walk has even parity. | Manuscript Section 2 proof; [sign_graph.py](code/genesis_alpha/sign_graph.py); `test_manuscript_examples.py::test_all_positive_triangle_and_odd_self_loop_are_obstructions`; `test_native_sign_graph.py::test_native_or_py_classify_odd_triangle`; `test_sign_graph.py::SignGraphTests::test_odd_triangle_and_gaugeable_matrix_have_distinct_receipts` | Fixed finite graph, binary parity, declared vertex gauge grammar. |
| PFP002-02 | Exact real symmetric matrix diagonal-sign stoquasticity reduces to that graph. | Section 3 entrywise proof; exact matrix adapter; `test_manuscript_examples.py::test_running_matrix_gauge_and_sign_change`; `test_sign_graph.py::SignGraphTests::test_exact_input_and_carrier_checks` | Does not cover general local or global unitaries. |
| PFP002-03 | A finite stoquastic real matrix has an entrywise nonnegative thermal exponential for nonnegative beta. | Shift and power-series proof, Section 3; no executable check | No sampling-time or variance guarantee. |
| PFP002-04 | Enumeration preserves an honest untested suffix and verifies prior coverage. | [frontier_search.py](code/genesis_alpha/frontier_search.py); `test_frontier_search.py::FrontierSearchTests::test_budget_unknown_retains_exact_untested_frontier_for_resume`; `test_frontier_search.py::FrontierSearchTests::test_resume_chain_covers_every_prior_index`; `test_frontier_search.py::FrontierSearchTests::test_changed_or_malformed_frontier_is_refused` | A truncated search is UNKNOWN; a skipped segment or different graph invalidates continuation. |
| PFP002-05 | Search order and chosen witness do not depend on worker completion order. | Fixed batches of eight and canonical result consumption; `test_frontier_search.py::FrontierSearchTests::test_parallel_schedule_does_not_change_selected_result_or_receipt` | No measured or promised multicore speedup. |
| PFP002-06 | Retrieval matches the complete declared presentation key. | PresentationIndex implementation; `test_frontier_search.py::FrontierSearchTests::test_index_separates_presentations_and_does_not_certify`; `test_frontier_search.py::FrontierSearchTests::test_changing_transformation_grammar_cannot_run_or_replay` | A matching key is not proof of physical adapter correctness; recheck every candidate. |
| PFP002-07 | The introductory matrix accepts gauge 010; its first two candidates fail, so a budget of two ends UNKNOWN with interval [2, 8) and a resumed budget of one verifies 010 at index 2. | Exact displayed matrix and endpoint equations; `test_manuscript_examples.py::test_running_matrix_gauge_and_sign_change`; `test_manuscript_examples.py::test_frontier_worked_trace_of_section_4` | All-positive triangle is an odd-cycle obstruction. |
| PFP002-08 | Equal-weight cancellation requires a closed involution, opposite signs, and equal magnitudes. | Pairwise proof and the +2, −1, −1 counterexample, Section 5; no executable check | Nonnegative total weight alone does not prove pairability. |
| PFP002-09 | At the specified triangle Fock parameters, the target integrated path has no positive equal-weight partner. | Section 6; [exact checker](code/exact_fock_gap.py); `test_exact_fock_gap.py::test_exact_gap_covers_every_length_class`; `test_exact_fock_gap.py::test_alternating_bounds_nest_without_numeric_exponentials`; finite 192-path enumeration plus bounds for all other lengths | Excludes individual rooted integrated-path pairing only; not time-labelled maps, regrouping, other representations, or all sign problems. |
| PFP002-10 | Checking and hashing use the same snapshotted matrix. | 2026-09-24 source repair in [provenance](code/PROVENANCE.md); `test_frontier_search.py::FrontierSearchTests::test_one_shot_matrix_is_digested_and_checked_from_one_snapshot` | A hash of a consumed iterator can bind the wrong object; an immutable snapshot is essential. |
| PFP002-11 | A found native sign-graph executable decides; its refusals and malformed outputs raise typed errors and are never replaced by a Python answer. | [native_sign_graph.py](code/native_sign_graph.py); `test_native_refusals.py::test_native_refusal_is_not_replaced`; `test_native_refusals.py::test_malformed_native_output_is_not_replaced` | Package code behavior; the paper's statements rest on the proofs and the Python checkers |
| PFP002-12 | The specified integrated rooted-path expansion converges absolutely. | Section 6: at most four outgoing hops per occupation state; at most \(64\cdot4^n\) sequences at length \(n\); each weight at most \(\beta^n/n!\); sum bounded by \(64e^{4\beta}\). | Applies to the specified finite triangle carrier and nonnegative beta; neither a total-tail bound of \(1/6144\) nor a sampling-efficiency claim. |

## Evidence levels

The graph and pairing arguments are self-contained mathematical proofs. The
test files are executable checks of the stated finite facts. This package
contains no machine-checked formal proof. Retained historical counts concern
their dated source bytes.

The Fock statement is not pure finite enumeration: it combines a finite
three-hop enumeration with a proved bound for an unbounded family of longer
sequences. The source code's physical_sign_problem_classification field is false.

The native transport also checks the shape and scalar types of gauge and walk
payloads before constructing witness objects. The parameterized regression
`test_native_refusals.py::test_malformed_native_witness_is_typed_and_not_replaced`
covers missing/null data, incorrect bit types, and malformed walk steps using
fixture executables. This verifies transport refusal behavior, not a build of
the optional Rust crate.

## Retained reference checks

The Crossref records for Troyer and Wiese and for Klassen and Terhal confirm
authors, titles, journals, volumes, article numbers, and DOIs. The Crossref
record for Harary confirms author, title, year 1953, journal, volume 2, issue
2, and DOI but gives no page numbers; the publisher's landing page, reached
through the DOI, gives pages 143–146. No quotation or claim requiring the full
text of any source is made. The balance result is proved in full in the
manuscript. No source is treated as proof of this implementation.

These bibliographic checks were recorded in the earlier author review. The
current preprint review distinguishes its accessible primary-source checks
from that retained evidence.

## Current validation

The manuscript's Section 7 lists the commands. The dated review receipt for
this revision records each command, tool version, exit status, and tested
scope, including the skipped-frontier and one-shot-iterator controls and the
actual Fock checker. A successful run does not establish a
Hamiltonian-to-presentation adapter or a model-benefit measurement.


# Genesis finite sign-checker source and paper-local repair

**Captured:** 2026-09-23 from the author's local, non-Git Genesis waystation at `C:\Users\a343o\source\repos\genesis\0_genesis_alpha_papers_program`. All four files were initially copied byte-for-byte. On 2026-09-24, Paper 002 repaired the exact-matrix input snapshot and added one regression test; the graph checker and its tests retain their original bytes. Both original and current hashes are recorded so the paper-local version is not mistaken for the original Genesis source.

| Paper 002 file | Genesis source relative to `0_genesis_alpha_papers_program/` | Original SHA-256 | Current SHA-256 |
| --- | --- | --- | --- |
| [`code/genesis_alpha/sign_graph.py`](genesis_alpha/sign_graph.py) | `code/genesis_alpha/sign_graph.py` | `9488ED63C65089AF3086DAFA3E01A9AF948FB5D3C88505103E376F0590F0B3E1` | `9488ED63C65089AF3086DAFA3E01A9AF948FB5D3C88505103E376F0590F0B3E1` |
| [`code/genesis_alpha/frontier_search.py`](genesis_alpha/frontier_search.py) | `code/genesis_alpha/frontier_search.py` | `C42C6E40455A6F8485370A4953A9252D9AA6F91EBCFCF2D2484C8DC2AB15881B` | `6ED99C4E086AB0E3C7F4876E0E3BC09EBE410914FD5F74281DA6FCDAAB2FA7F8` |
| [`tests/test_sign_graph.py`](tests/test_sign_graph.py) | `tests/test_sign_graph.py` | `6BC61D3900CB217B8990ED63D55BF2E3649389DDA88801B1D335703B5851DF8B` | `6BC61D3900CB217B8990ED63D55BF2E3649389DDA88801B1D335703B5851DF8B` |
| [`tests/test_frontier_search.py`](tests/test_frontier_search.py) | `tests/test_frontier_search.py` | `456F4A43415F048ECADF8C172F92FE3013CB2A85BA0279AE891AE1AB54E382F9` | `ACCD534AFF3D0F5AF2C54BFC373194A6AF0A4FEB9E25780230E4CA557830E308` |

The original `exact_matrix_digest` traversed its input twice, and `search_exact_matrix` traversed it again. A one-shot iterator of a positive triangle could consequently be hashed and checked as an empty matrix. The paper-local repair first snapshots the matrix rows, then validates, hashes, and checks that same snapshot. The new regression checks both direct hashing and the search entry point.

From `atlas/coda_atlas/pfp/002_pfp_signed_presentations_and_search_frontier/`, run:

```powershell
py -3 -B -m unittest discover -s tests -p 'test_*.py' -v
```

The original copied suite passed **18/18** tests on 2026-09-23; the repaired paper-local suite passed **19/19** tests on 2026-09-24. It checks finite host-supplied signed graphs, exact real symmetric matrix gauges, presentation-keyed retrieval, bounded deterministic parallel candidate enumeration, receipt replay, and an honest `UNKNOWN` frontier. It is not an MCTS implementation, a physical Hamiltonian-to-path adapter, a general fermion-sign classifier, or a multicore performance result.


## 2026-09-27 documentation revision

The PFP manuscript now uses repository baseline
52cb5457f6c485ba548cfd292f6012a941ed22cf. The source and test bytes listed
above were preserved. The command path was corrected after atlas relocation.
The historical 18/18 and 19/19 counts are not new execution claims; the authoring
pass did not run tests. Full reproduction commands are in the current manuscript.


## 2026-09-28 publication review reconciliation

On 2026-09-28, the recorded current SHA-256 for `tests/test_frontier_search.py` was reconciled with the actual test bytes shipped in the package (`ACCD534AFF3D0F5AF2C54BFC373194A6AF0A4FEB9E25780230E4CA557830E308`). The historical Genesis alpha capture hash (`456F4A43415F048ECADF8C172F92FE3013CB2A85BA0279AE891AE1AB54E382F9`) and intermediate 2026-09-24 repair receipts are preserved in the historical log.

## 2026-09-28 reconciliation for version 1.1.0

The "Current SHA-256" column above is out of date for three files. Their later
changes are packaging changes, recorded here without altering the original
capture hashes:

- `code/genesis_alpha/frontier_search.py`: imports reordered and wrapped for
  the lint configuration (repository commit c7970e2b9). The checking code is
  unchanged.
- `code/tests/test_sign_graph.py` and `code/tests/test_frontier_search.py`:
  module lookup extended to find `code/genesis_alpha` from `code/tests`
  (relocation commit 64a2019de), then imports reordered for the lint
  configuration (repository commit c7970e2b9). The test functions are
  unchanged.
- The two test files now live in `code/tests/`; the table above names their
  earlier paper-local location `tests/`.

| Paper 002 file | SHA-256 on 2026-09-28 |
| --- | --- |
| [`code/genesis_alpha/sign_graph.py`](genesis_alpha/sign_graph.py) | `9488ED63C65089AF3086DAFA3E01A9AF948FB5D3C88505103E376F0590F0B3E1` |
| [`code/genesis_alpha/frontier_search.py`](genesis_alpha/frontier_search.py) | `D3529C2150F6B5D43BE46A34C46BCDE07EE2C082DC9F18AD522114977C417BC9` |
| [`code/tests/test_sign_graph.py`](tests/test_sign_graph.py) | `CDFC820E4A5D4C86650873FAEFC81DB6FBC49B119820B05C81E942A4D4007E1F` |
| [`code/tests/test_frontier_search.py`](tests/test_frontier_search.py) | `C6D174036A0D531EE8D98C917637A84AC2674DFB7B11CD3D5A5E50356B6680F3` |

The unittest command above predates the move to `code/tests/`. From the
package root, the current commands run one test file each:

```powershell
py -3.12 -m pytest code/tests/test_sign_graph.py -q
py -3.12 -m pytest code/tests/test_frontier_search.py -q
```

The historical 18/18 and 19/19 counts remain bound to their dates. Current
execution evidence is the dated review receipt for version 1.1.0.

## 2026-10-02 initial v0.1 preprint review

The four Genesis graph/frontier source and test files above keep their
2026-09-28 bytes. The current package review inspects repository baseline
e11c07ce90318309f058c8097ffd1c440a8ffb84 and records revised package inputs in
[the new execution receipt](../docs/preprint_review_validation_2026_10_02.json).
The separate native transport now validates witness payload shapes before
constructing objects and rejects malformed output with a typed error; this
does not replace a native answer with the Python classifier. Its regression
fixtures are described in [the review](../docs/preprint_review_2026_10_02.md).
Earlier hashes, version numbers, commands, and counts retain their historical
scope.


---
documentation_contract: symbol-game-documentation/v1
title: "PFP II theoretical minimum: signed certificates, search, and path pairing"
kind: educational-companion
status: active
maturity: instructional
claim_status: scoped-exercises
authority_effect: "None"
source_paths:
  - atlas/coda_atlas/pfp/002_pfp_signed_presentations_and_search_frontier/paper.md
---

# Examiner theoretical minimum: PFP II

**AuthorityEffect:** None. The [Apartment 50 preface](00_preface_at_apartment_50.md)
is fictional examination staging. Use the [study guide](study_guide.md) to
prepare and keep the separate [instructor key](instructor_key.md) closed
during an attempt. The [manuscript](../paper.md) defines the claims.

This is a written and oral problem set, not a historical Examiner examination.
Show equations, witnesses, and the scope of each conclusion. Use exact
integers and fractions; numerical plots or a solver's verdict alone do not
replace the requested argument.

## Common instance and conventions

For Q1-Q4 and Q8-Q10, the ordered vertices are `(a,b,c)` and the
undirected edges are indexed as follows:

| Edge ID | Endpoints | Parity bit |
| --- | --- | --- |
| 0 | a, b | 1 |
| 1 | b, c | 1 |
| 2 | c, a | 0 |

The gauge equation is \(\alpha_u\oplus\alpha_v=c_e\). A walk step is
`(edge_id, departure, arrival)`. Multiple edges and self-loops are allowed.
An arrow in a walk records traversal; it does not make the edge directed or
attach a face.

The search uses all \(2^3=8\) assignments in zero-based lexicographic order:
`000,001,010,011,100,101,110,111`. Intervals are half-open: \([s,t)\)
includes \(s\) and excludes \(t\). Root-fixing in a proof does not change this
implemented search space.

## Level 0: Declare the question

**Q1. Carrier and move grammar (6 points).** Specify the carrier, coefficient
system, allowed transformation, and acceptance equation for the common
instance. What do bits zero and one require? Explain why a vertex name, a
bracket-wire encoding, or an unfilled graph drawing supplies no extra
mathematical structure.

## Level 1: Produce and attack a witness

**Q2. Gauge and its freedom (6 points).** Find a gauge with \(\alpha_a=0\)
and check all three equations. Find every gauge without that root condition.
Explain what changes if a second connected component is added.

**Q3. Three minimal failures (6 points).** Change edge 2 to parity one.
Give an indexed odd closed walk and prove that a gauge is impossible.
Then give an obstruction on one vertex and on two vertices joined by two
parallel edges. State the parity bits in each case. Explain why forbidding
loops would change the declared input grammar.

## Level 2: Prove the criterion and respect coefficients

**Q4. Same displayed numbers, different coefficients (8 points).** Instead
interpret the reports \((1,1,0)\) as rational numbers on the directed cycle
\(a\to b\to c\to a\), with an exact potential requiring
\(r_{uv}=p_v-p_u\). Compute the rational cycle sum and the binary parity.
Does a rational potential exist? Find the minimum uniform \(\ell^1\) change
to the three reports needed to make them exact, with both a lower bound and
an attaining repair. Do not import a filled triangle.

**Q5. Both directions of balance (10 points).** Prove that a finite graph
admits a gauge exactly when every closed walk has parity zero. Handle
disconnected components, loops, and parallel edges. Explain how a spanning
forest produces either witness in \(O(|V|+|E|)\), and why that algorithm is
the appropriate baseline for this grammar.

## Level 3: Transfer the witness to an exact matrix

**Q6. Work the adapter (8 points).** For
$$
H=\begin{pmatrix}0&1&-1\\1&0&1\\-1&1&0\end{pmatrix},
\qquad D=\operatorname{diag}(1,-1,1),
$$
derive the three graph bits and compute \(DHD\). Explain how zero
off-diagonal entries are treated. Give the input-contract response to a
float entry, a nonsquare matrix, and a nonsymmetric matrix. Does the
all-positive triangle obstruct an unrestricted global eigenbasis?

**Q7. Positivity without an efficiency claim (10 points).** Let \(H'\) be
a finite real symmetric stoquastic matrix. For \(\beta\geq0\), prove that
\(e^{-\beta H'}\) is entrywise nonnegative by choosing \(B=aI-H'\).
State why the series converges, what happens at \(\beta=0\), and what
additional evidence is needed before claiming efficient sampling or
low-variance estimates for observables.

## Level 4: Account for every tested candidate

**Q8. Exact frontier trace (8 points).** The common instance receives
budget two from cursor zero. List the tested assignments and their verdicts,
the receipt status, the witness field, and the remaining interval. Resume
with budget one and the first receipt. Give the new checks, status, witness,
and cursor. What does checking that second receipt require besides its own
digest?

**Q9. Adversarial continuation (6 points).** Explain the result of each
attempt: starting at index two with no prior receipts; flipping a recorded
verdict and recomputing its digest; reusing an old receipt after changing
the declared basis while retaining the Hamiltonian bytes. Name the evidence
that makes a valid continuation possible. Explain why an exact retrieval
key still does not certify a retrieved gauge or a physical adapter.

**Q10. Batches are part of the trace (6 points).** Run the common instance
from zero with budget eight. The implementation checks fixed batches of at
most eight and finishes a batch before stopping. Which witness is selected,
how many checks are recorded, and what is the cursor? Would workers one
and four change these answers? Contrast this with Q8 and state what a
zero-budget initial call establishes.

## Level 5: Check cancellation, not just the total

**Q11. Pairing obligations (4 points).** State the four requirements for a
sign-reversing equal-magnitude pairing on its paired subset. Explain why
the carrier with contributions \(+2,-1,-1\) has nonnegative total but no
positive equal-magnitude partner for either negative term. Does allowing a
collective regrouping ask the same question? Why can an absolutely convergent
thermal expansion of a nonzero finite-dimensional Hermitian system not have
every term canceled in such pairs?

## Level 6: Close the unbounded length argument

**Q12. Derive the target weight (8 points).** Use the six-mode order,
parameters, and hopping-sign rule of manuscript Section 6 for
$$
110;111\longrightarrow101;111\longrightarrow011;111
\longrightarrow110;111.
$$
Compute the three hopping signs, each visited energy, the simplex volume,
and the signed integrated weight. Explain why 64 occupation states do not
make the carrier of all rooted closed hopping sequences finite.

**Q13. Exclude a partner at every length (8 points).** Use the exact finite
facts: 192 rooted three-hop sequences, 96 positive and 96 negative; positive
three-hop paths visit energies at most two; all energies lie in \([0,6]\);
hops have magnitude one; and no one-hop closure exists. Derive the bounds
for lengths \(0,1,2,3,\geq4\) and the strict gap around
\(W_\star=e^{-1}/384\). Explain how alternating rational partial sums
certify the comparisons, why the long-path bound decreases, and why it
bounds one path rather than the total tail.

## Level 7: Defend the publication claim

**Q14. Evidence audit (6 points).** Write a short audit with one exact claim,
its declared domain, a relevant package test or checker, and the limit of
that evidence. Address these proposed conclusions:

- “Two failures prove there is no gauge.”
- “The path gap proves that this Hamiltonian has no sign-free representation.”
- “The manifest verifies the mathematics.”
- “A Python fallback test verifies the native executable.”

State the narrower conclusion, missing evidence, or refusal in each case.
Do not require a general physical adapter as a prerequisite for the already
scoped mathematical result.

## Scoring and oral defense

The points sum to 100. The key allocates partial credit to calculations and
arguments; a bare correct label receives no calculation or proof credit.
A score of at least 80 with no unresolved scope error is the instructional
competence target, not a validated learner metric.

After marking, defend three answers orally: Q5's sufficiency proof, Q8's
continuation, and Q13's all-length gap. Correct any promotion of UNKNOWN to
an obstruction, of a digest to truth, or of a restricted obstruction to a
general physical classification before recording mastery.


---
documentation_contract: symbol-game-documentation/v1
title: "PFP II study guide: from a sign equation to a scoped obstruction"
kind: educational-companion
status: active
maturity: instructional
claim_status: scoped-exercises
authority_effect: "None"
source_paths:
  - atlas/coda_atlas/pfp/002_pfp_signed_presentations_and_search_frontier/paper.md
---

# Study guide: PFP II

**AuthorityEffect:** None. Start with the fictional
[Apartment 50 preface](00_preface_at_apartment_50.md). This guide prepares the
[14-problem quiz](quiz.md); complete an attempt before opening the separate
[worked instructor key](instructor_key.md). All required readings and checks
are included in this deposit.

## What you need and what you should be able to do

Prerequisites are addition modulo two, finite graph walks, matrix
multiplication, exact fractions, a spanning-tree argument, factorials, and
the power series for the exponential. For the Fock example, use the
manuscript's explicit occupation and hopping rules; no prior many-body
simulation experience is required. Review those rules before attempting the
integration and length bounds.

By the end, produce and independently check both witness types; derive the
matrix adapter; distinguish a complete classifier from an unfinished
enumeration; replay a contiguous receipt chain; and explain exactly which
pairing operation the Fock example excludes.

## Notation and the objects being checked

| Object | Meaning | Typical mistake |
| --- | --- | --- |
| $c_e\in\mathbb Z_2$ | An edge's endpoint constraint | Treating XOR as rational addition |
| $\alpha_v$ | A vertex bit; sign $(-1)^{\alpha_v}$ | Assuming the chosen root removes candidates from the implementation |
| Odd closed walk | Indexed traversals, closure, parity one | Checking parity without adjacency or closure |
| Exact matrix | Integers or `Fraction` values in a fixed basis | Silently rounding a floating input |
| Presentation key | Full declared context for retrieval and replay | Matching only the Hamiltonian digest |
| Receipt frontier $[s,t)$ | The suffix outside the recorded checks | Treating an unfinished suffix as a negative proof |
| Integrated rooted path | A state sequence whose jump times were integrated out | Equating finite state count with finite sequence count |

An arrow records a traversal in a walk. A graph edge does not attach a
two-dimensional cell. A bracket-wire encoding, if used, needs its own
declared interpretation and parsing rules.

## Route through Levels 0-7

| Level | Read in the manuscript | Practice | Completion check |
| --- | --- | --- | --- |
| 0 | Sections 1-2 | Q1 | State the carrier and exact move grammar |
| 1 | Section 2 | Q2-Q3 | Check a gauge and construct indexed obstructions |
| 2 | Section 2 | Q4-Q5 | Separate coefficients and prove both directions |
| 3 | Sections 1 and 3 | Q6-Q7 | Compute $DHD$ and prove exponential positivity |
| 4 | Section 4 | Q8-Q10 | Account for cursor, batch, key, and prior coverage |
| 5 | Section 5 | Q11 | Check an actual pairing map, not just its sum |
| 6 | Section 6 | Q12-Q13 | Derive the target and cover every length class |
| 7 | Sections 7-8 and the claim ledger | Q14 | Match an exact claim to its evidence and limit |

## 1. Local equations and the global witness

Practice first on a tree: root one vertex at zero and propagate its bits.
There is no cycle constraint to violate. Add a closing edge and compare the
required endpoint bit with the propagated bit. A disagreement supplies an
odd closed walk through the tree.

For a gauge, check every edge equation, including loops and repeated
endpoints. For an obstruction, check every edge ID and endpoint, continuity
between steps, final closure, and the XOR of its bits. Reversing a traversal
does not change a binary edge bit. Give each parallel edge its own identity.

Then change coefficients. Rational reports on an oriented cycle require a
telescoping sum of zero. Modulo-two parity can vanish while that rational
sum does not. Keep the coefficient system and allowed report repairs in
the statement.

## 2. The matrix bridge

The adapter assigns a bit one to a positive nonzero off-diagonal entry
and zero to a negative one. This bit is the constraint needed to make the
transformed matrix entry negative; the graph sign $(-1)^{c_e}$ follows
that convention. Zero entries impose no equation.

Compute an entry of $DHD$ as $D_{ii}H_{ij}D_{jj}$ before applying a
general rule. A successful gauge proves stoquasticity under those diagonal
signs in the declared basis. Other basis changes require a different grammar.

For exponential positivity, shift the diagonal so $B=aI-H'$ is
entrywise nonnegative. Powers of $B$ remain nonnegative, and the convergent
power series gives the result for nonnegative $\beta$. This establishes
matrix-entry positivity; sampling cost and observable-estimator variance
require additional analysis.

## 3. Complete classification and incomplete search

The graph classifier is linear in the finite input size. Exhaustive
enumeration is retained to exercise a protocol for future grammars; its
worst-case candidate count is exponential.

| Search status | Evidence required | What follows |
| --- | --- | --- |
| `GAUGE_VERIFIED` | A gauge passes all equations | That gauge works in this grammar |
| `UNKNOWN` | The recorded segment has no valid gauge and a suffix remains | Continue only with a verified prior prefix |
| `RESTRICTED_OBSTRUCTION` | Replayed exhaustive coverage and a checked odd walk | No vertex gauge exists for this graph |

The direct graph classifier can supply an odd walk without exhaustive
enumeration. The search function issues its restricted terminal status
only after its own finite grammar is exhausted.

For the three-vertex example the implementation has eight candidates,
indexed zero through seven, even when a proof fixes a root. Track
`start_index`, ordered checks, `next_index`, and `stop_index`.
The cursor advances by the full consumed batch, not necessarily to one
past the first valid candidate.

A digest binds bytes; replay checks their asserted equations. Continuation
requires a contiguous chain of UNKNOWN segments beginning at zero, with
the same graph and presentation digests. Changing the basis, grammar,
estimator, adapter, or another key field changes the declared context.
A retrieved bit vector must be checked again even after a full-key match.

## 4. Cancellation and the infinite family of lengths

A pairing is a map on a closed paired subset. Check involution,
absence of fixed points, opposite signs, and equal magnitudes. Separate
unpaired survivors from that subset. A nonnegative total does not by
itself supply a pairing.

For the Fock example, keep the six-mode order fixed. Count occupied modes
strictly between a hop's endpoints for its sign and doubly occupied sites
for its energy. A constant-energy three-hop sequence has magnitude
$e^{-\beta E}\beta^3/3!$.

The proof has two different parts: exact enumeration establishes the
special facts for length three, while inequalities cover every other
length. For $n\geq4$, use

$$
\frac{\beta^{n+1}/(n+1)!}{\beta^n/n!}=\frac{\beta}{n+1}<1
\quad(\beta=1/4).
$$

This controls an individual sequence. Counting and summing many sequences
is a separate task.

For $x\in[0,1]$, odd truncations of the alternating series for $e^{-x}$
are lower bounds and even truncations are upper bounds. Compare rational
enclosures instead of rounded decimals. The target lies above every
long-path upper bound and below every relevant positive short-path lower
bound, excluding an equal-magnitude partner.

## 5. Replay the package and describe the evidence

From the package root, use the [README commands](../README.md#running-the-checks).
On Windows use `py -3.12`; elsewhere substitute your Python 3.12 interpreter.
The runtime checkers use the standard library. Tests require pytest;
notebook replay additionally requires nbclient, nbformat, and ipykernel.

| Replay | Supports | Does not establish |
| --- | --- | --- |
| `code/tests/test_sign_graph.py` | Input and signed-witness checks | A new graph theorem |
| `code/tests/test_manuscript_examples.py` | Displayed matrix and 2-then-1 search trace | General physical adapter validity |
| `code/tests/test_frontier_search.py` | Coverage, ordering, key, and snapshot controls | Sampling speedup |
| `code/exact_fock_gap.py` and its test file | Exact counts and rational gap checks | Exclusion of every representation |
| Native-adapter tests | Adapter behavior; fallback if no executable exists | A native build when binary discovery skips |
| Fresh notebook replay | The deposited notebook executes under the recorded environment | Independent experimental data |
| `verify_deposit.py` and release ZIP check | File census, hashes, archive identity | Truth of a theorem |

The [claim ledger](../paper_claim_ledger.md) maps the paper's statements to
proofs and named checks. Consult the current dated review receipt for actual
execution, versions, and skips; historical counts keep their original scope.

## Finish with a defense

Complete the quiz, mark it against the separate key, and write down the
reason for each error: wrong carrier, wrong coefficients, invalid witness,
missing coverage, or overextended claim. Rework the associated example
before the oral defense. The score and mastery target are teaching
conventions; no learner study or automatic authority is claimed.


