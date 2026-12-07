---
id: LIB-016572
index: '016572'
title: The Maximum Number of Mutually Unbiased Bases in Dimension Six
domain: quantum_mechanics
subdomain: mutually_unbiased_bases
key_concepts:
- mub6
- zauner_conjecture
- complex_hadamard
- exact_verification
summary: Resolves Zauner conjecture by proving N(6)=3 via computer-assisted branch-and-bound
  verification pipeline.
source_pdf: The-maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026.pdf
relative_pdf_path: omega_engine_library/coda_library/downloads/openai_math/family_266_mub6/The-maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026.pdf
content_fingerprint: 4f30d772d2f3b9b92eb48089855f195e
sha256: b4cc74c840c902494d589b51c8e9706490f37cf2735e69a0486122131c6b7446
thin: false
slug: the_maximum_number_of_mub6
omega_relevance:
  tower_layer: Finite QM / MUB6
  mechanism_binding: MUB(6)=3 exact verification
  authority_effect: None
---

# The Maximum Number of Mutually Unbiased Bases in Dimension Six

**Source File:** `The-maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026.pdf`  
**Repository Location:** `omega_engine_library/coda_library/downloads/openai_math/family_266_mub6/The-maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026.pdf`  
**SHA-256:** `b4cc74c840c902494d589b51c8e9706490f37cf2735e69a0486122131c6b7446`  
**AuthorityEffect:** `None`

---

<!-- Page 1 -->
The maximum number of mutually unbiased bases
in dimension six
OpenAI
September 24, 2026
Abstract
We prove that the maximum number of mutually unbiased orthonormal bases in C6 is three,
resolving Zauner’s dimension-six MUB conjecture. The upper bound is computer-assisted: under
the stated binary64 arithmetic and compiler conditions, a complete execution of the documented
verification pipeline excludes four arbitrary complex bases.
Contents
1
Introduction
2
1.1
Historical context and scope . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .
3
1.2
The covering and exclusion strategy
. . . . . . . . . . . . . . . . . . . . . . . . . . .
4
1.3
The elementary lower bound . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .
5
1.4
A Lie-algebra consequence . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .
6
2
Equivalences and an exhaustive seed cover
6
2.1
Equivalences and phase gauges
. . . . . . . . . . . . . . . . . . . . . . . . . . . . . .
7
2.2
A symmetry arrangement for nine phases
. . . . . . . . . . . . . . . . . . . . . . . .
8
2.3
Vanishing-sum filters and the shared displacement
. . . . . . . . . . . . . . . . . . .
9
2.4
Certified reuse of seed centers . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .
11
3
Completion over a fixed seed ball
12
3.1
Seed blocks and fixed complementary frames
. . . . . . . . . . . . . . . . . . . . . .
12
3.2
A unitary associated to every feasible completion . . . . . . . . . . . . . . . . . . . .
14
3.3
The unitary cells and their Taylor bounds . . . . . . . . . . . . . . . . . . . . . . . .
15
3.4
Comparison with a cell center . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .
16
3.5
A uniform linearization remainder
. . . . . . . . . . . . . . . . . . . . . . . . . . . .
17
3.6
Necessary flatness and separating inequalities . . . . . . . . . . . . . . . . . . . . . .
19
3.7
Finite recursion and unresolved cells . . . . . . . . . . . . . . . . . . . . . . . . . . .
20
4
Certified phase balls and their atlas
21
4.1
Residual and Root certificates . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .
21
4.2
Constructing Root certificates . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .
22
4.3
Transport and alignment of phase balls . . . . . . . . . . . . . . . . . . . . . . . . . .
25
4.4
Phase displacements for a retained completion cell
. . . . . . . . . . . . . . . . . . .
26
4.5
Direct and tangent bounds for a cell . . . . . . . . . . . . . . . . . . . . . . . . . . .
28
4.6
Bootstrap and local coverage
. . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .
31
4.7
Merging the global atlas . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .
31
1

<!-- Page 2 -->
5
Refining the phase-ball cover
32
5.1
A certified relation between two centers
. . . . . . . . . . . . . . . . . . . . . . . . .
33
5.2
Distance iteration and the searched tangent radius . . . . . . . . . . . . . . . . . . .
35
5.3
An exhaustive grid in tangent coordinates . . . . . . . . . . . . . . . . . . . . . . . .
36
5.4
Assignments, symmetry maps, and radius growth . . . . . . . . . . . . . . . . . . . .
37
5.5
Successful parents and the blocker induction . . . . . . . . . . . . . . . . . . . . . . .
38
5.6
Batch files and finite failure conditions . . . . . . . . . . . . . . . . . . . . . . . . . .
39
6
Excluding two further bases in a phase ball
40
6.1
The common Hadamard displacement
. . . . . . . . . . . . . . . . . . . . . . . . . .
41
6.2
Closed phase bins and single-vector inequalities . . . . . . . . . . . . . . . . . . . . .
41
6.3
From bins to closed vector balls . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .
44
6.4
Necessary edge tests . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .
45
6.5
The joint test with one tangent variable . . . . . . . . . . . . . . . . . . . . . . . . .
46
6.6
Exact graph exclusion . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .
47
6.7
Conservative arithmetic and invocation
. . . . . . . . . . . . . . . . . . . . . . . . .
49
7
Finite execution and the recorded certificate
49
7.1
Programs, records, and machine arithmetic
. . . . . . . . . . . . . . . . . . . . . . .
49
7.2
Specified finite control flow
. . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .
50
7.3
Finite bounds and conservative stopping . . . . . . . . . . . . . . . . . . . . . . . . .
52
7.4
The finite-execution implication . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .
52
7.5
The completed execution . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .
53
8
Conclusion of the proof
54
A Certified arithmetic
55
A.1 Arithmetic premises and elementary estimates . . . . . . . . . . . . . . . . . . . . . .
55
A.2 Pi and unit exponentials . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . . .
57
A.3 Seed filtering and seed-ball reuse . . . . . . . . . . . . . . . . . . . . . . . . . . . . .
58
A.4 Frames, comparison blocks, and A exclusion tests . . . . . . . . . . . . . . . . . . . .
59
A.5 Root certificates and normal-displacement constants . . . . . . . . . . . . . . . . . .
61
A.6 Integer lifts, dephasing, and sphere distances
. . . . . . . . . . . . . . . . . . . . . .
63
A.7 Candidate conversion and ellipsoidal coverage . . . . . . . . . . . . . . . . . . . . . .
64
A.8 The spectral and inverse-quadratic-form bounds . . . . . . . . . . . . . . . . . . . . .
65
A.9 Refinement relations, tangent grids, and radius updates
. . . . . . . . . . . . . . . .
67
A.10 Single-vector filters and vector-ball construction . . . . . . . . . . . . . . . . . . . . .
70
A.11 Pair edges and the joint directional test
. . . . . . . . . . . . . . . . . . . . . . . . .
72
A.12 Finite paths and preservation of inconclusive cases . . . . . . . . . . . . . . . . . . .
73
1
Introduction
Two orthonormal bases B and C of Cd are mutually unbiased if
|⟨b, c⟩|2 = 1
d
(b ∈B, c ∈C).
Here ⟨u, v⟩= ∑︁
j ujvj. For d ≥2, let N(d) be the largest number of pairwise mutually unbiased
orthonormal bases in Cd. Our main result is the following.
2

<!-- Page 3 -->
Theorem 1.1 (Computer-assisted). Under the arithmetic and compiler conditions in Appendix A,
the fresh complete execution documented in Section 7.5 certifies that there are no four pairwise
mutually unbiased orthonormal bases in C6. Consequently, N(6) = 3.
A common unitary transformation makes one basis the coordinate basis. The second is then the
column basis of H/
√
6, where H is a complex matrix satisfying
|Hij| = 1,
HH∗= 6I.
Such an unscaled matrix is called a complex Hadamard matrix. The upper-bound problem is to
exclude an extension of this pair by two further bases, for every possible H. The second basis is
unrestricted: the argument covers arbitrary complex Hadamard matrices, including those outside
previously studied families.
1.1
Historical context and scope
Mutually unbiased bases describe projective measurements for which a state from one basis pro-
duces the uniform outcome distribution in every other basis.
This finite-dimensional form of
complementarity appears in Schwinger’s unitary-operator framework [22]. Ivanović developed the
state-determination problem and prime-dimensional constructions [13]; Wootters and Fields proved
the statistical optimality of complete sets for state determination and constructed them in every
prime-power dimension [24]. One has N(d) ≤d+1; an operator-space proof and further prime-power
constructions are given in [1]. Dimension six is the first dimension outside the prime-power class.
The tensor-product construction gives three bases in C6 [16, Section 4]. Zauner’s dimension-six
MUB conjecture asserts that this lower bound is sharp. Its origin is traced to his 1991 diploma
thesis [25]; see also the historical account in [20, Section 2.3].
His doctoral thesis states the
corresponding quantum-design conjecture [26, Section 3.3], later translated in [27]. The equation
N(6) = 3 appears explicitly as Conjecture 1 of [16, Section 4].
Several complementary approaches developed the dimension-six problem. Grassl proved that the
standard–Fourier pair cannot belong to four mutually unbiased bases [9, Theorem 2]. Bengtsson and
collaborators studied its unbiased vectors and the surrounding landscape of Hadamard families [2].
Numerical searches by Butterley and Hall [6] and by Brierley and Weigert [4] supplied evidence for
the conjecture. Brierley and Weigert also used algebraic equations to enumerate unbiased vectors
for specified Hadamards [5]; their Section 3.4 supplies rigorous approximation bounds for exact
input matrices, while their Section 4.3 explains the limitations introduced by rounding coefficients
in sampled non-affine families.
The closest antecedent of the present proof is the certified discretization of Jaming, Matolcsi,
Móra, Szöllősi and Weiner. They proved that the standard basis together with any member of the
two-parameter Fourier family cannot be extended to four bases [15, Theorem 1.4]. Their Section 3
combines phase intervals, rigorous error bounds, subdivision, and exhaustive compatibility tests.
Jaming, Matolcsi and Móra subsequently formulated an unrestricted discretization program [14,
Sections 2–4]. The present proof completes an exhaustive cover of arbitrary second bases. The
completion and displacement estimates described below reduce this cover to a finite search with
certified error bounds.
Recent work on triples retains conjectural sufficient conditions for N(6) = 3 [19, Section 4].
The classification preprint of Cárdenes Wuttig and Tindall concerns individual order-six Hadamard
matrices and leaves their MUB compatibility unresolved [7, Section VI]. Our proof constructs a
cover of arbitrary second bases directly. Its upper bound combines that exhaustive cover with local
exclusion of two further bases and the complete execution and arithmetic contract of Theorem 7.1.
3

<!-- Page 4 -->
1.2
The covering and exclusion strategy
The second basis varies throughout the search, so the cover must retain its possible displacement
while testing additional vectors. The proof first covers every second basis by balls in its real entrywise
phases, then excludes two further bases uniformly throughout each ball. Figure 1 summarizes the
five parts of this argument.
1. Row and column rephasings make the first row and column of H equal to one. The first two
rows and columns then contain nine remaining phases. A symmetry reduction and necessary
interval tests cover their possible values by finitely many seed balls (Section 2).
2. In Stage A, write H in blocks with row and column sizes 2 + 4. The seed fixes the upper-left,
upper-right, and lower-left blocks up to their phase displacements; the lower-right 4-by-4
block remains to be completed. At each seed center that passes the frame checks, the upper-
right block and the conjugate transpose of the lower-left block have rank two, and hence
two-dimensional kernels in C4. Compressing the unknown block between these kernels gives a
2-by-2 matrix. The Hadamard equations bound its distance from
√
6 times its unitary polar
factor. A closed cover of U(2), the group of 2-by-2 unitary matrices, therefore accounts for
every feasible completion. Uniform Taylor bounds either exclude a cell or place all its exact
completions in certified phase balls (Sections 3 and 4). The frames for these kernels remain
fixed at the seed center, which need not itself be feasible.
3. In Stage B, each ball carries numerical directions approximating the tangent directions of the
Hadamard equations. A verified residual identity bounds the error in representing every exact
solution displacement by these directions. Covering the tangent coordinates and retaining
this normal bound yields smaller balls covering all the same exact solutions (Section 5). No
manifold parametrization is required.
4. In Stage C, a phase-bin search in each final ball covers every vector unbiased to the first two
bases by small vector balls. Make these vector balls the vertices of two graphs: an O edge
retains a possible orthogonal pair, and a U edge retains a possible unbiased pair. Necessary
tests remove only impossible edges. Two additional bases would require two disjoint six-cliques
in O, with all 36 cross edges in U. The finite search excludes this pattern (Section 6).
5. The complete execution accounts for every seed, every refined ball, and every initially unresolved
record. The fallback finishes with no unresolved record (Section 7).
The distinction between proposing a numerical object and certifying it is used throughout. A
floating-point center need not be an exact Hadamard matrix. A computed small eigenspace need not
parametrize a component. A numerical linear solve need not be accurate: its output is accepted only
when a separate bound verifies the required inequality. Every rejection uses a necessary condition
with an explicit safety margin. A failed certification or an exhausted search cap retains an unresolved
region; it cannot prove nonexistence.
All interval cells may be taken closed.
Their overlap, repeated phase representatives,
and redundant balls or graph vertices can weaken the exclusion but do not omit a possible
configuration.
The arithmetic premises are stated, and the finite ranges and rounding mar-
gins are proved, in Section A. The accompanying execution and build archives, identified in
verification/computation/README.md, preserve the evidence for the fresh run documented in
Section 7.5. This proof uses that run. The separate September 7 execution reported in the source
manuscript has not been authenticated here.
4

<!-- Page 5 -->
Arbitrary second basis H/
√
6
Symmetries and closed phase bins −→nine-phase seed balls
Stage A: all completions of each seed
Fixed frames and a polar factor −→a complete U(2) cover
Stages A and B: certified phase balls
Approximate tangent coordinates + bounded normal displacement
Stage C: all possible additional vectors
Closed vector bins −→vector balls −→two compatibility graphs
Every required two-clique pattern excluded
Every unresolved record retained, refined, and checked in the fallback
Figure 1: The proof preserves every exact candidate through successive covers. An exclusion removes
a region only after a necessary condition fails with its certified margin. The execution documented
in Section 7.5 supplies the finite coverage and terminal-exclusion premises of Theorem 7.1.
1.3
The elementary lower bound
The lower bound uses only the tensor-product construction mentioned above. We give it explicitly
to separate attainment of three bases from the computer-assisted exclusion of four.
Lemma 1.2 (Three mutually unbiased bases in dimension six). There exist three pairwise mutually
unbiased orthonormal bases in C6.
Proof. Identify C6 with C2 ⊗C3 in the standard product coordinates. Define
A0 = I2,
A1 =
1
√
2
(︄
1
1
1
−1
)︄
,
A2 =
1
√
2
(︄
1
1
i
−i
)︄
.
These matrices are unitary, and for r ̸= s every entry of A∗
rAs has squared modulus 1/2; the only
cross product that is not immediate from the entries is
A∗
1A2 = 1
2
(︄
1 + i
1 −i
1 −i
1 + i
)︄
.
Let ω = e2πi/3, and set
F =
1
√
3(ωjk)2
j,k=0,
D = diag(1, ω, ω),
B0 = I3,
B1 = F,
B2 = DF.
The identity 1 + ω + ω2 = 0 shows that F is unitary; D is unitary as well. Both F and DF have
entries of squared modulus 1/3. For their cross product,
(F ∗DF)jk = 1
3
2
∑︂
x=0
ωx2+(k−j)x.
5

<!-- Page 6 -->
If t = k −j is read modulo 3, the sum on the right is 1 + 2ω for t = 0 and 2 + ω2 for t = 1, 2. Each
has squared modulus 3. Consequently every entry of B∗
rBs has squared modulus 1/3 when r ̸= s.
For r = 0, 1, 2, let the columns of Ur = Ar ⊗Br form the rth basis. Each Ur is unitary. For
r ̸= s,
U∗
r Us = (A∗
rAs) ⊗(B∗
rBs),
so every entry has squared modulus (1/2)(1/3) = 1/6. Thus these three bases are mutually unbiased,
and U0 = I6.
1.4
A Lie-algebra consequence
An orthonormal basis B of C6 determines the Cartan subalgebra hB of traceless matrices diagonal
in that basis. It is spanned by the matrices bb∗−I/6 for b ∈B. The Killing form on sl6(C) is
K(X, Y ) = 12 tr(XY ); two subalgebras are Killing-orthogonal when this form vanishes between
them. For unit vectors b, c,
tr
(︁(bb∗−I/6)(cc∗−I/6)
)︁= |⟨b, c⟩|2 −1
6.
Thus two bases are mutually unbiased exactly when their associated Cartan subalgebras are Killing-
orthogonal. These algebras are closed under the standard adjoint, and the converse correspondence
uses this same adjoint condition.
Corollary 1.3 (Adjoint-closed Cartan subalgebras). Under the arithmetic and compiler conditions
of Appendix A, using the complete execution documented in Section 7.5 as in Theorem 1.1, the
maximum number of pairwise Killing-orthogonal Cartan subalgebras of sl6(C) that are all closed
under the same standard adjoint X ↦→X∗= X T is three.
Proof. By [3, Theorem 5.2], such collections of Cartan subalgebras correspond to collections of
mutually unbiased orthonormal bases of the same cardinality. Theorem 1.1 gives the upper bound
under its stated contract, and Lemma 1.2 gives attainment.
2
Equivalences and an exhaustive seed cover
The goal is to replace every possible second basis by one of finitely many nine-phase seed balls.
Closed phase discretization and necessary compatibility tests follow the approach of [15, Section 3]
and [14, Sections 2–3]. The symmetry reduction and shared-coordinate estimates below prove
completeness of this particular seed cover.
We use phases in cycles and write
e(t) = exp(2πit),
t ∈R,
with entrywise application to vectors and matrices. Matrix indices run from 0 to 5, and a phase
matrix is stored in row-major order, with (i, j) in position 6i + j. The Hermitian inner product
is ⟨u, v⟩= ∑︁
j ujvj, and A∗denotes conjugate transpose. Vectors have their Euclidean norms; a
matrix regarded as a phase or displacement vector has Frobenius norm ∥· ∥F . The notation ∥· ∥op
denotes the induced Euclidean operator norm. We identify a complex equation with its real and
imaginary parts, in that order, so that a complex scalar and its realification have the same norm.
An angle is in radians only when this is stated explicitly.
6

<!-- Page 7 -->
2.1
Equivalences and phase gauges
Definition 2.1. A matrix H ∈C6×6 is a complex Hadamard matrix here if every entry has modulus
one and HH∗= 6I. It is extendible if the standard basis and the columns of H/
√
6 belong to a
family of four mutually unbiased orthonormal bases.
A common unitary maps the first member of any proposed family to the standard basis.
Unbiasedness to that basis forces the entries of the second basis matrix to have modulus 1/
√
6. Thus
it is H/
√
6 for a matrix as in Definition 2.1; since H is square, HH∗= 6I also gives H∗H = 6I.
Every such H admits a real phase lift P with H = e(P).
Lemma 2.2 (Equivalences). Extendibility is invariant under row or column permutations, multipli-
cation of rows or columns by unit scalars, complex conjugation, and transposition.
Proof. Permuting or rephasing columns only changes the order or phases of vectors within the
second basis. A row permutation or row rephasing is a common unitary operation on all four bases;
it preserves the standard basis up to the same irrelevant changes. Complex conjugation preserves
both orthogonality and the moduli of inner products.
For transposition, put U = H/
√
6. Apply the common unitary U∗to a family whose first two
basis matrices are I, U. These two matrices become U∗, I. Interchange their roles and conjugate
every coordinate. The first two matrices are now I, UT . All these operations are reversible, which
proves the assertion in both directions.
The transposition argument applies to an exact Hadamard matrix. It does not assert that an
approximate center supplies a unitary change of basis.
For a real 6-by-6 matrix z, define double centering by
(Πz)ij = zij −1
6
∑︂
b
zib −1
6
∑︂
a
zaj + 1
36
∑︂
a,b
zab.
(2.1)
Its range is the horizontal subspace of matrices with every row sum and every column sum zero.
We also use unwrapped dephasing,
D0(P)ij = Pij −Pi0 −P0j + P00.
(2.2)
Lemma 2.3 (Horizontal phase representatives). The map Π is the orthogonal projection onto the
horizontal subspace. In particular, ∥Πz∥F ≤∥z∥F . If two phase representatives have difference
z, the second is equivalent under row and column rephasings to the first plus Πz. This statement
remains valid after arbitrary entrywise integer changes of phase representatives.
Proof. Formula (2.1) has zero row and column sums, and z −Πz is a sum of a matrix constant on
each row and a matrix constant on each column. Every such sum is orthogonal to the horizontal
subspace in the real Frobenius inner product. This proves the projection assertion and its norm
bound. If Q = P + z, then P + Πz = Q −(z −Πz) differs from Q by row and column phases, which
are allowed by Lemma 2.2. Entrywise integer additions leave e(P) unchanged.
Likewise, D0(P) gives an equivalent matrix with first row and column phases zero. When a
wrapped difference is used, its chosen integers define legitimate phase representatives. No argument
requires a rounded decision at a half-integer to agree with a uniquely preferred nearest representative.
7

<!-- Page 8 -->
2.2
A symmetry arrangement for nine phases
The gap of a finite circular multiset is its largest circular gap. Equivalently, it is the greatest length
of an open arc containing no point of the multiset. Points are counted with multiplicity when sorted;
a repeated point contributes a zero gap. For each pair of distinct rows of P, consider their six phase
differences modulo one, and do the same for each pair of distinct columns.
Lemma 2.4 (Seed arrangement). Every exact Hadamard matrix has an equivalent dephased
representative for which a pair of rows attaining the minimum gap among all row and column pairs
is the first pair, and its phases can be written
x = (0, x1, x2, x3, x4, x5),
0 ≤x1 ≤· · · ≤x5 ≤1,
gx = 1 −x5,
x1 ≤x5 −x4.
(2.3)
After any one of these five noninitial columns is selected and moved to second position, the last four
rows can be permuted so that the second column has phases
y = (0, ξ, y2, y3, y4, y5),
0 ≤y2 ≤y3 ≤y4 ≤y5 ≤1,
(2.4)
where ξ is the selected entry of x. These lists satisfy
5
∑︂
j=0
e(xj) = 0,
5
∑︂
j=0
e(yj) = 0,
gy ≥gx.
(2.5)
Proof. There are finitely many row and column pairs, so a pair of minimum gap exists. Transpose if
it is a column pair, and permute rows to make it the first pair. Choose one of its largest gaps, start
the circular ordering immediately after that gap, and use this starting point as the first column.
Dephase the first row and column. Ordering the remaining columns along the complementary arc
gives gx = 1 −x5 and the sorted list in (2.3).
If the final orientation inequality fails, interchange the two selected rows, use the old x5 column
as the starting column, and reverse the ordering. The new list is
x′
0 = 0,
x′
i = x5 −x5−i
(1 ≤i ≤5).
It has the same distinguished largest gap, and x′
1 = x5 −x4 whereas x′
5 −x′
4 = x1. Thus this
orientation satisfies the required inequality whenever the former one does not. The construction
uses a chosen largest gap and is unchanged in validity by ties or repeated points.
Select a noninitial column and place it second. Permuting the last four rows sorts its last four
phase entries, without changing either of the first two rows. Orthogonality of those rows gives
the first vanishing sum in (2.5); orthogonality of the first two columns gives the second. Row and
column rephasings rotate the relevant difference multisets; permutations merely reorder points or
relabel pairs. Transposition interchanges the two collections of pairs. Consequently their minimum
gap remains gx, and the newly selected column pair has gy ≥gx.
Set N = 112 and w = 1/N. All bins are closed:
Ib = [b/N, (b + 1)/N],
ub = (b + 1/2)/N,
0 ≤b < N.
(2.6)
They cover [0, 1], including both endpoints. Assignments at shared boundaries need not be unique.
Sorted exact phases admit nondecreasing bin indices, so write the five indices for x1, . . . , x5 as
bX = (a, b, c, d, l),
0 ≤a ≤b ≤c ≤d ≤l < N.
8

<!-- Page 9 -->
The orientation condition implies the necessary integral restriction
a
N ≤x1 ≤x5 −x4 ≤l + 1 −d
N
,
a ≤l −d + 1.
(2.7)
For this index tuple choose s ∈{0, . . . , 4} as the first minimizer of |2bX
s + 1 −N|. This is the
rule in seeds::mk. Its selected original column is s + 1, its selected exact phase is ξ = xs+1, and
the new column order is the original column zero, column s + 1, and the other four columns in their
former order. This selection only specifies a column; it imposes no further condition on ξ.
After arranging y as in (2.4), its five varying entries have bins
bY = (bX
s , bY
1 , bY
2 , bY
3 , bY
4 ),
0 ≤bY
1 ≤bY
2 ≤bY
3 ≤bY
4 < N.
The shared entry uses precisely the same bin as in x; it is not required to be ordered relative to the
four tail bins.
Lemma 2.5 (Stability of circular gaps). If each point of one circular multiset is matched to a point
of another at circular distance at most δ, their gaps differ by at most 2δ.
Proof. Take an empty open arc of length L in the first multiset. If L > 2δ, trim δ from each end. A
point of the second multiset inside the remaining open arc would have its matched first point in the
original empty arc, a contradiction. Hence the second gap is at least L −2δ. If L ≤2δ, the same
lower bound follows from nonnegativity. Apply this to a largest gap and then interchange the two
multisets. No preservation of the sorted order is used.
Lemma 2.6 (Necessary midpoint gap filters). For every bin pair containing lists as in Lemma 2.4,
the midpoint gaps, including the fixed zero, satisfy
gx,mid ≤1 −l −1
N ,
gy,mid ≥1 −l + 2
N .
(2.8)
Proof. Each varying phase is within w/2 of its midpoint, and the initial zero is unchanged. Lemma 2.5
bounds each gap change by w. Since x5 ∈[l/N, (l + 1)/N], we have 1 −(l + 1)/N ≤gx ≤1 −l/N.
Combining these inequalities with gy ≥gx proves both assertions.
For sorted midpoint bin indices q0, . . . , q4, the gap used by mk is
max
{︃q0 + 1/2
N
, q1 −q0
N
, . . . , q4 −q3
N
, 1 −q4 + 1/2
N
}︃
.
For a Y tuple it sorts a copy solely for this computation, preserving the stored shared-first ordering.
2.3
Vanishing-sum filters and the shared displacement
For either list, let u = (u0, . . . , u4) be its five varying midpoints. Define the real two-vector c and
real 2-by-5 matrix J by
c = 1 + ∑︁4
j=0 e(uj)
2πi
,
Jj = e(uj),
(2.9)
using realification in both definitions.
9

<!-- Page 10 -->
Lemma 2.7 (Necessary sum test). If 1 + ∑︁4
j=0 e(uj + ∆j) = 0 and |∆j| ≤w/2, then
∥c + J∆∥≤5πw2
4
.
(2.10)
In particular, for every v ∈R2,
|v · c| ≤5πw2
4
∥v∥+ w
2
4
∑︂
j=0
|v · Jj|.
(2.11)
Proof. The second derivative of e(t) has modulus 4π2. Taylor’s formula with integral remainder
therefore gives
⃓⃓⃓⃓
e(uj + ∆j) −e(uj)
2πi
−e(uj)∆j
⃓⃓⃓⃓≤π∆2
j.
Sum the five remainders and use the vanishing-sum hypothesis to obtain (2.10). Taking the dot
product with v, followed by the triangle inequality and |∆j| ≤w/2, gives (2.11).
The function sumok tests (2.11) in the residual direction and in directions perpendicular to the
five unit-exponential columns. The inequality holds for every real direction, so their numerical
construction need not reproduce any prescribed exact direction. The one-sided margins for evaluating
the residuals and supports are established in Section A.
In grid units h = N∆, write
E = 5π
4N ,
∥Jh + Nc∥≤E,
|hj| ≤1
2.
(2.12)
Lemma 2.8 (Shared-coordinate intervals). Let t be the position of a shared entry in one of the two
lists. Every feasible displacement satisfies, for each v ∈R2,
|Nv · c + (v · Jt)ht| ≤E∥v∥+ 1
2
∑︂
j̸=t
|v · Jj|.
(2.13)
If a = v · Jt ̸= 0 and the right side is r, this is the closed interval constraint
−Nv · c
a
−r
|a| ≤ht ≤−Nv · c
a
+ r
|a|.
(2.14)
The intervals obtained for the shared entry from X and Y must intersect.
Proof. Separate the shared term in (2.12), take its dot product with v, and bound each remaining
coordinate by 1/2. Solving the resulting absolute-value inequality gives (2.14) for either sign of a.
The shared midpoint is identical in both lists, so the same exact grid displacement belongs to both
sets of necessary intervals.
The function extend begins with [−1/2, 1/2] and intersects these constraints, using the shared
column direction and directions perpendicular to the other four columns. Here t = s for X and
t = 0 for Y . It omits divisors of magnitude below 10−6, which only removes a constraint. Numerator
and endpoint margins enlarge the computed intervals, as proved in Section A. The pair is rejected
only when the two resulting intervals are strictly disjoint; a common endpoint is retained.
The enumeration in seeds::build now has an explicit interpretation. It visits every weakly
increasing five-bin X tuple and applies (2.7), the first inequality in (2.8), and sumok. Separately,
for every possible first bin it visits all weakly increasing four-bin Y tails and applies sumok. The
program covout matches the shared bin, applies the second gap inequality, and intersects the shared
displacement intervals. Every discarded exact solution would therefore violate one of the necessary
conditions just proved. The numerical gap comparisons include outward slack, treated in Section A.
10

<!-- Page 11 -->
2.4
Certified reuse of seed centers
The nine seed coordinates, before moving the selected column, are
q = (x1, x2, x3, x4, x5, y2, y3, y4, y5) ∈R9.
(2.15)
For a bin pair let u ∈R9 be its rational midpoint and put h = N(q −u). Thus h ∈[−1/2, 1/2]9;
the shared displacement is hs. Retaining u as a center would cover the entire bin with radius
3/(2N) < 0.032. To reduce the number of centers, we instead test whether its feasible portion lies
in a radius-0.032 ball about a previously retained midpoint. If no such test succeeds, we retain u.
Let JX, JY , cX, cY denote the data in (2.9). Define a real 4-by-9 matrix J∗by specifying its
action:
J∗h =
(︄
JX(h0, h1, h2, h3, h4)T
JY (hs, h5, h6, h7, h8)T
)︄
,
p∗=
(︄
−NcX
−NcY
)︄
.
(2.16)
For feasible h we have J∗h = p∗+ r∗, where the two real two-vector blocks rX, rY of r∗satisfy
∥rX∥, ∥rY ∥≤E.
Lemma 2.9 (Support bounds for center reuse). Let u′ be a previously retained midpoint with the
same selected position s, and let k = N(u −u′) ∈Z9. Every feasible displacement in the current bin
pair satisfies
N2∥q −u′∥2 = ∥k + h∥2 ≤∥k∥2 + 9
4 + 2k · h.
(2.17)
Two upper bounds for the last term are
2k · h ≤
8
∑︂
j=0
|kj|,
(2.18)
2k · h ≤
8
∑︂
j=0
|kj −(JT
∗v)j| + 2v · p∗+ 2E(∥vX∥+ ∥vY ∥),
v ∈R4,
(2.19)
where vX, vY are the two real two-vector blocks of v.
Proof. Expand the square in (2.17) and use ∥h∥2 ≤9/4. The coordinate bounds give (2.18). For
the other bound, write
2k · h = 2(k −JT
∗v) · h + 2v · p∗+ 2v · r∗.
The first term is at most ∑︁
j |kj −(JT
∗v)j| by the same coordinate bounds. Cauchy–Schwarz on the
two residual blocks bounds the last term by 2E(∥vX∥+ ∥vY ∥).
The function supdual proposes vectors v and evaluates the right side of (2.19). The validity of
a proposal does not depend on how it was generated or on the accuracy of the heuristic linear solve.
Only finite proposed components of magnitude at most 104 are used. Its evaluation replaces 1.25π/N
by the larger 1.251π/N and adds a final support margin. Section A proves that the resulting bound
is conservative.
Set R = 0.032. For a proposed previous center, testBucket first tries (2.18), and then, if
applicable, the dual bound. It returns success only when the resulting upper bound in (2.17) is
below the safely lowered comparison threshold for (NR)2. Hence success certifies the entire feasible
portion of the current bin pair, rather than just its midpoint. Distance cutoffs, bucket indices, and
reach tests only decide which previous centers to try. Omitting a possible previous center cannot
produce a successful coverage test.
11

<!-- Page 12 -->
For clarity, the shared column is counted once in (2.15), although its displacement enters both
equations in (2.16). Reuse requires equality of the selected position s. Moving that position to the
start of the five X coordinates then applies the same coordinate permutation to the current point
and the retained center, and preserves their Euclidean distance. The resulting order is the selected
X entry, the other four X entries in order, and the four Y tail entries. These are precisely the nine
entries of the dephased first two rows and columns used in the next stage. Centers retained earlier
for the same X tuple are handled identically, with the first five components of k zero.
Proposition 2.10 (Exhaustive seed cover). For a completed execution of the specified covout
traversal under the arithmetic conditions of Section A, the written rational midpoint centers, each
with its recorded selected position, cover the seed coordinates of every exact complex Hadamard
matrix up to the equivalences of Lemma 2.2, by closed Euclidean balls of radius 0.032. After the
indicated column ordering and conversion of the centers to binary phase values, radius 0.0320001 is
sufficient.
Proof. Given an exact Hadamard matrix, first use Lemma 2.4 to arrange x. Choose a nondecreasing
closed bin assignment, determine s from that tuple, and then arrange and assign y with the same
shared bin. All these choices exist also on bin boundaries and at repeated phases. The tuple is
present in the stated enumeration. Lemmas 2.6, 2.7, and 2.8, together with their certified outward
numerical margins, ensure that its bin pair is not rejected by a necessary filter.
Consider the retained centers as the remaining bin pairs are traversed. If a coverage test succeeds,
Lemma 2.9 and the certified comparison margins put every feasible point of the current pair in a
radius-R ball about an already retained center. If no test succeeds, the program retains the current
midpoint itself. Its distance from any point of its full nine-dimensional bin is at most
√
9
2N =
3
224 < 0.032.
Thus, by induction over the traversal, the retained centers cover every feasible point in every
processed pair. Restricting the attempted reuse centers can only cause further midpoint insertions.
Previously retained centers remain retained and are included in the output.
The common selected-position permutation preserves all these distances. Finally, Section A
bounds the joint error of the nine binary midpoint phases by less than 10−14. The triangle inequality
therefore permits the enlarged radius 0.0320001. The centers need not themselves satisfy the exact
Hadamard equations; their balls cover the necessary seed coordinates of all exact solutions.
3
Completion over a fixed seed ball
This section supplies necessary conditions for a dephased Hadamard matrix whose nine seed phases
lie in one prescribed ball. It reduces the remaining completion problem to a covering of U(2). The
reduction uses frames fixed at the seed center; no exact Hadamard matrix is assumed to occur at
that center. All statements in this section first concern exact real and complex arithmetic. The
implementation uses the outward replacements and comparison margins justified in Section A.
3.1
Seed blocks and fixed complementary frames
Fix the stored seed center, taking its binary phase coordinates as exact real numbers. After moving
the shared column into the second position, write its relevant unit entries as a, b0, . . . , b3, c0, . . . , c3,
12

<!-- Page 13 -->
and put
E0 =
(︄
1
1
1
a
)︄
,
B0 =
(︄
1
1
1
1
b0
b1
b2
b3
)︄
,
(C0)i,: = (1, ci).
(3.1)
A feasible completion is an entrywise unit-modulus matrix
H′ =
(︄
E′
B′
C′
D′
)︄
,
H′H′∗= H′∗H′ = 6I,
with first row and first column equal to one. Its seed displacements, measured in radians, are
ordered as
s = (sa, sb0, . . . , sb3, sc0, . . . , sc3) ∈R9.
Thus the varied entries are aeisa, bjeisbj , and cieisci. The shared entry occurs once in s. With
zero-based row-major phase indexing, these coordinates occupy
(7, 8, 9, 10, 11, 13, 19, 25, 31).
(3.2)
The enlarged seed radius in cycles is denoted by rs, and Rs = 2πrs. In the stated computation
rs = .0320001. Set ∆E = E′ −E0, and define ∆B, ∆C similarly. To avoid confusing norms with
entries of the blocks, write
e1 = ∥∆E∥F ,
b′
1 = ∥∆B∥F ,
c′
1 = ∥∆C∥F .
The chord bound |eix −1| ≤|x| gives
e2
1 + (b′
1)2 + (c′
1)2 ≤∥s∥2 ≤R2
s.
(3.3)
Lemma 3.1 (Fixed frames). Let p ∈C4 have unit-modulus entries, let S = ∑︁
j pj, and set
M = (1 p). The squared singular values of M are 4 ± |S|. If |S| < 4, then
M(M∗M)−1 =
1
16 −|S|2
(︁41 −pS , 4p −1S
)︁.
(3.4)
Under the same condition |S| < 4, there is an orthonormal 4-by-2 matrix K with range ker M∗.
It may be constructed by completing 1/2 and the normalized residual of p by projected coordinate
vectors with nonzero residuals.
Proof. Direct multiplication gives
M∗M =
(︄
4
S
S
4
)︄
.
Its eigenvalues and inverse give the assertions about singular values and (3.4).
The first two
Gram–Schmidt vectors span ran M. At each subsequent step, the orthogonal complement of the
vectors already selected is nonzero. Since the coordinate vectors span C4, at least one has a
nonzero projection into that complement. Selecting and normalizing such a projection gives the
next orthonormal vector. The final two vectors form K.
Apply Lemma 3.1 to p = (bj)j and p = (ci)i. Throughout the seed ball keep the resulting frames
fixed, and write
GB = B∗
0(B0B∗
0)−1,
GC = C0(C∗
0C0)−1,
ran KB = ker B0,
ran KC = ker C∗
0.
(3.5)
13

<!-- Page 14 -->
Here K∗
BKB = K∗
CKC = I2. Define
mB = σmin(B0),
mC = σmin(C0),
m = min(mB, mC) > 0,
so that ∥GB∥op = 1/mB and ∥GC∥op = 1/mC. The numerical construction chooses particular
coordinate vectors; the ideal frames in this argument use those same choices. The acceptance checks
on rank and residual norms certify that this construction is defined. A failed frame check leaves the
seed unresolved and never excludes it.
We shall use the orthogonal projections
PK = KBK∗
B,
PB = I −PK = GBB0,
PC = I −KCK∗
C = GCC∗
0.
(3.6)
Finally, put
A0 = ∥E0∥op =
√︂
2 + |1 + a|,
A∗= min(2, A0 + Rs).
(3.7)
Both A0 and ∥E′∥op are at most A∗. Indeed A0 ≤2, every entry of E′ has modulus one and hence
∥E′∥op ≤∥E′∥F = 2, and ∥E′∥op ≤A0 + e1 ≤A0 + Rs.
3.2
A unitary associated to every feasible completion
The polar decomposition associates a unitary with a nonsingular square matrix, and its nearest-
unitary property in unitarily invariant norms is classical [8, Theorem 1]; see also [10, Theorem 1.1
and Corollary 2.3]. Here the compressed completion has an explicit positive defect. The next lemma
derives the trace-defect estimate required for the finite U(2) cover.
Lemma 3.2 (Polar comparison). For a feasible completion let Y = K∗
CD′KB. Then
6I −Y ∗Y = K∗
BB′∗B′KB + K∗
BD′∗PCD′KB ⪰0,
(3.8)
tr(6I −Y ∗Y ) ≤(b′
1)2 + (∥E′∥opb′
1 +
√
6 c′
1)2
m2
C
≤q,
(3.9)
where
q = R2
s
(︄
1 + A2
∗+ 6
m2
C
)︄
.
(3.10)
If q < 6, the polar factor V = Y (Y ∗Y )−1/2 belongs to U(2) and satisfies
∥Y −
√
6V ∥F ≤p :=
q
√
6 + √6 −q.
(3.11)
Proof. The lower-right block of H′∗H′ = 6I is B′∗B′ + D′∗D′ = 6I. Compress it by KB, and
subtract Y ∗Y = K∗
BD′∗(I −PC)D′KB. This proves (3.8). Its trace is
∥B′KB∥2
F + ∥PCD′KB∥2
F .
Since B0KB = 0, the first term is at most (b′
1)2. The off-diagonal block of column orthogonality
gives C′∗D′ = −E′∗B′, and consequently
C∗
0D′KB = −E′∗∆BKB −∆C∗D′KB.
Now PC = GCC∗
0 and ∥D′∥op ≤
√
6. These facts give the first inequality in (3.9). For the second,
apply Cauchy–Schwarz to A∗b′
1 +
√
6c′
1 and then use (3.3).
14

<!-- Page 15 -->
Let ℓ1, ℓ2 be the eigenvalues of 6I −Y ∗Y . They are nonnegative and have sum at most q < 6.
The singular values of Y are therefore positive and equal to
√︁6 −ℓj, so its polar factor is unitary.
Moreover
√
6 −
√︂
6 −ℓj =
ℓj
√
6 +
√︁6 −ℓj
≤
ℓj
√
6 + √6 −q.
Taking the Euclidean norm of these two singular-value differences, and using
√︂
ℓ2
1 + ℓ2
2 ≤ℓ1 + ℓ2 ≤q,
proves (3.11).
The inequality q < 6 is checked using outward bounds. In the specified parameter range the
stronger bound q < .32 follows from the accepted frame checks and the seed radius; see Section A.
The reduction therefore assigns at least one V ∈U(2) to every feasible completion of an accepted
seed ball.
3.3
The unitary cells and their Taylor bounds
Lemma 3.3 (A closed covering of U(2)). Every V ∈U(2) has a representation
V = e(α)
(︄
e(β) cos(2πt)
e(γ) sin(2πt)
−e(−γ) sin(2πt)
e(−β) cos(2πt)
)︄
,
(3.12)
with 0 ≤α ≤1
2, 0 ≤t ≤1
4, and 0 ≤β, γ ≤1. For an integer Nu divisible by four, the products of
closed intervals of width 1/Nu in these ranges cover this parameter domain. Their four bin counts
are Nu/2, Nu/4, Nu, Nu.
Proof. Choose a square root of det V having phase α ∈[0, 1/2] in cycles. Then e(−α)V ∈SU(2)
and has the form
(︄
z
w
−w
z
)︄
,
|z|2 + |w|2 = 1.
Choose t ∈[0, 1/4] with |z| = cos(2πt) and |w| = sin(2πt), and choose phases β and γ for z and w.
A phase of a zero entry may be chosen arbitrarily. Thus no boundary case requires division by an
entry. The interval products cover the stated closed domain directly.
Fix one cell and denote its midpoint matrix by U. If V is represented inside the cell, let
θ = (θα, θt, θβ, θγ),
|θj| ≤h := π
Nu
,
(3.13)
be its displacement from the midpoint in radians. Denote the midpoint angular differential, applied
to this displacement, by dU[θ]. All four derivatives here are with respect to radian angles, although
(3.12) uses cycle coordinates.
Lemma 3.4 (Uniform cell Taylor estimates). For the cell and displacement in (3.13),
∥V −U∥F ≤
√
6h,
∥V −U −dU[θ]∥F ≤
√
42
2 h2.
(3.14)
Proof. Follow the straight segment in the four angle coordinates and write its matrix as U(τ),
0 ≤τ ≤1. For this proof abbreviate the four constant angular velocities as x = θα, y = θt, z = θβ,
and w = θγ, and let T be the current radian t angle. Differentiating the four entries yields
∥U′(τ)∥2
F = 2
(︁x2 + y2 + z2 cos2 T + w2 sin2 T
)︁≤6h2.
15

<!-- Page 16 -->
For the two diagonal entries, the squared magnitudes of the real factors in the second derivative
have sum
(︁((x + z)2 + y2)2 + ((x −z)2 + y2)2)︁cos2 T
= 2
(︁(x2 + z2 + y2)2 + 4x2z2)︁cos2 T ≤26h4 cos2 T.
The imaginary factors of those two entries contribute
4y2(︁(x + z)2 + (x −z)2)︁sin2 T ≤16h4 sin2 T.
The off-diagonal entries give the same two bounds with z replaced by w and cosine and sine
interchanged. Real and imaginary factors add in squared magnitude. Hence ∥U′′(τ)∥2
F ≤42h4.
Integrating the first derivative, and then using the integral Taylor remainder with weight 1 −τ,
proves (3.14).
For clarity about the implementation, if the entries of U are Uij, its alpha derivative is iU, its beta
derivative has diagonal entries iU00, −iU11 and zero off-diagonal entries, and its gamma derivative
has off-diagonal entries iU01, −iU10 and zero diagonal entries. The t derivative differentiates the
displayed sine and cosine factors. These are precisely the four angular derivatives assembled by
uc::init and uc::initDeriv.
3.4
Comparison with a cell center
For the fixed seed and unitary cell define
D = Dspan + Dker,
Dspan = −C0E∗
0G∗
B,
Dker =
√
6KCUK∗
B,
Z = D′ −D.
(3.15)
The symbol D henceforth denotes this comparison block, which need not be entrywise flat. It is not
asserted to be the lower block of a Hadamard matrix at the seed center.
Lemma 3.5 (Orthogonal comparison pieces). The matrices ZPB, PCZPK, and (I −PC)ZPK are
pairwise Frobenius-orthogonal and sum to Z. They satisfy
ZPB = (−∆CE∗
0 −C′∆E∗−D′∆B∗)G∗
B,
(3.16)
PCZPK = GC(−E′∗∆B −∆C∗D′)PK,
(3.17)
(I −PC)ZPK = KC(Y −
√
6U)K∗
B.
(3.18)
Consequently every feasible completion associated to this unitary cell satisfies
∥Z∥F ≤z :=
⌜
⃓
⃓
⎷
(︄
Rs(
√
6 + A∗)
m
)︄2
+ (6h + p)2.
(3.19)
Proof. The right projections PB, PK are complementary and orthogonal; within the right PK part,
the left projections PC, I −PC are complementary and orthogonal. This proves the decomposition
and orthogonality. Row orthogonality gives D′B′∗= −C′E′∗. Since PB = B∗
0G∗
B, DkerPB = 0, and
DspanPB = Dspan, subtracting the comparison block gives (3.16). The identity C′∗D′ = −E′∗B′,
together with B0PK = 0 and PCDPK = 0, gives (3.17). The definitions of Y , KB, and KC give
(3.18).
16

<!-- Page 17 -->
Put rEB =
√︂
e2
1 + (b′
1)2. The four lower rows of H′ are orthogonal and have norm
√
6, so
∥[C′ D′]∥op =
√
6. Therefore
∥ZPB∥F ≤
√
6rEB + A0c′
1
mB
,
∥PCZPK∥F ≤A∗b′
1 +
√
6c′
1
mC
≤A∗rEB +
√
6c′
1
m
.
The vector of these two norms is bounded componentwise by
1
m
(︄√
6
A∗
A∗
√
6
)︄(︄
rEB
c′
1
)︄
.
The displayed matrix has operator norm
√
6 + A∗; its input norm is at most Rs by (3.3). For the
third piece, multiplication by the two orthonormal frames preserves Frobenius norm, and
∥Y −
√
6U∥F ≤∥Y −
√
6V ∥F +
√
6∥V −U∥F ≤p + 6h.
Pythagoras for the three pieces gives (3.19).
Lemma 3.6 (A row-block operator bound). For every cell midpoint U ∈U(2),
∥[C0 D]∥op ≤L := max
(︃√
6, ∥C0∥op
√︂
1 + (A0/mB)2
)︃
.
(3.20)
Also ∥DPK∥op =
√
6 and
∥D∥op ≤max
(︃√
6, ∥C0∥opA0
mB
)︃
.
(3.21)
Proof. The two terms Dspan, Dker in (3.15) have orthogonal right domains and orthogonal ranges.
In particular the cross terms in DD∗vanish, and G∗
BGB = (B0B∗
0)−1 gives
[C0 D][C0 D]∗= C0
[︁I + E∗
0(B0B∗
0)−1E0
]︁C∗
0 + 6KCK∗
C.
(3.22)
The first summand has range in ran C0 and operator norm at most ∥C0∥2
op(1 + A2
0/m2
B). The second
is six times the projection onto its orthogonal complement. Thus their sum has norm equal to
the larger of their norms, proving (3.20). Omitting the C0C∗
0 contribution proves (3.21). Finally
DPK = Dker, whose two nonzero singular values are
√
6.
3.5
A uniform linearization remainder
Let E1, B1, C1 be the seed first variations: at a varied entry, multiply the center entry by i times
the corresponding component of s; all fixed entries have variation zero. Define the linear map
J (s, θ) = (−C1E∗
0 −C0E∗
1 −DB∗
1)G∗
B
+ GC(−E∗
0B1 −C∗
1D)PK +
√
6KCdU[θ]K∗
B.
(3.23)
This is a necessary linear comparison inferred from the exact orthogonality equations. In particular
it is not obtained by assuming that the fixed frames vary differentiably with the seed or that an
exact completion exists at every seed center.
17

<!-- Page 18 -->
Lemma 3.7 (Linear remainder bound). Every feasible completion associated to the cell satisfies
∥Z −J (s, θ)∥F ≤Er,
Er =
⌜
⃓
⃓
⎷e2
off +
(︄√
6 · 42
2
h2 + p
)︄2
,
(3.24)
where
eoff = R2
s(L + A0 + 1)
2m
+ zRs
m .
(3.25)
Proof. The first two terms of (3.23) lie respectively in the spaces of the first two projections in
Lemma 3.5; the last term lies in the third. We bound the remainders in those spaces.
First replace C′, D′ in (3.16) by C0, D. The additional numerator terms are −∆C∆E∗−Z∆B∗.
Replacing E′, D′ in (3.17) by E0, D leaves −∆E∗∆B −∆C∗Z. Across the two orthogonal output
spaces, the seed-only product terms have combined Frobenius norm at most
e1
√︂
(b′
1)2 + (c′
1)2
m
≤R2
s
2m.
The product terms involving Z have combined norm at most
∥Z∥F
√︂
(b′
1)2 + (c′
1)2
m
≤zRs
m .
These inequalities use submultiplicativity with a Frobenius norm on the varying factor, the bounds
on GB, GC, and contraction by PK.
It remains in the first two spaces to replace each of ∆E, ∆B, ∆C by its first variation. Since
|eix −1 −ix| ≤x2/2, the combined Frobenius norm of their three Taylor remainders is at most
1
2
⎛
⎝
9
∑︂
j=1
s4
j
⎞
⎠
1/2
≤1
2∥s∥2 ≤1
2R2
s.
For arbitrary remainder inputs FE, FB, FC, put x = (∥FE∥2
F +∥FB∥2
F )1/2 and y = ∥FC∥F . Lemma 3.6
shows that the norms of their two linear output pieces are bounded componentwise by
1
m
(︄
L
A0
A0
√
6
)︄(︄
x
y
)︄
.
For the second component use ∥DPK∥op =
√
6. Since L ≥
√
6, the matrix has operator norm at
most L+A0. The combined seed Taylor contribution is therefore at most R2
s(L+A0)/(2m). Adding
the two product bounds gives (3.25).
In the third space the exact remainder is
KC
[︁Y −
√
6U −
√
6dU[θ]
]︁K∗
B.
Insert
√
6V , and apply the polar and unitary Taylor bounds. Its norm is at most p +
√
6 · 42h2/2.
This space is orthogonal to the first two, so Pythagoras proves (3.24).
Here is the entrywise form used to assemble (3.23). For 0 ≤i, j, k < 4, its shared seed coefficient
is
−ciia(GB)j1,
18

<!-- Page 19 -->
its bk coefficient is
−
[︁(GC)i0 + (GC)i1a
]︁ibk(PK)kj −Dikibk(GB)j1,
and its ck coefficient is
−1i=k ick
(︁(GB)j0 + a(GB)j1
)︁−(GC)i1ick(Dker)kj.
For the angular coefficients, if the entries of U are flattened in row-major order, use
Wij,l =
√
6(KC)i,⌊l/2⌋(KB)j,l mod 2,
0 ≤l < 4,
and contract with each angular derivative of U. These formulas identify the fixed and moving parts
of block::setup, makeD, and makeJ.
3.6
Necessary flatness and separating inequalities
We have bounded both the total block displacement Z = D′ −D by z and its remainder after the
linear comparison J (s, θ) by Er. We now use these two bounds in the necessary equations |D′
ij| = 1:
the first test uses the total displacement alone, and the second also uses its linear comparison and
the seed sum equations.
Lemma 3.8 (Norm exclusion). A feasible completion associated to a cell must satisfy
3
∑︂
i,j=0
(|Dij| −1)2 ≤z2.
(3.26)
Proof. Each D′
ij has modulus one, and the reverse triangle inequality gives
⃓⃓|Dij| −1
⃓⃓≤|D′
ij −Dij|.
Sum the squares and use (3.19).
For the second test define two complex constants and their linear parts by
cX = (1 + a + ∑︁
j bj)/i,
JXs = asa + ∑︁
j bjsbj,
cY = (1 + a + ∑︁
i ci)/i,
JY s = asa + ∑︁
i cisci.
The corresponding exact row and column sums vanish. Taylor’s formula therefore gives cX + JXs +
ρX = 0 and cY + JY s + ρY = 0, with
|ρX| ≤1
2R2
s,
|ρY | ≤1
2R2
s.
(3.27)
Take real and imaginary parts of these two equations, in that order. Append the following sixteen
real constants and linear forms:
cij = |Dij|2 −1
2
,
Jij(s, θ) = Re
(︁DijJij(s, θ)
)︁.
(3.28)
Denote the resulting real constant vector by call ∈R20 and the real linear matrix by Jall ∈R20×13,
with its first nine columns corresponding to s and its last four to θ.
19

<!-- Page 20 -->
Lemma 3.9 (Directional exclusion). Let y ∈R20 be arbitrary, split as two pairs yX, yY ∈R2 and a
flat part yD ∈R16, and write
g = J∗
ally = (gs, gθ) ∈R9 × R4.
Every feasible completion associated to the cell satisfies
y · call ≤Rs∥gs∥+ h∥gθ∥1 + Er∥D ◦yD∥F
+ 1
2z2 max
(︁0, max
i,j (−yD,ij)
)︁+ 1
2R2
s(∥yX∥+ ∥yY ∥).
(3.29)
Here ◦denotes entrywise multiplication, with the sixteen flat coordinates arranged as a 4-by-4 matrix.
Proof. Write R = Z −J (s, θ), so ∥R∥F ≤Er. Expanding the exact flatness equation gives
0 = |D′
ij|2 −1
2
= cij + Jij(s, θ) + Re(DijRij) + 1
2|Zij|2.
Weight these equations by yD, and weight the two complex seed equations by yX, yY using their
real coordinate pairs. Move every term other than y · call to the right. The linear contribution
is bounded above by Rs∥gs∥+ h∥gθ∥1, using the seed ball and angle box. Real Cauchy–Schwarz
bounds the flat remainder contribution by Er∥D ◦yD∥F . The seed remainders contribute at most
the last term of (3.29) by (3.27).
The quadratic term has a fixed sign before weighting.
After it is moved to the right its
contribution is
−1
2
∑︂
i,j
yD,ij|Zij|2 ≤1
2 max
(︁0, max
i,j (−yD,ij)
)︁∑︂
i,j
|Zij|2.
Use ∥Z∥F ≤z. This proves the remaining term and the stated inequality.
Corollary 3.10 (Dual certificates). A cell contains no feasible completion if (3.26) fails, or if some
real direction y violates (3.29). The choice of y may be heuristic; only its final inequality must be
certified. Positive normalization of y preserves the certificate.
Proof. Both inequalities are necessary for every feasible completion in the cell. All terms of (3.29) are
positively homogeneous in y. Thus a strict violation is a separating, or dual, certificate, independent
of how the direction was found.
The implementation stacks exactly these twenty equations in eq. The routine trial::pass
proposes directions by regularized linear solves and weight updates.
It excludes only when
trial::certificate verifies the final inequality. That routine checks finiteness, divides by the
largest absolute coordinate, and treats the resulting stored coefficients as the direction. It uses
the negative part of the flat weights, as required by (3.29). No accuracy or convergence assertion
about the proposing solves is needed. The used Stage A path is Asearch::testA; the auxiliary
Usearch::test and scalar routines do not supply additional exclusion tests for this run. The
actual norm and directional comparisons include the margins proved in Section A.
3.7
Finite recursion and unresolved cells
Proposition 3.11 (Completion coverage conditional on successful termination). Fix a seed ball for
which the frame and bound constructions are certified. Suppose that every final unitary cell is either
excluded by a certified necessary-condition test or covered by a certified phase ball as in Section 4.
Then those phase balls cover all feasible Hadamard completions of the seed ball, with the equivalences
specified by the phase-ball certificates. The Stage A recursion establishes precisely this conclusion if
it terminates with zero unresolved cells.
20

<!-- Page 21 -->
Proof. Given any feasible completion, Lemma 3.2 produces a unitary V . Lemma 3.3 places one of
its parameter representations in a closed base cell. Every certified exclusion test is necessary for
that completion, so it cannot exclude a cell containing this representation. If a cell is subdivided,
the two closed children in each coordinate cover the parent interval; their sixteen products cover
the parent cell. Hence the representation can be followed into at least one child. A successful
phase-ball certificate covers every feasible completion associated to its entire cell, so it covers the
chosen completion if that outcome is reached.
This is a finite induction through the processed cell tree. Zero unresolved cells means that every
branch ends in a certified exclusion or a certified phase-ball assignment. The branch followed by a
feasible completion cannot end in exclusion, and therefore ends in coverage.
In the stated invocation the base grid is Nu = 16. Retained cells are split to Nu = 32 and then
64 by replacing every bin index bj with both 2bj and 2bj + 1. At the first level only the norm test
is needed. At 64 and deeper, every unexcluded cell is offered to the phase-ball coverage routine;
unsuccessful coverage causes all sixteen children to be processed with the same seed and the same
fixed frames, using the new value of h. Subdivision is allowed through Nu = 512.
A coverage or snapping failure does not exclude a cell. A live cell at the depth cap increments the
unresolved count. Exceeding the deeper-node cap of 1,000,000 sets the give-up flag and increments
that count; later short returns under that flag cannot restore successful status. A failed frame
construction is recorded as a failed seed. The driver records every seed with unresolved cells and
returns failure if any seed failed. Thus a negative or global-coverage conclusion requires successful
processing of all prescribed seed indices, including all shards, with no failed seed or unresolved
cell. Retaining some valid phase balls from an unsuccessful seed does not certify the unprocessed
remainder. These conditions are part of the computational obligation, not consequences of the local
inequalities alone.
4
Certified phase balls and their atlas
This section converts a cell retained by the completion search of Section 3 into a ball of real phase
matrices. For a center P, the matrix e(P) need not be an exact Hadamard matrix. The certificates
control the center’s residual and the displacement of every exact solution in the ball. Phase matrices
and their ball radii are measured in cycles. Angular displacements explicitly identified below are
measured in radians.
We use the entrywise exponential e and the orthogonal double-centering projection Π defined in
the seed-cover section. Real 6-by-6 matrices are identified with R36 in row-major order. A phase
displacement is horizontal if it belongs to ran Π. All vector norms are Euclidean, all phase-matrix
norms are Frobenius, and norms of linear maps are induced Euclidean norms unless a subscript
specifies otherwise. Stars on real matrices mean transpose.
4.1
Residual and Root certificates
For a real phase matrix P, define F(P) ∈C15 by
Fij(P) =
1
2πi
5
∑︂
g=0
e(Pig −Pjg),
0 ≤j < i ≤5.
(4.1)
Edges are ordered by increasing i, then increasing j; a complex coordinate is stored as its real part
followed by its imaginary part. We also regard F(P) as a real 30-vector. Since every entry of e(P)
21

<!-- Page 22 -->
has modulus one, F(P) = 0 is equivalent to the row Hadamard conditions, and hence to all the
Hadamard conditions. Its real derivative LP : R36 −→R30, in complex notation, is
(LP x)ij =
5
∑︂
g=0
e(Pig −Pjg)(xig −xjg).
(4.2)
The factor 2πi from differentiation cancels the denominator in (4.1). These are the residual and full
derivative in buildH::gen, in patchx.cpp.
Definition 4.1 (Root certificate). A Root consists of a stored real center P, a stored real 36-by-k
matrix T, and nonnegative constants
C,
n0,
id,
ort,
hor,
mnorm,
froot.
The source stores column a of T as T[a] and uses 0 ≤k ≤10. Write
nP (s) = n0 + id s + C s2,
s ≥0.
(4.3)
It is certified if the basic bounds
∥T ∗T −I∥≤ort,
∥(I −Π)T∥≤hor,
∥F(P)∥≤froot
(4.4)
hold, together with the following displacement assertions. For every horizontal δ satisfying F(P +δ) =
0, put η = T ∗δ and s = ∥δ∥. Then
∥(I −TT ∗)δ∥≤nP (s),
(4.5)
s2 ≤(1 + ort)∥η∥2 + ∥(I −TT ∗)δ∥2.
(4.6)
For every such δ and every horizontal v, with h′ = δ −v, one also has
∥(I −TT ∗)h′∥≤
[︁id + C(∥δ∥+ ∥v∥)
]︁∥h′∥+ mnorm ∥F(P + v)∥.
(4.7)
These assertions have no radius restriction. A Root certificate neither requires F(P) = 0 nor asserts
the existence of an exact solution. A radius will be attached when a phase ball is recorded.
The first two displacement bounds explain how the certificate will be used. For such a δ, if
s0 ≥∥δ∥and t0 ≥∥T ∗δ∥, then nonnegativity of the coefficients of nP gives
∥δ∥≤
(︂
nP (s0)2 + (1 + ort)t2
0
)︂1/2 .
For a retained completion cell we shall bound both the full displacement and its tangent coordinates.
The displayed bound can then improve the radius that covers all exact completions in the cell. The
difference bound will compare displacements from two centers during refinement.
Remark 4.2. The columns of T are only numerical directions. Neither exact horizontality nor exact
orthogonality is assumed. In particular
∥T∥≤
√
1 + ort,
and the explicit hor error will be retained when raw coordinate displacements are projected. The
normal estimates bound the omitted directions; those directions are not set equal to zero. No
constant-rank or manifold hypothesis on the exact solution set is needed.
4.2
Constructing Root certificates
The construction uses an auxiliary real map M : R30 −→R36 to turn the residual equation into a
bound on (I −TT ∗)δ. This map is used only to establish the Root assertions and is not serialized.
We first control the nonlinear remainder after applying M.
22

<!-- Page 23 -->
Lemma 4.3 (Quadratic and difference remainders). There is a real 30-vector RP (x) such that
F(P + x) = F(P) + LP x + RP (x).
Put aij(x) = ∥xi −xj∥2, where xi is row i of x. Then
|(RP (x))ij| ≤πaij(x),
(4.8)
|(RP (x) −RP (v))ij| ≤π
√︂
aij(x −v)
(︁√︂
aij(x) +
√︂
aij(v)
)︁.
(4.9)
Let M : R30 −→R36 be any real matrix. For real unit y ∈R36, let wij(y) be the Euclidean norm of
the two edge coordinates of M ∗y. If
∑︂
i>j
wij(y)aij(x) ≤b∥x∥2
for every horizontal x and every unit y,
(4.10)
then, for horizontal x, v,
∥MRP (x)∥≤πb∥x∥2,
(4.11)
∥M(RP (x) −RP (v))∥≤πb ∥x −v∥(∥x∥+ ∥v∥).
(4.12)
Proof. For real t, put
r(t) = e(t) −1 −2πit
2πi
.
Its derivative is e(t) −1, of modulus at most 2π|t|. Integration from zero gives |r(t)| ≤πt2. On the
segment from v to x, convexity of absolute value gives
|r(x) −r(v)| ≤2π|x −v|
∫︂1
0
|(1 −u)v + ux| du ≤π|x −v|(|x| + |v|).
Apply these formulas to each scalar row difference and sum over g. The unit factors e(Pig −Pjg) do
not affect modulus. Cauchy–Schwarz in g gives (4.9).
Pairing MRP (x) with a real unit y and using the two-coordinate Cauchy–Schwarz inequality on
each edge proves (4.11). For the difference use, separately,
∑︂
i>j
wij
√︂
aij(x −v)aij(x) ≤
⎛
⎝∑︂
i>j
wijaij(x −v)
⎞
⎠
1/2 ⎛
⎝∑︂
i>j
wijaij(x)
⎞
⎠
1/2
≤b∥x −v∥∥x∥,
and the same inequality with v in the last factor. Take the supremum over y. This also proves that
the same constant controls both remainders.
Lemma 4.4 (Two computable remainder constants). Two sufficient choices in (4.10) are
b =
√
8 ∥M∥,
b =
√
6 ∥S∥,
where the 30-by-216 real matrix S has row
Sa,: = M∗
:,a ⊗(ei −ej)∗
when a is either of the two real-coordinate indices of edge i > j. Consequently π times the smaller
of any certified upper bounds for these two quantities is a valid C.
23

<!-- Page 24 -->
Proof. For horizontal x, its row vectors satisfy ∑︁
i xi = 0. Let s = ∥x∥and ui = ∥xi∥2. Expansion
gives
∑︂
i>j
aij(x) = 6s2,
∑︂
i>j
aij(x)2 = 6
∑︂
i
u2
i + s4 + 2
∑︂
i,j
(xi · xj)2.
(4.13)
Indeed the cross terms use ∑︁
j̸=i xi · xj = −ui. Also
ui =
⃦⃦⃦⃦⃦⃦
−
∑︂
j̸=i
xj
⃦⃦⃦⃦⃦⃦
2
≤5(s2 −ui),
∑︂
i,j
(xi · xj)2 ≤
∑︂
i,j
uiuj = s4.
Thus ∑︁
i u2
i ≤(5/6)s4, and the second sum in (4.13) is at most 8s4. Cauchy–Schwarz on the edges,
with ∑︁wij(y)2 = ∥M∗y∥2, proves the first choice of b.
For the second, apply S to y ⊗x:,g, then sum squared norms over g. For unit y this gives
∑︂
i>j
wij(y)2aij(x) ≤∥S∥2s2.
Another Cauchy–Schwarz inequality, now using ∑︁aij = 6s2, proves the claim. The row Gram of S
is computable without forming its 216 columns:
(SS∗)ab =
(︁(ei −ej) · (ei′ −ej′)
)︁(M:,a · M:,b).
(4.14)
Here the edge labels are repeated for their real and imaginary parts. This is the sign-factor formula
in buildH::patch.
Proposition 4.5 (Sufficient conditions for a Root certificate). Let P, T and the nonnegative
constants be as in Definition 4.1. Suppose the basic bounds (4.4) hold and an auxiliary stored real
36-by-30 matrix M satisfies
∥M∥≤mnorm,
mnorm froot ≤n0,
∥Π −TT ∗−MLP Π∥≤id,
(4.15)
and C is an upper bound for a remainder constant πb in Lemma 4.3. Then these data form a certified
Root.
Proof. Let δ be horizontal with F(P + δ) = 0, and put η = T ∗δ. Write E = Π −TT ∗−MLP Π.
The Taylor equation at the exact solution gives
(I −TT ∗)δ = Eδ −MF(P) −MRP (δ).
The certificate and Lemma 4.3 prove (4.5). The squared inequality follows without assuming that
TT ∗is a projector:
∥δ −Tη∥2 = ∥δ∥2 −2∥η∥2 + η∗(T ∗T)η ≥∥δ∥2 −(1 + ort)∥η∥2.
In fact this calculation holds for arbitrary δ.
For any horizontal v, put h′ = δ −v and subtract the Taylor formulas at δ and v. Since h′ is
horizontal and F(P + δ) = 0,
(I −TT ∗)h′ = Eh′ −MF(P + v) −M
(︁RP (δ) −RP (v)
)︁.
Apply (4.12). This proves (4.7), including its residual term at the possibly inexact comparison point
P + v.
24

<!-- Page 25 -->
The use of a numerical factorization followed by a checked Gram defect is a standard device in
verified matrix-norm estimation; compare [21]. The bounds here are derived from the displayed
residual identities and the source-specific arithmetic estimates, including the error in the proposed
tangent frame.
Proposition 4.6 (Certificates produced by the source). A successful call to buildH::patch, under
the arithmetic conditions of Section A, certifies (4.4), (4.15), and a valid remainder constant C.
Therefore it produces certified Root data in the sense of Definition 4.1.
Proof. The direct checks, rather than the accuracy of the proposed eigendecomposition, establish
the assertion. The source first proposes an approximate horizontal basis and a splitting of the
25-coordinate horizontal Jacobian. Eigenvalues below .64 propose columns of T; the other columns
propose factors HV , LV for M. Every accepted factor entry is checked to have magnitude at most 2,
and at most 25 columns occur. More than 10 proposed T columns causes failure.
Certified absolute row sums of the column Grams of HV , LV bound their squared operator
norms. The bound mnorm also includes the difference between the accumulated stored M and the
exact product HV L∗
V of those stored factors. The required additions and the 2.1 · 10−11 Frobenius
bound on this difference are proved in Section A.5. Thus mnorm bounds the actual stored map, and
the first choice in Lemma 4.4 supplies a certified C.
For the optional tensor improvement the source forms the row Gram (4.14). It proposes a real
change of basis U and checks an upper β for ∥U∗U −I∥. If β < .1, then ∥U−1∥2 ≤1/(1 −β). A
certified absolute-row-sum bound r for U∗(SS∗)U implies
∥S∥2 ≤
r
1 −β .
This uses congruence by an invertible matrix, not assumed exact orthogonal diagonalization. The
second choice in Lemma 4.4, with the one-sided margins in Section A.5, gives the alternative C.
Both candidates are upper bounds, so their minimum is allowed.
Finally, the source evaluates the full 36-coordinate identity in (4.15), not merely the identity in
the proposed horizontal coordinates. The padded Frobenius residual gives id. Corresponding checks
on T ∗T −I, (I −Π)T, and F(P) give the basic bounds, and the stored n0 is an upper bound for
mnorm froot. Section A.5 proves the one-sided error estimates for all these checks and records their
acceptance thresholds. Replacing operator norms by Frobenius norms only enlarges the bounds.
Proposition 4.5 therefore applies to every successful call.
4.3
Transport and alignment of phase balls
Lemma 4.7 (Equivalence transport). Let Φ permute rows and columns of a phase matrix, with
optional transpose and optional simultaneous change of all signs. Then Φ is a real linear isometry
commuting with Π, and
∥F(ΦP)∥= ∥F(P)∥.
(4.16)
The residual norm is also invariant under row/column rephasings and entrywise integer additions.
Replacing P, T by ΦP, ΦT, with Φ applied to every column of T, preserves all the certified Root
assertions with the same scalar constants. The existence of an extension by two further mutually
unbiased bases is preserved in both directions.
Proof. Commutation with double centering and preservation of Euclidean norms follow from the
formulas for these maps. Row or column permutations, conjugation, and rephasing preserve the
25

<!-- Page 26 -->
residual norm directly. For transpose, put A = e(P). Both AA∗and A∗A have diagonal entries 6,
and
∥AA∗∥2
F = ∥A∗A∥2
F ,
∥F(P)∥2 = ∥AA∗∥2
F −216
8π2
.
The first identity follows by cyclically permuting the factors under the trace. For AT the same
expression uses A∗A, up to transpose/conjugation. This proves (4.16) at every real center, not just
at a solution.
Pull back horizontal δ, v by Φ−1 in (4.5)–(4.7). Inner products, norms, horizontality, and exact
solution status are preserved, and the residual term is preserved by (4.16). The same argument
preserves (4.4). No transported matrix M is required.
Extendibility is preserved by Lemma 2.2. Its transpose argument applies to each exact solution;
it does not use unitarity of the approximate center.
Write
D0(P)ij = Pij −Pi0 −P0j + P00.
For any two real centers P, Q and any integer matrix N,
d = Π(D0(P) −D0(Q) −N)
=⇒
e(Q + d) is phase-equivalent to e(P).
(4.17)
Indeed ΠD0(P) = ΠP; subtracting Π from the identity operator leaves a matrix constant on rows
plus a matrix constant on columns. Thus the difference between Q+d and P −N is such a rephasing.
For every horizontal δ, the same fixed alignment makes e(Q + d + δ) equivalent to e(P + δ). This
is why a particular choice of integers suffices: no optimality of the wraps is needed. The source’s
rounded dephase and wrap operations determine these integer choices, and Section A bounds their
remaining arithmetic error.
4.4
Phase displacements for a retained completion cell
Use the notation of Section 3. In particular D is the ideal comparison block at the fixed seed and
unitary-cell center, D′ is the lower-right block of a feasible exact flat matrix, and Z = D′ −D. The
certified bounds and linearization are
∥Z∥F ≤z,
∥Z −J (s, θ)∥F ≤Er,
∥s∥≤Rs,
|θa| ≤h
(1 ≤a ≤4),
as in (3.19), (3.23), and (3.24). Here s ∈R9 and θ ∈R4 are in radians. Denote by Is the nine seed
positions, whose row-major indices are
(7, 8, 9, 10, 11, 13, 19, 25, 31),
and by ID the 16 lower-right positions (i, j) with 2 ≤i, j ≤5. The first row and column have zero
raw displacement.
Lemma 4.8 (Arc and weighted-arc bounds). Suppose mj = |Dj| > 0 at every lower-right position
and put D◦
j = Dj/mj. Choose the shortest angular displacement, in radians, dj ∈[−π, π] from D◦
j
to D′
j. Let slack be a nonnegative upper bound for z2 −∑︁
j(mj −1)2, let mi be a positive lower
bound for minj mj, and choose
qd ≥slack
mi
,
qd < 3.8.
26

<!-- Page 27 -->
Then valid upper bounds are
∥d∥≤arc,
⎛
⎝∑︂
j
mjd2
j
⎞
⎠
1/2
≤weighted,
(4.18)
provided
arc ≥
√qd
√︁
1 −qd/4,
weighted ≥
√
slack
√︁
1 −qd/4.
Proof. Since D′
j has modulus one,
|D′
j −Dj|2 = (mj −1)2 + mj|D′
j −D◦
j|2.
(4.19)
Summing proves ∑︁
j mj|D′
j −D◦
j|2 ≤slack, and hence ∑︁
j |D′
j −D◦
j|2 ≤qd. In particular no
individual chord reaches 2. If cj = |D′
j −D◦
j|, then |dj| = 2 arcsin(cj/2). On 0 ≤c ≤√qd its
derivative is at most (1 −qd/4)−1/2. Integrating from zero gives |dj| ≤cj(1 −qd/4)−1/2, and the
two summed bounds follow.
The source’s Candidate::prep only attempts this argument when its direction and magnitude
checks pass. It uses the stored flat sum sum and sets
slack = max(0, z2 −sum + 10−5) + 10−10,
qd = slack/mi + 10−8.
The subtraction 10−6 from each computed magnitude gives mi and the upper reciprocal invmagj =
1/(mj −10−6) + 10−9. The ratio has 10−7 added and the final arc quantities each have 10−8 added.
As proved in Section A, these numbers have the one-sided properties of Lemma 4.8 for the ideal
comparison block. Failure of any check means failure to cover this cell by this route, not an exclusion
of the cell.
Lemma 4.9 (Stored center and support representation). Let P0 be the stored Candidate phase
matrix. On a successful preparation path there is a correction ϵ, in cycles, with
∥ϵ∥≤2 · 10−6,
(4.20)
such that, up to entrywise integer choices, the actual feasible phase matrix has the form
P0 + ϵ + u
2π.
(4.21)
Here the raw angular matrix u is s at Is, is d at ID, and is zero elsewhere. In particular
∥u∥≤
√︂
R2s + arc2.
(4.22)
Let X : R13 −→R36 give s at the seed positions and, at the lower-right positions, give
(X(s, θ))j = ℑ
(︁D◦
jJ (s, θ)j
)︁.
(4.23)
Then
u = X(s, θ) + eD + esin,
∥eD∥≤Er,
∥esin∥1 ≤arc3/6,
(4.24)
where both errors are supported on ID.
27

<!-- Page 28 -->
Proof. The first row and column of P0 are zero. Its seed entries are the binary seed-center phases
after integer reduction; this is the fixed center used in the completion bounds. On ID, the source
proposes a phase with atan2 but checks its unit direction:
⃓⃓e((P0)j) −Dnum
j
/mnum
j
⃓⃓< 10−7.
Section A bounds the latter normalized direction’s error from the ideal D◦
j by 5.5 · 10−8, and the
total true chord error by 1.56 · 10−7. For circular phase distance t ∈[0, 1/2], the chord 2 sin(πt)
is at least 4t, by concavity of sine on this interval. Thus a suitable integer lift has phase error at
most one quarter of that chord. Over 16 positions this is below (4.20). No accuracy property of the
proposed atan2 value was assumed. Adding the shortest block displacements and the original seed
displacements proves (4.21); their supports are disjoint, proving (4.22).
On a lower-right position,
ℑ(D◦
jZj) = sin dj.
The difference between this quantity and (4.23) has Euclidean norm at most ∥Z −J (s, θ)∥F ≤Er.
Finally
∑︂
j
|dj −sin dj| ≤1
6
∑︂
j
|dj|3 ≤1
6∥d∥3 ≤arc3/6.
These are the two errors in (4.24).
4.5
Direct and tangent bounds for a cell
Fix a certified Root P, T. Let N incorporate the particular integer choices made by Root::finish
and Candidate::delta, and define the ideal horizontal alignment
∆= Π(P0 −D0(P) −N).
(4.25)
By (4.17), every exact feasible matrix in the cell has an equivalent representation e(P + δ), with
horizontal
δ = ∆+ Π
(︃
ϵ + u
2π
)︃
.
(4.26)
The equivalence preserves the extension problem. The computed delta array approximates the
particular ideal ∆; its rounding error is included in the estimates below.
Lemma 4.10 (A direct displacement bound). Either of the following is an upper bound for ∆· u:
S1 = Rs∥(X∗∆)s∥+ h∥(X∗∆)θ∥1 + Er∥∆D∥+ ∥∆D∥∞arc3/6,
(4.27)
S2 = Rs∥∆s∥+ weighted
⎛
⎝∑︂
j∈ID
∆2
j/mj
⎞
⎠
1/2
.
(4.28)
Subscripts s, D on a phase matrix mean restriction to Is, ID; subscripts on X∗∆mean its nine seed
and four angle coordinates. With S∆= min(S1, S2), a valid bound is
∥δ∥≤
(︄
∥∆∥2 + R2
s + arc2
(2π)2
+ S∆
π
)︄1/2
+ ∥ϵ∥.
(4.29)
Proof. Equation (4.24), the seed ball, and the angle box give (4.27). Direct weighted Cauchy–
Schwarz using (4.18) gives (4.28). Since ∆is horizontal, ∆· Πu = ∆· u. Expand the squared norm
of ∆+ Πu/(2π), use contraction by Π, and then add ∥Πϵ∥≤∥ϵ∥by the triangle inequality.
28

<!-- Page 29 -->
The source’s covercompute::value computes these supports and uses their minimum, with
+.0001 before division by π. Its d2 bounds (R2
s + arc2)/(2π)2, with 10−8 added, and
s0 =
√︂
nd + d2 + (supp + .0001)/π + .00001.
Section A proves this is an upper bound in (4.29): it includes the projection error in nd, support-
coefficient error, and ϵ. An early successful return based solely on this bound is valid.
For a sharper bound put η = T ∗δ. The expression obtained by temporarily omitting projection
and center correction, in radians, is
2πT ∗∆+ T ∗u.
The total omission has the explicit bound
∥2πη −(2πT ∗∆+ T ∗u)∥≤hor
√︂
R2s + arc2 + 2π
√
1 + ort ∥ϵ∥.
(4.30)
Indeed T ∗(I −Π) = ((I −Π)T)∗, and ∥T ∗Πϵ∥≤∥T∥∥ϵ∥.
We next enclose the sum of two linear images of balls by one ellipsoid. This is a standard outer-
sum construction in ellipsoidal calculus; see [17, Section 2.2.2, equation (2.16)]. The support-function
proof below also covers singular shape matrices.
Lemma 4.11 (Ellipsoid containment). For real linear maps A, B, vectors ∥s∥≤r, ∥v∥≤q, and
β > 0, the sum As + Bv belongs to the ellipsoid
{G1/2w : ∥w∥≤1}
whenever
G ⪰(1 + β)r2AA∗+ (1 + 1/β)q2BB∗.
Proof. For each real test vector z, the support of the sum is at most
r∥A∗z∥+ q∥B∗z∥≤
(︁(1 + β)r2∥A∗z∥2 + (1 + 1/β)q2∥B∗z∥2)︁1/2 ≤(z∗Gz)1/2.
The scalar inequality follows by completing a square. For completeness, diagonalizing the positive
semidefinite G shows that the vectors satisfying |z · x| ≤(z∗Gz)1/2 for every z are exactly G1/2
times the unit ball: zero-eigenvalue directions force zero components, and taking za = xa/λa in the
positive-eigenvalue coordinates gives ∑︁x2
a/λa ≤1. This proves the claimed containment, including
singular G.
Partition X = (Xs, Xθ), and let Ts, TD denote the rows of T restricted to the indicated position
sets. From the angle box, 2πT ∗∆+ hT ∗Xθ[−1, 1]4 is the convex hull of the 16 offsets
Uσ = 2πT ∗∆+ h
4
∑︂
a=1
σaT ∗Xθ,a,
σa ∈{−1, 1}.
(4.31)
By Lemma 4.11 with β = .45, the sum of the seed and eD contributions to T ∗u lies in an ellipsoid
whenever
Glin ⪰1.45R2
s(T ∗Xs)(T ∗Xs)∗+ (1 + 1/.45)E2
rT ∗
DTD.
(4.32)
The remaining sine error has norm at most
(︃
max
j∈ID ∥Tj,:∥
)︃
arc3/6.
There is also a bound using the raw seed and weighted angle balls, with a single offset U0 = 2πT ∗∆:
Gdir ⪰1.8R2
sT ∗
s Ts + (1 + 1/.8)weighted2T ∗
D diag(1/mj)TD.
(4.33)
This is Lemma 4.11 with β = .8. It has no sine-error term because it bounds d directly.
29

<!-- Page 30 -->
Lemma 4.12 (Offset ellipsoid norm bound). Let G ⪰0 and U ∈Rk. For every γ > λmax(G) and
∥w∥≤1,
∥U + G1/2w∥2 ≤γ
(︁1 + U∗(γI −G)−1U
)︁.
(4.34)
The simpler upper bound ∥U∥+
√︁
λmax(G) for the norm is also valid. If offsets range over a convex
hull of finitely many Uσ, it suffices to take the largest of the bounds at those offsets.
Proof. Put A = γI −G ≻0. Expanding and completing the square,
∥U + G1/2w∥2 ≤γ + ∥U∥2 + 2w∗G1/2U −w∗Aw ≤γ + ∥U∥2 + U∗G1/2A−1G1/2U.
Since G commutes with A−1, the last two terms equal γU∗A−1U. The simpler bound is the triangle
inequality. For fixed w, convexity of norm bounds the norm at any convex combination of offsets by
the maximum over those offsets; taking the supremum over w proves the last assertion.
Let E(G; {Uσ}) denote any certified upper bound obtained from Lemma 4.12. The preceding
arguments give either of the tangent bounds
∥T ∗δ∥≤E(Glin; {Uσ}) + maxj∈ID ∥Tj,:∥arc3/6 + hor
√︁
R2s + arc2
2π
+
√
1 + ort∥ϵ∥,
(4.35)
∥T ∗δ∥≤E(Gdir; {U0}) + hor
√︁
R2s + arc2
2π
+
√
1 + ort∥ϵ∥.
(4.36)
Numerical realization of these tangent bounds.
In covercompute, off is the computed
2πT ∗∆, AB is the computed T ∗X, and U holds the 16 corners. The covariance calculations use the
stored AB coefficients; their errors from the ideal coefficients are charged separately outside the
ellipsoid. More explicitly, if ˆ︁A denotes the stored AB matrix, the first stored covariance dominates
the right-hand side of (4.32) with T ∗Xs replaced by ˆ︁As, and its corners use ˆ︁Aθ. Section A gives
∥ˆ︁A −T ∗X∥< 1.5 · 10−5,
∥(s, θ)∥< .226,
so this substitution costs less than 3.4·10−6 radians. For both covariance choices a diagonal 10−7I is
added. The reciprocals in the second choice are the certified upper invmag values, so this change also
enlarges the covariance. Section A proves positive semidefinite domination of the exact covariance
expressions in this stored-coefficient model.
The function spectralUpper bounds the norm of a symmetric stored G by the smaller of
a maximum absolute row sum plus 10−10, and ∥G2∥1/2
F
computed with 2 · 10−7 added. Thus
ell starts with a certified triangle-inequality bound. For each attempted γ, it uses a lower gap
gap ≤γ −λmax(G), requiring gap ≥10−6. If z is any finite trial solve and r = U −(γI −G)z, then
U∗(γI −G)−1U ≤U∗z + ∥U∥∥r∥
gap
.
(4.37)
This follows by substituting (γI −G)−1U = z + (γI −G)−1r. The source checks the finite scale of
z, bounds this residual expression with its explicit 10−10-scale additions, and adds 10−6 after taking
the candidate square root and again upon return. It does not rely on accuracy of its Cholesky solve.
Section A verifies the errors including division by the lower gap.
On a potentially successful completion-cell path, the external error in either applicable tangent
bound, in radians, is below .00012. This includes the coefficient and offset errors, the projection
term in (4.30) (less than 8.81·10−5 radians), and the center correction (less than 1.27·10−5 radians).
Accordingly the source adds .00015 in radians before division by 2π, and another .00002 in cycles
afterward. The sine term is included only for (4.35). These margins establish an upper t0 ≥∥T ∗δ∥
while retaining both the phase lift and approximate-horizontality errors.
30

<!-- Page 31 -->
4.6
Bootstrap and local coverage
Proposition 4.13 (Finite improvement of a certified radius). Suppose s0 ≥∥δ∥and t0 ≥∥T ∗δ∥
for every feasible solution in a completion cell, using the particular alignment (4.26). Starting with
any such upper s, a further upper is
(︂
nP (s)2 + (1 + ort)t2
0
)︂1/2 .
(4.38)
Replacing s by this number only when it decreases s, and stopping after any finite number of steps,
preserves coverage of every feasible solution in the cell.
Proof. The constants in nP are nonnegative, so nP (∥δ∥) ≤nP (s). Substitute (4.5) into (4.6) and
use the given tangent upper. Each proposed update is an upper bound at the current stored upper,
so induction proves the assertion. No convergence or uniqueness assertion is involved.
The source’s bootstrap uses at most 30 updates. It inflates its tangent input by .00002 and
its initial radius by 10−6, then evaluates (4.38) with 10−8 added at each attempted update. The
positive-expression error bounds of Section A make each update an upper. When k = 0, the
mathematical tangent norm is zero; the source’s small positive tangent input is harmless.
Scale failures in ell return 100, which makes that tangent path fail bootstrap’s t < 10 guard.
Its failure sentinel is 10. These values cannot pass the local target .103; they are not certificates.
The other guard requires 0 ≤init < 3 and C < 20. A direct valid s0 can still establish coverage
without either ellipsoid path.
local::test returns success only after a certified covercompute bound for a specific Root fits
the target with its final margins. It grows that Root’s recorded radius to cover the bound, adding
10−8. Selecting only a few nearby Roots by a heuristic score cannot invalidate this implication. If
those fail, snapping merely proposes a new center, which must pass buildH::patch and the same
covering computation. Failed snapping or failed coverage does not discard the completion cell: the
completion search subdivides it, or records an unresolved seed if its depth or node limit is reached,
as described in Section 3.
4.7
Merging the global atlas
Definition 4.14 (Record and its covered solution set). A Record is a certified Root with a
nonnegative radius r. Its solution set consists of matrices e(P + δ) with δ horizontal, ∥δ∥≤r, and
F(P + δ) = 0. Coverage by Records may be up to the extendibility-preserving equivalences of
Lemma 4.7; the chosen equivalence may differ for different assignments. The term sphere in the
source includes the interior and boundary of this closed ball.
Lemma 4.15 (A certified atlas merge). Let a local Record have center P and radius r. Let Q be an
existing certified atlas center. Suppose an allowed Φ and integer matrix N have been selected, and d
is a certified upper for
⃦⃦Π
(︁D0(ΦP) −D0(Q) −N
)︁⃦⃦.
Then the local Record is covered up to equivalence by the Record at Q of radius r + d.
Proof. An exact solution e(P + δ) from the local Record first transports to e(ΦP + Φδ). The center
alignment (4.17) represents it at Q by the horizontal displacement
Π(D0(ΦP) −D0(Q) −N) + Φδ.
Its norm is at most d + r. Both transformations preserve exact solution status and extendibility.
31

<!-- Page 32 -->
The implementation in atlas.cpp uses mapH for Φ. Its two index arrays are genuine permutations.
To see this directly in variants, the leading two row indices are distinct and complement supplies
precisely the other four. The six column labels remain attached to six distinct integers when their
phase keys are sorted and cyclically reordered. The later tail sort and rotation only permute the
four remaining row labels. With the transpose flag the lookup is 6 col[j] + row[i], rather than
6 row[i] + col[j]; either lookup is a bijection of all 36 entries. The sign flag multiplies every entry,
and every column of T, by the same sign.
For a finite certified center, canonicalMap obtains at least one callback, so it does not use an
uninitialized or degenerate index choice. In each finite pivot list a largest gap is attained and is
admitted by the nonnegative tolerance. A list attaining the smallest such largest gap is admitted by
the next comparison. Among its five tail scores a maximum is attained and is admitted by the final
comparison. The first resulting callback initializes the chosen map. Ties and repeated phase values
do not alter the distinct attached labels. The signature used to choose among these maps need not
be a canonical invariant.
Atlas::find computes an explicit wrapped dephased difference, projects it, and evaluates its
norm. On a successful return it adds 10−7 to the computed norm, exceeding the dephasing/projection
errors certified in Section A. Atlas::add then grows the selected radius to at least the incoming
radius plus this distance, with another 10−8 added and a separate 2 · 10−8-margin comparison to the
cap. This is Lemma 4.15. It remains valid when an alternative map found by variants supplied
the distance; only existence of that allowed map is needed to establish the merge.
If no merge is certified, the source inserts the transformed Root and its original local radius.
The hash buckets, pivot selection, and early raw-distance cuts only reduce the opportunities to
merge; none removes an input Record. The A atlas uses radius cap .125. Its size cap aborts rather
than certifying a discarded Record.
Proposition 4.16 (Output meaning of a successful A stage). Suppose the initial seed cover is valid
and the completion search processes all its seeds with no failed or unresolved seed. Then the A-stage
Records cover, up to extendibility-preserving equivalence, every exact second-basis Hadamard matrix
required for the four-basis problem.
Proof. The completion parametrization covers each feasible matrix in a seed by its closed unitary
cells. Follow any such matrix through containing cells. A sound exclusion cannot reject it; subdivision
retains a containing child. Since the search is finite and the failed-setup and unresolved depth/node-
limit paths are assumed absent, this path must end with a certified local covering bound. The
preceding propositions give a certified Root ball for that assignment. Atlas insertions preserve these
balls, and every merge preserves their solution sets up to equivalence by Lemma 4.15. This proves
the claim. Boundaries cause no exception: all seed balls, unitary cells, ellipsoids, and phase balls
used in this argument may be taken closed, and overlapping assignments are harmless.
5
Refining the phase-ball cover
The purpose of Stage B is to replace a finite collection of certified phase balls by balls of a smaller
prescribed radius. The centers need not be exact Hadamard matrices, and the argument makes no
regularity assumption on the Hadamard locus. In particular, the tangent coordinates used below do
not parametrize that locus: they organize an exhaustive search, while the normal estimates from
Section 4 control the remaining directions.
All vector spaces of phases in this section are real. A phase matrix is identified with a vector in
R36, and ∗denotes transpose on real spaces. Write V = im Π for the horizontal subspace. For a
32

<!-- Page 33 -->
certified center P and a radius R ≥0, let
S(P, R) =
{︁[e(P + δ)] : δ ∈V,
∥δ∥≤R, F(P + δ) = 0
}︁.
(5.1)
Here brackets denote the equivalence classes used in the preceding sections, including the permitted
signed permutation and transpose operations. These equivalences preserve the extendibility property
being tested. Thus a cover by the sets (5.1) is sufficient even when different parts of it use different
arrangements of the same matrix.
5.1
A certified relation between two centers
For the Root at P, denote its stored tangent matrix by T : Rk −→R36 and put
oP = ortP ,
αP = idP ,
γP = CP ,
µP = mnormP ,
εP = frootP ,
nP (s) = n0P + αP s + γP s2.
(5.2)
All these constants are nonnegative. We use the same notation, with subscript Q, for a second
certified Root with center Q and tangent matrix S : RkQ −→R36. In particular,
∥T ∗T −I∥≤oP ,
∥S∗S −I∥≤oQ,
∥F(Q)∥≤εQ.
(5.3)
We will apply the normal and difference inequalities (4.5) and (4.7).
The following elementary identity explains why approximate, rather than exact, orthogonality is
sufficient throughout the construction.
Lemma 5.1. Put A = I −TT ∗. For every x ∈R36, with ζ = T ∗x,
∥T∥≤√1 + oP ,
∥A∥≤1 + oP ,
∥x∥2 ≤(1 + oP )∥ζ∥2 + ∥Ax∥2.
(5.4)
These statements do not require x or the columns of T to be horizontal.
Proof. The Gram bound gives the first inequality. The eigenvalues of TT ∗lie in [0, 1 + oP ], so those
of I −TT ∗lie in [−oP , 1]; hence its norm is at most max(1, oP ) ≤1 + oP . Finally,
∥Ax∥2 = ∥x∥2 −2∥ζ∥2 + ∥Tζ∥2 ≥∥x∥2 −(1 + oP )∥ζ∥2,
using ∥Tζ∥2 ≥(1 −oP )∥ζ∥2.
Let D0 be the unwrapped dephasing operator,
(D0X)ij = Xij −Xi0 −X0j + X00.
Choose any integer matrix N and define
dq = Π
(︁D0Q −D0P −N
)︁,
ηq = T ∗dq,
nq = ∥Adq∥.
(5.5)
The implementation chooses N by wrapping differences of cached dephased entries. The chosen lift
need not minimize any distance. Indeed, D0X −X ∈ker Π, so
Q −P −dq ∈N + ker Π.
Vectors in ker Π are row and column rephasings. Consequently P + dq and Q differ only by integer
phases and rephasings.
Fix a parent radius R and an exact solution displacement δ ∈V with ∥δ∥≤R. Set
η = T ∗δ,
h′ = δ −dq,
d = ∥h′∥,
ξ = T ∗h′ = η −ηq,
ν = Ah′.
(5.6)
Both dq and h′ are horizontal. Moreover Q + h′ is equivalent by the same rephasing to P + δ, and
therefore is exact. Thus the Root estimates at both centers apply to this one solution.
33

<!-- Page 34 -->
Proposition 5.2. Suppose t ≥∥ξ∥. Choose upper bounds
D ≥R + ∥dq∥,
v0 ≥nP (R) + nq,
λ ≥αP + γP D,
e0 ≥µP εQ.
(5.7)
Let Sh = ΠS and choose
σ ≥∥S∗
hA∥,
β = (1 + oP )
√︂
(1 + oP )(1 + oQ).
(5.8)
Then
d ≤D,
d2 ≤(1 + oP )t2 + ∥ν∥2,
(5.9)
∥ν∥≤min{v0, (1 + oP )d, λd + e0},
(5.10)
∥S∗h′∥≤βt + σ∥ν∥,
(5.11)
d2 ≤(1 + oQ)∥S∗h′∥2 + nQ(d)2.
(5.12)
Proof. The triangle inequality gives d ≤R + ∥dq∥≤D. Lemma 5.1, applied to h′, gives the other
inequality in (5.9). Also
∥ν∥≤∥Aδ∥+ ∥Adq∥≤nP (R) + nq ≤v0,
because the coefficients of nP are nonnegative. The operator bound on A gives the second candidate
in (5.10). For the third, use (4.7) with its horizontal argument v = dq:
∥Ah′∥≤
[︁αP + γP (∥δ∥+ ∥dq∥)
]︁d + µP ∥F(P + dq)∥≤λd + e0.
Here residual-norm invariance under rephasing gives ∥F(P + dq)∥= ∥F(Q)∥≤εQ.
To prove (5.11), first use horizontality of h′ to obtain S∗h′ = S∗
hh′. The identities
h′ = Tξ + ν,
T ∗ν = (I −T ∗T)ξ,
ν = Aν + TT ∗ν
therefore imply
S∗h′ = S∗
hTξ + S∗
hAν + S∗
hT(I −T ∗T)ξ.
Since Π is an orthogonal projection,
∥S∗
hT∥≤∥Sh∥∥T∥≤
√︂
(1 + oQ)(1 + oP ).
The first and third terms are thus bounded together by βt, and the middle term by σ∥ν∥. This
calculation also shows why no assumption of exactly horizontal stored tangent columns, and no
omitted error term involving hor, is hidden in the estimate. Finally apply the squared inequality at
the child Root and its normal bound to the horizontal exact-solution displacement h′. This gives
(5.12).
The coefficient σ has a direct small-matrix certificate. With W = (ASh)∗, its row Gram is
G = WW ∗= S∗
hA2Sh,
∥S∗
hA∥2 = ∥G∥.
(5.13)
The code constructs these rows by projecting each child tangent column and subtracting its
components against the parent columns, in that order. A certified upper bound for the norm of G,
followed by a square root, gives (5.8). For any exact real symmetric G, either of the quantities
max
i
∑︂
j
|Gij|,
√︂
∥G2∥F
bounds ∥G∥: the first is the symmetric absolute-row bound, while ∥G∥2 = ∥G2∥≤∥G2∥F proves
the second. The routine spectralUpper uses their minimum with margins for arithmetic and Gram
perturbation, detailed in Section A. When kQ = 0, the operator is zero and the code sets σ = 0.
34

<!-- Page 35 -->
5.2
Distance iteration and the searched tangent radius
The relation estimates yield a useful upper iteration without requiring either contraction or a
fixed-point theorem. For fixed t, write
z = √1 + oP t,
v(b) = min{v0, (1 + oP )b, λb + e0},
ψP (b) =
√︂
z2 + v(b)2,
ψQ(b) =
√︂
(1 + oQ)(βt + σv(b))2 + nQ(b)2.
(5.14)
Start at
b0 = min{D,
√︂
z2 + v2
0}
(5.15)
and replace bj by
bj+1 = min{bj, ψP (bj), ψQ(bj)}.
(5.16)
Lemma 5.3. Every iterate in (5.15)–(5.16) is an upper bound for the distance d of every parent
solution with ∥η −ηq∥≤t. The same conclusion holds if any proposed bound is replaced by a larger
certified number, or if the process is stopped after any finite number of steps.
Proof. Both candidates for b0 are upper bounds by Proposition 5.2. If d ≤bj, (5.10) and nonneg-
ativity of all coefficients give ∥ν∥≤v(bj). Thus (5.9) gives d ≤ψP (bj). Equations (5.11)–(5.12),
together with nQ(d) ≤nQ(bj), give d ≤ψQ(bj). Their minimum is therefore still an upper bound.
The argument holds simultaneously for every solution satisfying the tangent constraint; it does not
select a single solution at any step. Enlargement and early stopping preserve the conclusion.
The routine relationB::eval implements this argument with at most 30 attempted improve-
ments. It accepts 0 ≤t ≤2 and otherwise returns the non-success sentinel 10, which exceeds every
radius used here. On the accepted path it first enlarges t by 2 · 10−8, adds 10−9 to the parent
tangent factor, and uses 10−8-scale enlargements in the initial distance, normal, child-tangent and
updated distance bounds. A proposed value that does not improve the current upper bound ends
the iteration. Section A verifies these enlargements, the bounds computed in init, and the final
10−8 addition against the separate binary64 operations. Denote the resulting computed function by
ˆ︁D(t). Its required semantic property is the conclusion of Lemma 5.3:
∥η −ηq∥≤t
=⇒
∥δ −dq∥≤ˆ︁D(t)
(0 ≤t ≤2).
(5.17)
The proof of this property consists of the preceding induction plus the explicit arithmetic bounds;
the numerical snapping or eigen-iterations are not premises of that induction.
There are two ways to use (5.17). One may evaluate it at the farthest tangent distance of a
particular box. Alternatively, for a queried sphere radius 0 ≤a ≤.126, init searches for a useful
tangent-distance threshold ρ. The search begins with ℓ= 0 and u = 1.01a, rejects if ˆ︁D(0) > a−10−7,
and makes 25 midpoint trials. A trial m replaces ℓprecisely when
ˆ︁D(m) < a −2 · 10−7;
(5.18)
otherwise it replaces u. Finally the code sets
ρ = max(0, ℓ−10−8)
(5.19)
and reports a usable relation only if ρ > 10−7.
35

<!-- Page 36 -->
Lemma 5.4. Every usable returned threshold certifies
∥η −ηq∥≤ρ
=⇒
[e(P + δ)] ∈S(Q, a).
The search need not find the largest possible threshold. In particular, its correctness does not require
monotonicity of the floating-point function ˆ︁D.
Proof. A positive returned ρ > 10−7 cannot arise from the initial value ℓ= 0. Thus the final stored
ℓwas assigned by a successful trial (5.18). The arithmetic margins ensure ρ ≤ℓand ˆ︁D(ℓ) < a.
Apply (5.17) with this one stored trial value ℓ. It is a uniform certificate for every true tangent
distance at most ℓ, and hence for every distance at most ρ. The alignment (5.5) then gives the
stated containment. No comparison between ˆ︁D at distinct arguments is needed.
For a previously completed parent used as a blocker, a is its fixed input radius and this lemma
suffices. For an atlas child, the search uses the allowed cap a = τ, not merely its current radius.
When boxes are assigned to that child, the code evaluates ˆ︁D again at an upper tangent distance for
those boxes and grows the stored radius to that certified distance, with an additional margin. It
checks both that the tangent argument is at most ρ and that the new radius is at most τ. Failure of
either check aborts. Thus even an unfavorable rounded reevaluation cannot silently assign a box to
a sphere too small to contain it.
5.3
An exhaustive grid in tangent coordinates
For every solution in the parent record,
∥η∥= ∥T ∗δ∥≤√1 + oP R =: EP .
(5.20)
Let w > 0 be the stored refinement width, regarded as an exact real number. The code forms an
inflated upper bound E for EP by adding 10−7 to the computed right side of (5.20), and chooses
L = ⌈E/w + 0.500001⌉,
n = 2L + 1,
with the stated rounded evaluation. The error bounds in Section A ensure that the resulting outer
endpoints ±(L + 1/2)w contain [−EP , EP ].
For u ∈Rk and h ≥0, write
B(u, h) =
k
∏︂
a=1
[ua −h, ua + h].
(5.21)
The base boxes have ua = baw, −L ≤ba ≤L, and h = w/2. Their union contains [−EP , EP ]k,
so every tangent vector in (5.20) belongs to at least one base box. All intervals are closed; grid
boundaries are included.
The minimum squared distance of a box from the origin is
dist(0, B(u, h))2 =
k
∑︂
a=1
max(0, |ua| −h)2.
(5.22)
The routine outside uses a lower version of this expression, subtracting 10−8 inside each nonnegative
part, and compares with the inflated E2. Hence an accepted outside test means that the box cannot
contain the tangent vector of a parent solution. Stored centers are approximations to the exact
36

<!-- Page 37 -->
multiples of w; repeated subdivision centers are interpreted as exact dyadic offsets from this same
grid. The coordinate and arithmetic errors, bounded in Section A, are covered by these margins.
Subdivision is exhaustive because
B(u, h) =
⋃︂
ϵ∈{−1,1}k
B(u + ϵh/2, h/2).
(5.23)
The code visits all 2k children if they need to be examined; their common boundaries remain covered.
When k = 0, the empty product (5.21) is the single point of R0, so there is one base box and no
subdivision is needed or permitted.
Lemma 5.5. For every tangent box,
max
η∈B(u,h) ∥η −ηq∥=
(︄k
∑︂
a=1
(|ua −ηq,a| + h)2
)︄1/2
.
(5.24)
Consequently, if a certified upper bound tB ∈[0, 2] for this expression satisfies ˆ︁D(tB) ≤r, all parent
solutions with tangent vector in this box belong to S(Q, r). The same statement holds with r = a if
tB ≤ρ for a usable searched relation.
Proof. In each coordinate the maximum of |ηa −ηq,a| on the corresponding interval is |ua −ηq,a| + h.
The endpoints attaining these coordinate maxima can be chosen independently, so the maximum of
the sum of their squares is the sum in (5.24). The conclusions follow from (5.17) and Lemma 5.4.
The routine corner adds 10−8 after the computed norm to obtain such an upper tB. The
multi-box routine markRec uses the same geometric fact on entire base boxes. At each coordinate
it enlarges |baw −ηq,a| + w/2 by 10−8, accumulates its square, and keeps a branch only while the
partial sum is at most (ρ −5 · 10−8)2. After a complete box is marked, the bound used for radius
growth is the accumulated norm plus 2 · 10−8, or the maximum of these bounds when several boxes
are marked. The coordinate inflations make this a true farthest-distance upper, while the gap
between 5 · 10−8 and 2 · 10−8 keeps it below ρ after rounding. At k = 0 the marked bound is 2 · 10−8,
also smaller than every usable ρ. The detailed error comparison is given in Section A.
In particular, a relation discovered while solving a proper subbox does not justify marking
its base box merely because that subbox is covered. A mark is made only after the independent
whole-base-box test just described. Integer coordinate ranges and hash neighborhoods only limit
which marking or reuse attempts are made. Any unmarked box remains in the ordinary exhaustive
traversal.
5.4
Assignments, symmetry maps, and radius growth
Let τ be the common cap on child radii. The atlas stores a list of certified Roots Qi with current
radii ri ≤τ. Its centers, tangent columns and certificate constants remain fixed after insertion; only
ri may grow.
For a live box, the program may propose a new center by snapping a matrix near P +Tu. This is
only a method of proposing a Root. It does not assert that P +Tu is exact, that snapping converges,
or that the tangent coordinates describe a smooth locus. A proposal must pass the independent
Root certificate and the parent–child relation test. If tB is the box’s corner bound, the direct path
uses r = ˆ︁D(tB) + 2 · 10−8 and requires r < τ −10−7 before assignment.
37

<!-- Page 38 -->
Lemma 5.6. Suppose a box has been certified into S(Q, r), with r < τ.
A signed permuta-
tion/transpose map Φ may be used to arrange Q. If an existing atlas center Z has a certified aligned
distance ℓfrom ΦQ, then growing its radius to any certified upper bound for r + ℓcovers the box,
provided that bound is at most τ. Alternatively, inserting ΦQ with radius r covers the box. A later
failure to construct a reuse relation does not undo either assignment.
Proof. For a solution in S(Q, r), take its horizontal displacement h with ∥h∥≤r. Certificate
transport and the commutation ΦΠ = ΠΦ give a horizontal displacement Φh of the same norm at
ΦQ. By the definition of aligned distance, there is a horizontal vector a with ∥a∥≤ℓsuch that Z +a
is equivalent to ΦQ by integer phases and rephasings. Therefore Z + a + Φh is an equivalent exact
solution, and ∥a + Φh∥≤ℓ+ r. This proves the merge claim; the insertion claim is the special case
of retaining the transformed center itself. Both are established before any later reuse attempt.
The function assign implements this triangle argument. For a merge it requires r+ℓ+2·10−8 < τ
and grows the old radius to the maximum of its present value and r + ℓ+ 10−8. These margins are
certified in Section A. If no merge succeeds, it inserts the canonical transformed Root with radius r.
The returned map is the one used in the successful merge, or the canonical map in the insertion
case; no assertion that the search found the nearest atlas center is needed.
For subsequent reuse, inverseTransform pulls the selected atlas Root Z back to Φ−1Z. This
is a signed permutation of its stored phase and tangent coefficients, with its constants unchanged,
as justified by Lemma 4.7. The pulled-back Root and Z have isometric solution spheres. A fresh
relation to Φ−1Z may therefore grow the radius stored at Z. Any integer or rephasing alignment
needed for that fresh relation is chosen anew in (5.5). A failure of this optional addNear step cannot
invalidate the already established direct assignment.
Preloading also permits a map to be applied to the parent. This does not change the coordinates
labeling its boxes. Indeed, for V = ΦP, the transported tangent matrix and displacement satisfy
(ΦT)∗(Φδ) = T ∗δ = η.
(5.25)
Thus a relation from the parent Root at V to a stored child or blocker can be used on the same grid
indices. The represented matrices change only within their permitted equivalence classes. Trying a
limited collection of maps, omitting hash neighbors, or applying an early distance cutoff can only
omit possible reuse certificates; none of these operations declares a box covered by itself.
5.5
Successful parents and the blocker induction
A blocker is an earlier input parent whose entire refinement has succeeded. It is queried at its
original fixed radius. In contrast, an atlas child is queried directly as a certified-center sphere and
its radius is grown when needed. This distinction is important: a child created during an unfinished
parent search can already be reused, whereas that unfinished parent cannot be used as a blocker.
Proposition 5.7. Suppose Stage B is run on a finite list of records with valid Root certificates,
under the arithmetic assumptions and error bounds of Section A. On a completed run, let A be its
final atlas of children and let B be the list of input parents whose refinement failed. Then
⋃︂
(P,R) input
S(P, R) ⊆
⋃︂
(Q,r)∈A
S(Q, r)
∪
⋃︂
(P,R)∈B
S(P, R).
(5.26)
In particular, a completed run with no bad parents replaces the input cover by a child cover. A
nonempty bad list remains an obligation.
38

<!-- Page 39 -->
Proof. Process the parents in the order used by the program. The induction invariant is that every
previously successful parent sphere is covered by the current atlas. It holds before the first parent.
Appending children and increasing radii preserve it.
For the current parent, first consider an individual box in the finite subdivision tree. A successful
outside test proves that it contains no parent solution. A successful direct assignment covers all
its solutions by Lemmas 5.5 and 5.6. A successful relation to a child covers them by that child’s
checked radius update. A successful relation to a blocker covers them by the blocker sphere, which
is already covered by the atlas by the induction invariant. Finally, success on all children covers the
box by (5.23). These are all the successful returns of the cell solver, so induction from the leaves
proves its assertion for every successful cell.
The grid covers every possible tangent vector by (5.20). The traversal can finish successfully
only after every base box has been either rejected as outside, marked by a valid whole-box relation,
or solved as above. Hence success for the current parent proves coverage of its entire sphere and
permits its addition to the blocker list. If the parent fails, it is not added to that list and is retained
in B. Any children already produced while attempting it remain valid stored spheres; reusing them
does not assume that this failed parent has been covered.
The invariant therefore holds for every successful parent. Failed parents appear explicitly on the
right of (5.26), proving the claimed inclusion.
This proof involves two finite inductions: one on subdivision depth and one on the order of
completed parents. It does not infer coverage of a parent from children that merely assume coverage
of that same parent. Moreover, later radius growth cannot invalidate an earlier certificate, because
centers and Root constants are immutable and the corresponding solution sets only enlarge.
5.6
Batch files and finite failure conditions
Batching writes appended atlas Roots in their insertion order, in groups of at most 256. The radius
written for each Root is the common cap τ, rather than its current achieved radius. If a Root at
index i is emitted before the run ends, every later state satisfies
ri ≤τ,
S(Qi, ri) ⊆S(Qi, τ),
(5.27)
with exactly the same center, tangent columns and certificate constants as in its batch. No future
merge changes these data. At successful completion, the final partial batch and the count marker
account for every appended index. Consequently replacing the child union in (5.26) by the union of
all batch spheres at radius τ is valid.
Each batch is completed under a temporary filename before atomic rename. Downstream
computation may read these completed files while Stage B continues, but the final conclusion still
requires the complete batch collection and the final Stage B failure checks. The existence of an
intermediate batch, or even a count marker without the exit and bad-list checks, is not a certificate
that all parents were covered. The exact execution protocol is specified in Section 7.
Corollary 5.8. Under the hypotheses of Proposition 5.7, suppose a batching invocation completes
with no bad parents and every emitted batch is included. Then the input solution sets are covered,
up to the permitted equivalences, by the emitted records with their stored target radius τ.
Proof. Use (5.26) with the bad union empty, and enlarge each final child sphere according to (5.27).
The immutable insertion order and the completed batch collection include each final child center.
39

<!-- Page 40 -->
For clarity, the implementation uses the following finite limits. Input radii satisfy 0 ≤R ≤0.126,
the child cap and width satisfy
0.0001 ≤τ ≤0.126,
0.0001 ≤w ≤0.05,
0 ≤k ≤10.
The normal constants are nonnegative and are checked against
γP < 20,
n0P , εP < 10−6,
αP < 10−4,
oP , horP < 10−5,
µP < 2.
Stored phase entries have magnitude at most 4, and stored tangent entries at most 1.01. These
range checks accompany genuine Root certificates; the range checks alone do not establish those
certificates. A prospective Root with more than ten tangent columns is rejected, not truncated.
The base grid is limited to 50,000,000 boxes, subdivision depth is at most six, and the atlas is
limited to 2,000,000 Roots. A single Record file is limited to 2,000,000 records and the combined
input to 8,000,000. The grid product is checked before multiplication past its limit. Within the
admitted ranges one has L ≤1262; the mixed-radix indices fit the stated integer types, and every
split uses at most 210 children. The integer and floating-point bounds are recorded in Section A.
Exceeding the grid limit fails the parent. An unresolved cell at the depth limit, or an unresolved
cell with k = 0, also fails it. Invalid input, impossible radius updates, exhausted atlas capacity and
file errors abort the run. An unsuccessful proposal or relation can lead to subdivision or failure,
but never directly to a discard. In particular, the clipped alignment tests in relationB::init only
decline a relation: their chosen cut is at most 0.249 in the direct-proposal path and at most 0.23 in
ordinary reuse. They are not exclusions of parent solutions.
The invocation parameters used for the three prescribed refinement passes are respectively
(τ, w) = (0.07, 0.013),
(0.016, 0.005),
(0.011, 0.0038).
The second pass uses batching; the third is applied to the records retained by the first exclusion pass.
These choices affect whether the finite search succeeds, but not Proposition 5.7. The proposition is
an algorithmic implication and does not assume any claimed run counts, hashes, or generated data.
Establishing that its successful-completion hypothesis was met for the required records is a separate
execution obligation, addressed in Section 7.
6
Excluding two further bases in a phase ball
We now give a local exclusion procedure for a certified Hadamard phase ball. Its conclusion concerns
every exact Hadamard in that ball, including its boundary. Theorem 7.1 combines these local
conclusions with the exhaustive cover and the execution checks.
Two further bases would consist of two groups of six vectors, each vector unbiased to the first
two bases. Within either group the vectors are pairwise orthogonal; across the groups every pair
is unbiased. We first cover all possible individual vectors by small closed balls in their phase
coordinates. We will show that the twelve vectors must have distinct covering-ball labels. Necessary
pair tests then give two graphs on these labels: an edge is retained whenever the tests do not rule out
orthogonality or unbiasedness, respectively. The two bases would require two disjoint orthogonality
six-cliques with all 36 cross edges in the unbiasedness graph. Excluding this pattern in the graphs
will therefore exclude the two bases throughout the Hadamard phase ball.
Covering unbiased vectors and testing two compatible sets of six vectors goes back to [15,
Section 3] and [14, Sections 2–4]. In the present cover, the second basis varies throughout a certified
phase ball. The pair tests therefore retain its common tangent displacement when combining the
two vectors’ constraints.
40

<!-- Page 41 -->
6.1
The common Hadamard displacement
Fix a Record with center P ∈R6×6, radius 0 ≤r ≤.03, and real tangent matrix T ∈R36×k, where
0 ≤k ≤10. Recall e(t) = exp(2πit), and write A = e(P) entrywise. The root certificates of
Section 4 supply
∥T ∗T −I∥≤ω,
∥F(P)∥≤f0 < 10−6,
0 ≤ω < 10−5,
(6.1)
where
Fij(P) =
1
2πi
∑︂
g
e(Pig −Pjg),
i > j.
For every horizontal δ with ∥δ∥≤r such that e(P + δ) is Hadamard, those certificates also give
η = T ∗δ,
ν = δ −Tη,
∥η∥≤rH :=
√
1 + ω r,
∥ν∥≤n := n0 + ιr + Γr2.
(6.2)
Here ω, n0, ι, Γ are respectively the stored certificate constants ort, n0, id, and C. The admitted
ranges include 0 ≤n0 < 10−6, 0 ≤ι < 10−4, and 0 ≤Γ < 20. The tangent bound in (6.2)
follows already from (6.1); the normal bound is the certified root estimate. In particular, no exact
orthonormality of the stored columns of T is assumed.
Throughout this section the first two bases are the coordinate basis and the columns of e(P +
δ)/
√
6. If further bases exist, they share this one displacement δ and hence this one η. Each
vector unbiased to the coordinate basis is of the form e(β)/
√
6. Its global phase may be chosen so
that β0 = 0, and its other five phases may then be lifted to [0, 1]. Further changes of a vector’s
global phase, made independently for different vectors below, do not change the common Hadamard
displacement.
The single-vector sums use a uniform operator bound. The identity
∥AA∗−6I∥F = 2π
√
2 ∥F(P)∥
and (6.1) imply
∥A/
√
6∥op ≤
√︄
1 + 2π
√
2
6
f0 < K,
K := 1.00001.
(6.3)
6.2
Closed phase bins and single-vector inequalities
At resolution M, the five variable phases are covered by the closed intervals [b/M, (b + 1)/M],
0 ≤b < M. The phase 1 represents the same point as 0, so this includes every torus boundary. Let
u be a bin midpoint, with u0 = 0, and let
a =
1
2M ,
d0 = 0,
|dj| ≤a (j > 0),
x = d −1
6
(︂∑︂
j
dj
)︂
1.
Up to global phase the vector in this bin has phases u + x.
Lemma 6.1 (Bin displacement bounds). Every such x satisfies
∑︂
j
xj = 0,
∥x∥≤XM :=
√︃29
6 a,
∥x∥1 ≤LM := 5a,
∥x∥∞≤IM := 3
2a.
(6.4)
41

<!-- Page 42 -->
Proof. The squared norm is convex in the five free coordinates, so its maximum is attained at a
vertex of their box. There ∥x∥2 = 5a2 −(∑︁
j dj)2/6; the sum of five signs is odd, giving the asserted
upper bound. The ℓ1 norm is likewise convex. With zero, one, or two positive free coordinates, its
vertex values are respectively 10a/6, 4a, and 5a; sign reversal covers the remaining cases. Finally,
for j > 0, the centering map has coefficient 5/6 on dj and coefficient −1/6 on each of the other four
free coordinates, giving |xj| ≤3a/2. Its zeroth coordinate is bounded by 5a/6.
For a center u, index the Hadamard columns by i and vector coordinates by j, and define
qji = e(uj −Pji)
√
6
,
Si =
∑︂
j
qji,
S′
i =
∑︂
j
qjie(xj −δji).
(6.5)
The necessary unbiasedness equations are |S′
i| = 1 for every i. The map Qw = (∑︁
j qjiwj)i has the
same operator norm as A/
√
6: conjugation, transposition, and multiplication by diagonal unitaries
preserve the relevant norm. Thus (6.3) also bounds Q.
Lemma 6.2 (Direct displacement tests). If ∥x∥≤X, ∥x∥1 ≤L, and ∥δ∥≤r, then
∥S′ −S∥≤2π(KX + r),
|S′
i −Si| ≤2π(L/
√
6 + r).
(6.6)
Consequently, with τ = 2π(L/
√
6 + r), unbiasedness requires
max{0, 1 −τ}2 ≤|Si|2 ≤(1 + τ)2,
∑︂
i
(|Si| −1)2 ≤[2π(KX + r)]2.
(6.7)
Proof. First perturb the vector phases by x and then the Hadamard phases by δ. The first change
has norm at most K∥(e(xj) −1)j∥≤2πKX. For the second change, the ith component has
magnitude at most
2π
√
6
∑︂
j
|δji| ≤2π∥δ:,i∥.
Their combined norm is at most 2πr. The first change in a single component is bounded by 2πL/
√
6,
which proves (6.6). Apply
⃓⃓|Si| −|S′
i|
⃓⃓≤|Si −S′
i| and use |S′
i| = 1.
For the sharper tests introduce real arrays
ci = |Si|2 −1
4π
,
Jij = −Im(Siqji),
Bik =
∑︂
j
JijT(j,i),k.
(6.8)
In particular ∑︁
j Jij = 0. For y ∈R6 put
Gy := max
j
⃓⃓⃓⃓⃓
∑︂
i
yiSiqji
⃓⃓⃓⃓⃓,
Ny :=
⎛
⎝∑︂
i,j
y2
i J2
ij
⎞
⎠
1/2
.
The product S ◦y denotes componentwise multiplication.
Lemma 6.3 (Weighted Taylor estimate). Suppose ∥x∥≤X and ∥x∥∞≤I. For every y ∈R6, the
unbiasedness equations imply
⃓⃓y · (c + Jx −Bη)
⃓⃓≤E(y; X, I),
(6.9)
42

<!-- Page 43 -->
where
E(y; X, I) := nNy + π
[︂
∥y∥∞(KX + r)2 + min{GyX2, K∥S ◦y∥IX}
+ 2
√
6∥S ◦y∥Xr + 1
√
6∥S ◦y∥∞r2]︂
.
(6.10)
For a bin, this gives the necessary support inequality
|y · c| ≤a
∑︂
j>0
|(J∗y)j| + rH∥B∗y∥+ E(y; XM, IM).
(6.11)
Proof. Write ∆i = S′
i −Si. The expansion of (|S′
i|2 −1)/(4π) has constant term ci, linear term
∑︁
j Jij(xj −δji), and the squared-increment term |∆i|2/(4π).
After multiplication by yi and
summation, the latter has magnitude at most π∥y∥∞(KX + r)2 by (6.6).
To bound the remaining exponential remainder, use the exact identity
e(xj −δji) −1 −2πi(xj −δji) = [e(xj) −1 −2πixj] + [e(−δji) −1 + 2πiδji]
+ (e(xj) −1)(e(−δji) −1).
The scalar estimates
|e(t) −1| ≤2π|t|,
|e(t) −1 −2πit| ≤2π2t2
follow by integrating the first and second derivatives along the real segment from 0 to t. Pairing
the pure-x remainder with ∑︁
i yiSiqji and dividing by 2π gives πGyX2. Alternatively, its remainder
vector has norm at most 2π2∥(x2
j)j∥≤2π2IX; the Q operator bound and Cauchy’s inequality give
πK∥S ◦y∥IX. Both estimates are valid, so their minimum is valid.
The pure-δ contribution is at most
π
√
6
∑︂
i
|yiSi|
∑︂
j
δ2
ji ≤π
√
6∥S ◦y∥∞r2.
The product contribution is at most
2π
√
6
∑︂
i
|yiSi|
∑︂
j
|xjδji| ≤2π
√
6X
∑︂
i
|yiSi| ∥δ:,i∥
≤2π
√
6∥S ◦y∥Xr.
Finally, δ = Tη + ν replaces each linear Hadamard sum ∑︁
j Jijδji by (Bη)i, with weighted error at
most nNy. These estimates prove (6.9). For a bin, Jx = Jd because every row of J sums to zero.
Its box support is a ∑︁
j>0 |(J∗y)j|, and ∥η∥≤rH supplies the tangent support in (6.11).
There is also a useful scalar test before the tangent decomposition. Set Smax = maxi |Si|, and
for a bin write X = XM, L = LM, I = IM. Unbiasedness requires
|ci| ≤a
∑︂
j>0
|Jij| + r∥Ji,:∥+ ρ,
(6.12)
where
ρ = min
{︂
π
[︁(KX + r)2 + Smax
(︁KIX + (2Xr + r2)/
√
6
)︁]︁,
π
[︁(L/
√
6 + r)2 + Smax(X + r)2/
√
6
]︁}︂
.
(6.13)
43

<!-- Page 44 -->
The first remainder bound follows from the proof of Lemma 6.3 with a coordinate direction and
without decomposing δ. For the second, use the scalar increment bound in (6.6) and apply the
second-order exponential bound directly to x−δ:,i, whose norm is at most X +r. The full Hadamard
linear term is supported by r∥Ji,:∥, so no normal-error term is added in (6.12).
The routine Layer::test applies (6.7), (6.12), and then (6.11) for proposed directions y. In the
last test it forms J∗y and the real companion sums ∑︁
i yi Re(Siqji). The Euclidean norm of this
pair of real sums is exactly the coefficient magnitude defining Gy. Directions may be proposed by
an inexact linear solve: the inequality holds for every real y, so the proposal method is immaterial.
The implementation checks that its proposal is finite with maximum absolute entry strictly between
10−100 and 10100, then normalizes by that maximum. The resulting stored coefficients themselves
are the test direction.
6.3
From bins to closed vector balls
The initial resolution is M = 12. Every bin is tested, and every retained bin is split into all 25 = 32
children at each doubling 12 →24 →48 →96. On one coordinate the child indices are 2b and
2b + 1, whose closed intervals cover the parent interval exactly. An actual vector therefore follows at
least one surviving bin path, including when a phase lies on a bin or torus boundary. Exceeding the
cap of 2,000,000 retained bins is an unresolved outcome, never an exclusion.
For v ∈R6 and s ≥0, define the closed vector ball
Bvec(v, s) =
⎧
⎨
⎩
λe(v + x)
√
6
: |λ| = 1, x ∈R6,
∑︂
j
xj = 0, ∥x∥≤s
⎫
⎬
⎭.
(6.14)
The retained final bins are compressed into balls of this form. The required covering property does
not depend on the quality of the clustering heuristic.
Lemma 6.4 (Certified clustering). Suppose each retained bin midpoint u is assigned to a center v
and an integer vector m ∈Z6. Let
h = u −v −m −1
6
(︂∑︂
j
(uj −vj −mj)
)︂
1.
If the assigned radius is at least ∥h∥+ XM, then Bvec(v, s) covers the whole bin up to global phase.
The final assignment in cluster has this property.
Proof. For any raw displacement d in the bin, subtracting its mean gives x as in Lemma 6.1. With
the assigned integers fixed, the phase difference from v is h + x up to an integer vector and a scalar
phase. It has zero mean and norm at most ∥h∥+ XM. This proves the covering assertion also on
every boundary.
In each assignment iteration the routine computes coordinatewise integer wraps of u −v, then
subtracts their mean. A candidate rejected by its distance cutoff is simply not used; the bin is
assigned to another center or to a newly inserted midpoint center. Thus no bin is dropped by the
heuristic. For each assigned center its radius is updated to the maximum of the computed projected
midpoint distance plus the bin-norm upper bound and 10−9. This is an outward upper bound as
certified in Section A. New midpoint centers use midpoint distance zero, with the same allowance.
The earlier Lloyd iterations adapt the nearest-center/centroid heuristic of [18, Sections IV–VI].
They may move centers, but a subsequent complete assignment follows each such movement. In the
last iteration the assigned centers are not moved. Deleting centers with no assigned bins cannot
44

<!-- Page 45 -->
lose coverage. The returned centers and radii therefore meet the covering assertion. An attempt to
exceed 2048 centers, or a failure of the final checks |vj| ≤2 and 0 ≤s < .1, is unresolved rather
than negative.
For the specified invocation, the heuristic radius parameter is .042 and there are two assignment
iterations. With w = 1/M the candidate threshold is (.042 −1.11w)2, and the coordinate cutoff
is the square root of twice that threshold plus 10−10. These constants affect only the choice of
assignments; the proof is the final radius update in Lemma 6.4. In particular it does not assume
that the selected wrapped lift minimizes torus distance.
Lemma 6.5 (Distinct labels). Two vectors in the same ball Bvec(v, s) with s < .1 are neither
orthogonal nor mutually unbiased. Hence the twelve vectors in two further mutually unbiased
orthonormal bases must occupy twelve distinct retained balls.
Proof. After removing global phases, their unscaled inner-product sum has the form ∑︁
j e(zj) with
∥z∥≤2s < .2. Therefore
⃓⃓⃓⃓⃓⃓
∑︂
j
e(zj)
⃓⃓⃓⃓⃓⃓
≥6 −
∑︂
j
|e(zj) −1| ≥6 −2π
√
6 ∥z∥> 6 −2
5π
√
6 > 20
7 >
√
6.
The last estimates use π < 22/7 and
√
6 < 5/2. Orthogonality requires the unscaled magnitude to
be zero, and unbiasedness requires it to be
√
6. Every pair among the twelve vectors has one of
these two relations, so no pair can share its assigned ball.
6.4
Necessary edge tests
Take two distinct balls with centers u, v and radii su, sv < .1. For actual representatives with
displacements xu, xv as in (6.14), set
Qj = e(uj −vj),
S =
∑︂
j
Qj,
z = xu −xv,
re = su + sv,
∥z∥≤re.
(6.15)
The actual unscaled inner product is, up to conjugation and global phase, S′ = ∑︁
j Qje(zj). Since
|S′ −S| ≤2π
√
6 re, necessary direct tests for orthogonality (O) and unbiasedness (U) are
|S|
2π
√
6 ≤re
(O),
⃓⃓|S|/
√
6 −1
⃓⃓
2π
≤re
(U).
(6.16)
Define the real matrix DO ∈R2×6 and the row DU ∈R1×6 by
(DO):,j =
(︄
−Im Qj
Re Qj
)︄
,
(DU)j = Re S (DO)1j + Im S (DO)2j
6
.
(6.17)
Lemma 6.6 (Edge Taylor equations). For the indicated relation, the following necessary residual
bound holds:
∥qO + DOz∥≤EO := πr2
e,
qO = (Re S, Im S)∗
2π
,
(6.18)
|qU + DUz| ≤EU := πr2
e(1 + |S|/6),
qU = |S|2/6 −1
4π
.
(6.19)
45

<!-- Page 46 -->
Consequently the direct support tests
|S|2
2π ≤6re∥DU∥+ EO|S|,
(6.20)
|qU| ≤re∥DU∥+ EU
(6.21)
are necessary as well.
Proof. The exponential remainder R = S′−S−2πi ∑︁
j Qjzj has magnitude at most 2π2∥z∥2 ≤2π2r2
e.
When S′ = 0, division by 2π in real coordinates gives (6.18). Dot this equation with (Re S, Im S);
the resulting derivative row is 6DU, proving (6.20).
For unbiasedness expand (|S′|2/6 −1)/(4π). Its constant and linear terms are qU and DUz.
Pairing R with S contributes at most 2|S||R|/(24π) ≤π|S|r2
e/6. The squared-increment term
contributes at most |S′ −S|2/(24π) ≤πr2
e. This proves (6.19); supporting its linear term over
∥z∥≤re gives (6.21).
6.5
The joint test with one tangent variable
For each ball t = 0, 1, form ct, Jt, Bt, St from (6.5) and (6.8) at its actual center. Write its radius
as st and let
Eball
t
(y) := n
⎛
⎝∑︂
i,j
y2
i (Jt
ij)2
⎞
⎠
1/2
+ π
[︄
∥y∥∞(Kst + r)2 + s2
t max
j
⃓⃓⃓⃓⃓
∑︂
i
yiSt
iqt
ji
⃓⃓⃓⃓⃓+ 2
√
6∥St ◦y∥str + 1
√
6∥St ◦y∥∞r2
]︄
.
(6.22)
This is the estimate proved in Lemma 6.3, using X = st and only the first pure-x remainder bound.
In particular, it is valid on the whole closed Euclidean vector ball.
For an edge type E ∈{O, U}, write ℓ= 2 or 1, respectively, and use DE, qE, EE from Lemma 6.6.
Lemma 6.7 (Joint necessary support). Suppose one vector from each of the two balls is unbiased
to the coordinate basis and to the same second basis, whose matrix is e(P + δ)/
√
6, and the pair has
relation E. For every y0, y1 ∈R6 and ye ∈Rℓ,
⃓⃓y0 · c0 + y1 · c1 + ye · qE
⃓⃓
≤
1
∑︂
t=0
[︂
st
⃦⃦(Jt)∗yt + (−1)tD∗
Eye
⃦⃦+ Eball
t
(yt)
]︂
+ rH
⃦⃦(B0)∗y0 + (B1)∗y1
⃦⃦+ EE∥ye∥.
(6.23)
Proof. For each single vector the linearized equation is ct + Jtxt −Btη with weighted residual
bounded by Eball
t
(yt). The edge equation is qE + DE(x0 −x1) with residual norm at most EE.
Multiply these three equations by their directions and add. The coefficients of x0, x1 are respectively
(J0)∗y0 + D∗
Eye and (J1)∗y1 −D∗
Eye. Their supports over the displacement balls give the first two
norm terms in (6.23). Because the Hadamard is common, the coefficient of its single tangent variable
is −(B0)∗y0 −(B1)∗y1; supporting it over ∥η∥≤rH gives the displayed shared tangent term. The
remaining terms follow by the triangle inequality and Cauchy’s inequality. Bounding the two normal
remainders separately is safe even though they originate in the same ν.
46

<!-- Page 47 -->
a0
b0
a1
b1
a2
b2
a3
b3
a4
b4
a5
b5
A: six-clique in O
B: six-clique in O
All 36 cross edges in U
Figure 2: Two further mutually unbiased bases would require twelve distinct vector-ball labels: six
pairwise orthogonality-compatible labels in each set, with every cross pair unbiasedness-compatible.
The graphs retain all necessary edges. A completed search excluding this pattern therefore excludes
the two bases throughout the phase ball.
This is the comparison implemented by graph::joint. It first calls single::support with a
zero vector-displacement coefficient array for each ball, and only afterwards adds the edge derivatives.
Thus the maximum coefficient in (6.22) is formed from the pure single-vector remainder; it cannot
be decreased by cancellation with an edge coefficient. The tangent coefficient array, in contrast,
is shared and accumulates both −(Bt)∗yt contributions before its norm is taken. As with the
single-vector test, the linear solve and its weights only propose normalized directions; validity
depends solely on (6.23) for the proposed direction.
The inequalities just proved are necessary in exact real arithmetic. In the implementation, each
rejection is a strict violation of an outward-enlarged bound; equalities and unresolved comparisons
retain the candidate. Sections A.10 and A.11 certify these comparisons, whose margins are listed in
Section 6.7 below. Thus every genuine pair retains its required relation when the tests are evaluated
numerically.
6.6
Exact graph exclusion
Make one vertex for each retained ball. Join two distinct vertices by an O edge if their orthogonality
type has not been excluded by its direct and joint tests. Define U edges similarly for unbiasedness.
Both graphs are undirected and have no self-loops. Every genuine pair retains its corresponding
edge by the preceding lemmas. Extra edges are harmless: retained pairwise possibilities need not
have a simultaneous realization.
By Lemmas 6.4 and 6.5, two additional mutually unbiased orthonormal bases would give disjoint
vertex sets A, B satisfying
|A| = |B| = 6,
A, B are O-cliques,
A × B ⊆E(U).
(6.24)
The following finite search tests this necessary configuration.
Figure 2 displays the required pattern. Every edge means that its necessary tests survived; the
search asks whether even these permissive graphs contain the pattern.
Lemma 6.8 (Complete graph search). The mode-1 search of graph::exist, started with both pools
equal to the full vertex set and first-clique target size six, returns false only if (6.24) is impossible.
A work-cap exhaustion never gives a negative certificate.
Proof. First consider clique on a candidate set P and target size m. For m = 0 it succeeds, and for
m = 1 it tests nonemptiness. For m ≥2, it repeatedly selects the least remaining vertex i, removes
47

<!-- Page 48 -->
it from P, and searches P ∩NO(i) for an (m −1)-clique. For m = 2 that search is just nonemptiness.
Every clique has a unique least vertex, so this enumerates every possibility. Terminating when fewer
than m candidates remain is also exact.
Now suppose that A, B satisfy (6.24). Interchange their names if necessary so that a = min(A∪B)
belongs to A. At the root, exist tries possible least vertices of the first clique in increasing order.
It deletes each tried root vertex from both its local first pool and its second pool. Thus when a is
selected, every required remaining vertex in A ∪B is still available. This root deletion imposes only
the chosen convention that the minimum of the union lies in the first clique. It is performed only
when the remaining first-clique target is six, and therefore not in any recursive call.
After an increasing prefix S ⊆A has been selected, with 1 ≤|S| ≤5, the recursive first pool is
the set of vertices larger than max S that are O-adjacent to every vertex of S. The second pool is
the set of vertices larger than a that are U-adjacent to every vertex of S. Selecting the next vertex
i intersects the remaining first pool with NO(i) and the second pool with NU(i). In the branch
selecting the next member of A, these pools still contain the required remaining members of A and
all of B, respectively. The lack of U self-loops also removes every selected first-clique vertex from
the second pool.
A first-pool cardinality check cannot reject a pool containing the needed remaining vertices.
A second-pool cardinality check cannot reject a pool containing B. The mode-1 prune runs the
exact auxiliary six-clique test on the second pool: it too must succeed if B is present, and later
intersections can only shrink that pool. On selection of the sixth first-clique vertex, an auxiliary
six-clique test of the resulting second pool is exactly the remaining requirement. Hence a complete
branch survives for every configuration (6.24).
Finally, all recursive tests interpret exhaustion of the work budget as possibility and set a
persistent give-up flag. The public candidate result is the logical disjunction of its search result
and this flag. A negative result therefore requires both an exhausted combinatorial search with no
configuration and an unset give-up flag; hitting the cap cannot certify exclusion.
The graph has at most 2048 vertices and is represented by 32 unsigned 64-bit words per adjacency
set. Only valid vertex indices are inserted, all unused bits are zero, and intersections and cardinalities
are exact integer operations. A least-set-bit operation is called only on a nonempty set. Thus the
finite-set operations in the preceding proof are the operations performed by the code. The specified
search uses mode 1 and a cap of 5,000,000 steps.
Proposition 6.9 (Local exclusion certificate). Assume the root certificate (6.1)–(6.2) and the
arithmetic guarantees of Section A. If Stage C returns a negative result for the Record, then no
exact Hadamard e(P + δ) in its closed horizontal radius-r ball can be extended, together with the
coordinate basis, by two further mutually unbiased orthonormal bases.
Proof. Every additional vector belongs to a bin at the initial resolution. The necessary tests retain
a bin path containing it at all four resolutions. If the retained set becomes empty, no such vector
exists. Otherwise a successful clustering covers all retained bins by closed balls. Two additional
bases would give twelve distinct ball labels with every required edge retained, hence a configuration
(6.24). A completed negative graph search excludes that configuration by Lemma 6.8. Overflow,
clustering failure, a surviving graph possibility, and work-cap exhaustion are all unresolved outcomes
and are never reported as negative. These are exactly the two successful negative paths of negative:
an empty completed bin layer, or a completed negative graph search.
48

<!-- Page 49 -->
6.7
Conservative arithmetic and invocation
We finish by specifying the outward replacements and comparison margins that connect the necessary
inequalities to the implemented certificate. Their arithmetic justification is in Sections A.10 and A.11.
For a bin the source forms its halfwidth with a 10−12 increase, then increases each of XM, LM, IM
by a further 10−12 after the indicated multiplication. The stored tangent and normal bounds are
formed as
ˆ︁rH =
√
1 + ω r + 10−9,
ˆ︁n = n0 + ιr + Γr2 + 10−9.
The upper scalar squared-magnitude threshold in (6.7) is increased by 2 · 10−7, and its lower
threshold, when τ < 1, is decreased by that amount. The combined squared-distance threshold, the
right side of (6.12), and the right side of (6.11) each receive a 2 · 10−7 comparison allowance.
For a pair, the radius sum is increased by 10−10. The distance tests (6.16) permit a further
2 · 10−7 on that radius. Both edge residual bounds EO and EU are increased by 2 · 10−8; the direct
comparisons (6.20) and (6.21) receive another 2 · 10−7. The right side of the joint comparison
(6.23) receives 3 · 10−7. Cluster assignment radii include the 10−9 allowance already described in
Lemma 6.4.
The bounds |Pij| ≤4 and |vj| ≤2 keep all trigonometric arguments used here within the guarded
range of expair. The proof of Section A includes the errors in these arguments, in q, S, c, J, B, in
the short weighted sums and norms, and in the positive support expressions. Inexact solution of the
proposal systems supplies no separate assumption.
For clarity, the invocation parameters used for this certificate are 12 4 1 .042 1 1 5000000:
initial resolution 12, four bin layers, one proposed bin direction, clustering parameter .042, one
proposed joint direction, graph mode 1, and the stated graph work cap. The two Lloyd iterations
are the fixed default. The conclusion of Proposition 6.9 is conditional on a completed negative result
for the individual Record; no collection of unexecuted tests is itself such a result.
7
Finite execution and the recorded certificate
The computation used below was completed on 4 October 2026 (UTC). This section specifies its
finite inputs, the tests for complete execution, and the implication from those tests to nonexistence.
The geometric and arithmetic justification of each rejection is given in Sections 2–6 and Appendix A.
A successful exit by itself is not the certificate: the inputs, record counts, saved failures, and coverage
of all shards must agree as described here.
7.1
Programs, records, and machine arithmetic
The accompanying verification/code/ directory contains the seven unchanged source files
seed.cpp, covout.cpp, ub.cpp, patchx.cpp, atlas.cpp, stageB.cpp, and stageC.cpp. Their
byte lengths and full SHA-256 digests are listed in verification/code/extraction.json. The
source hashes were checked before the recorded run, and the packaged copies match those same
bytes. Only four translation units are built as entry points:
Executable
Translation unit
Role
covrun
covout.cpp
Nine-phase seed cover
arun
atlas.cpp
Completion search and coarse atlas
brun
stageB.cpp
Certified refinement
crun
stageC.cpp
Vector cover and graph exclusion
49

<!-- Page 50 -->
The other files are included through the macros in these translation units. Their standalone sample
drivers are not executed. In particular, A uses Asearch, and C uses graph search mode 1.
A serialized Record contains a certified Root and a radius r. Its interpretation is the set of exact
Hadamard solutions represented, up to the equivalences of Section 2, by e(p + h) with horizontal
h and ∥h∥≤r. The stored p need not itself be an exact solution. The Root data justify the
normal-displacement inequalities on this set; their construction is part of Section 4.
The binary format is explicit. A file begins with an eight-byte unsigned record count. Each
record consists, in order, of a four-byte signed integer k, 36 binary64 entries of p, k rows of 36
binary64 entries of T, and the eight binary64 values
C, n0, id, ort, hor, mnorm, froot, r.
Thus a record occupies 356 + 288k bytes, and a valid zero-count file is exactly eight bytes. The
platform is little endian. No phase data are converted to decimal between stages. The evidence
checks parse every record, validate finite bounded fields, and require the declared count to reach the
exact end of file. They also check that every saved C failure is an unchanged, ordered subsequence
of its assigned inputs.
The recorded platform was x86-64, Intel Xeon Platinum 8573C, Ubuntu GCC 13.3.0, and glibc
2.39. The builds, prepared on the same UTC date before the run, were
g++ -O3 -march=native -ffp-contract=off covout.cpp -o covrun
g++ -std=gnu++17 -O3 -march=native -ffp-contract=off atlas.cpp -o arun
g++ -std=gnu++17 -O3 -march=native -ffp-contract=off stageB.cpp -o brun
g++ -std=gnu++17 -O3 -march=native -ffp-contract=off stageC.cpp -o crun
The first command used this compiler’s default GNU C++17 dialect. The arithmetic assumptions
are binary64, round to nearest, separate operations without contraction or fast-math reassociation,
correctly rounded binary64 square root, masked floating-point exceptions, and neither flush-to-zero
nor denormals-are-zero. Separate probes compiled with the cover and A/B/C flag sets both passed
and recorded FLT_EVAL_METHOD=0, 32-bit int, 64-bit size_t, 64-bit uint64_t equal to unsigned
long, eight-bit bytes, and MXCSR 0x1f80. Both probes recorded nearest rounding on entry and
during the check, and passed the square-root and gradual-underflow samples. These probes and
the program checks provide limited evidence for the stated platform conditions, not a proof of
all primitive-operation or compiler semantics. Those semantics remain assumptions; Appendix A
supplies the numerical bounds under them. The retained build/build-manifest.json identifies
the exact sources, binaries, compiler commands, probe outputs, and arithmetic evidence.
One additional code-generation condition is needed by coverSeeds::run: both pow(...,2)
expressions must be lowered to the binary64 multiplications analyzed in Appendix A. For the actual
covrun, inspection of the saved disassembly finds the scale multiplication, its square, subtraction,
square root, addition, and second square at hexadecimal addresses 6035, 6039, 603d, 605c, 606d,
and 608b, respectively. There is no dynamic pow symbol. Absence of that symbol alone would not
establish the required instruction sequence. The recorded binary is identified by its full SHA-256
digest, so this check applies to that build. The specified lowerings address only this code-generation
condition, not the full arithmetic model itself. A new build requires this check again. Its binary
hash, like any native build hash, need not equal that of the recorded binary.
7.2
Specified finite control flow
All invocations use the C numeric locale and fresh output paths. The cover is run to normal
completion before A reads its output. A uses all four parts i = 0, 1, 2, 3 with parts=4; part i
50

<!-- Page 51 -->
processes exactly the center indices congruent to i modulo 4. Its constants are seed radius .0320001,
local target .103, global target .125, levels=3, iters=2, and first=1.
The following are the program invocations, with i and j standing for the indicated shard and
batch indices. The accompanying verification/code/proof_run.py runner was used in this
execution and performs the validation between stages; this display only specifies the program
arguments. A separate bounded supervisor retained the runner’s exit and process-cleanup record.
export LC_ALL=C
./covrun centers.txt
./arun centers.txt i 4 coarsei.bin badi.txt
./brun .07 .013 mid.bin midbad.bin - \
coarse0.bin coarse1.bin coarse2.bin coarse3.bin
./brun .016 .005 fine.bin finebad.bin batches/f mid.bin
./crun 12 4 1 .042 1 1 5000000 0 1 \
batches/badj.bin batches/fj.bin
./brun .011 .0038 fb1.bin fb1bad.bin - ALL_NONEMPTY_C_BAD_FILES
./crun 12 4 1 .042 1 1 5000000 i 4 fb1cbadi.bin fb1.bin
There is one initial C invocation for every batch named by the completed batches/fdone.txt
marker. In C the first seven parameters mean initial grid 12, four layers, one linear-support iteration,
proposed cluster radius .042, detail 1, graph mode 1, and graph-step cap 5,000,000. Thus the
single-vector grids are 12, 24, 48, 96. The unchanged default number of clustering passes is two.
The mid and fine B invocations are sequential. A batching B invocation writes consecutive
groups of at most 256 atlas records, replacing each batch radius by its target .016, and atomically
renames each completed batch. The checked concatenation of all batch records equals fine.bin,
except for that radius replacement. Every original fine radius is at most .016, so the replacement
enlarges the represented sets. The completion marker agrees with both the number of batches and
the sum of their record counts. The recorded run waited for B fine to finish before starting C; it
used up to sixteen independent C workers. Concurrency changes scheduling only: workers have
distinct output files and do not share mutable search state.
For every initial C process, the normal status is 0 exactly when its saved bad count is zero,
and 1 exactly when that count is positive. The four reported failure categories—uncapped graph
candidate, graph-step cap, bin overflow, and clustering failure—sum to that bad count. None of
them is an exclusion. Every nonempty-count bad file is passed to B fallback in C-locale filename
order, including failures whose locations differ from those in another run. Final C uses all four
modulo-4 parts of the fallback output. If initial C has no bad records, fallback and final C are
unnecessary; that shortcut was not used in the recorded run.
The required terminal conditions are:
1. successful builds, a normally completed cover, and a complete center file;
2. four A exits 0, all assigned centers processed, terminal failedBalls=0, and four empty bad
text files;
3. both B exits 0, all input parents processed, agreement of logged and saved output counts, and
zero-count B bad files;
4. every initial C batch processed exactly once with consistent exit, done count, bad count, and
saved records;
5. every initial C bad record included in fallback, fallback exit 0 with all parents processed and
zero saved failures, and four final C exits 0 with total done equal to the fallback count and
zero saved failures.
51

<!-- Page 52 -->
Missing files, truncated data, an unexpected exit, resource exhaustion, an unresolved A or B parent,
or a final C bad record prevent acceptance. Recoverable search diagnostics are distinguished from
these terminal conditions. For example, A’s ownfail counts unsuccessful proposals of a local Root
cover that are followed by subdivision. A0 reported such a diagnostic in this run; its terminal
unresolved count was nevertheless zero.
7.3
Finite bounds and conservative stopping
The control flow has explicit finite bounds. Before filtering, the nondecreasing five-bin lists for the
seed cover number at most
(︄
116
5
)︄
= 160,389,488,
and for any fixed shared bin the four ordered tail bins number at most
(︄
115
4
)︄
= 6,913,340.
The former bound is below the signed 32-bit limit. Pair traversals use range loops and 64-bit
counters. All bin differences lie between −111 and 111; their nine-coordinate square sum is at most
9·1112, so the integer distance and bucket arithmetic fit the stated types. The stored five-coordinate
differences also fit the signed eight-bit type used by the cover.
A retains nonfinal unitary grid lists only through grid 32; the grid 64 has at most 644/8 =
2,097,152 cell tests per seed. Further tests are bounded by the 1,000,000 extra-node cap, and the
deepest grid is 512. Reaching the cap or reaching the deepest grid without a certificate records an
unresolved seed. Trial-direction and Root proposal failures can lose an opportunity to cover a cell,
but cannot make an uncovered cell successful. The local candidate list uses topK=4 in an array of
size 8.
The Root dimension is at most k = 10. Atlas sizes and individual record file counts are capped
at 2,000,000, and concatenated B/C input counts at 8,000,000. For B the validated widths and radii
give L ≤1262 and hence axis indices at most 2524; the product grid is checked against 50,000,000
before multiplication. Mixed-radix strides and marks therefore fit the stated index types. Each
unresolved box is split to depth at most six, and the 2k child masks fit an integer. Only successfully
completed parents are inserted into B’s list of earlier covered parents. A grid-cap rejection is a
parent failure, not a completed parent.
C retains at most 2,000,000 phase bins. The first grid has 125 = 248,832 cells; a later grid tests
at most 32 children per retained bin. Clustering permits at most 2048 balls. Its graph bitsets have
32 words of 64 bits, and all members have indices below the current node count. Word shifts are
unsigned. The graph pair counts fit an integer, and the joint test has at most 14 rows. Recursive
clique search decreases the requested clique size or removes a candidate; the step cap supplies an
additional bound. A cap sets the conservative candidate/give-up flag and saves the record. It
does not return a negative certificate. Consequently no finite resource cap in the specified run can
establish nonexistence by silently dropping a region.
7.4
The finite-execution implication
Theorem 7.1 (Finite-execution certificate). Use the seven specified source files and the arithmetic
conditions of Appendix A. Suppose the invocations in Section 7.2 meet all of its terminal conditions,
with the record provenance and batch checks stated there. Then four mutually unbiased orthonormal
bases in C6 do not exist.
52

<!-- Page 53 -->
Proof. Suppose four such bases exist. Normalize the first to the standard basis and write the second
as H/
√
6. Proposition 2.10 places the seed coordinates of an equivalent exact Hadamard matrix in
one of the generated seed balls. All A shards together process that seed. Proposition 4.16 therefore
places an equivalent exact solution in a coarse Record. Each equivalence preserves extendibility by
two further bases.
Apply Proposition 5.7 first to B mid and then to B fine, and Corollary 5.8 to the emitted
batches. They place an equivalent exact solution in a record of fine.bin, and therefore in its
checked, possibly enlarged batch record. Completeness of the marker and the per-batch done counts
ensures that initial C processes that record. A negative C result would contradict its extendibility
by Proposition 6.9. Hence it must occur among the saved initial failures. If there are none, this
already gives a contradiction. Otherwise the fallback branch is executed, and the subsequence and
fallback-input checks include that very record in B fallback.
The successful fallback again covers its exact solutions, up to the same equivalences, by the
records of fb1.bin. The final four modulo-4 shards partition those records without omission. Every
final record has a negative C result, contradicting extendibility. Each coverage implication used
here is justified by its geometric lemma and the one-sided arithmetic bounds; counts and hashes
establish the identity and completeness of the finite chain, not those inequalities in isolation.
7.5
The completed execution
The execution began at 03:10:26 and completed at 04:24:56 on 4 October 2026 (UTC). Both the
runner and its supervisor exited 0; the supervisor recorded no cleanup or finalization errors, no
remaining children, and unchanged input hashes. The execution evidence includes the raw command
and stream records, exact file contents, record provenance, batch concatenation, actual fallback
inputs, and final modulo partition. Together with the validation records, these account for all 100
native invocations and show no final unresolved records. They document the finite execution, not
an automatic verification of the geometric or arithmetic lemmas.
Table 1 records this computation. All four A shards exited 0, with empty bad text files. Each B
invocation exited 0 with an eight-byte zero-count bad file. Initial C had 73 exits 0 and 15 exits 1,
all accounted for by saved failures. All final C shards exited 0 with eight-byte zero-count bad files.
Stage
Inputs processed
Output records
Unresolved records
Seed cover
151,744,086 pairs
249,878 centers
—
A0
62,470
764
0
A1
62,470
774
0
A2
62,469
757
0
A3
62,469
788
0
B mid
3083
600
0
B fine
600
22,379
0
Initial C
22,379
—
163 (all graph caps)
B fallback
163
1127
0
Final C0
282
—
0
Final C1
282
—
0
Final C2
282
—
0
Final C3
281
—
0
Table 1: Observed execution on 4 October 2026 (UTC). The seed cover retained 22,829 five-bin x
lists. The fine records form 88 batches: 87 · 256 + 107 = 22,379.
The nonzero initial C failure files, in the actual order supplied to B fallback, were
53

<!-- Page 54 -->
bad10.bin bad3.bin bad4.bin bad5.bin bad52.bin bad53.bin
bad55.bin bad56.bin bad6.bin bad7.bin bad78.bin bad79.bin
bad8.bin bad80.bin bad84.bin
They contain all 163 unresolved records. There were no initial bin overflows, clustering failures, or
uncapped graph candidates. There were no final failures of any category. Thus all 100 program
invocations in the full pipeline are accounted for: one cover, four A processes, two B refinements, 88
initial C processes, one B fallback, and four final C processes. The fifteen initial C exits 1 are resolved
by that fallback chain. No rejection threshold, graph cap, refinement width, or mathematical source
file was altered, and no additional refinement level was inserted.
For scale, the wrapper-measured stage wall times, including polling and validation, were 621.59
seconds for the cover, 2020.32 seconds for the four parallel A shards, 1071.49 and 407.45 seconds for
B mid and B fine, and 300.23, 8.12, and 36.27 seconds for initial C, fallback B, and final C. The
outer supervisor measured 4470.33 seconds for the complete pipeline. These are observations on
this platform, not native CPU times or running-time guarantees. No stage hit its wall deadline, and
no retry or resource-limit increase was used.
Table 2: SHA-256 digests of the actual principal data files.
Full per-file inventories accompany the computation archive.
File
SHA-256
centers.txt
c48bc9a2be1eb2cdeea82ea1b030d7cb9f00a6c9563b63f0248dd115748a5789
coarse0.bin
77b0cda59484ffde0654db8d6008bcaab1daf1deefd00d4dc085d3d751418cd4
coarse1.bin
48ca7775dba57a87a10d154da8b172074b29c9a65b32e44ee169f23a48d24b8a
coarse2.bin
418b6d9cf338187c63635d26050940a13177515050a057b2bc67fd11a163e43e
coarse3.bin
8c23427e63e31cd18abbb80838e3289e646fd108fa850687ca7b857471376535
mid.bin
e97c74dde90a0e758df2cb5d9708f5bd6bd660ed920b3299f5df92ff4de11be4
fine.bin
9b5b743b61907277fa6687a0ad45677bbcd0e4c9bd44a0d93d258253fb52923d
fb1.bin
ef85ec73217ecb0c770d3c775396df88b60ca06918f77310df5dff2f6d9bf215
The execution archive identified by verification/computation/README.md preserves the nu-
merical data and records of this complete run, with internal path and host fields redacted: all
sources and binaries, center and record files, all 88 input batches and their C bad files, fallback
data, all final bad files, stdout and stderr, commands, exits, platform information, and validation
records. In the execution archive, full-run-01/pipeline/status.json is the whole-run record;
*.stage.json files describe stages and individual *.status.json files describe child processes. The
outer record is full-run-01/run.json. verification/REPRODUCE.md gives rebuild and execution
instructions. Archived native binaries document this run; they are not a portability claim.
The proof here uses only this newly completed chain and the values in Tables 1 and 2. The
complete evidence packet for the execution reported on 7 September 2026 was not recovered.
Although the new principal data hashes and stage counts agree with those reported for that run,
this agreement does not authenticate the earlier execution. Neither its reported results nor earlier
timed or sampled diagnostics substitute for any stage of the new full run.
8
Conclusion of the proof
Proof of theorem 1.1. Under the arithmetic and compiler conditions specified in Section 7.1 and
Appendix A, the checked terminal, provenance, and batch data for the execution documented in
54

<!-- Page 55 -->
Section 7.5 permit application of Theorem 7.1. It excludes four mutually unbiased orthonormal
bases in C6. Lemma 1.2 gives three such bases, so N(6) = 3.
A
Certified arithmetic
This section supplies the one-sided arithmetic estimates used in Sections 2, 3, 4, 5, and 6. The
source files, parameters, build, and completed execution are documented in Section 7. The estimates
concern those entry points and parameters. Auxiliary routines not called by those entry points are
not additional exclusion tests.
We distinguish an exact stored number, meaning the real number represented by a binary64
datum, from the ideal mathematical quantity it approximates. Proposed solve directions, proposed
inverse matrices, and proposed changes of basis are usually used in the first sense. Their accuracy is
not assumed: finite bounds and residual inequalities are checked before a proposal can justify an
exclusion or a covering step. For complex arrays, an entrywise error is an error in complex modulus.
Matrix norms without a subscript are Euclidean operator norms.
A.1
Arithmetic premises and elementary estimates
The primitive-operation model is the binary64 specification of IEEE 754 [12, Sections 3.4, 3.6, 4.3,
5.4.1 and 7.5]. The accumulation estimates use the usual product-of-rounding-factors argument [11,
Section 2.12 and Lemma 3.1], with the explicit additive underflow allowance retained below.
The arithmetic premises are separate, correctly rounded binary64 addition, subtraction, multipli-
cation, division, and square root in round-to-nearest mode, with binary64 evaluation of intermediate
results. The build uses -ffp-contract=off, and does not use fast-math or reassociation that
changes these operations. Subnormal numbers are not flushed to zero, and denormal inputs are
not treated as zero. Floating exceptions are masked, so an unsuccessful heuristic calculation can
produce an infinity or NaN and be rejected by its subsequent checks. The relevant integer types,
numeric locale, and file representation are specified in Section 7.
The function environment sets and checks nearest rounding and checks the binary64 properties
of double. The A/B/C entry points also inspect MXCSR, rejecting a non-nearest mode, DAZ,
FTZ, or unmasked exceptions. The same no-DAZ/no-FTZ environment is required for covout,
although its entry point does not itself inspect those bits. The default-nearest premise also applies
to constants and the global basis constructed before main. These are explicit arithmetic premises,
not a claim that a source-level static assertion formally verifies every compiler transformation. The
recorded build checks and their limits are described in Section 7.
The functions nearbyint and floor choose integers at finite bounded arguments. The particular
integer chosen at a boundary is permissible wherever the proof subsequently uses that integer lift.
No accuracy premise is imposed on atan2: Candidate checks the unit exponential of the phase
it proposes. Decimal literals are either used as exact stored parameters, or allowed a relative
translation error of at most 5 · 10−16 when compared with a displayed decimal.
Put
u = 2 · 10−16,
τ = 10−300,
γm = 2.1 · 10−16(m + 1).
(A.1)
For a correctly rounded basic operation with finite exact result z at the scales below,
| fl(z) −z| ≤u|z| + τ.
(A.2)
The true binary64 relative unit roundoff is smaller than u, and the additive allowance is much larger
than half the least positive subnormal. Overflows are excluded for the certificate evaluations by the
scale bounds proved below; they need not be excluded in an untrusted solve.
55

<!-- Page 56 -->
Lemma A.1 (Accumulation and norm bounds). For m ≤2000, a dot product on exact stored
inputs, formed as separate products and successive additions, satisfies
⃓⃓⃓⃓⃓fl
(︄m
∑︂
i=1
aibi
)︄
−
m
∑︂
i=1
aibi
⃓⃓⃓⃓⃓≤γm
m
∑︂
i=1
|aibi| + 4(m + 1)τ.
(A.3)
An initial addend is included in the absolute sum and increases the small operation-count constant
by one. A product of three factors instead of two increases that constant by one more. For the
square-sum/square-root norms used here,
|fl(∥a∥) −∥a∥| ≤2.2 · 10−16(m + 2)∥a∥+ 10−140.
(A.4)
If the computed components approximate other components, their Euclidean difference is added to
this bound.
Proof. For each product term, the product rounding and the additions through which it passes
contribute at most m + 1 multiplicative factors of the form 1 + δ, |δ| ≤u. In the stated range,
(1 + u)m+1 −1 < γm. Propagating the additive errors in (A.2) costs less than 4(m + 1)τ; all
amplification factors here are less than 1.001. This proves (A.3). The same argument applies to
positive sums and to three-factor products. For a sum of squares it gives relative error at most γm and
an additive error at most 4(m + 1)τ. Taking its square root, using |√1 + t −1| ≤|t|/(1 +
√︁
1 −|t|)
for |t| < 1, and then including the final square-root rounding gives (A.4). The additive effect
is bounded by
√︁
4(m + 1)τ plus the square-root rounding; this is smaller than 10−140. Finally
|∥a∥−∥b∥| ≤∥a−b∥. Thus no division by a small norm is needed to handle perturbed components.
For exact stored complex numbers, the explicit source operations obey
| fl(z + w) −(z + w)| ≤u(|z| + |w|) + 2τ,
(A.5)
| fl(zw) −zw| ≤10−15|z||w| + 8τ.
(A.6)
For the latter, each real component uses two real products and an addition or subtraction. Its error
is bounded by (2u + u2) times the sum of the two absolute products, plus the additive allowance.
Cauchy’s inequality bounds each such sum by |z||w|, and
√
2(2u + u2) < 10−15. Real scaling and
division are componentwise instances of (A.2). Squared moduli also satisfy the useful perturbation
bound
⃓⃓|z + e|2 −|z|2⃓⃓≤2|z||e| + |e|2,
(A.7)
before their own multiplication/addition errors.
The additive underflow terms can be retained throughout these inequalities. The norm allowance
10−140 is deliberately loose. All subsequent certified divisions have the explicit lower bounds given
below; in particular the residual test divides only by a gap of order 10−6 or larger. Its norm factors
and scale are at most the displayed 108–1011 scales, so its propagated additive terms remain below
10−120. The second square root in the spectral estimate is handled separately by an absolute term
of order 10−69. That term is covered there before the result is reused. Other normalizations have
denominators bounded below by .148, .45, or larger. At each iterative upper-bound update the
new local error is absorbed by its own positive margin. There is therefore no unchecked chain of
ill-conditioned divisions propagating a subnormal error: all such additive contributions are below
10−50 when they are absorbed in the strict budgets below.
56

<!-- Page 57 -->
A.2
Pi and unit exponentials
The source literal 0x1.921fb54442d18p+1 represents the binary rational
ˆ︁π = 884279719003555
281474976710656.
Here is an exact certificate for its error. Write
A(x, n) =
n−1
∑︂
j=0
(−1)jx2j+1
2j + 1
,
s = 16A(1/5, 12) −4A(1/239, 4).
If t = arctan(1/5), then tan(2t) = 5/12 and tan(4t) = 120/119; subtracting arctan(1/239) gives
tangent 1 in (0, π/2). This proves Machin’s identity π = 16 arctan(1/5) −4 arctan(1/239). The
alternating-series remainder gives
|s −π| ≤
16
25 525 +
4
9 2399 .
Exact rational arithmetic gives
ˆ︁π −s =
−1204334632739641172855772829555432415587
10003273510806667494906565283020800000000000000000000000.
(A.8)
Adding the displayed rational remainder bounds and comparing integers proves
|ˆ︁π −π| < 1.225418 · 10−16 < 2 · 10−16.
(A.9)
The range-reduction argument uses Sterbenz’s exact-subtraction lemma [23]; a statement includ-
ing gradual underflow is given in [11, Theorem 2.5 and the following discussion]. The polynomial
and argument-error estimates are proved here for the particular degree-18/19 implementation.
Lemma A.2 (Unit-exponential error). At a finite stored x with |x| ≤16, expair differs from
e(x) = exp(2πix) in complex modulus by less than 2 · 10−14. For all its uses in the certificate,
including argument formation, the following common bound is valid:
εexp = 6 · 10−14.
(A.10)
Proof. The multiplication 4x is exact. Let k be its nearest integer. Then |x −k/4| ≤1/8. If k ̸= 0,
x and k/4 have the same sign and their absolute values are within a factor two, so the subtraction
is exact by Sterbenz’s lemma. If k = 0 it is immediate. Multiplication by the exact double 2ˆ︁π forms
a stored angle y with
|y −2π(x −k/4)| < 3 · 10−16,
|y| < .786.
The error follows from (A.9), the remainder bound 1/8, and one multiplication rounding.
The source evaluates cosine through degree 18 and sine through degree 19. In the jth nonconstant
term, the error in −y2 is reused j times, and there are j further multiplications and j divisions. The
small integer denominators are exact. Its relative error is therefore at most (1+u)3j −1 < 5.5·10−15
for j ≤9. For additive underflow errors, compare with a recurrence using the same multiplicative
rounding factors but zero additive errors. Its terms have magnitude below two, and each recurrence
contracts the previous additive error by a factor less than 1/2: the numerator factor has magnitude
below .7862 and the smallest denominator is two. Errors from that factor, the product, and the
division give the conservative recurrence Ej ≤Ej−1/2 + 4τ, E0 = 0. Thus Ej < 8τ; after both
coordinates’ nine additions their total contribution is below 10−295, including when y2 or a later
57

<!-- Page 58 -->
term underflows. The absolute even-term sum at .786 is below 1.4, its nonconstant part below .4;
the odd-term sum is below 1, its part after y below .2. For the nonconstant even terms the successive
ratio after the first is at most .7862/12, and for the odd terms after y it is at most .7862/20. Their
geometric majorants give the claimed absolute sums without evaluating a transcendental function.
The first omitted cosine and sine terms are below 3.330 · 10−21 and 1.247 · 10−22, respectively; in
particular both tails are below 4 · 10−20.
The term errors contribute less than 2.2 · 10−15 in cosine and 1.1 · 10−15 in sine. Put α =
(1 + u)9 −1 < 1.81 · 10−15 and ρ = (1 + u)27 −1 < 5.5 · 10−15. Including the nine additions
and the tails gives coordinate errors less than .4ρ + 1.4(1 + ρ)α + 4 · 10−20 < 4.74 · 10−15 and
.2ρ + (1 + ρ)α + 4 · 10−20 < 2.92 · 10−15. Their Euclidean combination, the 3 · 10−16 angle error, and
the additive underflow term give complex error below 6 · 10−15, hence below the asserted 2 · 10−14.
The quadrant permutations and sign changes are exact.
For a rational bin midpoint, division by the grid size, or multiplication of b + 1/2 by the stored
reciprocal of that size, has error below 5 · 10−16 cycles. The latter product has ideal magnitude at
most one. Subtraction of a phase of magnitude at most four, or a stored ball phase of magnitude at
most two, brings the total argument error to less than 2 · 10−15 cycles. The Lipschitz constant of e
is 2π, so this additional error fits inside (A.10). Dyadic unitary centers are exact; Stage A treats
the stored seed phases as exact after enlarging the seed ball; buildH treats its stored p as exact and
compares row-edge exponentials with products of ideal unit entries.
All relied-on arguments satisfy the range condition. Seed and dyadic unitary phases are bounded
near [0, 1]; gen checks |pj| ≤4; Candidate checks |Pj| ≤.51 before its exponential; C validates
|pj| ≤4 and checks ball phases of magnitude at most two. The largest C difference has magnitude at
most six. The constants
√
6 and its reciprocal are formed by the indicated square root and division;
2 · 10−15 is an ample absolute error bound for each.
A.3
Seed filtering and seed-ball reuse
Here n = 112 and the stored w approximates 1/n. Midpoint-gap calculations contain only small
integer arithmetic and a few products/subtractions; (A.2) bounds their total error, including the
comparison threshold, by 10−14. Their slack is 10−8. The orientation filter is integral.
For a list of five varying phases, the computed residual c in sumok has component error below
2·10−13. Indeed its five exponential errors, after division by 2π, total less than 4.8·10−14 in complex
modulus, and the divisions, additions, and constant error cost less than 3 · 10−15. The sharper
componentwise bound 1.1 · 10−13 will also be useful. Each test direction is regarded as an exact
stored pair; its norm is less than 1.1. The five column perturbations, the residual perturbation, and
ordinary arithmetic in chk cost together less than 10−11. Its remainder coefficient approximates
5π/(4n2) within 10−15. The actual 10−8 comparison addition therefore preserves every feasible list.
For extend, the stored direction has norm at most 1.01. Let v, a, and r denote its stored
directional residual in grid units, shared coefficient, and support before inflation. Their errors satisfy
|∆v| < 3.3 · 10−11,
|∆a| < 10−13,
|∆r| < 10−12.
(A.11)
For the first bound, multiply the sharpened residual bound by 112 and by a direction of norm at
most 1.01, and include a two-term dot and one multiplication. The other two follow from (A.10),
four absolute support terms, and a two-component norm. If |ds| ≤1/2 is feasible, these estimates
give
|v + ads| ≤r + 3.3 · 10−11 + 1
2 · 10−13 + 10−12 + rounding.
58

<!-- Page 59 -->
The source adds 10−7 to r before dividing by |a|. It skips |a| < 10−6; at an accepted divisor
|a| > .999 · 10−6, allowing literal translation. The midpoint quotient has magnitude below 1.2 · 108
and the radius quotient below 3 · 106: the residual has magnitude below 112, and the support before
division is below three. Their divisions and endpoint additions can move an endpoint by less than
10−7. The extra 10−5 on each endpoint is therefore sufficient. Intersecting these outward intervals
retains the true shared value.
In supdual, all proposed entries are checked by |va| ≤104, with a negated comparison that also
rejects NaN. They are then exact stored test coefficients. The four right-hand side errors against
−nc are below 3 · 10−11 each. The signed term consequently has input error at most
2
4
∑︂
a=1
|va| 3 · 10−11 ≤2.4 · 10−6 < 2.5 · 10−6.
Its absolute term sum is below 107, so its arithmetic error is below 10−7. Each of the nine row-dot
residuals has error below 4 · 10−9: its four input contributions are at most 4 · 104εexp, and its short
dot costs less than 10−10. Each pair norm has error below 10−10 by (A.4). The remainder coefficient
uses 1.251 instead of 1.25, which leaves positive slack after its own rounding. The final absolute
scale is below 2 · 107. Summing these contributions shows that the ideal support expression is at
most the computed proposal plus 10−4. The actual addition is .01. If no usable proposal improves
the initial 1010 bound, that initial bound already exceeds the trivial support.
Integer differences lie in [−111, 111], including those stored in int8_t; all their squared/absolute
sums are exact and small. The comparison radius is
RN2 = fl((fl(.032 · 112))2) −.0001
with the source’s indicated operation ordering. The total possible error before the subtraction is
below 10−12, so this is smaller than the ideal (.032 · 112)2. This reasoning requires the pow(x,2)
calls in covout to be lowered to binary64 multiplication, as checked for the fresh build documented
in Section 7. It is not a claim about an arbitrary library implementation of pow. The other
square-power value T, bucket reach, and integer cuts only select reuse attempts; missing an attempt
does not discard the current bin pair. A newly inserted midpoint needs radius only 1.5/112 < .032.
Finally, the nine division-rounded seed phases differ from their rational midpoints in norm by less
than 10−14, which is absorbed when the A seed radius is increased to .0320001.
A.4
Frames, comparison blocks, and A exclusion tests
All ideal quantities in this subsection use exact unit exponentials at the specified centers, and the
same coordinate indices selected by the code. We never need the selected coordinate to maximize
the ideal projection score.
For frame, the four-term sum S has error below 2.5 · 10−13; its squared modulus has error below
2.2 · 10−12 by (A.7), and its modulus below 2.6 · 10−13 by (A.4). If the stored m =
√︁
4 −|S| passes
m > 1.25, the ideal m > 1.24. Using |√a −
√
b| = |a −b|/(√a +
√
b) at these lower bounds gives
errors below 3 · 10−13 in m and top =
√︁
4 + |S|. In particular 16 −|S|2 > 6.1; its error is below
2.3 · 10−12, so its reciprocal has error below 7 · 10−14. The two pseudoinverse numerators have
modulus at most eight and error below 5.1 · 10−13. For example the row-times-S product contributes
at most the row error times |S|, plus the S error, plus (A.6). Division/scaling then gives
|∆Gij| < 10−12,
|Gideal
ij
| < .81,
(A.12)
the second inequality following from the lower singular bound.
59

<!-- Page 60 -->
The first constant basis column is exact. The next column has numerator error below 1.3 · 10−13
and denominator
√︁
4 −|S|2/4 > 1.5 with error below 2 · 10−13. Its ideal entries have modulus at
most one, so the quotient error is below 4 · 10−13. For each of the remaining two columns, use the
actual selected coordinate projection q. In the first such projection the earlier two products give
entry error below 9 · 10−13, and its norm error is below 2 · 10−12. The accepted computed norm is
greater than .449999, so the ideal projection is nonzero and normalization gives entry error below
7·10−12. In the last projection the extra column-product error gives entry error below 1.6·10−11 and
norm error below 3.5 · 10−11. The same denominator check gives entry error below 1.2 · 10−10. This
argument inductively constructs the ideal orthonormal complements with the selected coordinates.
The two-product kernel projector has entry error below 3 · 10−10; multiplying two complement
entries and
√
6 gives a W entry error below 8 · 10−10.
The following table records the rest of the propagation, with the source array names. Its errors
include ordinary operation rounding.
Quantity
Absolute error per entry
Ideal scale used
base
10−11
two factors of modulus at most 2 times G
fixed
2 · 10−9
projector times a factor at most 1.62
bm, cm
2 · 10−12
unit entry times G
uc.U, angular
derivatives
2 · 10−13
products of unit phases/trig entries
K, D
4 · 10−9
four W products and base
mag
4 · 10−8
|D| < 4.6
√mag
5 · 10−9
norm Lipschitz
jac
10−8
ideal modulus at most 6
flat real J
10−7
dot of D and jac
flat c
5 · 10−8
(|D|2 −1)/2
pre-equation c
4 · 10−13
short unit-exponential sums
pre-equation coefficients
6 · 10−14
unit exponentials
To verify the larger entries, each base factor 1 + cia has error below 1.3 · 10−13; its multiplication by
G and the two-term sum give the listed base bound. The larger fixed term uses the projector error
times a factor at most 1.62, plus a G/unit combination with error below 3 · 10−12, leaving room
inside 2 · 10−9. Four W products cost less than 4(8 · 10−10) plus the unitary and base errors, below
4 · 10−9. The ideal K entry is at most
√
6, and the block operator estimate of Section 3 gives
∥D∥≤max{
√
6, ∥C0∥A0/mB} < 4.6.
Each seed derivative has modulus at most 1.62 + .81 · 4.6 < 6; the individual angular derivatives
before the complement/
√
6 factors have operator norm at most one. Fixed error, moving-block
error times .81, and coefficient error times 4.6 fit inside 10−8. The flat dot error is then less than
6(4 · 10−9) + 4.6(10−8) plus a short-dot rounding error, below 10−7. Finally, each ||Dj| −1| ≤3.6;
the 16 squared deviations have total error below 10−6. The direct A flat-norm test adds 10−5 to its
threshold.
The bounds returned by get.
The stored lower singular bounds subtract 10−8 and remain
greater than 1.239. The A bound adds 10−7, and L is recomputed with the inflated top and A
bounds before adding another 10−7. The seed and angular radii have their explicit 10−9 and 10−10
additions. They satisfy
Rs < .203,
h < .197,
A < 2.001,
L < 6.
60

<!-- Page 61 -->
With Amax = min(2, A + Rs + 10−8) the relevant field scales are
q < .32,
off < .74,
pol < .068,
uget < 1.26,
z < 1.5,
E < 1.
(A.13)
For example q ≤.2032(1 + 10/1.2392) + 10−7 < .32, off ≤.203(
√
6 + 2)/1.239 + 10−7 < .74, and
pol ≤.32/(
√
6 + √6 −.32) + 10−7 < .068. Then uget = 6h + pol + 10−9 and the two-dimensional
norm give the z bound. Substitution of the same bounds in
E3 = 1
2
√
252 h2 + pol,
Ephase = L + A + 1
2m
R2
s,
eoff = Ephase + zRs/m
before their additions gives E = ∥(eoff, E3)∥< 1. All displayed inequalities leave room for the
literal/operation errors.
Each field is evaluated from the then-current stored upper/lower inputs, which are treated as
exact in this local step. The scalar formulas contain fewer than twenty nonconstant elementary
operations, positive sums/products, divisions by at least 1.239, or by
√
6 + √6 −q > 4, and square
roots with arguments at least one except for norms. In 6 −q the relative amplification is less than
6/5; norms use (A.4). Applying (A.2) with these bounds gives error below 10−12 for each field
before its explicit 10−9, 10−8, or 10−7 addition. The single multiplication error in R2
s is included.
Positive substitution therefore preserves the upper bounds. In particular the invalid-q branch cannot
occur after a successful setup at the specified seed radius.
Directional A exclusion.
trial::certificate rejects a nonfinite direction, then requires its
maximum magnitude to lie between 10−100 and 10100. Division by that maximum produces an exact
stored direction with |yi| ≤1. Its computed constant pairing has error below 9 · 10−7 and each of
its 13 derivative pairings has error below 1.7 · 10−6: there are 16 flat rows, four pre-equation rows,
and short dots with ideal J magnitudes at most 28. Hence the seed and angular linear supports can
together be low by less than
(.203
√
9 + .197 · 4)1.7 · 10−6 < 2.38 · 10−6 < 3 · 10−6.
The norm
√
sd approximates ∥D ◦yD∥within 2 · 10−8, by the positive square bound and the 16
D-entry errors. All other positive products/norms and their addition cost less than 10−9 at these
scales. Thus the actual .0001 margin exceeds the whole possible comparison error. A failed or
skipped proposal does not reject the cell.
A.5
Root certificates and normal-displacement constants
This subsection verifies the numerical premises of the Root inequalities in Section 4. It concerns
only successful patch calls. The stored center P is exact for these calculations; gen rejects |Pj| > 4
or a nonfinite phase. Each ideal row-edge product is a product of unit exponentials, so its computed
error is below 2εexp + 10−15(1 +εexp)2 < 1.3 · 10−13. The six-term edge sum has error below 8· 10−13.
Across the 15 complex edges, division by 2π gives vector error less than
√
15 8 · 10−13
2π
< 5 · 10−13.
The squared-modulus, scaling, sum, and final root add less than 10−13 at the bounded unit-sum
scale. Thus
√
val approximates ∥F(P)∥within 10−12. The accepted value satisfies val < 10−18,
and the stored froot =
√
val + 10−9 is an upper bound.
61

<!-- Page 62 -->
The stored inverse-like matrix M.
Regard every accepted hvec, lvec, and T entry as an
exact stored number. Their absolute values are checked to be at most two. There are at most
25 good columns. If HV , LV denote these stored factor arrays, the accumulated M differs from
HV L∗
V by less than 6 · 10−13 per entry: a 25-term dot has absolute product sum at most 100, giving
γ25100 < 5.5 · 10−13. There are 36 · 30 entries, so the Frobenius difference is below 2.1 · 10−11.
The Gram dots for HV and LV have lengths 36 or 30 and absolute product sums at most 144.
Their errors are below 1.2 · 10−12. After absolute values and at most 25 additions, each Gram row
sum has error below 10−10: the input error contributes at most 3 · 10−11 and addition error at the
3600 row scale is less than 2 · 10−11. Consequently the code’s ah + 10−8 and al + 10−8 bound the
largest eigenvalues of the exact stored-factor Grams. The product and square root forming
mnorm =
√︂
(ah + 10−8)(al + 10−8) + 10−8
(A.14)
have error below 5·10−12, even before the acceptance check mnorm < 2: the root scale is at most 3601,
and only a few positive operations occur. The final 10−8 also covers the 2.1 · 10−11 factor-product
perturbation. Hence
∥Mstored∥≤mnorm < 2.
The code’s n0 = mnorm froot + 10−9 is upward, and so is the first remainder coefficient C =
ˆ︁π
√
8 mnorm + 10−7.
Optional tensor improvement.
For the exact stored M, let A∗be the 30-by-30 row Gram of
the tensor map S in Section 4. Its (a, b) entry is an M-column dot product times
(ei −ej) · (ei′ −ej′),
with the edge sign repeated for the two real edge parts. The sign factor is an integer of magnitude
at most two. A length-36 dot with products bounded by four therefore has error below 3 · 10−12
after that multiplication. Since ∥M∥< 2, the ideal Gram entries have magnitude at most eight.
The Jacobi output U is used only if all its stored entries have absolute value at most two. For
that exact stored U, the residual Gram U∗U −I has computed entry error below 10−12, since its
dots have length 30 and absolute sum at most 121 including the identity term. Its 900 entry errors
have Euclidean total at most 3 · 10−11. The residual Frobenius norm is at most 3631 at these loose
entry bounds; its accumulation/root error is below 8 · 10−10. Thus
beta = fl(∥U∗U −I∥F ) + 10−8
is an upper bound for the operator defect.
The computed product X differs from A∗U by less than 2 · 10−10 per entry: input perturbation
contributes at most 30·2·3·10−12, and its dot has absolute product sum at most 481. Exact product
entries are at most 480. The further product U∗X differs from U∗A∗U by less than 1.3 · 10−8 per
entry: at most 30 · 2 · 2 · 10−10 comes from X, and the length-30 dot contributes less than 2 · 10−10.
Each absolute row sum therefore has error below 10−6, including addition rounding at row scale
below 900000.
If beta < .1, the exact stored U is invertible and ∥U−1∥2 ≤(1 −beta)−1. The exact matrix
U∗A∗U is symmetric. The inflated computed absolute-row bound row + .0002 therefore gives
∥A∗∥≤row + .0002
1 −beta .
62

<!-- Page 63 -->
The update
C ←min
⎧
⎨
⎩C, ˆ︁π
√︄
6(row + .0002)
1 −beta
+ .00001
⎫
⎬
⎭
(A.15)
is consequently safe. The denominator exceeds .9; at the displayed row scale the scalar evaluation
error is below 10−8, smaller than its final .00001. No eigensolver accuracy has been assumed.
The horizontal-projector identity.
An entry of the exact double-centering projector is the
product of the two appropriate centering-matrix entries. The computed PI differs by less than 10−15
per entry. In the matrix LP , each row has only 12 nonzero entries, with error below 1.3 · 10−13 from
the edge products. Forming LP gives error below 5 · 10−12 per entry against LP Π; the ideal entry
magnitude is at most 8.4. In the residual
Π −TT ∗−MLP Π
each computed entry then has error below 10−9. The propagated LP error is at most 30·2·5·10−12 =
3 · 10−10; the remaining PI, T-product, and short accumulation errors fit in the remainder of the
budget, with absolute sum below 560. The 1296 entry errors have Frobenius total below 3.6 · 10−8.
Norm accumulation is below 10−8 even with residual norm 20161. Thus the actual 2 · 10−6 addition
in id suffices.
For T ∗T −I, length-36 dots have errors below 1.2 · 10−12. With k ≤10, their aggregate and
norm error is below 10−10. Projecting a stored T column by the row/column mean formula has
component error below 10−13: its row, column, and grand sums have lengths 6, 6, and 36 and entries
bounded by two. The subtraction and Frobenius calculation of (I −Π)T have error below 10−11.
The 10−8 additions in ort and hor cover these. We have therefore established, on every successful
Root path,
∥F(P)∥≤froot,
∥M∥≤mnorm,
mnormfroot ≤n0,
∥Π −TT ∗−MLP Π∥≤id,
∥T ∗T −I∥≤ort,
∥(I −Π)T∥≤hor.
(A.16)
The acceptance thresholds are id < 10−4, ort, hor < 10−5, C < 20, and mnorm < 2. In particular
∥T∥≤
√
1 + ort < 1.00001.
(A.17)
Signed permutation transport of stored P and T is exact before dephasing. The transported
inequalities of Section 4 therefore use the same constants.
A.6
Integer lifts, dephasing, and sphere distances
For |pj| ≤4, the three operations in unwrapped dephasing pij −pi0 −p0j + p00 have entry error
below 8 · 10−15; their intermediate magnitudes are at most 8, 12, and 16. Subtracting the integer
selected by nearbyint gives error below 10−14 against the exact dephase minus that same integer. A
wrapped difference of two such arrays has error below 3 · 10−14 per entry against the ideal difference
with the combined selected integers. The one-sided Candidate version, whose other array is already
a stored dephased phase, has the same bound. These comparisons do not assume identical rounding
choices for an independently formed ideal phase.
For a stored wrapped array, |zj| ≤1/2. Its row and column sums have error below 4 · 10−15,
and its length-36 grand sum below 1.4 · 10−13. Dividing by 6 or 36 and combining the means
gives projection-operation error below 10−14 per component. Projection contracts the prior input
63

<!-- Page 64 -->
error.
Consequently the computed projected difference has Frobenius error below 10−11.
All
distance-square and norm errors at the successful cutoffs below are negligible compared with 10−7.
Thus Atlas::find’s returned √s + 10−7 is an upper distance for the selected ideal projected lift.
A merge uses radius r + distance + 10−8 and checks a cap with 2 · 10−8 slack. Its sum-rounding error
is below 10−14. The same arithmetic applies to assign and to the local sphere-radius additions.
Searching only some buckets or transforms may miss a merge; it cannot certify a merge that fails
these tests.
A.7
Candidate conversion and ellipsoidal coverage
The coverage estimates here are needed only after successful Candidate preparation, at final unitary-
grid levels Nu ≥64. Let mj = |Dj| denote an ideal comparison-block magnitude. The stored
magnitude test √magj > .15 implies mj > .14999998. Normalizing D by its computed magnitude
has unit-direction error below
2 · 4 · 10−9
.14999998 + norm/division rounding < 5.5 · 10−8.
Candidate additionally checks a computed chord smaller than 10−7 between this normalized value
and the exponential of its proposed phase. With (A.10), the true unit chord error is less than
1.56 · 10−7. If a circular phase distance in cycles is v ∈[0, 1/2], its chord is 2 sin(πv) ≥4v. Across
16 entries the phase-center correction therefore has norm below 1.56 · 10−7, and in particular below
the 2 · 10−6 allowance used in Section 4. The nine seed entries use exact stored seed centers and an
exact integer subtraction.
For the D-position coefficients X, the normalized-direction error times the Jacobian bound six,
plus the 10−8 Jacobian error and short-dot rounding, is below 10−6 per entry. The other used X
entries are exact. The mi subtraction of 10−6 therefore gives a positive magnitude lower bound
greater than .148, and invmagj = 1/( ˆ︁mj −10−6) + 10−9 is an upper bound for 1/mj, below 6.8.
The flat-sum error is below 10−6, so the 10−5 addition in slack, followed by its additional 10−10,
gives the required nonnegative weighted chord-square upper bound. In the passed branch q < 3.8
and 1 −q/4 > .049. The arithmetic in dividing slack by mi has error below 10−12: slack< 4.1
and the denominator is above .148. The ratio (1 −q/4)−1/2 has error below 10−12 before its 10−7
addition; the denominator lower bound bounds the derivative, and q/4 is a binary scaling. The
remaining positive products/roots, and the division by (2π)2 in d2, each have error below 10−12
before their 10−8 additions. In particular the stored quantities are upper bounds with
arc < 8.8,
weighted < 10,
invmagj < 6.8.
(A.18)
The direct distance bound.
If nd≤.1452, the ideal horizontal difference ∆has norm below
.146. Its computed squared norm has error below 10−10 by Section A.6. Each pairing of ∆with an
X column has error below 7 · 10−7: the D-part column error has norm at most 4 · 10−6, the ideal
column norm is below 25, and
.146 · 4 · 10−6 + 25 · 10−11 + dot rounding < 7 · 10−7.
At Rs < .203 and h < .05, the two linear support terms have combined error below 10−6. The
D-subnorm error is below 2 · 10−11 and its infinity-norm error below 10−11; the latter remains
harmless even after multiplication by 8.83/6. For the alternative support, the weighted norm
on exact stored positive invmag has component perturbation at most
√
6.8 10−11, plus positive
64

<!-- Page 65 -->
square/norm rounding. The weights themselves are upper bounds. Thus either support can be low
by less than 2 · 10−6, and their minimum has the same property.
The code adds .0001 to that minimum before division by π. This covers the support error, the
10−10 squared-distance error, the error in division by π, and the remaining positive additions in
the square-root argument. The final .00001 covers the center correction 2 · 10−6 and square-root
rounding. Consequently s0 is a valid upper bound for the true aligned solution distance.
Tangent offsets and external errors.
The computed off approximates 2πT ∗∆within 10−9 in
norm, by (A.17), the projected difference error, and short-dot rounding. The error in the whole
X array is at most
√
208 10−6 in Frobenius norm; there are 13 columns and 16 affected positions.
Multiplication by T ∗and the less than 2 · 10−13 rounding of each dot give
∥AB −T ∗Xideal∥< 1.5 · 10−5.
(A.19)
The parameter-vector norm is below
√︁
.2032 + 4(π/64)2 < .226, so substitution of stored AB costs
less than 3.4 · 10−6 radians. Formation of the corner offsets adds less than 10−11, using coefficients
of magnitude below 25. The same bound applies to convex combinations of these corners.
Using raw rather than projected angular displacement costs at most
hor
√︂
R2s + arc2 < 8.81 · 10−5
radians,
and the center correction costs at most 2π√1 + ort 2 · 10−6 < 1.27 · 10−5 radians. The row-subnorm
factor multiplying the sine remainder has downward arithmetic error below 10−10 even after its
arc3/6 factor, by positive square/norm propagation. Adding these errors and (A.19)’s effect gives
less than .00012 radians in either appropriate tangent bound, excluding the covariance/ell error
treated next. The code adds .00015 radians and then further cycle-unit slack of .00002.
Covariance domination.
For the first covariance, compare the exact stored symmetric G with
the mathematical covariance using the stored AB, Rs, and E, and rational β = .45. Each nine-term
AB outer-product dot has absolute sum at most 9 · 252 = 5625 and error below 1.3 · 10−11. Its
multiplier 1.45R2
s is below .06. The D2 dots have 16 products, bounded even by four each. Including
coefficient translation, products, sums, and the intended diagonal addition gives total entry error
below 10−11.
For the second covariance, use stored weighted and invmag, with rational β = .8.
Each
Dweighted dot has absolute sum less than 16(1.00001)2 · 6.8 < 110. Its two-product-per-term
accumulation has error below 5 · 10−13 by (A.3) with one extra factor. The multiplying coefficient is
below 225. Coefficient translation and the subsequent arithmetic, even at absolute intermediate
scale 26000, give total entry error below 10−9. Both G arrays are explicitly stored symmetrically.
The added 10−7I dominates k times either entry-error bound for k ≤10. Hence the exact stored G
is positive semidefinite and dominates the required covariance in each case. This conclusion does
not depend on numerically observed positive eigenvalues.
A.8
The spectral and inverse-quadratic-form bounds
Lemma A.3 (The stored spectral upper bound). For an exact stored symmetric k-by-k matrix G
with k ≤10 and |Gij| ≤10, spectralUpper returns an upper bound for ∥G∥.
Proof. An absolute row sum has error below 3 · 10−13 by (A.3) or direct positive-sum propagation.
The code adds 10−10 to their maximum. For its other bound, put m = maxij |Gij| and A = ∥G2∥F .
65

<!-- Page 66 -->
Each computed G-squared dot has error below 3·10−14m2 +10−297: it has ten products and absolute
sum at most 10m2. Symmetry implies A ≥m2, because one diagonal sum of squares contains a
term m2. The 100 dot errors and the norm evaluation therefore give
| fl(
√
fro4) −A| < 4 · 10−13A + 10−139.
This remains valid when individual off-diagonal dots cancel or underflow. Taking the next square
root, by the inequality used in Lemma A.1, costs less than 4 · 10−13√
A + 10−69 before its own tiny
rounding. Since
√
A ≤100, the total possible downward error is less than 10−10. The code adds
2 · 10−7. The exact fourth-norm quantity
√︁
∥G2∥F bounds ∥G∥. Both returned candidates are upper
bounds, so their minimum is also an upper bound. In particular its value gu is nonnegative and at
most 100.1.
The ell guard checks symmetry and |Gij| ≤10, and checks each offset component to have
magnitude at most ten. Its invalid return value 100 cannot certify a cell: after conversion to cycles
it exceeds 10, so the associated bootstrap path returns its nonsuccess sentinel. A different valid
bound may still succeed. For valid data the initial triangle bound is √mx + √gu + 10−8. Here mx is
the maximum squared offset norm. Its norm error is below 10−13 and the triangle bound is upward
and smaller than 43.
For each proposed resolvent parameter, interpret stored gam = γ as exact. The proposal formula
and the input scales give 0 < γ < 418. Since gu is an upper spectral bound,
gap = fl(γ −gu −10−9) ≤γ −λmax(G).
(A.20)
The two subtraction errors are below 2 · 10−13, absorbed by 10−9. Only a stored gap of at least
10−6 is used. Allowing literal translation still gives a gap above .999 · 10−6 for scale estimates.
For one offset vector U, the trial solve is used only if each stored |zi| < 108. Let sz = max(1, ∥z∥∞).
Its exact residual is r = U −γz + Gz. The following local bounds hold:
Computed quantity
Error against exact stored-input expres-
sion
Scale
each residual component
2 · 10−12sz
absolute sum ≤528sz
residual norm
2 · 10−11sz
norm ≤
√
10 528sz
U–z dot
3 · 10−13sz
absolute sum ≤100sz
U norm
10−13
norm ≤
√
1000
For example the component bound follows from at most twelve terms and the scale 528 using (A.3);
its aggregate contributes at most
√
10 2 · 10−12sz to the norm, and (A.4) adds less than 5 · 10−12sz.
The dot and U-norm bounds are the same lemmas at lengths ten.
The exact inverse quadratic form satisfies
U∗(γI −G)−1U ≤U∗z +
∥U∥∥r∥
γ −λmax(G).
(A.21)
Indeed (γI −G)−1U = z + (γI −G)−1r. The code forms the right-hand-side upper using
(︁dotv + 10−10sz
)︁+ (√un + 10−10)(√res + 10−10sz)
gap
,
(A.22)
with the shown binary64 operations. The rounded dot part exceeds U∗z by at least 9 · 10−11sz
and has magnitude at most 101sz. The first rounded norm factor is at least (1 + 2 · 10−12)∥U∥,
because ∥U∥≤
√
1000; the second is at least ∥r∥. Together with (A.20), product/division rounding
66

<!-- Page 67 -->
therefore leaves a quotient B such that the required exact quotient in (A.21) is at most (1−10−12)B.
This quotient is finite and below 6 · 1018 by the displayed norm scales and the gap lower bound.
The final addition’s possible error is at most u(101sz + B) + τ, which is smaller than the surplus
9 · 10−11sz + 10−12B. Thus (A.22) is an upper bound even when its dot part is negative and
cancellation occurs.
Taking the maximum with zero and over the offsets gives high. The ellipsoid formula of Section 4
then uses
√︁
γ(1 + high) + 10−6. There is no overflow at the stated scales. If this candidate can
lower the existing bound below 43, its exact unrounded root is less than 44; its scalar downward
error is then below 10−12, covered by 10−6. A candidate that cannot improve the existing upper
need not have a tighter absolute estimate. The routine adds another 10−6 at return. Cholesky
accuracy has not entered this argument; it merely proposes the checked stored z.
Bootstrap and saved radii.
Together with Section A.7, this establishes the tangent upper
whenever its bootstrap path is usable. The bootstrap guard requires 0 ≤init < 3, 0 ≤t < 10,
and C < 20, with previously certified nonnegative Root constants. It first adds .00002 to t and
10−6 to the distance upper. At a current upper s ≤3.00001, the normal polynomial n0 + ids + Cs2
is below 181. Its positive-operation error, the tangent-factor error, and the two-component norm
error total less than 10−12; there are only a few products/sums, and (A.4) applies at norm scale
181. The update’s 10−8 addition is sufficient. Accepting an improvement therefore preserves the
upper inductively, and stopping keeps the preceding valid upper. This is a finite sequence of up to
30 upper-bound improvements, not a convergence assertion. The subsequent positive additions in
saved sphere radii preserve the same inequalities.
A.9
Refinement relations, tangent grids, and radius updates
The B inputs are genuine earlier Root certificates. In addition, validate enforces 0 ≤R ≤.126,
0 ≤C < 20, 0 ≤n0, froot < 10−6, 0 ≤id < 10−4, 0 ≤ort, hor < 10−5, 0 ≤mnorm < 2,
0 ≤k ≤10, and |pj| ≤4. The stored T entries pass the range check |Tja| ≤1.01; their stronger
operator bound is (A.17), supplied by the genuine Root certificate.
The relation initialization.
On a passed raw-difference/cut path, Section A.6 gives a projected-
difference error below 10−11 in norm, and the computed cutoff implies ∥dq∥< .251 for the ideal
chosen lift. More precisely, cut is at most the stored .249. The passed norm check, with its 1e-6
allowance, therefore gives ˆ︃
∥dq∥< .249002, including literal and operation errors. Each computed
ηq,a = T ∗
a dq has error below 1.1 · 10−11: multiply the projection error by the norm-< 1.00001 T
column and include a length-36 dot. For nq = ∥(I −TT ∗)dq∥, combine the dq error with
∥T∥
√
10 1.1 · 10−11
and the short entrywise products and final norm. The result is below 5 · 10−11. The actual 10−8
addition to nq is sufficient.
Writing o = ortP , the ideal quantities in Section 5 are bounded by the stored fields
total = R + ˆ︃
∥dq∥+ 10−8,
nu0 = n0P + idP R + CP R2 + nq + 10−8,
lam = idP + CP total + 10−8,
e = mnormP frootQ + 10−7.
67

<!-- Page 68 -->
Their ordinary positive-operation errors are below 10−13, and their input errors have already been
covered. The following loose scales hold on every passing path:
total < .377,
nu0 < .58,
lam < 7.55,
e < 2.2 · 10−6.
(A.23)
For the second bound, use ∥I −TT ∗∥≤1 + o and ∥dq∥< .251; the parent normal polynomial at
R ≤.126 is below .318. For the first, the sharper stored-norm bound above gives
total < .126 + .249002 + 10−8 + 10−12 < .375003 < .377,
where 10−12 covers literal translation and the two additions. The remaining inequalities follow from
these range bounds.
For the cross-normal factor σ, the code first projects each child T column, giving S, and then
forms W = (I −TT ∗)S. A projected component has error below 10−13. Its dot with a parent column
has error below 7 · 10−13 against the exact projected dot: the projection error has norm below
6 · 10−13, and the remaining dot rounding is small. At most ten such terms in W give component
error below 10−11. Exact W column norms are below 1.01, since both projection and the checked T
operators are bounded. Thus the W-column Gram has entry errors below 2 · 10−10: two column
perturbations each of norm at most 6 · 10−11, times 1.01, plus a length-36 dot suffice. The spectral
perturbation is below 2 · 10−9. The Gram is explicitly stored symmetrically and passes |Gij| ≤2, so
Lemma A.3 applies. The returned
sig =
√︂
spectralUpper(G) + 10−7 + 10−8
is an upper bound. The inner addition exceeds the Gram perturbation and any final scalar addition
rounding; the outer one exceeds the square-root rounding. Its value is below 4.6, already from the
absolute-row bound. For zero child tangent columns, σ = 0 is exact.
The upper-bound iteration and the rho search.
Interpret a passed input t as an exact stored
upper bound on the desired tangent distance, or as a threshold for the entire interval of distances
below it. The guard is 0 ≤t ≤2. The initial increase of t by 2 · 10−8 and the 10−9 addition in
z = √1 + o t + 10−9 ensure the parent tangent upper. Both initial distance choices, total plus 10−8
and hp(z, nu0) + 10−8, are valid. With oc = ortQ, each iteration forms upper bounds corresponding
to
v = min{nu0, (1 + o)d, lam d + e} + 10−8,
ep = (1 + o)
√︂
(1 + o)(1 + oc) t + sig v + 10−8,
d1 = hp(z, v) + 10−8,
d2 = hp
(︁√1 + oc ep, n0Q + idQd + CQd2)︁+ 10−8.
Here v is a computed upper for the true normal distance. The distance update takes the minimum
of the last two bounds only if it improves the previous upper. Throughout, the stored current
distance is below .378, the normal upper below .39, ep < 3.9, and the child normal polynomial below
2.9. The (1 + o)d choice alone supplies the normal scale. At these scales each positive product/sum,
factor, and two-component norm has total local downward error below 10−13, including the child
polynomial’s error before its use in the norm. This follows from fewer than twenty elementary
operations per field, the displayed magnitudes, and (A.4); no small norm appears in a denominator.
Thus every 10−8 addition, and the 10−9 in z, preserves the upper. The final 10−8 addition also does
so.
68

<!-- Page 69 -->
If the rho search returns ρ > 10−7, a positive lower-endpoint update must have occurred. Its
final stored lo came from an actual trial with eval(lo) < target −2 · 10−7. Every actual tangent
distance at most this lo is covered by that upper computation. The returned ρ = max(0, lo −10−8)
is at most lo; subtraction rounding at these scales is far smaller than 10−8. This argument requires
no monotonicity of rounded evaluations and no assertion that bisection finds a maximal valid
threshold. For child-radius growth, eval is directly recomputed at the assigned tangent-distance
upper, inflated, and checked against the target.
The base grid and the outside test.
Use the stored positive width wB as an exact grid
parameter. The allowed range is 10−4 ≤wB ≤.05. The stored grid radius E = √1 + ortP R + 10−7
exceeds the true tangent radius by more than .999 · 10−7. For L = ⌈E/wB + .500001⌉, the quotient
scale is at most 1261 and its error is below 10−12. The .000001 excess over the half-cell term is much
larger, so the integer base range covers [−E, E] in every coordinate. In particular L ≤1262. Exact
base centers have magnitude below .203 per coordinate. Their computed products have error below
10−16. Halving a stored width is exact here; after at most six subdivision levels, each computed
center differs from the intended exact dyadic child center by less than 10−15 per coordinate.
For a box center c and halfwidth h, its true minimum coordinate distance from zero is (|ca|−h)+.
The code instead forms (|ˆ︁ca| −h −10−8)+, whose exact value is no larger than the true one after
all center and elementary-operation errors. If a box intersects the true tangent ball of radius E0,
the exact sum of these squared lower distances is at most E2
0. The square-sum rounding is below
4 · 10−17 at E0 ≤.127, while
E2 −E2
0 ≥2E0(.999 · 10−7) + (.999 · 10−7)2 > 9.9 · 10−15.
This also handles E0 = 0. Rounding of E2 is smaller still. Consequently outside cannot reject an
intersecting box.
Farthest corners and marking.
The corner-distance norm before its final margin has error
below 5 · 10−11 against the exact box and exact ηq: use the ηq component errors, center errors, and
(A.4). Its 10−8 addition is sufficient. For markRec, each coordinate radius
|ˆ︁ca −ˆ︁ηq,a| + wB/2 + 10−8
already exceeds the true farthest coordinate distance. The accumulated square sum s, followed by
√s + 2 · 10−8, therefore bounds the true farthest tangent distance, including its norm-rounding error.
For k > 0, the final accumulated s has also passed comparison with (ρ −5 · 10−8)2 and ρ ≥5 · 10−8.
At ρ < .13, square/comparison/root rounding costs less than 10−14 in distance; hence
√s + 2 · 10−8 ≤ρ −3 · 10−8 + 10−14 < ρ.
For k = 0, the marked distance is 2 · 10−8, which is below the required positive rho threshold. Thus
a marked box is wholly covered, and the child-radius update receives a valid tangent upper within
rho. Heuristic integer ranges can miss marks but cannot mark a box without this whole-box test.
Split-box use of the separate corner test has an additional 10−8 comparison slack, and a direct
successful snap assignment uses its own inflated eval return and target comparison. The triangle
merges following assignment were certified in Section A.6.
69

<!-- Page 70 -->
A.10
Single-vector filters and vector-ball construction
The C stage validates its Root and 0 ≤r ≤.03. At every bin resolution M ≥6, the halfwidth,
Euclidean bin radius X, one-norm bound, and infinity-norm bound are formed as
a = .5/M + 10−12,
X =
√︂
5 −1/6 a + 10−12,
x1 = 5a + 10−12,
x∞= 1.5a + 10−12.
Their operations have error below 10−14, and their 10−12 additions are upward. They satisfy
X < .19, x1 < .42, and x∞< .126. The stored tangent and normal bounds
rt =
√
1 + ort r + 10−9,
rn = n0 + idr + Cr2 + 10−9
are upper bounds, with rt < .030001 and rn < .019.
The square-root/product and positive-
polynomial errors are below 10−13. The constant K = 1.00001, even allowing its literal translation
error, exceeds the needed operator bound: the Root residual gives
∥e(P)/
√
6∥≤
√︂
1 + (2π
√
2/6) 10−6 < 1.00000075 < K.
For bin or ball centers, put, as in Section 6,
qji = e(uj −Pji)/
√
6,
Si =
∑︂
j
qji,
ci = (|Si|2 −1)/(4π).
Let Jij = −ℑ(Siqji) and Dre
ij = ℜ(Siqji). The following errors are uniform for the called arrays:
Quantity
Entry error
Ideal magnitude bound
q
10−13
1/
√
6
S
7 · 10−13
√
6
|S|2
4 · 10−12
6
|S|
10−12
√
6
c, J, Dre
10−12
J and Dre at most 1
B
7 · 10−12
at most
√
6 1.00001
Indeed the scaled exponential error is actually less than 2.5 · 10−14 before the loose 10−13 allowance.
Six terms and addition rounding give the S bound. Equation (A.7) gives less than 2
√
6(7 · 10−13)
plus tiny arithmetic, below 4 · 10−12. Norm Lipschitz gives the magnitude bound. The companion
products cost at most (7 · 10−13)/
√
6 +
√
6 10−13 plus product rounding, below 10−12. Finally
Bia = ∑︁
j JijTji,a, where Tji,a is the entry at phase position (j, i) in tangent column a, has six terms,
each T entry bounded by 1.00001, so its input and short-dot errors are below 7 · 10−12.
Direct bin filters.
The scalar magnitude-change bound 2π(x1/
√
6+r) and its squared thresholds
have arithmetic error below 10−10 at the displayed scales. The same holds for the aggregate norm
threshold and the accumulated distance of (|Si| −1)i; the six magnitude errors, multiplied by
bounded factors in their squares, are below 10−10 in total. The lower scalar test is used only when
the computed magnitude-change bound is below one. If the required ideal bound crosses one solely
because of rounding, the tested lower square is of order at most (10−10)2, and the code subtracts
2 · 10−7 from it. Otherwise the squared lower threshold can be propagated on the correct side of one
with the same 10−10 allowance. Thus this conditional lower test is safe also at the crossing.
70

<!-- Page 71 -->
The scalar linear-support sums use at most five absolute J coefficients and a six-component J
norm. Their input errors, the two alternative Taylor remainders, and the error in the maximum S
magnitude give total possible underestimation below 10−9. For example their linear input effects
are at most 5 · 10−12a +
√
6 10−12r; the remainder factors use only X < .19, x∞< .126, r ≤.03, and
|Si| ≤
√
6, and hence multiply the S/J perturbations by bounded factors below ten. The remaining
positive scalar arithmetic is below 10−10. All these direct exclusions use a 2 · 10−7 comparison
margin.
The directional single-vector support.
The heuristic solve is accepted only with finite coor-
dinates and a maximum magnitude between 10−100 and 10100. After division by that maximum,
regard the resulting stored |yi| ≤1 as the exact test direction. Define the exact stored-coefficient
expressions
ay =
∑︂
i
yici,
ha =
∑︂
i
yiBia,
zj =
∑︂
i
yiJij,
˜︁zj =
∑︂
i
yiDre
ij,
NJ =
∑︂
i,j
y2
i J2
ij,
NS =
∑︂
i
y2
i |Si|2,
MS = max
i
y2
i |Si|2,
my = max
i
|yi|,
Mz = max
j
(z2
j + ˜︁z2
j ).
The support compared with |ay| is the stored evaluation of
a
∑︂
j>0
|zj| + rt∥h∥+ rn
√︁
NJ
+ π
[︄
my(KX + r)2 + min{
√︁
Mz X, K
√︁
NS x∞}X + 2
√NS
√
6 Xr +
√MS
√
6 r2
]︄
.
(A.24)
This is the necessary support bound from Section 6. Its coefficient errors against ideal arrays satisfy
|∆ay| < 7 · 10−12,
|∆zj|, |∆˜︁zj| < 7 · 10−12,
|∆ha| < 4.3 · 10−11.
The first two use six input errors and a short dot. The last uses six B errors and the same dot
estimate.
The square roots in (A.24) are norms, so they are stable also near zero. For example √NJ is
the norm of the 36 components yiJij; their perturbation norm is at most 6 · 10−12 before arithmetic,
below 10−11 overall. Similarly √NS is the norm of the complex components yiSi, and √MS their
maximum modulus; their errors are below 10−11. Finally √Mz is the maximum norm of the
two-component pairs (zj, ˜︁zj). Each such norm changes by at most
√
2 7 · 10−12 < 1.1 · 10−11. A
maximum and a minimum of a fixed collection of approximate scalar values have error at most the
largest of their component errors; no agreement of the selected index is needed.
For completeness, the linear h effect in (A.24) is below .030001
√
10(4.3 · 10−11) < 4.1 · 10−12; the
z effect is below 5a(7·10−12) < 3·10−12; the normal term contributes less than .019·10−11. The first
Taylor-norm choice contributes less than π(.19)2(1.1·10−11) < 1.3·10−12, and the alternative choice is
smaller at the quoted scales. The mixed and pure-r terms contribute less than 2π(.19)(.03)10−11/
√
6
and π(.03)210−11/
√
6. The remaining positive-factor arithmetic is below 10−10, so the entire possible
support undererror is below 10−9. Together with the constant-pairing error, this is well inside the
actual 2 · 10−7 comparison slack.
71

<!-- Page 72 -->
Vector-ball radii.
A rational bin midpoint is formed with error below 5 · 10−16 per variable.
All stored centers used by clustering are finite and of magnitude at most two; this holds for new
midpoint centers and is checked after each update. For a nonfar difference, wrapped subtraction
and subtraction of its mean have Euclidean error below 2 · 10−14 against the exact projection for
the selected integer choices. The six-component distance norm costs less than 10−13 more. The last
assignment therefore covers the entire bin by the radius
√
dst + layer.xnorm + 10−9.
For a newly inserted center, dst is zero and the midpoint error alone is already covered. The final
assignment pass does not move its centers. Intermediate averaging passes are only proposals, and
the last radii are recomputed from actual assignments. Nonfinite or oversized centers, a failed radius
check, or a cluster cap cause failure, not an exclusion.
A.11
Pair edges and the joint directional test
Let two accepted vector balls have radii s0, s1 < .1. The stored pair radius re = s0 + s1 + 10−10 is an
upper bound for their sum and satisfies re < .201. Each product Qj of the two stored unit phases
has complex error below 1.3 · 10−13, its six-term sum S below 8 · 10−13, and its squared modulus
below 1.1 · 10−11; the last uses |S| ≤6 in (A.7). The edge constants and derivatives, for either O or
U, have error below 10−12 per real component. For the U derivative, for instance, the product of S
with a unit coefficient is divided by six, leaving error at most
8 · 10−13 + 6(1.3 · 10−13)
6
+ short product rounding < 10−12.
The O constant is S divided by 2π, and the U constant is (|S|2/6 −1)/(4π), which satisfy the same
budget.
The edge-remainder bounds are evaluated with an added 2 · 10−8. Their positive-operation error,
including the input error in |S|, is below 10−10; at re < .201 their uninflated values are below .255.
The direct distance and support comparisons, including the O test in direction S and the norm √jj,
have combined possible error below 10−9. Indeed the latter norm has coefficient perturbation at
most
√
6 10−12; its multiplier is at most 6re < 1.206, and the constant/norm-S effects are at most
the displayed 1.1 · 10−11 scale times bounded factors. Their actual comparison slack is 2 · 10−7.
For the joint test there are at most 6 + 6 + 2 = 14 rows. The proposed direction is checked
finite and normalized as before, so its stored entries have magnitude at most one. The constant
pairing has error below 1.5 · 10−11. Each accumulated shared-Hadamard coefficient has error below
9 · 10−11, since it receives at most twelve B input errors of 7 · 10−12 plus short-dot rounding. Each
vector-phase coefficient, including its edge contribution, has error below 9 · 10−12: six single-vector
entries and at most two edge entries each contribute at most 10−12.
Within each call to single::support, the vector-phase coefficient array starts at zero. The
pure-vector remainder is formed using its J sum and real companion sum before the joint routine adds
the edge derivatives. Thus its maximum two-component coefficient norm has the same 1.1 · 10−11
error bound as in Section A.10, with X replaced by st < .1 and only the first coefficient-norm
alternative retained. The weighting of the common B norm has input effect below
.030001
√
10 9 · 10−11 < 8.6 · 10−12.
Each vector-phase norm has perturbation at most
√
6 9 · 10−12, multiplied by st < .1. The two
single-vector residual supports have the norm-Lipschitz errors just proved; the edge residual upper
72

<!-- Page 73 -->
multiplies a direction norm of at most
√
2 and has only ordinary bounded norm/product rounding.
Adding these contributions and the positive scalar arithmetic gives total possible support undererror
below 10−8. The actual comparison adds 3 · 10−7. Together with the constant-pairing error this
certifies the joint rejection. No edge deletion depends on accuracy of the heuristic solves or their
weight updates.
A.12
Finite paths and preservation of inconclusive cases
The preceding estimates apply to bounded finite certificate evaluations. We finish by explaining
why exceptional heuristic values cannot bypass those preconditions.
1. In the seed cover, all direct lists come from finite integer midpoints and expair. The dual
solver’s entries must pass the negated bounded comparison |va| ≤104; NaN and infinity fail
it. A failed proposal leaves the large safe support bound. Gap/hash/reach cuts that are not
necessary feasibility tests select only possible reuse attempts.
2. For A, a failed frame normalization makes setup fail, and the entry point records an unresolved
seed ball. It does not certify that seed ball empty. The passed frames, fixed radius, and
dyadic unitaries give finite bounded block coefficients. The potentially ill-conditioned solves
only propose directions; the final trial::certificate checks every direction entry and its
maximum before use.
3. The snapping iteration calls gen, which rejects nonfinite or out-of-range phases. Root certifi-
cation requires val < 10−18, checks proposed eigenvalues finite, checks HV/LV before using
them, and checks T before its certificate products. Those bounded arrays make the products
finite. The optional tensor change of basis is range-checked; an unusable one cannot lower the
previously valid C bound. The final conjunction of strict Root thresholds also rejects NaN.
4. Candidate’s inverse-angle output passes a finite range condition before its exponential and a
unit-direction comparison afterwards. Its magnitude and chord guards bound every normal-
ization. Failure is an unsuccessful coverage proposal. In ell, the data are range/symmetry
checked, invalid Cholesky pivots fail, and every final trial-solve coordinate is checked before a
residual certificate is evaluated. The bounded residual scales exclude overflow. The explicit
sentinel values are outside the usable bootstrap range or far above the target radius.
5. B/C operate on genuine certified Records and also enforce the stated numeric ranges in
validate. The read-time finish may form floating dephasings before validation, but performs
no conversion of those values to an integer index; validation rejects invalid phases before
they can reach indexed geometric searches. B’s relation and grid formulas are then finite and
bounded as proved above. A failed relation only removes a coverage opportunity; a failed
live-box solve keeps the parent unresolved.
6. C’s direct scalar and pair formulas have bounded finite inputs and nonnegative square-sum
arguments, so explicit finite checks at every individual arithmetic operation are unnecessary.
Every potentially ill-conditioned directional solve is separately checked and normalized. Its
failure keeps the bin or edge. Clustering checks final center and radius bounds; caps and
incomplete graph searches report possibility/failure, as described in Section 6, rather than a
negative certificate.
In particular, min/max are not used to turn an unchecked NaN from a heuristic solve into a valid
small certificate. Within successful bound evaluations their inputs are finite, and a minimum of two
established upper bounds remains an upper bound. Within proposal generation, a bad proposal is
73

<!-- Page 74 -->
checked before it can justify an exclusion or cover. These facts also explain why a less successful
heuristic or a different valid rounding outcome may increase unresolved work without invalidating a
successful certificate.
Summary of the comparison margins.
The following table collects the numerical separation
used above; error means the entire adverse comparison error or the stated local upper-bound error,
not the error of an untrusted solver.
Certificate path
Established adverse error
Explicit margin
seed gap / direct support
10−14 / 10−11
10−8
shared-coordinate numerator
< 3.5 · 10−11
10−7
shared-coordinate endpoints
10−7
10−5
seed dual support
10−4
.01
A flat norm
10−6
10−5
A directional comparison
< 4 · 10−6
.0001
Root identity Frobenius check
< 5 · 10−8
2 · 10−6
Root orthogonal / horizontal checks
10−10 / 10−11
10−8
tensor transformed row bound
10−6
.0002
Candidate direct support
2 · 10−6
.0001
Candidate external tangent error
.00012 radians
.00015 radians
first / second G entry error
10−11 / 10−9
10−7I
spectral row / fourth-norm bound
3 · 10−13 / 10−10
10−10 / 2 · 10−7
bootstrap update
10−12
10−8
B projected normal / local update
5 · 10−11 / 10−13
10−8
B cross-Gram spectral perturbation
2 · 10−9
10−7 before root
C direct / directional comparison
10−9
2 · 10−7
C joint support
10−8
3 · 10−7
The resolvent signed-addition argument is given separately in Section A.8, since its absolute scale
can be large and its proof uses both an absolute dot surplus and a relative quotient surplus. All
margins in the table are used in the source at the places proved above; none is inferred merely from
an observed distance from a threshold.
References
[1] Somshubhro Bandyopadhyay, P. Oscar Boykin, Vwani Roychowdhury, and Farrokh Vatan. A
new proof for the existence of mutually unbiased bases. Algorithmica, 34(4):512–528, 2002.
https://arxiv.org/abs/quant-ph/0103162.
[2] Ingemar Bengtsson, Wojciech Bruzda, Åsa Ericsson, Jan-Åke Larsson, Wojciech Tadej, and
Karol Życzkowski. Mutually unbiased bases and Hadamard matrices of order six. Journal of
Mathematical Physics, 48:052106, 2007. https://arxiv.org/abs/quant-ph/0610161v2.
[3] P. Oscar Boykin, Meera Sitharam, Pham Huu Tiep, and Pawel Wocjan. Mutually unbiased
bases and orthogonal decompositions of Lie algebras. arXiv:quant-ph/0506089v1, 2005. Version
1, 10 June 2005. Manuscript PDF.
[4] Stephen Brierley and Stefan Weigert. Maximal sets of mutually unbiased quantum states in
dimension 6. Physical Review A, 78(4):042312, 2008. https://arxiv.org/abs/0808.1614v1.
[5] Stephen Brierley and Stefan Weigert. Constructing mutually unbiased bases in dimension six.
Physical Review A, 79(5):052316, 2009. https://arxiv.org/abs/0901.4051v2.
74

<!-- Page 75 -->
[6] Paul Butterley and William Hall. Numerical evidence for the maximum number of mutually
unbiased bases in dimension six. Physics Letters A, 369:5–8, 2007. https://arxiv.org/abs/
quant-ph/0701122v2.
[7] Mateo Cárdenes Wuttig and Joseph Tindall. A complete classification of complex Hadamard
matrices of order six, 2026. https://arxiv.org/abs/2608.18053v2.
[8] Ky Fan and A. J. Hoffman. Some metric inequalities in the space of matrices. Proceed-
ings of the American Mathematical Society, 6(1):111–116, 1955. https://doi.org/10.1090/
S0002-9939-1955-0067841-7.
[9] Markus Grassl. On SIC-POVMs and MUBs in dimension 6, 2004. https://arxiv.org/abs/
quant-ph/0406175v2.
[10] Nicholas J. Higham. Computing the polar decomposition—with applications. SIAM Journal
on Scientific and Statistical Computing, 7(4):1160–1174, 1986. https://doi.org/10.1137/
0907079.
[11] Nicholas J. Higham. Accuracy and Stability of Numerical Algorithms. Society for Industrial
and Applied Mathematics, Philadelphia, PA, 2 edition, 2002. https://doi.org/10.1137/1.
9780898718027.
[12] IEEE. IEEE standard for floating-point arithmetic. IEEE Std 754-2019 (Revision of IEEE Std
754-2008), 2019. https://standards.ieee.org/ieee/754/6210/.
[13] I. D. Ivanović. Geometrical description of quantal state determination. Journal of Physics A:
Mathematical and General, 14(12):3241–3245, 1981. https://doi.org/10.1088/0305-4470/
14/12/019.
[14] Philippe Jaming, Máté Matolcsi, and Péter Móra. The problem of mutually unbiased bases in
dimension 6. Cryptography and Communications, 2(2):211–220, 2010. https://arxiv.org/
abs/1201.0640v1.
[15] Philippe Jaming, Máté Matolcsi, Péter Móra, Ferenc Szöllősi, and Mihály Weiner. A generalized
Pauli problem and an infinite family of MUB-triplets in dimension 6. Journal of Physics A:
Mathematical and Theoretical, 42(24):245305, 2009. https://arxiv.org/abs/0902.0882v2.
[16] Andreas Klappenecker and Martin Rötteler. Constructions of mutually unbiased bases. In
Finite Fields and Applications, volume 2948 of Lecture Notes in Computer Science, pages
137–144. Springer, 2004. https://arxiv.org/abs/quant-ph/0309120.
[17] Alex A. Kurzhanskiy and Pravin Varaiya. Ellipsoidal toolbox. Technical Report UCB/EECS-
2006-46, University of California, Berkeley, May 2006. https://www2.eecs.berkeley.edu/
Pubs/TechRpts/2006/EECS-2006-46.pdf.
[18] Stuart P. Lloyd. Least squares quantization in PCM. IEEE Transactions on Information
Theory, 28(2), 1982. https://doi.org/10.1109/TIT.1982.1056489.
[19] Máté Matolcsi, Ákos K. Matszangosz, Dániel Varga, and Mihály Weiner. Triplets of mutually
unbiased bases. Journal of Algebraic Combinatorics, 63:26, 2026. Article 26. https://link.
springer.com/article/10.1007/s10801-026-01506-x.
75

<!-- Page 76 -->
[20] Daniel McNulty and Stefan Weigert. Mutually unbiased bases in composite dimensions—a
review. Quantum, 10:2051, 2026. https://doi.org/10.22331/q-2026-04-01-2051.
[21] Siegfried M. Rump. Verified bounds for singular values, in particular for the spectral norm
of a matrix and its inverse.
BIT Numerical Mathematics, 51(2):367–384, 2011.
https:
//doi.org/10.1007/s10543-010-0294-0.
[22] Julian Schwinger. Unitary operator bases. Proceedings of the National Academy of Sciences,
46(4):570–579, 1960. https://doi.org/10.1073/pnas.46.4.570.
[23] Pat H. Sterbenz. Floating-Point Computation. Prentice-Hall, Englewood Cliffs, NJ, 1974.
[24] William K. Wootters and Brian D. Fields. Optimal state-determination by mutually unbi-
ased measurements. Annals of Physics, 191(2):363–381, 1989. https://doi.org/10.1016/
0003-4916(89)90322-9.
[25] Gerhard Zauner.
Orthogonale lateinische Quadrate und Anordnungen, verallgemeinerte
Hadamard-Matrizen und Unabhängigkeit in der Quanten-Wahrscheinlichkeitstheorie. Diplomar-
beit, Universität Wien, 1991. https://www.gerhardzauner.at/documents/gzdiplthd.pdf.
[26] Gerhard Zauner. Quantendesigns: Grundzüge einer nichtkommutativen Designtheorie. PhD
thesis, Universität Wien, 1999. See Section 3.3, p. 57, for the dimension-six MUB conjecture.
https://arnold-neumaier.at/ms/zauner.pdf.
[27] Gerhard Zauner. Quantum designs: Foundations of a noncommutative design theory. Interna-
tional Journal of Quantum Information, 9(1):445–507, 2011. English translation of the 1999
doctoral thesis. https://www.gerhardzauner.at/documents/gz-quantumdesigns.pdf.
76
