# Using topology to reveal all mutually unbiased bases in dimension six

**Source PDF:** `Using topology to reveal all mutually unbiased bases in dimension six.pdf`

## Page 1

Using topology to reveal all mutually unbiased bases in dimension six
Mateo Cárdenes Wuttig1, 2, ∗and Joseph Tindall3
1Department of Applied Physics, Yale University, New Haven, Connecticut 06520, USA
2Yale Quantum Institute, Yale University, New Haven, Connecticut 06520, USA
3Center for Computational Quantum Physics, The Flatiron Institute,
162 5th Avenue, New York, New York 10010, USA
(Dated: November 5, 2026)
Mutually unbiased bases (MUBs) describe complementary quantum measurements: certainty in
one basis gives no information about the others. In dimension six, triples of MUBs are known, but
whether a fourth basis could exist remained unresolved for over three decades. OpenAI recently
reported a proof that none exists. Here we use the topology of the space of complex Hadamard
matrices, which describe transitions between MUBs, to characterize all sets in dimension six. We
prove that every mutually unbiased triple belongs to a two-parameter family or is a single isolated
triple built from the Fourier matrix. Since none of them extend to a fourth basis, this also proves
that no four MUBs exist. Our proof rests on a new topological result that all order-six complex
Hadamard matrices except Tao’s form a connected space. Connectedness reduces the classification of
triples to finitely many overlapping four-dimensional phase balls. We certify with interval arithmetic
that these balls cover the space and for every pair of MUBs represented in a ball, we then determine
all third bases that extend it. Dimension six is now the first non-prime-power dimension in which all
sets of MUBs are classified.
I.
INTRODUCTION
How many quantum measurements can be complemen-
tary, and what forms do they take? Mutually unbiased
bases (MUBs) answer this question mathematically. Two
orthonormal bases A = {|ai⟩} and B = {|bj⟩} in Cd are
mutually unbiased when
|⟨ai|bj⟩|2 = 1
d
for all i, j.
(1)
Preparing a state in one basis then gives equal probabil-
ities for every outcome of the other measurement basis.
MUBs connect this form of complementarity [1, 2] to
state reconstruction [3], uncertainty relations [4], quan-
tum key distribution [5], and entanglement tests [6]. They
are closely tied to complex Hadamard matrices, which
describe the transitions between different MUBs [7, 8].
The largest number of MUBs, N(d), determines how
many perfectly complementary measurements a d-level
quantum system supports. At most d + 1 are possible,
and complete sets attaining this bound allow full quantum
state reconstruction and exist whenever d is prime or a
power of a prime [3, 9–11]. Dimension six is the smallest
dimension that is not a prime power. Tensor products
of MUBs in dimensions two and three give three bases
in C6 ∼= C2 ⊗C3 [10], which have been realized with sin-
gle photons using polarization and three orbital-angular-
momentum modes [12]. In 1991, Zauner conjectured that
three MUBs is the maximum in dimension six [13, 14], a
question that remained open for decades [13–18].
Most attempts to resolve this conjecture start from a
pair of bases, represented by a 6 × 6 complex Hadamard
∗mateo.cardeneswuttig@yale.edu
matrix, and ask whether it is compatible with a third
or fourth basis.
Many families of such matrices are
known [19–26], and several have been excluded from par-
ticipating in three or four MUBs. Grassl ruled out quar-
tets containing the standard and Fourier bases [27], and
Jaming et al. extended this to the whole two-parameter
Fourier family [28]. Tao’s isolated matrix does not even
admit a third basis [29], and triples of product bases
admit no fourth [30–32]. Further work has constrained
the structure any quartet must have [33–39], and a wide
range of analytical and numerical approaches has been
explored [40–59], including for smaller sets of mutually
unbiased vectors known as constellations [60].
None of these results rule out a fourth basis in gen-
eral [61]. However, every known triple belongs to one of
two types, a two-parameter family and a single isolated
triple built from the Fourier matrix [50, 62]. Both cannot
be extended to four MUBs because they are related by a
matrix in the Fourier family [28]. Matolcsi, Matszangosz,
Varga and Weiner searched numerically for triples, found
only these two types, and conjectured that no others ex-
ist [63], which would also imply Zauner’s conjecture that
no four MUBs exist [13, 14].
Recent months have seen rapid progress on mutu-
ally unbiased bases, much of it assisted by AI [64–67].
It was recently proved that every order-six complex
Hadamard matrix can be reconstructed algebraically from
just four phases [64], building on Szöllősi’s original con-
struction [68], and larger sets of MUBs than previously
known were constructed [65], including five in dimension
twelve, where earlier numerical searches had failed [69].
Most recently, OpenAI reported a computer-assisted proof
that at most three MUBs exist in dimension six [70]. Their
proof covers all Hadamard matrices with balls around
nine phases and uses floating-point interval bounds and
a graph search inside each ball to exclude a fourth basis.
arXiv:2611.06917v1  [quant-ph]  4 Nov 2026

## Page 2

2
R(µ)
­ ½
4
R = 0
µc
H6
X
Tao
F6
f +
a
b
c
R < 0
2,775 phase balls in ­ cover X
F6
rj
0:05¼
Local tests
No triple
Refine
Symmetric
(known triples)
Figure 1. Schematic structure of our topological proof, which classifies all MUBs in dimension six. a, Four
phases θ fix a dephased 3 × 3 corner, which can be completed to a Hadamard matrix when the reconstruction invariant R(θ)
is positive. These strict seeds form the region Ω= {θ : R(θ) > 0}, bounded by R = 0. Explicit paths such as θc (see Eq. 8)
join all local maxima of R (blue points), so Ωis connected. b, The continuous reconstruction f+(θ) maps Ωto Hadamard
classes, sending all maxima to one class (blue point). Adding the Fourier matrix F6 (green point) gives the connected space
X of all non-Tao Hadamard matrices. c, We cover X with the image of 2,775 overlapping phase balls, each certified to lie
strictly inside Ω, together with a separate chart for F6 (green). In each ball, we rule out a triple through a graph search for six
mutually orthogonal candidate vectors and local exclusion tests, or we prove that every triple has an order-three symmetry.
These symmetric triples are exactly the known types: the two-parameter family (green patch) and the isolated Fourier triple
(green point). This approach covers all MUB sets in dimension six, and since the known triples cannot be extended to a quartet,
no four MUBs exist.
It does not use results on the known Hadamard families
and leaves the triplet classification question open.
Here, we classify all sets of MUBs in dimension six up to
standard equivalence. Mutually unbiased pairs are given
by our reconstruction of order-six complex Hadamard
matrices, including pairs that admit no third basis. For
triples, we prove the conjecture of Matolcsi, Matszangosz,
Varga and Weiner [63]: every triple is equivalent either to
a member of the two-parameter family or to the isolated
Fourier triple [50, 62], which also proves that no four
MUBs can exist [13, 14, 28]. Dimension six thus becomes
the first non-prime-power dimension in which all sets of
MUBs are classified.
Our proof, sketched in Fig. 1, rests on the topology
of the space of complex Hadamards. First, we simplify
our earlier reconstruction [64] and show that every order-
six complex Hadamard matrix except Tao’s can be built
from four phases, with the Fourier matrix F6 reached as
a limit. We then prove that the region of phases on which
this reconstruction applies is topologically connected, and
so is the space of all non-Tao Hadamard matrices. By
connectedness, a finite union of closed balls is the whole
space as soon as every boundary point of each ball lies
in the interior of another. We use 2,775 balls in the four
phase coordinates, plus one additional chart around F6,
and use interval arithmetic to verify that every triple
whose second basis lies in a ball is of a known type. Since
Tao’s matrix admits no third basis [29], this completes
the classification of all triples.
Finally, we show that
our results also give an analytical proof of the Fourier-
vanishing conjecture of Matolcsi, Ruzsa and Weiner [71],
for which OpenAI recently reported a computer-assisted
proof [72].
The reconstruction and the connectedness of the space
are formalized in Lean [73]. The cover and the exclusion
of quartets in each ball are verified by two independent
interval-arithmetic checkers, in Arb and Julia, and Lean
proves that these ball certificates then exclude four MUBs.
The triple classification, meanwhile, is verified by a single
certifier in Arb and exact arithmetic.
Inside each ball, we use the graph-search tests intro-
duced in OpenAI’s proof [70] to certify where the vectors
of a further basis can lie. We reprove the inequalities be-
hind them in Lean, so our proof is logically independent
of theirs and relies on none of their certificates [70, 72].
II.
COVERING ALL HADAMARD MATRICES
A set of MUBs can be written as a set of unitary ma-
trices, with each matrix representing one basis and its
columns the basis vectors. A complex Hadamard matrix
of order d is a d×d matrix H with entries of unit modulus,
|Hij| = 1, and orthogonal columns, H†H = dId [8, 19].
Two bases A and B are then mutually unbiased, in the
sense of Eq. (1), exactly when
√
d A†B is a complex
Hadamard matrix. Applying the same unitary to every
basis preserves unbiasedness, so without loss of generality
we take the first basis to be the identity I6. Every mu-
tually unbiased pair then has the form {I6, H/
√
6} and
every triple the form
{I6, H/
√
6, K/
√
6} ,
(2)
where H, K and H†K/
√
6 are complex Hadamard matri-
ces.
A
hypothetical
quartet
of
MUBs
(which
we
will
prove
does
not
exist)
can
be
written
as
{I6, H/
√
6, K/
√
6, L/
√
6},
where
L,
H†L/
√
6
and
K†L/
√
6 are also Hadamard. We call the pair (I6, H/
√
6)
extendable if such K and L exist. If H is extendable, any
member of its equivalence class is, and the converse also
holds. Two Hadamard matrices are equivalent, written
H′ ∼H, if one can be obtained from the other by permut-
ing rows and columns and multiplying them by phases.
This means that they lie in the same equivalence class,
H′ ∈[H], where [H] is the set of all Hadamard matrices
related to H by such operations. Likewise, two sets of
MUBs are equivalent if they are related by a common

## Page 3

3
Figure 2. Visualization of the reconstruction invariant
R(θ) and its maxima over the four-seed space T4. The
large torus T2
12 retains the first two seed phases. The smaller
torus T2
34 resolves the other two angles at fixed (θ1/α, θ2/α)
with α = arccos(1/4). Blue circles mark the 18 seeds which
maximize R(θ) with Rmax = 313/212. In the projection to
T2
12, some of them overlap. Dotted outlines correspond to
coordinates on the other side of the tori. The large surface
shows M = maxθ3,θ4(R/Rmax), while the small surfaces shows
R/Rmax, where gray regions correspond to R ≤0. Both share
the same colorbar.
unitary, by rephasing and permuting the vectors within
each basis, and by permuting the bases.
A.
Minimal four-phase reconstruction
We write the complex Hadamard matrix H in block
form H = ( E B
C D ) with 3 × 3 submatrices. We are free
to dephase H such that the entries of the first row and
column are unity. The top left corner then leaves us with
four free phases:
E(θ) =


1
1
1
1 eiθ1 eiθ2
1 eiθ3 eiθ4

.
(3)
This seed θ = (θ1, θ2, θ3, θ4) lies in T4 = T2
12 × T2
34, where
T = {z ∈C : |z| = 1}. We recently proved [64] that a
representative of every complex 6 × 6 Hadamard matrix
can be built from an appropriate seed and a finite choice of
algebraic completions, and that, except for Tao’s matrix
and a single Karlsson matrix, solving one quadratic and
one cubic equation suffices to reconstruct those matrices.
Here we simplify this four-phase construction further.
The reconstruction invariant R.
For a fixed corner E,
orthogonality requires a block B with entries of magni-
tude one and BB† = 6I3 −EE†. This, however, does
not determine the equivalence class of B uniquely. To
distinguish this, we use the complex invariant
Ψ(B) = perm(B) det(B)2
Q
j,k Bjk
,
(4)
where perm denotes the permanent and det the determi-
nant. This quantity is unchanged by rephasing or permut-
ing the rows or columns of B. From the initial seed E, the
formulas in the Methods section define three real quanti-
ties g, η, χ, which satisfy g = | det B|2, η = | perm B|2 and
χ = −2 Re Ψ(B) for every B. Thus E fixes both the real
part and the absolute value of Ψ(B), with |Ψ(B)|2 = g2η.
We now define
R(θ) = 4g2η −χ2,
(5)
which is a trigonometric polynomial in the four seed
phases. Permuting the rows or columns of E and dephas-
ing leaves R unchanged. For a strict seed with R(θ) > 0,
the imaginary part of Ψ(B) has fixed nonzero magni-
tude but undetermined sign, giving two conjugate values
Ψ± = (−χ±i
p
R(θ))/2. Their squared separation is then
R(θ) = |Ψ+ −Ψ−|2 = 4
 Im Ψ(B)
2.
(6)
For a strict seed θ, the reconstruction in the Methods sec-
tion realizes both values and shows that each determines
B up to column phases and permutations. Choosing the
complex conjugate Ψ(C) = Ψ(B) fixes C up to row phases
and permutations, while orthogonality uniquely forces the
last block D = −CE†(B†)−1. This conjugate pairing
guarantees that D has unit-modulus entries, completing
the Hadamard matrix. In the following, we write H+(θ)
for the block completion with corner E(θ) obtained by
choosing Ψ(B) = Ψ−and Ψ(C) = Ψ+.
Which Hadamard matrices are reached by a strict seed
completion.
The Fourier matrix Fn is defined through
its entries (Fn)jk = e2πijk/n for j, k = 0, . . . , n −1. Every
order-six Hadamard matrix not equivalent to F6 has a
strict corner E with R > 0 (SM Proposition S.5), while
F6 has R = 0 at every corner. At a strict corner, both
sides B and C carry one of the two distinct, complex-
conjugate roots z± of the quadratic z2 −χ
g z + η = 0, so
their labels are either conjugate, Ψ(C) = Ψ(B) (matched),
or equal. Equal labels occur only for Tao’s matrix (SM
Proposition S.4).
Suppose a matrix M has a strict corner with equal
labels. We show in SM Proposition S.4 that M must
then contain a 3 × 3 Hadamard subblock. The only order-
six Hadamard matrices with such a subblock are, up to
equivalence, Tao’s matrix and the two Fourier families.
Every strict corner of a Fourier-family matrix is matched,
so M is equivalent to Tao’s matrix.
It remains to fix the orientation of a matched comple-
tion. Exchanging both block rows and both block columns

## Page 4

4
replaces the horizontal side B by C, which reverses the
sign of Im Ψ(B) and preserves R > 0. After dephasing,
the opposite corner therefore represents the same class
with the H+ orientation. This leads us to the following
theorem:
Theorem 1 (Minimal four-phase reconstruction). For
every strict seed θ, the matched completion H+(θ) exists
and is unique up to equivalence, and its class depends
continuously on θ. Every complex Hadamard matrix of
order six outside the equivalence classes of Tao’s matrix
and F6 is equivalent to H+(θ) for some strict seed θ.
Theorem 1 is proved in SM Sec. 1. The reconstruction
reaches the whole three-dimensional Karlsson family [24,
74] with F6 as a limit [64]. Note that θ 7→[H+(θ)] is not
an injective construction, because different strict seeds
can produce equivalent Hadamard matrices.
B.
Connectedness of non-Tao Hadamard matrices
Write X = H6 \ {[T ]} for the set of equivalence classes
of order-six Hadamard matrices other than Tao’s matrix
T , where H6 contains all order-six Hadamard equivalence
classes. Two classes are close if they have representatives
with nearly equal phases. An explicit distance metric
between two equivalence classes is defined in the Methods
in Eq. 27. A space is connected, in the topological sense,
if it cannot be divided into two nonempty, disjoint open
subsets. Equivalently, its only subsets that are both open
and closed are the empty set and the set itself.
Theorem 2 (Connectedness). The space X of non-Tao
order-six Hadamard classes is connected.
We first prove that the strict seeds form a connected
region Ω= {θ : R(θ) > 0}. Consider any connected
component of Ω. Its closure in the phase torus T4 is
compact, so R attains a maximum there. This maximum
is positive and cannot occur on the boundary, where R = 0.
It therefore occurs inside the component and is a positive
local maximum of R. Thus every connected component
of Ωcontains at least one positive local maximum.
There are exactly eighteen such maxima (SM Propo-
sition S.1), all related by row and column permutations
of the corner followed by dephasing. They are shown
explicitly in Fig. 2. One such maximal corner is produced
by the seed
θ∗= (α, 2α, −α, −2α) ,
(7)
where α = arccos(1/4), giving Rmax = 313/212. We join
these eighteen seeds by explicit paths along which R stays
positive. Each path moves the four corner phases from a
maximum to one of nine closed curves on which R = 256.
One of these curves is parametrized by
θc(φ) = (φ, φ + π, φ + π, φ)
(mod 2π) ,
(8)
where 0 ≤φ ≤2π. Its nine distinct images under row
and column permutations followed by dephasing meet at
real corners with entries ±1. These joins connect all nine
curves and therefore all eighteen maxima while R remains
positive. The path formulas, their strict positivity and
the full joining argument are given in SM Sec. 1 a. Since
every component contains a maximum and all maxima
have been joined, Ωis connected. The continuous re-
construction f+(θ) = [H+(θ)] therefore has a connected
image A = f+(Ω).
We can connect the Fourier class (where R = 0) to this
connected image via the continuous Hadamard family
H(t) =

F3
F3
F3D(t) −F3D(t)

,
(9)
where D(t) = diag(1, eit, 1) and 0 ≤t ≤π/2. For t > 0,
the side-label calculation in SM Sec. 1 b gives [H(t)] ∈A.
At t = 0, H(0) = F2 ⊗F3 ∼F6. This path attaches [F6]
to A, so A ∪{[F6]} is path connected.
Tao’s class is isolated and distinct from [F6] [8,
Lemma 3.3 and Sec. 5.6.4], so it cannot belong to the con-
nected set A ∪{[F6]} but, by Theorem 1, all other equiv-
alence classes do. Thus we can identify X = A ∪{[F6]},
proving Theorem 2.
C.
Phase-ball coverage
Connectedness now lets us prove global statements
about order-six Hadamard matrices from local statements
on overlapping regions of Hadamard classes. We build
closed regions of classes by reconstructing matrices as
their four seed parameters vary, and on each region we
certify a local statement: that every triple inside is of a
known type, or that no quartet exists. We then verify that
interior parameter points produce open sets of classes,
and that every class on the boundary of one region is
also represented by an interior point of another. The
union W of the regions, with their complex conjugates,
transposes and conjugate transposes, is therefore open,
and as a finite union of closed sets it is also closed. Since
X is connected, a nonempty W must equal X, so the
statements certified on each region hold throughout X.
Seed balls.
For each region j, we choose a central seed
θ(j) ∈Ω, a vector of four corner angles. We vary these
angles by adding Mjw, where w ∈R4 contains four real
displacement parameters and the fixed invertible 4 × 4
matrix Mj sets the directions and scales of these changes.
Allowing w to have Euclidean length at most rj > 0 gives
the closed ellipsoid
Bj = {θ(j) + Mjw : ∥w∥2 ≤rj} ⊂Ω,
(10)
which we call a seed ball, with w = 0 giving its center.
Since Ωis open, every sufficiently small seed ball lies inside
it. We choose rj accordingly and certify Bj ⊂Ωby show-
ing that Im Ψ(B) keeps one sign throughout the closed
ball, so that R = 4(Im Ψ)2 > 0 there. The same certificate

## Page 5

5
¡3¼
5
¡3¼
10
0
3¼
10
µ1
¡¼
¡4¼
5
¡3¼
5
¡2¼
5
µ2
¡9¼
10
¡3¼
5
µ3
¼
5
2¼
5
3¼
5
µ4
𝕋2
12
µ1
µ2
0
𝕋2
34
µ3
µ4
0
¡12¼
25
¡2¼
5
µ1
¡22¼
25
¡4¼
5
n = 4
1
40
1
20
3
40
1
10
1
8
Ball radius rj (rad)
0
500
1000
No. of
balls
2775 seed balls
171 122 264
1180 1038
1
85
Nµ
µ2
Figure 3. Phase-ball coverage in seed space. We fix the maximizing seed (−α, −2α, −2α, 2π −4α), with α = arccos(1/4),
as the reference (purple stars). The tori show the 2,775 stored four-dimensional seed balls projected onto (θ1, θ2) and (θ3, θ4),
respectively. The larger plots show coverage near the maximizing seed. Color represents the number of overlapping balls Nθ.
Gray (in the tori) and white (in the plots) indicate zero. The lower inset shows all n = 4 balls in the plotted collection that
cover the fixed seed in four dimensions, projected as blue ellipses. Dots mark their centers, and lines extend to their boundaries.
The upper inset shows the distribution of phase ball radii rj.
shows that the matched completion exists throughout the
ball with a fixed orientation. Using interval arithmetic,
we then bound the reconstructed matrices over the whole
closed ball, including its boundary, so that a single local
test applies to the entire family (Methods). Different cor-
ners can represent the same Hadamard class, so covering
X does not require every equivalent seed to lie in a stored
ball.
Figure 3 illustrates the arrangement of the certified
seed balls through projections onto the two pairs of corner
phases, with enlarged views around a maximum of R. The
gaps in these projections need not leave Hadamard classes
uncovered, because an equivalent corner can represent
the same class inside a certified ball. Most of the 2,775
stored balls have parameter radii
1
10 or 1
8 radians.
The neighbourhood of F6.
The Fourier matrix needs
its own phase ball. Its corners all have R = 0, so no strict
seed ball contains it. We therefore add a chart through
F6 whose coordinates are three shifted corner phases and
y = −2 Im Ψ(B), so that y2 = R. These coordinates
continue across R = 0 and place F6 at the origin. We
certify one closed ball in this chart and classify every triple
that extends a pair {I6, H/
√
6} with H in this image.
Boundary transfers.
To show that the union W is
open, we need two facts. First, the interior of each ball
maps to an open set of classes. Nearby Hadamard ma-
trices keep the matching signs of a strict corner, so by
matched uniqueness an open set of strict seeds maps to
an open set of classes. The chart at F6 has the same
property across R = 0 (Methods). Second, every class on
the boundary of a ball must lie in the interior of another.
We cover each parameter sphere ∥w∥2 = rj by spherical
caps, 117,391 in all, whose union is checked exactly, and
on each cap certify a transfer into the interior of another
ball or of the F6 chart. A transfer either keeps the same
corner, or changes corner and checks that the matching
signs agree, or enters the chart at F6, with row and col-
umn permutations, transposition and conjugation allowed
throughout.
Building the seed ball cover.
To construct the seed ball
cover, we build an automated driver program. Starting
from an initial ball, it repeatedly takes boundary boxes
that no existing ball covers yet. For each one it proposes a
new seed center, ellipsoid and transfer target, reconstructs
the corresponding Hadamard matrices and runs the local
tests. If a test fails, the driver reduces the radius rj and
tries again. Separate certifying programs then re-check
every enclosure, local test and boundary transfer from
the stored data alone [75].
III.
NO FOUR MUTUALLY UNBIASED BASES
A.
Classifying all triples
The known MUB triples form a continuous two-
parameter family and a single isolated triple built from
the Fourier matrix [50, 62]. We now prove that these
exhaust all triples up to equivalence, as conjectured by
Matolcsi, Matszangosz, Varga and Weiner [63].

## Page 6

6
Tao’s matrix admits no third basis [29], so triples must
live in X. For all seed balls and around F6, we certify
that every triple whose second basis H/
√
6 lies in it either
does not exist or has an order-three symmetry (Methods).
In four balls the certificates cover only the labelling of the
bases in which H is the transition closest to Fourier form,
as measured by a score defined in Methods. Every triple
has such a labelling, so none is missed. The certificates
use rigorous enclosures of the vectors unbiased to both I6
and H/
√
6, valid for every H in the region at once, and
subdivide a region where needed (see Methods and SM
Sec. 3).
The symmetry is a unitary T with T 3 = I6 that fixes
each vector of one basis up to a phase and permutes the
vectors of each of the other two in two cycles of three.
Taking the fixed basis to be I6, it is diagonal,
T = diag(1, 1, ω, ω, ω2, ω2),
ω = e2πi/3.
(11)
Because each eigenvalue appears twice, any vector v un-
biased to I6 satisfies ⟨v, Tv⟩= 0, so {v, Tv, T 2v} is au-
tomatically orthonormal. Each of the other two bases
is therefore fixed by just two vectors, and the triple by
twelve phases. Solving the remaining unbiasedness con-
dition shows that every triple with this symmetry, in-
dependently of the phase balls, is in the two-parameter
family or is the isolated Fourier triple (Methods and SM
Sec. 3 e). Since we have certified that all of our phase
balls (and the chart around F6) force every triple to have
the symmetry, this proves Conjecture 1 of Ref. [63].
Both types of triple contain a pair related by a matrix
in the Fourier family, which has been excluded from a
quartet [28]. This gives our first proof of N(6) = 3. We
therefore, in combination with Theorem 1, can prove the
following theorem.
Theorem 3 (Classification of all MUB sets). Up to equiv-
alence, every nonempty set of MUBs in C6 is one of the
following:
1. a single basis {I6};
2. a pair {I6, H/
√
6}, where H is Tao’s matrix, F6, or
H+(θ) for a strict seed θ;
3. a triple in the continuous two-parameter family, or
the isolated Fourier triple.
No set contains four or more bases.
B.
Exclusion of quartets
The same phase ball cover can also be used to exclude
quartets directly without classifying triples. In each seed
ball, we ask whether I6 and H/
√
6 can be joined by two
further bases. Every vector of such a basis is unbiased to
I6, so it is fixed by five phases [27, 29, 54, 76]. Interval
arithmetic encloses all vectors that are also unbiased to
H/
√
6, for every H in the ball at once, in finitely many
small boxes.
We group these boxes into labels, small
enough that no label contains two orthogonal or two
unbiased vectors, and build a graph whose edges record
which pairs of labels could still contain orthogonal or
unbiased vectors. Two further bases would then need
twelve distinct labels, split into two groups of six, with
every pair within a group joined by an orthogonality edge
and every pair across the groups joined by an unbiasedness
edge.
An exhaustive search finds no such pattern in
any ball (SM Proposition S.6). Around F6, a separate
exclusion rules out quartets for every Hadamard matrix
within a phase ball (Methods). Since Tao’s matrix admits
no third basis [29], this proves N(6) = 3.
This local test follows OpenAI’s recent approach [70],
although our connectedness result (Theorem 2) allows us
to replace their nine-dimensional cover of 249,878 centres
with 2,775 balls in four seed phases.
IV.
OUTLOOK AND DISCUSSION
Every order-six complex Hadamard matrix other than
F6 and Tao’s matrix can be built from four phases, and the
space of these matrices is topologically connected outside
of Tao’s matrix. Connectedness lets us turn questions
about the whole space to checks on a finite cover of
certified four-dimensional phase balls. We exploit this to
obtain a complete classification of all sets of MUBs in
dimension six.
First, every MUB pair {I6, H/
√
6} is either formed
from Tao’s matrix or belongs to this connected space
which can be navigated by continuously varying just four
phases. Second, every triple {I6, H/
√
6, K/
√
6} is equiva-
lent to a member of a continuous two-parameter family
or to the isolated Fourier triple, proving the conjecture of
Matolcsi, Matszangosz, Varga and Weiner [63]. Neither
type of triple admits a fourth basis [28], which proves
Zauner’s conjecture N(6) = 3 [13, 14]. The same cover
also excludes quartets directly, giving a second proof that
no four MUBs exist, without using the triple classification.
Dimension six is thus the first non-prime-power dimension
in which all sets of MUBs are classified.
The order-six Hadamard reconstruction is useful be-
yond classifying MUBs.
Its identities give an analyt-
ical proof of the Fourier-vanishing conjecture [71] for
which OpenAI previously reported a computer-assisted
proof [72], see SM Proposition S.8. More broadly, the
four-phase coordinates and the connectedness of X give
a compact four-dimensional parameter space, covered by
finitely many phase balls, from which to prove statements
about order-six Hadamard matrices.
A.
Mutually unbiased constellations
Every triple of MUBs in dimension six is strongly
unextendible: no unit vector is unbiased to all three
bases. This directly follows from the classification here,

## Page 7

7
since both types of triple are known to be strongly un-
extendible [31, 66]. In the notation of mutually unbi-
ased constellations [60], where {n1, . . . , n4}6 denotes four
groups of ni orthonormal rays with every squared overlap
between groups equal to 1/6, this means that {5, 5, 5, 1}6
is empty. Since five orthonormal rays fix the sixth, a
five is a complete basis. This resolves Problem 10.3 of
Ref. [61] (SM Sec. 5).
Smaller constellations do exist, however. We give ex-
act algebraic examples of {5, 3, 3, 3}6, {5, 4, 3, 1}6 and
{5, 5, 2, 2}6 (SM Sec. 5). The first had not been found
by numerical searches [60] and was believed to not ex-
ist [57, 59, 77].
B.
Higher dimensions
After six, the smallest open dimensions are now ten
and twelve. Our bound does not pass to multiples of six,
because restricting bases to a six-dimensional subspace
need not preserve orthonormality or unbiasedness, and
dimension twelve already supports five MUBs, more than
the tensor-product count of four [65]. Dimension ten,
where the tensor product of dimensions two and five gives
three MUBs, is the natural next target for the strategy
adopted here: a corner reconstruction of the Hadamard
matrices, a scalar whose maxima can be used to prove
the space connected, and certified local exclusions from
overlapping regions. Proving all, or almost all, order ten
Hadamard matrices obey a strict seed completion from a
dephased 5 × 5 corner would be a first step towards such
a proof. More generally, establishing an upper bound or
specific value for non-prime power dimensions N(d) < d+1
(and thus N(d) < d [11]) would be a major step towards
a complete understanding of MUBs [61].
C.
Physical implications
Our results describe how much freedom complementary
measurements in dimension six have, and that freedom
shrinks as more measurements are added. A pair of com-
plementary measurements is flexible: since X is connected
(Theorem 2), any mutually unbiased pair not involving
Tao’s matrix can be deformed continuously into any other,
up to equivalence, without losing mutual unbiasedness.
Specifically, one basis can be held fixed while the four-
phase reconstruction gives explicit coordinates for the
other along the path. Tao’s matrix is the only exception:
it is an isolated point that no such deformation reaches.
Adding a third measurement removes most of this free-
dom. Pairs that extend to a triple lie in two-parameter
families inside the four-parameter space of pairs, so a
generic pair admits no third. Every triple is equivalent
to a member of one two-parameter family or to a sin-
gle isolated triple, so protocols built on three mutually
unbiased measurements, such as three-basis key distribu-
tion or entropic uncertainty relations, can be optimised
over an explicit, low-dimensional set. Even a single extra
state is too much: strong unextendibility means that no
pure state gives uniform outcome statistics in all three
measurements of any triple.
A fourth measurement is therefore impossible. No four
orthonormal-basis measurements in dimension six can all
be mutually unbiased, even under ideal experimental con-
trol, which rules out saturating quantum random access
code and Bell-correlation benchmarks that require four
MUBs [55, 56]. A system with more distinguishable states
can thus support fewer mutually complementary measure-
ments, as N(5) = 6, N(6) = 3 and N(7) = 8 show, and
dimension six now proves that the tensor-product lower
bound can be exact [10, 65].
V.
METHODS
A.
Four-phase reconstruction
We write an order-six complex Hadamard matrix in
terms of 3×3 blocks as H = ( E B
C D ) and dephase it, so that
its first row and first column consist of ones. The top-left
corner is then fixed by four phases θ = (θ1, θ2, θ3, θ4),
E(θ) =


1
1
1
1 eiθ1 eiθ2
1 eiθ3 eiθ4

,
(12)
and the first row of B and the first column of C also
consist of ones. Orthogonality of the first three rows and
of the first three columns of H fixes the overlap matrices
of B and CT in terms of E [64, 68],
Gh = BB† = 6I3 −EE†,
Gv = CT ¯C = 6I3 −ET ¯E,
(13)
with ¯E the complex conjugate of E. The diagonal entries
of Gh all equal 3, and its off-diagonal entries s = (Gh)21,
t = (Gh)31 and r = (Gh)32 are
s = −(1 + eiθ1 + eiθ2),
t = −(1 + eiθ3 + eiθ4),
r = −(1 + ei(θ3−θ1) + ei(θ4−θ2)).
(14)
The reconstruction invariant R of the main text depends
only on X = |s|2, Y = |t|2, Z = |r|2 and the combinations
p = X + Y + Z,
J = 2 Re(sr¯t).
(15)
Explicitly,
R(E(θ)) = 4g2η −χ2
= 4(27 −3p + J)2(9 −p + J)
−

XY + XZ + Y Z −XY Z−
(p −9)(p −18) + (p −15)J
2,
(16)

## Page 8

8
with g = 27−3p+J, η = 9−p+J, and χ the expression in
square brackets. For a block B with BB† = Gh and unit-
modulus entries, g = | det B|2 and η = | perm B|2. Both
overlap matrices give the same g, η, χ and R, and for R >
0 both are positive definite with g > 0 (Supplementary
Proposition S.2). Equation (16) therefore evaluates R
directly from the four seed phases.
The side blocks.
We write
B =


1
1
1
x1 x2 x3
z1 z2 z3

,
|xj| = |zj| = 1,
(17)
so that BB† = Gh, which requires
3
X
j=1
xj = s,
3
X
j=1
zj = t,
3
X
j=1
zj ¯xj = r.
(18)
For R > 0 these equations have two solutions up to
column permutations, distinguished by the invariant Ψ of
the main text (see Eq. 4), which takes one of the values
Ψ± = (−χ ± i
√
R)/2. The completion H+(θ) uses the
conjugate pair
Ψ(B) = Ψ−,
Ψ(C) = Ψ+.
(19)
To construct B from this choice, set ζ = −Ψ(B)/g =
(χ+i
√
R)/(2g). Since g > 0, this is the root with positive
imaginary part of
ζ2 −χ
g ζ + η = 0,
(20)
whose roots satisfy ζ + ¯ζ = χ/g and |ζ|2 = η. From the
overlap matrix alone we form
P1 = rs2 + ¯r t2 + (3 −Z)st,
P2 = t¯s2 + r2¯t + (3 −Y )r¯s,
P3 = s¯t2 + ¯r2¯s + (3 −X)¯r ¯t,
(21)
and, with (c1, c2, c3) = (9 −Z, 9 −Y, 9 −X), the unit-
modulus numbers
λj = g + cj ¯ζ
Pj
,
j = 1, 2, 3,
(22)
whose denominators are nonzero for R > 0 (Supple-
mentary Proposition S.2). These give the row products
u = x1x2x3 and v = z1z2z3 and the permanent perm B,
u = λ1¯λ2,
v = λ1¯λ3,
perm B = ζλ1,
(23)
consistent with | perm B|2 = |ζ|2 = η.
Each row of B now follows from its sum and prod-
uct. Since the entries have unit modulus, xjxk = u¯xℓ
for distinct j, k, ℓ, so P
j<k xjxk = u¯s, and similarly
P
j<k zjzk = v¯t. The entries of the second and third
rows are therefore the roots of
ξ3 −sξ2 + u¯s ξ −u = 0,
ξ3 −tξ2 + v¯t ξ −v = 0,
(24)
respectively, counted with multiplicity. To assemble the
columns, we fix the order of the xj and choose the order
of the zj satisfying
3
X
j=1
xjzj = st −perm B,
3
X
j=1
¯xjzj = r,
(25)
where the first condition follows from
P
j xj

(P
k zk) =
P
j xjzj + perm B. This determines B uniquely up to
column permutations, including when roots repeat (Sup-
plementary Proposition S.2). The same procedure applied
to Gv with ¯ζ gives CT , and hence C up to row permuta-
tions.
The forced block.
Since g = | det B|2 > 0, B is invert-
ible, and orthogonality between the first and last three
rows of H determines
D = −CE†G−1
h B.
(26)
For the conjugate pair of labels, D has unit-modulus
entries and thus H is a complex Hadamard matrix (Sup-
plementary Proposition S.3). Reversing both labels gives
the other matched completion.
B.
Bounds on reconstructed matrices
We work in X, the space of equivalence classes of order-
six complex Hadamard matrices, with Tao’s isolated class
removed. Here equivalence allows row and column rephas-
ings and permutations. Each class [H] represents a pair
of MUBs via {I6, H/
√
6}.
We measure the distance between two classes through
the phases of their entries. Writing H = eiQH entrywise,
with a real phase matrix QH ∈R6×6, we define
dph([H], [K]) = inf ∥QH −QK∥F ,
(27)
where the infimum runs over all representatives eiQH ∼H
and eiQK ∼K, that is, over row and column rephas-
ings and permutations and over the choice of each phase
modulo 2π, and ∥· ∥F denotes the Frobenius norm.
We choose a central seed θ0 ∈T4 and describe nearby
seeds using four real parameters w = (w1, . . . , w4):
θ(w) = θ0 + Mθ0w,
∥w∥2 ≤rH,
(28)
Here rH is the chosen radius of the ball. The point w = 0
gives the central seed, and the invertible 4×4 matrix Mθ0
maps w to an ellipsoid of seed angles centered around θ0.
For each w in the ball, we reconstruct the order-six
Hadamard matrix for the seed θ(w) by computing B, C
as above and D from Eq. (26), choosing Ψ(C) = Ψ(B)
with Im Ψ(B) > 0. This is the other matched completion,
H+(−θ(w)): the stored balls use this orientation through-
out, and since the cover includes conjugates (and, by the
block exchange of SM Sec. 1 d, either orientation reaches
every class), nothing below depends on the choice. Let

## Page 9

9
Q(w) be its phase matrix, with row and column phases
removed by the projection in Supplementary Information,
section 2 a.
Using interval arithmetic, we verify that
Im Ψ(B) keeps one sign throughout the closed ellipsoid.
This gives R = 4(Im Ψ(B))2 > 0 there, and the same
matched completion at every seed, so that one enclosure
Q(w) = P + Uw + ν(w),
∥w∥2 ≤rH,
ν(w) ∈R6×6,
∥ν(w)∥F ≤n,
(29)
can describe every Hadamard matrix reconstructed from
the ellipsoid. Here P is a stored finite precision approx-
imation of the center phases Q(0), and U : R4 →R6×6
a finite precision approximation of their linear change
with w. The remainder ν(w) = Q(w) −P −Uw collects
the nonlinear variation and the differences between these
approximations and the exact values, and n bounds its
Frobenius norm over the whole ball. The radius rH thus
bounds the four seed parameters, while the enclosure
bounds all 36 entry phases. The ellipsoid, the reconstruc-
tion choice and the enclosure bounds are stored in the
certificates we provide [75].
To obtain n, we start from a quadratic approximation
of the completion and solve independent combinations
of the row-orthogonality equations for a correction that
leaves the seed fixed.
Bounds on the quadratic term,
the correction and rounding then give n (Supplementary
Information, section 2 b).
C.
Fourier neighborhood
The pair {I6, F6/
√
6} is already known not to belong
to a quartet [27, 28]. No strict seed ball contains F6,
because every corner of F6 has R = 0, so we add a sepa-
rate parameterized patch through F6, whose image lies
within phase distance 0.1636 of F6. We classify every
triple on this patch, and exclude quartets (by an exact,
Lean-formalized cover) on the larger ball of phase radius
7/40 around F6, which contains it. The reconstruction, ex-
clusion and openness bounds are given in Supplementary
Information, section 2 c.
D.
Representatives of all MUB triples and the
order-three symmetry
Up to equivalence, a triple of MUBs can be written
as {I6, U2, U3}, with H =
√
6 U2 and K =
√
6 U3 in the
notation of the main text. Its three transition matrices, H,
K and H†K/
√
6, are all Hadamard. Below, bFn = Fn/√n
is the normalized Fourier matrix and ω = e2πi/3.
The isolated Fourier triple is the tensor product of qubit
and qutrit MUB triples,
U2 = bF2 ⊗bF3,
U3 = [diag(1, i) bF2] ⊗[diag(1, ω2, ω2) bF3].
(30)
The continuous two-parameter family is [23, 28]
U2 =
1
√
2
 bF3
D bF3
bF3 −D bF3

,
U3 =
1
√
2

R bF3 −DS† bF3
S bF3
DR† bF3

,
(31)
where the diagonal matrices D, R, S are given explicitly as
functions of two seed coordinates (θ1, θ2) in SM Sec. 3 h.
Both of these types of triple have an order-three sym-
metry: a unitary T with T 3 = I6 that maps each of the
three bases to itself. It keeps every vector of one basis
fixed up to a phase, and cycles the vectors of each of the
other two bases in two groups of three. Up to equivalence,
we may take the basis that T keeps fixed to be I6. A
unitary that fixes every standard basis vector up to a
phase is diagonal, and here its diagonal entries are the
three cube roots of unity, each appearing twice. Ordering
the coordinates accordingly,
T = diag(1, 1, ω, ω, ω2, ω2).
(32)
Let {I6, H/
√
6, K/
√
6} be a triple on which T acts
in this way. Label rows by (t, a), where t ∈Z3 picks an
eigenspace of T and a ∈Z2 one of its two coordinates, and
columns by (s, b), where b ∈Z2 picks a three-cycle and
s ∈Z3 a position in it. After row and column rephasings,
Hta,sb = ωts(−1)abxb
t,
Kta,sb = ωts(−1)abyb
t
(
ut,
a = 0,
vt,
a = 1,
(33)
with twelve unit phases xt, yt, ut, vt. These formulas al-
ready make H and K Hadamard and the columns of
H†K/
√
6 orthogonal, so it remains to impose unit mod-
ulus on the entries of H†K/
√
6. This matrix consists of
four circulant 3 × 3 blocks, and a discrete Fourier trans-
form reduces the conditions to equations in their Fourier
sums. Generic solutions give the continuous family of
Eq. (31). The exceptional solutions have upper circulant
blocks with first rows ω±s2+ls, l ∈Z3, up to constant
phases, and give either the continuous family again or
the isolated triple of Eq. (30). All degenerate parameter
values are included (SM Sec. 3 e).
E.
Local triple classification and coverage
We treat one parameter ball of the cover at a time
(Sec. V B). By Sec. V D, it suffices to show that every
triple {I6, H/
√
6, K/
√
6} with H reconstructed from the
ball either does not exist or has the symmetry T (in four
balls, every such triple whose first transition has the least
ΓF ; see Ordering below).
Where the tests below are
inconclusive on the whole ball, we subdivide its enclosing
box in w (see Eq. (28)) into four-dimensional parameter
cells and repeat them on each cell. For about four-fifths

## Page 10

10
of the seed balls, the tests exclude every completing basis
K, so {I6, H/
√
6}, with H reconstructed from the ball,
cannot extend to a triple.
1. Find every vector unbiased to I6 and H/
√
6.
Each
column of K/
√
6 is a vector with entries eiϕj/
√
6, with
ϕ1 = 0. Writing Hjk = eiQjk, unbiasedness to H/
√
6
requires
fk(ϕ, Q) = 1
6

6
X
j=1
ei(ϕj−Qjk)

2
−1 = 0,
k = 1, . . . , 6.
(34)
We cover the five phases ϕ2, . . . , ϕ6 by closed vector phase
boxes, and discard a box when verified bounds, uniform
over every H in the ball or cell (Sec. V B), show that
these equations have no solution in it. The retained boxes
are grouped into labels, each small enough to contain no
two orthogonal vectors, so the columns of a completing
basis lie in six distinct labels. We call such a choice of
six labels a pattern, and keep every pattern that passes
the pairwise orthogonality tests on all fifteen pairs. These
tests follow OpenAI’s approach [70] (SM Sec. 2 d).
2. Exclude or classify each pattern.
Pairwise tests do
not show that six columns can be chosen consistently.
Write F = 0 for the full set of real orthogonality and
unbiasedness equations of the triple.
Throughout, H
ranges over the ball or cell, and all six columns are tested
against the same H. Each pattern is resolved by one of
the following.
• Exclusion. The pattern’s boxes are subdivided and
the pairwise tests repeated. A box is removed when
it is incompatible with every box of some other label,
and the pattern is excluded when no six compati-
ble boxes remain. Alternatively, a verified bound
yT F > 0 for a fixed real vector y excludes it (SM
Sec. 3 c).
• Normal-form localisation. Near the continuous fam-
ily, two directions of the column phases barely affect
the equations to first order. About a numerical
reference close to a triple, we separate these two di-
rections from the other 28, and remove the leading
quadratic and cubic influence of these two direc-
tions on the 28 by an invertible change of variables,
bounding what remains. Verified bounds on the
remaining terms, which include the variation of H
and do not assume that the reference is exact, con-
fine every solution to a small region. Boxes outside
it are discarded, and the pattern goes to the next
test with these tighter bounds (SM Sec. 3 d).
• Symmetry. We propose an anchor basis and a col-
umn ordering for which the symmetry, conjugated
into that basis, should cycle the vectors of the other
two bases in two groups of three. The proposed
action preserves F, and verified derivative bounds
show that the phase distance ε of any solution from
these cyclic relations satisfies ε ≤qε with q < 1.
Hence ε = 0, and every triple in the pattern has the
symmetry (SM Eq. (A.106)). This does not assert
that a triple exists.
• Ordering. In four of the 2,775 seed balls, patterns
along a nearly flat direction are not resolved by the
tests above at the cell sizes used. There a pattern
may instead be discharged by the score ΓF of SM
Eq. (A.97), which is invariant under equivalence,
transposition and conjugation. Specifically, if one of
the other two transitions has a score strictly below
ΓF (H) throughout the pattern, the pattern contains
no triple whose first transition has the least score
of the three (SM Lemma S.1).
3. Verify coverage.
A parameter cell is discarded only
when it is proved to lie strictly outside the original ball,
and each retained cell is identified with the ball’s recon-
struction branch (SM Sec. 2 e). On every retained cell,
every pattern is excluded, shown to be symmetric or, in
the four balls above, discharged by ordering. To see that
no triple is missed, order its bases so that the transition
between the first two has the least ΓF of the three. This
transition is not Tao’s matrix, since that matrix admits
no third basis [29], so it has a representative in the cover,
where the steps above classify every triple with this or-
dering. Together with the classification of pairs and the
exclusion of quartets, this gives Theorem 3.
ACKNOWLEDGEMENTS
M.C.W. acknowledges the hospitality of the Center for
Computational Quantum Physics at the Flatiron Institute,
a division of the Simons Foundation.
AI assistance and author contributions.
OpenAI’s
ChatGPT 6 Astra and Claude Opus 5.5 assisted signifi-
cantly in developing the proof. M.C.W. and J.T. directed
the AI agents in a search for a cover-based proof excluding
four MUBs based on the four-dimensional coordinates of
Hadamard matrices. The authors reviewed the mathe-
matical arguments and methods developed by the agentic
systems, and refined them with a view towards simplicity
and efficiency. The authors prepared the manuscript and
are responsible for its content.
DATA AVAILABILITY AND VERIFICATION
All code and data are available at https://github.
com/JoeyT1994/NoFourMUBS.
The repository contains
the Lean formalisation and the certifiers, and follows
the order of this manuscript: from the four-phase recon-
struction and connectedness theorems to the phase-ball
cover, the exclusion of quartets and the classification of
triples. The certificates for the triple classification, includ-
ing those for the ball at F6, are attached to the release
tc-verification-2026-11-04. SM Table I summarizes
how each result is verified.

## Page 11

11
Phase-ball cover and quartet exclusion.
Two indepen-
dent checkers, one using Arb ball arithmetic [78] and one
written in Julia, verify from the stored data that the
2,775 seed balls and the ball at F6 cover every non-Tao
class: the enclosure of each ball, and the 117,391 bound-
ary caps through which every ball’s boundary transfers
into another. The same checkers also verify the exclusion
of quartets on every seed ball. At F6, they check that
the chart lies within phase distance 7/40 of F6, where
quartets are excluded by an exact, Lean-formalized cover.
The complete check took about 33 minutes on a 128-core
node in Arb, and 67 minutes on a 64-core node in Julia.
Triple classification.
On the same phase-ball cover,
each of the 2,775 seed balls has its own certificate for its
triples, 3.3 GB in total, and the ball at F6 is classified
by a separate calculation whose 383,829 shell verdicts are
also release assets. The certifier reruns the tests described
in the Methods on each ball using only the data stored in
its certificate, recomputing every bound in Arb or exact
arithmetic, apart from a few floating-point comparisons
in the graph-search tests that carry proved error margins
(SM Sec. 3 g). For 2,373 of the phase balls, the tests close
the whole ball at once, and checking takes about 20 s
on one core. The other 402 need refining into smaller
cells, so their certificates are dyadic trees, with a median
size of 2.5 MB and a median check of about 90 s on one
128-core node. Checking all 2,775 took about 900 core-
hours, under five hours on sixteen nodes of the Flatiron
Institute’s Rusty supercomputer.
[1] J. Schwinger, Unitary operator bases, Proceedings of the
National Academy of Sciences 46, 570 (1960).
[2] I. D. Ivonovic, Geometrical description of quantal state
determination, Journal of Physics A: Mathematical and
General 14, 3241 (1981).
[3] W. K. Wootters and B. D. Fields, Optimal state-
determination by mutually unbiased measurements, An-
nals of Physics 191, 363 (1989).
[4] H. Maassen and J. B. M. Uffink, Generalized entropic
uncertainty relations, Phys. Rev. Lett. 60, 1103 (1988).
[5] N. J. Cerf, M. Bourennane, A. Karlsson, and N. Gisin,
Security of quantum key distribution using d-level systems,
Phys. Rev. Lett. 88, 127902 (2002).
[6] C. Spengler, M. Huber, S. Brierley, T. Adaktylos, and
B. C. Hiesmayr, Entanglement detection via mutually
unbiased bases, Phys. Rev. A 86, 022311 (2012).
[7] T. Durt, B.-G. Englert, I. Bengtsson, and K. Życzkowski,
On mutually unbiased bases, International Journal of
Quantum Information 08, 535 (2010).
[8] W. Tadej and K. Życzkowski, A concise guide to com-
plex hadamard matrices, Open Systems & Information
Dynamics 13, 133 (2006).
[9] Bandyopadhyay, Boykin, Roychowdhury, and Vatan, A
new proof for the existence of mutually unbiased bases,
Algorithmica 34, 512 (2002).
[10] G. L. Mullen, A. Poli, and H. Stichtenoth, eds., Fi-
nite Fields and Applications (Springer Berlin Heidelberg,
Berlin, Heidelberg, 2004).
[11] M. Weiner, A gap for the maximum number of mutually
unbiased bases, Proceedings of the American Mathemati-
cal Society 141, 1963 (2013), 0902.0635.
[12] V. D’Ambrosio, F. Cardano, E. Karimi, E. Nagali, E. San-
tamato, L. Marrucci, and F. Sciarrino, Test of mutually
unbiased bases for six-dimensional photonic quantum sys-
tems, Scientific Reports 3, 2726 (2013).
[13] G. Zauner, Orthogonale Lateinische Quadrate und Anord-
nungen, Verallgemeinerte Hadamard-Matrizen und Un-
abhängigkeit in der Quanten-Wahrscheinlichkeitstheorie
[English: Orthogonal Latin Squares and Arrays, Gener-
alized Hadamard Matrices and Independence in Quan-
tum Probability Theory], Diplomarbeit, Universität Wien
(1991).
[14] G. Zauner, Quantendesigns: Grundzüge einer nichtkom-
mutativen Designtheorie, Ph.D. thesis, University of Vi-
enna (1999), english translation: International Journal of
Quantum Information 9, 445–507 (2011).
[15] A. I. Kostrikin, I. A. Kostrikin, and V. Ufnarovski, Or-
thogonal decompositions of simple Lie algebras (type An),
Trudy Matematicheskogo Instituta imeni V. A. Steklova
158, 105 (1981), english translation: Proceedings of the
Steklov Institute of Mathematics 158, 113–129 (1983).
[16] W. K. Wootters and B. D. Fields, Searching for mutually
unbiased observables, in Bell’s Theorem, Quantum Theory
and Conceptions of the Universe, edited by M. Kafatos
(Springer Netherlands, Dordrecht, 1989) pp. 65–67.
[17] O. Krueger and R. F. Werner, Some open problems
in quantum information theory (2005), arXiv:quant-
ph/0504166 [quant-ph].
[18] P. Horodecki, L. Rudnicki, and K. Życzkowski, Five open
problems in quantum information theory, PRX Quantum
3, 010101 (2022).
[19] I. Bengtsson, W. Bruzda, Å. Ericsson, J.-Å. Larsson,
W. Tadej, and K. Życzkowski, Mutually unbiased bases
and hadamard matrices of order six, Journal of Mathe-
matical Physics 48, 052106 (2007).
[20] K. Beauchamp and R. Nicoara, Orthogonal maximal
abelian *-subalgebras of the 6×6 matrices, Linear Algebra
and its Applications 428, 1833 (2008).
[21] M. Matolcsi and F. Szöllősi, Towards a classification of
6 × 6 complex hadamard matrices, Open Systems & In-
formation Dynamics 15, 93 (2008).
[22] A. J. Skinner, V. A. Newell, and R. Sanchez, Unbi-
ased bases (hadamards) for six-level systems: Four ways
from fourier, Journal of Mathematical Physics 50, 012107
(2009).
[23] F. Szöllősi, A two-parameter family of complex Hadamard
matrices of order 6 induced by hypocycloids, Proc. Amer.
Math. Soc. 138, 921 (2010).
[24] B. R. Karlsson, Three-parameter complex hadamard ma-
trices of order 6, Linear Algebra and its Applications 434,
247 (2011).
[25] N. Barros e Sá and I. Bengtsson, Families of complex
hadamard matrices, Linear Algebra and its Applications
438, 2929 (2013).

## Page 12

12
[26] A. Bondal and I. Zhdanovskiy, Orthogonal pairs and mu-
tually unbiased bases, Journal of Mathematical Sciences
216, 23 (2016).
[27] M. Grassl, On sic-povms and mubs in dimension 6 (2009),
arXiv:quant-ph/0406175 [quant-ph].
[28] P. Jaming, M. Matolcsi, P. Móra, F. Szöllősi, and
M. Weiner, A generalized pauli problem and an infinite
family of mub-triplets in dimension 6, Journal of Physics
A: Mathematical and Theoretical 42, 245305 (2009).
[29] S. Brierley and S. Weigert, Constructing mutually un-
biased bases in dimension six, Phys. Rev. A 79, 052316
(2009).
[30] D. McNulty and S. Weigert, All mutually unbiased prod-
uct bases in dimension 6, Journal of Physics A: Mathe-
matical and Theoretical 45, 135307 (2012).
[31] D. McNulty and S. Weigert, On the impossibility to extend
triples of mutually unbiased product bases in dimension
six, International Journal of Quantum Information 10,
1250056 (2012).
[32] D. McNulty and S. Weigert, The limited role of mutually
unbiased product bases in dimension 6, Journal of Physics
A: Mathematical and Theoretical 45, 102001 (2012).
[33] M. Aschbacher, A. M. Childs, and P. Wocjan, The limita-
tions of nice mutually unbiased bases, Journal of Algebraic
Combinatorics 25, 111 (2007).
[34] P. O. Boykin, M. Sitharam, P. H. Tiep, and P. Wocjan,
Mutually unbiased bases and orthogonal decompositions
of Lie algebras, Quantum Information and Computation
7, 371 (2007).
[35] L. Chen and L. Yu, Product states and schmidt rank
of mutually unbiased bases in dimension six, Journal
of Physics A: Mathematical and Theoretical 50, 475304
(2017).
[36] D. McNulty and S. Weigert, Comment on ‘product states
and schmidt rank of mutually unbiased bases in dimension
six’, Journal of Physics A: Mathematical and Theoretical
58, 168001 (2025).
[37] M. Liang and L. Chen, Reply to comment on ‘product
states and schmidt rank of mutually unbiased bases in
dimension six’, Journal of Physics A: Mathematical and
Theoretical 58, 168002 (2025).
[38] D. Goyeneche, A new method to construct families of
complex hadamard matrices in even dimensions, Journal
of Mathematical Physics 54, 032201 (2013).
[39] Y. Huang, M. Liang, and L. Chen, Order-six chms contain-
ing exactly three distinct elements, Quantum Information
& Computation 26, 1 (2026).
[40] P. Jaming, M. Matolcsi, and P. Móra, The problem of
mutually unbiased bases in dimension 6, Cryptography
and Communications 2, 211 (2010).
[41] M. Matolcsi, A fourier analytic approach to the problem
of mutually unbiased bases, Studia Scientiarum Mathe-
maticarum Hungarica 49, 482 (2012).
[42] A. S. Maxwell and S. Brierley, On properties of karlsson
hadamards and sets of mutually unbiased bases in dimen-
sion six, Linear Algebra and its Applications 466, 296
(2015).
[43] M. Matolcsi and M. Weiner, An improvement on the
delsarte-type lp-bound with application to mubs, Open
Systems & Information Dynamics 22, 1550001 (2015).
[44] M. N. Kolountzakis, M. Matolcsi, and M. Weiner, An
application of positive definite functions to the problem
of MUBs, Proceedings of the American Mathematical
Society 146, 1143 (2018).
[45] A. S. Bandeira, N. Doppelbauer, and D. Kunisky, Dual
bounds for the positive definite functions approach to
mutually unbiased bases, Sampling Theory, Signal Pro-
cessing, and Data Analysis 20, 18 (2022).
[46] G. McConnell, H. Spencer, and A. Tahir, Evidence for
and against Zauner’s MUB conjecture in C6, Quantum
Information and Computation 21, 721 (2021).
[47] M. Reimpell and R. F. Werner, Meaner king uses biased
bases, Phys. Rev. A 75, 062334 (2007).
[48] P. Butterley and W. Hall, Numerical evidence for the max-
imum number of mutually unbiased bases in dimension
six, Physics Letters A 369, 5 (2007).
[49] P. Raynal, X. Lü, and B.-G. Englert, Mutually unbiased
bases in six dimensions: The four most distant bases,
Phys. Rev. A 83, 062303 (2011).
[50] D. Goyeneche, Mutually unbiased triplets from non-affine
families of complex hadamard matrices in dimension 6,
Journal of Physics A: Mathematical and Theoretical 46,
105301 (2013).
[51] J. Batle, A. Farouk, M. Naseri, and M. Elhoseny, New
approach to finding the maximum number of mutually
unbiased bases in c6, Applied Mathematics &; Information
Sciences 10, 2077 (2016).
[52] B. Gültekin, S. B. Samuel, and Z. Gedik, Generalized
numerical construction of mubs: a group theoretical in-
vestigation, Journal of Physics A: Mathematical and The-
oretical 59, 365303 (2026).
[53] A. Fatah, I. McLoughlin, and S. Ghafoor, A repro-
ducible software workflow for unanchored approximate
mub optimization: A case study in dimension six (2026),
arXiv:2607.10615 [cs.MS].
[54] H. Führ and Z. Rzeszotnik, On biunimodular vectors for
unitary matrices, Linear Algebra and its Applications
484, 86 (2015).
[55] M. P. Colomer, L. Mortimer, I. Frérot, M. Farkas, and
A. Acín, Three numerical approaches to find mutually
unbiased bases using Bell inequalities, Quantum 6, 778
(2022).
[56] E. A. Aguilar, J. J. Borkała, P. Mironowicz, and
M. Pawłowski, Connections between mutually unbiased
bases and quantum random access codes, Phys. Rev. Lett.
121, 050501 (2018).
[57] S. Brierley and S. Weigert, Mutually unbiased bases and
semi-definite programming, Journal of Physics: Confer-
ence Series 254, 012008 (2010).
[58] S. Gribling and S. Polak, Mutually unbiased bases: poly-
nomial optimization and symmetry, Quantum 8, 1318
(2024).
[59] L. Mortimer, Mutually unbiased bases as a commuting
polynomial optimization problem, Phys. Rev. A 112,
042211 (2025).
[60] S. Brierley and S. Weigert, Maximal sets of mutually
unbiased quantum states in dimension 6, Phys. Rev. A
78, 042312 (2008).
[61] D. McNulty and S. Weigert, Mutually Unbiased Bases in
Composite Dimensions – A Review, Quantum 10, 2051
(2026).
[62] Á. K. Matszangosz and F. Szöllősi, A characterization
of complex hadamard matrices appearing in families of
mub triplets, Designs, Codes and Cryptography 92, 4313
(2024).
[63] M. Matolcsi, Á. K. Matszangosz, D. Varga, and M. Weiner,
Triplets of mutually unbiased bases, Journal of Algebraic

## Page 13

13
Combinatorics 63, 26 (2026).
[64] M. Cárdenes Wuttig and J. Tindall, A complete classifi-
cation of complex hadamard matrices of order six (2026),
arXiv:2608.18053 [quant-ph].
[65] M. Cárdenes Wuttig and J. Tindall, More mutually unbi-
ased bases (2026), arXiv:2609.40311 [quant-ph].
[66] H.-Y.
Sun,
Mutually
unbiased
bases:
common
states, completion, and extension obstructions (2026),
arXiv:2610.12180 [quant-ph].
[67] A. Ranchin, A new non-affine family in the karlsson-
szollosi intersection (2026), arXiv:2610.33207 [quant-ph].
[68] F. Szöllősi, Complex hadamard matrices of order 6: a four-
parameter family, Journal of the London Mathematical
Society 85, 616 (2012).
[69] J. Wu, Z. Liu, and S. Wu, Numerical search for extensions
of tensor-product mutually unbiased bases in non-prime-
power composite dimensions up to 100, Information 17,
10.3390/info17080796 (2026).
[70] OpenAI, The maximum number of mutually unbiased
bases in dimension six, OpenAI Math Release preprint
OAI:The-maximum-number-of-mutually-unbiased-bases-
in-dimension-six-September-24-2026 (2026).
[71] M. Matolcsi, Z. I. Ruzsa, and M. Weiner, Systems of
mutually unbiased hadamard matrices containing real and
complex matrices, Australasian Journal of Combinatorics
55, 35 (2013).
[72] OpenAI, Exact Fourier certificates for complex Hadamard
matrices of order six, OpenAI Math Release preprint
OAI:Exact-Fourier-certificates-for-complex-Hadamard-
matrices-of-order-six-September-24-2026 (2026).
[73] L. d. Moura and S. Ullrich, The lean 4 theorem prover
and programming language, in Automated Deduction –
CADE 28, edited by A. Platzer and G. Sutcliffe (Springer
International Publishing, Cham, 2021) pp. 625–635.
[74] B. R. Karlsson, H2-reducible complex hadamard matrices
of order 6, Linear Algebra and its Applications 434, 239
(2011).
[75] M. Cárdenes Wuttig and J. Tindall, Using topology to re-
veal all mutually unbiased bases in dimension six: proofs,
certificates and Lean formalisation, https://github.com/
JoeyT1994/NoFourMUBS (2026), gitHub repository, ac-
cessed November 3, 2026.
[76] O. Andersson and I. Bengtsson, Clifford tori and unbiased
vectors, Reports on Mathematical Physics 79, 33 (2017).
[77] S. Weigert and T. Durt, Affine constellations without
mutually unbiased counterparts, Journal of Physics A:
Mathematical and Theoretical 43, 402002 (2010).
[78] F. Johansson, Arb: Efficient arbitrary-precision midpoint-
radius interval arithmetic, IEEE Transactions on Com-
puters 66, 1281 (2017).
[79] M. Liang, L. Chen, F. Long, and X. Qiu, The non-H2-
reducible matrices and some special complex Hadamard
matrices, Quantum Information Processing 23, 278
(2024).
[80] R. Krawczyk, Newton-algorithmen zur bestimmung von
nullstellen mit fehlerschranken, Computing 4, 187 (1969).
[81] W. Tadej and K. Życzkowski, Defect of a unitary matrix,
Linear Algebra and its Applications 429, 447 (2008).
[82] D. Singer, A bijective proof of borchardt’s identity, The
Electronic Journal of Combinatorics 11, R48 (2004).

## Page 14

14
Table I summarizes how each of the major results in this work is verified.
Result
How it is verified
File location
Reconstruction and connectedness
(Theorems 1 and 2)
Exact algebra and certificates, fully formalized in Lean MinimalReconstruction/,
Connectedness/, lean/
The seed balls, the Fourier chart and
their symmetry images cover every
non-Tao class
Interval arithmetic, checked by two independent pro-
grams in Arb and Julia
PhaseCover/
No four MUBs exist
The above Arb and Julia programmes exclude quartets
in every seed ball. Meanwhile, an exact cover formalized
in Lean excludes them near F6, and Lean then derives
N(6) = 3 under the atlas hypotheses checked by Arb
and Julia
QuartetExclusion/, lean/
Triples
on
2,771
seed
balls
and
minimum-transition triples on the
other four are of known type
One certificate per ball, checked in Arb and exact arith-
metic, with binary64 bounds for Stage C
TripleClassification/
Every triple near F6 is of known type A certified core, the two crossings and a shell of cells,
checked in Arb and exact arithmetic, with the same
Stage C bounds
TripleClassification/
Fourier vanishing (Proposition S.8)
Exact identities of the reconstruction, formalized in Lean MinimalReconstruction/,
lean/
Table I. How each of the major results in this work is verified and where the corresponding files can be found on the corresponding
Github repository.
1.
Proofs of the reconstruction and connectedness theorems
This section proves the two global results of the main text. We first find the positive local maxima of R on the seed
torus and join them by explicit paths of strict seeds, so that the strict seeds form a connected set (Sec. 1 a). We then
construct the two side blocks and the forced fourth block at every strict seed, and show that the completion is unique
and continuous (Sec. 1 b). Section 1 c shows that the only classes not reached in this way are those of F6 and Tao’s
matrix, and Sec. 1 d combines these results.
Theorem 1 (Minimal four-phase reconstruction; restated)
For every strict seed θ, the matched completion H+(θ) exists and is unique up to equivalence, and its class depends
continuously on θ. Every complex Hadamard matrix of order six outside the equivalence classes of Tao’s matrix and F6
is equivalent to H+(θ) for some strict seed θ.
Theorem 2 (Connectedness; restated)
The space X of non-Tao order-six Hadamard classes is connected.
a.
Positive maxima and connected strict seeds
Every component of Ω= {θ ∈T4 : R(θ) > 0} contains a positive local maximum, and we join all maxima.
Use two ordered triples of unit phases, each with product one:
E(e, o) =


1
1
1
1 e1/o2 o1/e3
1 o1/e2 e1/o3

.
(A.35)
For (a, b, c, d) = (eiθ1, eiθ2, eiθ3, eiθ4), take e = (ad, b, c)/τ, o = (bc, d, a)/τ, τ 3 = abcd. The traces U = P ek, V = P ok
range independently over
∆(z) = |z|4 + 18|z|2 −8 Re(z3) −27 ≤0,
∂{∆≤0} = {2eit + e−2it}.
(A.36)
The cubic λ3 −Uλ2 + ¯Uλ −1 recovers the first triple up to ordering, and similarly for V . Roots vary continuously
with the trace, including coincidences, and the map from triple phases to seed phases has determinant three. Thus a
seed maximum is also a maximum in U, V .

## Page 15

15
Proposition S.1 (Positive local maxima). The positive local maxima of R are the eighteen seeds obtained by row and
column permutations and dephasing of
E∗=


1
1
1
1
eiα
e2iα
1 e−iα e−2iα

,
α = arccos(1/4),
R(E∗) = 313
212 .
(A.37)
They all attain the global maximum.
Proof. We consider interior and boundary traces in ∆≤0; this boundary differs from R = 0. Put A = U + V ,
B = U −V , u = |A|2, v = |B|2. Then
g = 2v −3u,
η = v −2u,
χ = 1
2(3u −v)(v −u + 12) −2 Re(AB2).
(A.38)
If ∆(U) < 0 and ∆(V ) < 0, both traces can vary freely near the point, and R > 0 gives v > 2u. If χ = 0,
∂vR = 4(2v −3u)(6v −11u) > 0. If A = 0, rotating B to √v and varying A = a gives ∂aR = −2v2(v + 12) < 0.
Otherwise ∂ϕR = −4χv√u sin ϕ, where ϕ = arg(AB2), so ϕ = 0 or π at a positive critical point. The R-preserving
rotation (A, B) 7→(e−2iτA, eiτB) gives real A = a ̸= 0 and B = √v, with
f(a, v) = 4(2v −3a2)2(v −2a2) −
 1
2(3a2 −v)(v −a2 + 12) −2va
2 .
(A.39)
Eliminating v from fa = fv = 0 leaves, apart from R = 0,
9a6 −135a5 + 854a4 −2838a3 + 5070a2 −4392a + 1296 = 0.
(A.40)
Starting with this polynomial and its derivative, take the negative remainders of successive polynomial divisions.
The number of sign changes drops by two from −∞to +∞. Since the polynomial is positive for a ≤0, both real roots
are positive. Substitution into fa = fv = 0 gives χ < 0 at both. The variation A = aeiε has R′′ = −4χav > 0, so
neither is a maximum.
Suppose ∆(U) = 0 at a smooth boundary point while ∆(V ) < 0. The same rotation preserves R and gives
Uτ = (e−2iτA + eiτB)/2. If the derivative of ∆(Uτ) at zero is nonzero, one sign of τ moves Uτ inside, reducing to the
preceding case. If that derivative vanishes, write U = 2z + z−2 and V = rz −(r + 1)z−2, with |z| = 1 and r ∈R. Then
d2
dτ 2 ∆(Uτ)

0 = −9(r + 2)2(2 −z3 −z−3)2/2 < 0, so small nonzero τ again moves Uτ inside. Equality requires three
coincident phases or the other trace on the boundary. For three coincident phases, take U = 3, V = x + iy. At positive
R, ∂yR = 0 forces y = 0 and −1 < x < −4/5, where ∂xR < 0.
With both traces on the boundary, set c = cos((t −s)/2), h = cos(3(t + s)/2) for U = 2eit + e−2it, V = 2eis + e−2is.
Then
R = −256(2c2 + 1)2(8c4 + 4c3h −4c2 + 1)2(16c4 + 16c3h + 4c2h2 −4c2 −4ch −1).
(A.41)
At |c| = 1, R ≤0; at c = 0 the only critical point is the saddle (0, 0). For c ̸= 0, elimination in the interior gives
(4c2 −1)(2c2 −1)(16c4 −4c2 −1) = 0. The first two factors give R = 0. The positive case of the last has c2 = (1+
√
5)/8,
h = 4c3 −3c. At its representative V = 3, cos t = (
√
5 −3)/4, splitting the repeated phases by U(ε) = 2eit cos ε + e−2it
gives R′′(0) = 330(23
√
5 −51) > 0. On h = 1, positivity requires −1/2 < c < 1/2; the same polynomial root count
for Rc(c, 1) leaves only c = 1/4. The case h = −1, c = −1/4 gives the same traces. Ordering the triples gives the
eighteen seeds below. A global maximum is positive and must be among them, so permutation invariance proves the
proposition.
Joining the maxima.
To join the maxima through R > 0, let e(i)(t) have entry e−2it at position i and eit elsewhere,
and let θij(t, s) be the seed of E(e(i)(t), e(j)(s)). The 3 × 3 positions and two signs of α give the eighteen distinct
maxima:
θij(α, −α),
θij(−α, α),
i, j = 1, 2, 3.
(A.42)
Join each along θij(t, −t) to t = ±π/2. For c = cos t ∈[0, 1/4],
R(θij(t, −t)) = 256(1 −2c)(1 + 2c)5(1 + 2c2)2(4c3 −2c + 1)2 > 0.
(A.43)
The endpoints lie on the nine curves {θij(t, t + π)}, where R = 256. For i = j = 1 the entries are (z, −z, −z, z),
z = −e−3it, giving the main-text curve. At (t, s) = (0, π) all curves with fixed j meet because e = (1, 1, 1); at (π, 0) all
with fixed i meet because o = (1, 1, 1). Thus all nine curves and eighteen maxima are joined. Hence Ωis connected
and, being open in four phase coordinates, path connected.

## Page 16

16
b.
Reconstruction of the side blocks
We write H[I, J] for the submatrix with row set I and column set J, both in increasing order, where Ic, Jc denote
their complements in {1, . . . , 6}.
Use the overlaps and invariants of Methods Eqs. (14)–(16), writing z = −Ψ(S)/g for the reconstruction value ζ. At
a strict seed,
z± = χ ± i
√
R
2g
= −Ψ∓
g .
(A.44)
For the main-text family H(t) =

F3
F3
F3D(t) −F3D(t)

, with D(t) = diag(1, eit, 1) and 0 ≤t ≤π/2, take I = {2, 4, 6}
and J = {1, 3, 5}. Then
Ψ(H(t)[I, Jc]) = −3e−2it(2eit −1)3 = Ψ(H(t)[Ic, J]).
(A.45)
Its imaginary part is −6 sin t(1 + cos t) < 0 for t > 0. Hence R = 144 sin2 t(1 + cos t)2 > 0, giving a strict corner with
both blocks and opposite signs. This supplies the starting point for existence below and the path to F6 at t = 0.
For either overlap matrix G in Methods Eq. (13), use its s, t, r, X, Y, Z and the reconstruction formulas in Methods.
Here Pj, cj, λj for j = 1, 2, 3 denote the corresponding Methods quantities with ζ = z, where z is a root from Eq. (A.44).
For R > 0 the denominators are nonzero and |λj| = 1, as shown below. A unit-entry block with BB† = G satisfies
g = | det B|2,
η = | perm B|2,
χ = −2 Re Ψ(B),
|Ψ(B)|2 = g2η.
(A.46)
Proposition S.2 (Reconstruction of B and C). For R(θ) > 0, both overlap matrices (Methods) are positive definite,
g > 0, and each root determines a block with the required overlap matrix and entries of magnitude one, unique up to
column phases and permutations. Construct C by applying this to CT . Equations (A.46) and (6) also hold at g = 0;
only z requires g > 0.
Proof. Expanding after multiplying by products of the unit entries proves the identities without assuming g > 0. For
R > 0, η + | det E|2 = 36 −4p and g = η + 2(9 −p) give p < 9, g > 0. The principal minors of the overlap matrix
3, 9 −X, g are positive. Also,
|Pj|2 = g2 + cjχ + c2
jη = η

cj + χ
2η
2
+ R
4η > 0,
(A.47)
which gives |λj| = 1 using z + ¯z = χ/g and |z|2 = η. To prove existence, write a block with first row (1, 1, 1) as S(ϕ),
where ϕ gives the six remaining phases. Its overlap map and, by differentiation, its Jacobian are
γ(ϕ) = (Re s, Im s, Re t, Im t, Re r, Im r),
| det Dγ(ϕ)| = 1
4| Im Ψ(S(ϕ))|,
(A.48)
Fix Ψ(B) = Ψ−, Ψ(C) = Ψ+. The nonzero Jacobians make the seeds admitting both blocks open in Ω. Compactness
of the normalized block phases makes this set closed: limits satisfy the overlap equations and retain the chosen roots,
whose imaginary parts cannot vanish in Ω. It is nonempty by Eq. (A.45), so connectedness gives existence throughout
Ω. Conjugating the construction at the conjugate seed gives the other roots. The preceding connectedness proof used
only R.
To prove uniqueness, set the first row to one and write the block as S = (1; x; y). Put u = Q
j xj, v = Q
j yj. The
same identities give
u = λ1¯λ2,
v = λ1¯λ3,
perm S = zλ1.
(A.49)
The cubics in Methods, with yj in place of zj, fix the entries of each row up to ordering. Choose an ordering of x. The
quantities P
j yj = t, P
j xjyj = st −perm S and P
j ¯xjyj = r are fixed. If the xj are distinct, the coefficient matrix
of these three equations for y is invertible: multiplying column j by xj gives a Vandermonde matrix. If x = (a, a, b)
with a ̸= b, the first two sums fix y3 and y1 + y2, while v fixes y1y2. Only an interchange of the first two columns
remains. All three xj cannot coincide because g > 0. This proves uniqueness up to column permutations, including
when entries coincide.
Proposition S.3 (Completion and continuity). For any reconstructed blocks B, C with roots (z+, z−) or (z−, z+), the
formula for the fourth block D gives entries of magnitude one and completes the strict corner to a Hadamard matrix.
The first choice defines a continuous map f+ from Ωto Hadamard equivalence classes.

## Page 17

17
Proof. Block orthogonality gives HH† = 6I6. For normalized B, V = CT with roots z, w, put W = ¯V (|Dkl|2 −1)kl ¯BT .
Each row and column of D has squared norm three, so the first row and column of W vanish. The sums P
k SakSckSik
for a normalized block S are affine in its root by Eq. (A.49) and z2 = (χ/g)z −η. Substituting these expressions
into W and reducing z2, w2 with their quadratic equations expresses each remaining entry as a linear combination of
z + w −χ/g and zw −η, with coefficients depending only on the seed. For conjugate roots,
z + w = χ/g,
zw = η
=⇒
W = 0.
(A.50)
Since B, V are invertible, W = 0 forces every entry of D to have magnitude one.
Continuity and orientation.
The nonzero Jacobians in Eq. (A.48) give unique analytic local blocks B, C by the
implicit function theorem; g > 0 makes D analytic too. Uniqueness therefore makes f+ continuous in the phase
distance of Eq. (A.65), with the local analyticity required below. Corner permutations extend to the full matrix and
preserve the roots. Thus all eighteen maximal seeds (see Fig. 2) give the same Hadamard class.
c.
Fourier families and exceptional classes
We exclude equal roots at strict Fourier-family corners and identify their only class with R = 0 everywhere. For
F = F3 and v = (1, p, q), write [62, Eq. (1)] F(p, q) =
  F
DvF
F −DvF

, Dv = diag(v). Its paired rows (i, i + 3) have the
same left half and opposite right halves. For every three-element row and column set,
Ψ(F(p, q)[I, Jc]) = Ψ(F(p, q)[Ic, J]).
(A.51)
If the selected rows contain a complete pair, so do the complementary rows. Direct expansion gives Ψ = 0 when all
columns lie in one half and 24 when both halves are used. Otherwise choose one member of each pair, absorbing its
sign into vi. If all columns lie in one half, both blocks are equivalent to F, with Ψ = 81.
If both halves are used, column ordering and rephasing give, with ω = e2πi/3,
E =


1
1
v1
1
ω
v2
1 ω2 v3

,
D =


1
−v1
−v1
ω2
−ωv2
−ω2v2
ω
−ω2v3
−ωv3

.
(A.52)
Reversing columns makes D equivalent to ¯E, proving Eq. (A.51).
For p = eiα, q = eiβ, expansion and the four sign choices between paired rows give
max
corners R = 36
 | sin(2β −α)| + | sin(α + β)| + | sin(β −2α)|
2.
(A.53)
It vanishes exactly at α = aπ/3, β = bπ/3, 0 ≤a, b < 6, a + b ≡0 (mod 3). Pair exchanges change the signs of
p, q; cyclic right-column permutations multiply them by (ωk, ω2k). These set p = 1, then q = ±1, whose sign can
be removed. Thus every such matrix is equivalent to F2 ⊗F3 ∼F6. Transposition gives the same results for the
transposed family.
Proposition S.4 (Equal roots at a strict corner). If B, C at a strict corner do not have conjugate roots, the Hadamard
matrix is equivalent to Tao’s matrix.
Proof. The two distinct roots are conjugate, so B, C have equal roots. Compare H with the conjugate-root completion
H0 having the same first three rows T = [E B].
Normalized blocks with different roots cannot share a column. Removing a shared column would leave rank-two
matrices with the same overlap matrix, related by a unitary fixing (1, 1). It preserves each row’s mean and multiplies
its difference by a phase λ. A row (u, v) keeps entries of magnitude one only if Im λ Im(u¯v) = 0. A nonreal row ratio
forces λ = ±1, giving the same block up to a column interchange and hence the same root. Otherwise all rows have
u = ±v, allowing infinitely many blocks, contrary to Proposition S.2.
Put Q = T †T/6, P = I −Q. These rank-three projections have diagonal 1/2. The normalized bottom rows of
H, H0, after taking adjoints, give two orthonormal bases of the range of P sharing no ray. Their two-dimensional
spaces of traceless diagonal Hermitian operators intersect only at zero: a common nonzero operator would have a
one-dimensional eigenspace. On the range of P, the Hermitian operators form a nine-dimensional real space. Each
Peje†
jP is orthogonal to both diagonal spaces under the trace inner product, since its expectation in every basis vector
is 1/6. Six operators in a space of dimension at most five are dependent, so PDwP = 0 for a nonzero real diagonal Dw.

## Page 18

18
Since |Pjk| = |Qjk|, the Frobenius norms of PDwP, QDwQ agree. Both vanish, giving
QDw + DwQ = Dw,
(wj + wk)Qjk = 0 (j ̸= k),
X
j
wj = 0.
(A.54)
If all |wj| agree, there are three of each sign; columns of T with the same sign are orthogonal. Otherwise group indices
by |wj|. Each diagonal block of the projection Q has integer trace equal to half its size, so one block has size two. The
corresponding columns of T are proportional and orthogonal to the others. Rephase their direction to (1, 1, 1)T . The
other columns are then multiples of the two nonconstant columns of F3, both of which occur because T has rank three.
In either case H contains a 3 × 3 Hadamard block.
The classification of order-six Hadamards containing a 3 × 3 Hadamard subblock is related to Ref. [79, Lemma 11].
We give the argument here with both transpose orientations retained. Normalize this block to F = F3, with ω = e2πi/3.
The other three blocks are also order-three Hadamards. Equivalence to F, absorbing cyclic permutations and reversals
into phases, gives the following form with unit parameters v = (1, p, q), w = (1, r, s):
H(v, w) =
 F
DvF
FDw −1
3FDwF †DvF

,
Dv = diag(1, p, q),
Dw = diag(1, r, s).
(A.55)
The bottom-right block has squared row and column norms three. Flatness leaves four real conditions whose Fourier
sums give
a±(p, q)a±(r, s) = 0,
a±(p, q) = 1/p + ω±1p/q + ω∓1q.
(A.56)
Both a±(p, q) vanish exactly when p3 = 1, q = p2, making v a column of F. Such a v or w gives a Fourier family
or its transpose. Otherwise each pair makes one function vanish. Its three unit summands have product one, so
all parameters are cube roots of unity. Cyclic permutations let us set p = r = 1, leaving q, s ∈{ω, ω2} with q ̸= s.
The two choices are transposes. For q = ω2, s = ω, row order (1, 4, 5, 2, 6, 3) gives Tao’s symmetric representative.
Equation (A.51) excludes the Fourier families from the assumed equal-root case, leaving Tao’s matrix.
Singular minors and conjugate rows.
A singular 3 × 3 matrix with entries of magnitude one has proportional rows
or columns. At rank two, writing one row as α times a second plus β times a third gives 2 Re(¯αβzj) = 1 −|α|2 −|β|2,
|zj| = 1. If αβ ̸= 0, a line meets the unit circle at most twice, so two coordinate ratios agree. In an order-six Hadamard,
proportional rows in a minor give complete rows (1, 1, 1; 1, 1, 1) and (1, 1, 1; −1, −1, −1) after rephasing. The other
rows sum to zero on both halves, which are therefore multiples of nonconstant Fourier rows. Orthogonality pairs equal
Fourier directions with opposite right phases, giving F(p, q); proportional columns give its transpose.
Three complete rows (1; x; ¯x) also force a Fourier family. Orthogonality gives P xj = P x2
j = 0. Let ek be the
sum of all products of k distinct entries of x. Orthogonality and e6−j = e6¯ej give e1 = e2 = e4 = e5 = 0. Thus the
polynomial with the six entries as roots is
6
Y
j=1
(T −xj) = T 6 −e3T 3 + e6.
(A.57)
This is quadratic in T 3, so the entries are the three cube roots of each of two numbers. Ordering them puts these rows
in [F DvF] with v = (1, u, u−1). Since a±(u, u−1) = ω±1(u3 −1)/u, Eq. (A.56) makes either v or w a column of F,
giving a Fourier family or its transpose.
Proposition S.5 (Vanishing of R at every corner). An order-six Hadamard has R = 0 at all 400 three-row, three-column
corners if and only if it is equivalent to F6.
Proof. Every corner has R ≥0 by Eq. (6). If a minor is singular or three rows have the conjugate form above,
Eq. (A.53) gives F6. Assume that all corners have R = 0 and neither preceding reduction applies. We constrain the
overlap invariants p, J of a three-row block, then rule out the remaining values using orthogonality of the complete
rows.
Normalize three complete rows to (1; x; y) and let EA be the block in column triple A. Its overlap entries are
s = P
A xj, t = P
A yj, r = P
A ¯xjyj. The complementary block has overlaps −s, −t, −r, preserving p and reversing J.
Put W = XY + XZ + Y Z −XY Z and DC = Ψ(EC) −Ψ(EC) = 0. For an invertible block with row products u, v,
define λ1 = −uv det EA/ det EA, λ2 = λ1/u, λ3 = λ1/v. The identities used for reconstruction give (g + cjz)λj = Pj
for the real root z. This equation remains valid when its coefficient vanishes.

## Page 19

19
If J = 0, the two equations R = 0 give g = 3z2 > 0, p = 9 −z2, W = z2(z + 3)2, −3 ≤z ≤3. The values z = −3, −2
give p = 0, 5. Otherwise put τ = z + 3. The denominators z(3τ −X) and their relabellings are nonzero: X = 3τ would
give (Y −Z)2 = 3z(z + 2)2τ 2/(3z + 8) < 0. Here nonnegativity forces −3 < z < 0 and 3z + 8 > 0. Relabel and rephase
so s, t > 0. Order the columns so that A consists of columns 1, 2, 3. Write Dij for DC when column i of this block is
replaced by column j, where i = 1, 2, 3 and j = 4, 5, 6. Expanding the two vanishing sums
3
X
i=1
6
X
j=4
xjDij = 0,
3
X
i=1
6
X
j=4
(s −xi)yjDij = 0
(A.58)
with these identities gives XY Z = (1−z)τ 3. In the separate square-sum elimination over all twenty corners, the moment
denominator (Q
i(3z + 9 −Xi))3 is nonzero by the case just excluded, and the discarded factor z2τ 4 + (z + 2)2XY Z is
positive. Consequently
(T −X)(T −Y )(T −Z) = (T −τ)2(T −(1 −z)τ).
(A.59)
Relabel so X = Y = τ and rephase so s = t = √τ. Then λ1 = 1, perm EA = z and P
A xjyj = st −perm EA = 3.
Each summand is one, so yj = ¯xj. The complementary half has s′ = t′ = −√τ and the same z, giving the same
conclusion there. This is the conjugate row form already excluded.
For J ̸= 0, exchange halves so J > 0. The equations R(p, ±J, W) = 0 give
W = 2J2 + p(p −3)(p −9)
p −15
,
4J2 + (p −9)3(p −5) = 0.
(A.60)
Since p + J ≤9, put k = 2J/(9 −p)2 > 0. Then p = 9 −4/(1 + k2), J = 8k/(1 + k2)2. The row-product denominators
on the two halves are
Lj,± = 3(9 −p) ± J −2(1 ± k)cj
1 + k2
.
(A.61)
Expanding P
C DC = 0 gives (sr¯t −¯s¯rt)(X −Y )(Y −Z)(Z −X) = 0. Thus two moduli agree or sr¯t is real. If two
moduli agree, relabel so X = Y . The equation for W gives their common value 2/(1 + k2) or (3k2 ± 2k + 1)/(1 + k2).
If sr¯t is real, XY Z = 16k2/(1 + k2)4. Substitution in the second vanishing sum P
C(P
j∈C xjyj)DC = 0 rules out all
four cases when every Lj,± ̸= 0. The resulting nonzero factors are k2(3k4 + 2k2 + 3), k2(3k2 + 1)2 and k2(1 + k2Z).
Hence some denominator vanishes. Factoring their product in these four cases leaves the positive possibilities
k = 1/3,
k = 1,
3k3 + k2 + k −1 = 0.
(A.62)
These give p = 27/5, p = 7 and p = p∗, respectively; eliminating k in the last case gives the cubic below. Exchanging
halves supplies both signs of J. The possibilities obtained in the two cases are
(p, J) = (0, 0), (5, 0), (7, ±2), (27/5, ±54/25),
or p = p∗,
p3
∗−17p2
∗+ 107p∗−243 = 0.
(A.63)
For p = 27/5, X = Y = Z = 9/5.
Finally, for any fixed column c, orthogonality gives
X
C∋c
pC = 54,
X
C∋c
JC = 0,
X
C∋c
X2
C ≥54.
(A.64)
The last sum is 54 + | P
j u2
j|2 for the overlap phases uj of two rows. Also, P
C∋c | det EC|2 = 108 yields the middle
equality. The cubic for p∗has positive derivative and no root modulo five, so its unique real root is irrational and
the first equality excludes it. Writing the middle sum as 2A + (54/25)B = 0 with |A|, |B| ≤10 gives A = B = 0. If
n5, n7, ne count the ten corners with p = 5, 7, 27/5, then 25n5 + 35n7 + 27ne = 270, n7, ne are even and their total is
at most ten. Only (0, 0, 10) and (8, 2, 0) remain. The first gives P X2
C = 162/5 < 54. In the second, the two p = 7
corners C1, C2 have opposite J. A column belonging to C1 but not to C2 lies in C1, Cc
2, whose equal nonzero J values
contradict the same count at that column. This exhausts the alternatives. Equation (A.53) proves the converse.
d.
Proof of both theorems
Proof of Theorems 1 and 2. Exchanging both block rows and block columns replaces ( E B
C D ) by ( D C
B E ). The new corner
is strict, since R(D) = 4(Im Ψ(C))2 = R(θ) > 0, and the new B has the opposite imaginary-part sign. Uniqueness

## Page 20

20
therefore represents the same class with the H+ choice after changing the seed. Thus both choices of conjugate roots
reach the same classes as the seed varies; their completions at a fixed seed need not be equivalent.
The continuous image f+(Ω) is path connected, and Eq. (A.45) joins it to [F6]. Tao’s isolated class, distinct from
[F6] [8, Lemma 3.3 and Secs. 5.6.1, 5.6.4], is absent. Propositions S.5 and S.4 and the block exchange include every
other class. Thus f+(Ω) ∪{[F6]} = X, proving Theorems 1 and 2.
2.
The phase-ball cover and the exclusion of quartets
This section supplies the local half of the proof. The seed balls and the ball at F6 are closed regions of classes; we
show that their union is open in the phase distance, so that by Theorem 2 it is the whole non-Tao space, and that
no point of it is a quartet edge. Section 2 a states the result, Sec. 2 b encloses the reconstructed matrices on a seed
ball, Sec. 2 c gives the chart at F6, Sec. 2 d the vector covers and pair tests that exclude quartets, and Sec. 2 e the
boundary transfers and the closed subdivisions used later for triples.
a.
Phase distance and the seed cover
For real phase matrices, with entrywise exponentials and phases in radians,
dph([H], [K]) =
inf
eiQH ∼H
eiQK ∼K
∥QH −QK∥F .
(A.65)
Equivalence allows row and column rephasings and permutations. We use Euclidean vector and operator norms and
list phase entries row by row. The projection onto the space V of matrices with zero row and column sums, and the
dephased-corner map, are
h(X) =
 
Xjk −1
6
X
m
Xjm −1
6
X
m
Xmk + 1
36
X
m,n
Xmn
!6
j,k=1
,
(A.66)
L(Q) = (Qab −Qa1 −Q1b + Q11)a,b=2,3,
Lh = L.
(A.67)
Proposition S.6 (Exclusion on the seed cover; computer-assisted). Let W be the union of the images of the stored
closed seed balls and the closed parameter ball through F6, including their conjugates, transposes and conjugate
transposes. In the phase distance of Eq. (A.65), W is open, closed, nonextendable, and contains F6 in a patch interior.
Proof. Compactness makes W closed. The checks below establish exclusion, openness of interior images and transfer
of every boundary class into an interior image. Hence W is open and connectedness makes it the non-Tao space.
Conjugation preserves overlaps; changing to the H/
√
6 basis and conjugating gives HT , so exclusion respects the
stated symmetries.
b.
Completion enclosures on a seed ball
For a square system F and fixed square Y , the uniform bounds [80]
∥Y F(0)∥≤b,
sup
∥z∥≤ρ
∥I −Y DF(z)∥≤κ < 1,
b + κρ < ρ
(A.68)
make z 7→z −Y F(z) a contraction into the ball interior. The derivative bound implies that Y is invertible, so the
fixed point is the unique zero. Uniform bounds give continuous parameter dependence, and joint analyticity gives
analytic dependence. This criterion supplies both completion methods below.
The 15 complex row overlaps give 30 real equations; row norms are already six. Their derivative and Taylor bounds
are
(ΦP (δ))ab =
X
k
ei(Pak−Pbk+δak−δbk),
1 ≤a < b ≤6,
(A.69)

## Page 21

21
(JP v)ab = i
X
k
ei(Pak−Pbk)(vak −vbk),
(A.70)
∥D2Φ∥≤2
√
3,
∥D3Φ∥≤2
√
6,
∥ΦP (δ) −ΦP (0) −JP δ∥≤
√
3∥δ∥2
F ,
(A.71)
where Φ(q) = Φ0(q); differentiation and Cauchy–Schwarz prove the bounds. At an exact center q0 ∈V , choose LZ = I4
and a basis X of V ∩ker L, of dimension 21. With J = DΦ(q0), verify (JX)T JX invertible and set
W1 = ((JX)T JX)−1(JX)T ,
U∗= (Z −XW1JZ)Mθ0,
H2 = −XW1D2Φ(q0)[U∗, U∗],
qp(w) = q0 + U∗w + 1
2H2[w, w].
(A.72)
For G(w, z) = W1Φ(qp(w) + Xz), W1JX = I, G(w, 0) vanishes through second order, and DzG(0, 0) = I. Contraction
on the whole parameter ball follows if
sup
∥w∥≤rH
∥G(w, 0)∥+ τ
sup
∥w∥≤rH
∥z∥≤τ
∥DzG(w, z) −I∥< τ.
(A.73)
The phases qp(w) + Xz(w) have seed θ0 + Mθ0w. Near zero, uniqueness identifies them with the analytic Hadamard
reconstruction, so all 30 equations vanish although only 21 combinations were imposed. The real analytic identity
theorem extends this equality to the connected interior, and continuity includes the boundary. Rounding to stored
P, U gives Q = P + Uw + ν, ∥ν∥F ≤n, provided
n ≥1
2∥H2∥r2
H + ∥X∥τ + ∥q0 −P∥F + rH∥U∗−U∥.
(A.74)
Enclosure on boxes.
Alternatively cover the closed parameter ball by closed boxes B. For the six normalized phases
of B, let F(ϕ, w) be the real and imaginary off-diagonal entries of S(ϕ)S(ϕ)† −Gh(θ(w)), ordered as in γ. Around a
polynomial predictor eϕ(w) verify, entrywise,
|Y F(eϕ, w)| ≤b,
|I −Y DϕF(eϕ + z, w)| ≤A
(w ∈B, |z| ≤ρ),
b + Aρ < ρ,
(A.75)
with A, b ≥0, ρ > 0. This is Eq. (A.68) in the norm maxj |zj|/ρj. Apply it also to CT , Gv. For a polynomial eD and
approximate inverse A0,
D −eD = −(CE† + eDB†)(B†)−1,
(B†)−1 =
X
ℓ≥0
(I −A0B†)ℓA0,
sup
B
∥I −A0B†∥∞< 1.
(A.76)
The maximum absolute row-sum norm bounds the geometric tail. For |z| < 1/2, | arg(1 + z) −Im(z −z2/2)| ≤
|z|3/[3(1 −|z|)]. Integer phase shifts, projection by h, and interval polynomial bounds including rounding then verify
sup
w∈B, ∥w∥≤rH
∥QB(w) −P −Uw∥F ≤n.
(A.77)
Both constructions verify the fixed opposite nonzero signs of Im Ψ(B), Im Ψ(C). Propositions S.2 and S.3 identify
the completion; nearby Hadamards retain an interior seed and these signs, proving openness of interior images. The
column and full phase bounds are
r = max
c
∥Uc∥rH + n,
rF = ∥U∥rH + n,
(A.78)
where Ucw is column c of Uw.
c.
Fourier neighborhood
At F6 the side Gram Jacobian is singular, with rank five. Replace the fourth corner phase by y = −2 Im Ψ(B),
whose sign selects the matched choice, and use
θ0 = (1, 2, 2, 4)π/3,
ξ = (θ1 −θ0
1, θ2 −θ0
2, θ3 −θ0
3, y),
R(E(θ)) = y2.
(A.79)

## Page 22

22
Since ∂4R(θ0) = 1152
√
3 ̸= 0, the last equation locally recovers θ4. With ξ = (u1, u2, u3, y), ϕ0 = (3, 4, 5, 0, 2, 4)π/3
and B = S(ϕ0 + φh), solve the seven real equations
BB† = Gh(θ),
Im Ψ(B) = −y/2,
θ = θ0 + (u1, u2, u3, t)
(A.80)
for (t, φh), and the corresponding system with (u1, u3, u2, −y) for (t′, φv) of CT . Contraction on the stored ellipsoid
DF = {MF w : ∥w∥≤rH}, with rH ≃0.13, verifies both solutions, g > 0 and ∂4R > 0 between the resulting phases.
Thus R = y2 implies t = t′. Enclosures on overlapping boxes lie in each other’s uniqueness regions, so they agree and
contain the exact Fourier solution at zero. The forced-block formula gives an analytic HF (ξ) in the interior, continuous
on the closure. Conjugate roots prove the Hadamard equations for y ̸= 0; continuity proves them at y = 0.
Choose continuous horizontal phases Q(ξ) on this convex domain. For the orthogonality derivative JF at F6,
TF = ker JF ∩V has dimension four [81, Theorem 5.2] and the least singular value on V ∩T ⊥
F is
√
3. The checks give
∥Q(ξ) −Q(0)∥F ≤0.1636 < RG = 0.45, a singular-value bound 1.7 > 2
√
3RG, and invertibility of Dξ projTF (Q(ξ) −
Q(0)). Two Hadamard displacements of norm at most RG with the same projection satisfy, by Eq. (A.71),
0 ≥(1.7 −2
√
3RG)∥δ1 −δ2∥F .
(A.81)
They coincide; the inverse function theorem therefore puts every nearby Hadamard in the chart, proving openness also at
F6. Overlap phase lifts agree because their dephased differences are integer multiples of 2π bounded by 4(0.1636) < 2π.
For direct quartet exclusion, the sharper residual bound
√
2∥δ∥2
F gives the normal component ∥ν∥F ≤
p
2/3ρ2. At
ρ = 7/40, the vector and graph tests below pass with n = 2501/100000, r = 12606/100000, including rounding. Since
0.1636 < 7/40, they exclude quartets throughout the chart.
d.
Complete vector covers and pair tests
For the unbiasedness equations fk(ϕ, Q) of Methods Eq. (34), fix ϕ1 = 0 and cover the other phases by closed boxes.
At a box center u and matrix phases P, put Aλ = ∇ϕ2,...,ϕ6(λ · f) and Bλ = ∇Q(λ · f). For half-width a radians,
Taylor expansion with Q −P = Uw + ν gives the necessary inequality
|λ · f(u, P)| ≤a∥Aλ∥1 + rH∥U †Bλ∥2 + n∥Bλ∥F + Eλ.
(A.82)
Here Eλ bounds the remainder uniformly in both enclosures, and U † is the adjoint. A strict violation for any real λ
excludes the entire box.
For the explicit bounds, use cycles: e(t) = e2πit, ( bw, bν, brH, bn, br, brF ) = (w, ν, rH, n, r, rF )/(2π) and bδ = (Q−P)/(2π) =
U bw + bν; P remains in radians. Cover the five phases [27, 29, 54, 76] by boxes of side 1/M, M = 12, 24, 48, 96, retaining
all 32 children of each split unless excluded. Include the first phase’s zero displacement and subtract the mean.
Checking the 32 vertices gives, for a = 1/(2M),
∥x∥≤X =
p
29/6 a,
∥x∥1 ≤5a,
∥x∥∞≤3a/2.
(A.83)
Set qji = e(uj)e−iPji/
√
6, Si = P
j qji, S′
i = P
j qjie(xj −bδji) and K ≥∥eiP /
√
6∥op. Since unbiasedness requires
|S′
i| = 1, the bounds
|S′
i −Si| ≤2π(5a/
√
6 + br),
∥S′ −S∥2 ≤2π(KX + brF )
(A.84)
exclude a box when ||Si| −1| or ∥(|Si| −1)i∥2 exceeds the corresponding right side.
These follow by applying
|e(t) −1| ≤2π|t| first to x, then to bδ. For the sharper weighted test set ci = (|Si|2 −1)/(4π), Jij = −Im( ¯Siqji),
Bik = P
j JijU(j,i),k, vi = Siyi and Gy = maxj | P
i yi ¯Siqji|. Every solution satisfies
|y · c| ≤a
X
j>1
|(JT y)j| + brH∥BT y∥+ bn∥diag(y)J∥F + E0(y),
(A.85)
E0(y) = π
h
min{∥y∥∞(KX + brF )2, ∥y∥1(KX + br)2} + min{GyX2, 3
2aK∥v∥2X}
+ 2X
√
6 min{∥v∥2brF , ∥v∥1br} +
1
√
6 min{∥v∥∞br2
F , ∥v∥1br2}
i
.
(A.86)
Expanding |S′
i|2 −1 with |e(t) −1 −2πit| ≤2π2t2 gives the squared increment and the x-only, mixed and bδ-only
remainders. Cauchy–Schwarz with brF jointly or br columnwise gives the alternatives. Substitute U bw + bν for the

## Page 23

23
matrix-error terms; for y = ei, replace these by br(P
j J2
ij)1/2. Row sums of J vanish, justifying mean subtraction.
Finally f = 4πc gives Eq. (A.82) in radians with Eλ = 4πE0(λ).
The pair overlap in radians is
⟨v(ϕ), v(ψ)⟩= 1
6
X
j
ei(ψj−ϕj).
(A.87)
Group retained boxes into labels, each a mean-zero phase ball of radius s < 0.1 cycles. A box belongs to a label
only if its center distance, minimized over integer windings and mean subtraction, plus X is at most s. Within a
label the unscaled overlap is at least 6 −4π
√
6s >
√
6, excluding both orthogonality and unbiasedness. For labels
A, B, put Qj = e(uj −vj), S = P
j Qj, re = sA + sB. Orthogonality requires |S| ≤2π
√
6re; unbiasedness requires
|S| −
√
6
 ≤2π
√
6re. The same Taylor inequalities give the following residual, derivative and remainder triples:
q =
1
2π
Re S
Im S

,
D =

−Im Q1 · · · −Im Q6
Re Q1
· · ·
Re Q6

,
ϵ = πr2
e
(orthogonality),
(A.88)
q = |S|2/6−1
4π
,
D = −1
6(Im( ¯SQj))6
j=1,
ϵ = πr2
e(1 + |S|/6)
(unbiasedness).
(A.89)
Combining these equations with each vector’s unbiasedness equations gives, for real weights,
|yA · cA + yB · cB + ye · q| ≤sA∥JT
AyA + DT ye∥+ sB∥JT
ByB −DT ye∥
+ brH∥BT
AyA + BT
ByB∥+ Eball
A
(yA) + Eball
B
(yB) + ϵ∥ye∥.
(A.90)
Here Eball = bn∥diag(y)J∥F + E0(y) with X = s and the x-only remainder replaced by Gys2. The common Hadamard
motion is combined before taking norms. Setting yA = yB = 0 gives the separate pair tests; ye = (Re S, Im S) gives
the orthogonality test. Only impossible edges are removed, and a quartet uses at most one vector per label. Absence
of the main-text graph pattern therefore excludes quartets on the whole closed ball.
e.
Boundary transfers and closed subdivisions
Each parameter sphere ∥w∥2 = rH is covered by spherical caps; an exact polar-facet certificate, checked in integers,
shows that the caps cover the sphere. For a source cap and strict target t, verify agreement of both imaginary-part
signs and, for some N ∈Z4,
sup
w∈cap ∥M −1
t
(θs(w) −θ0
t + 2πN)∥2 < rH,t.
(A.91)
The bound holds on the whole cap by a 5 × 5 positive-definite S-lemma witness for the affine predictor of the source
ball’s enclosure, which accounts for its remainder; after a corner change use L to extract the seed. Reconstruction
uniqueness identifies the classes. For a Fourier target, the stored frame satisfies DF ⊂E1/5, where
Eρ = {(u1, u2, u3, y) : u2
1 −u1(u2 + u3) + 7
4(u2
2 + u2
3) + 1
2u2u3 + (y/24)2 ≤ρ2},
0 ≤ρ ≤1/5.
(A.92)
Throughout the cap we verify that the signed parameter ξ′ of Eq. (A.79) for the transformed source K lies in the
interior of DF and that dph([K], [F6]) < 3/20. The Fourier transfer theorem then gives K ∼HF (ξ′) without a separate
side or orientation test.
For local triple certification on a seed ball, split the enclosing cube [−rH, rH]4 into all sixteen closed children. A
cube Q
i[ai, bi] is outside the original ball only when P
i dist(0, [ai, bi])2 > r2
H; tangencies are retained. Every other
terminal cube must lie in a certified local parameter ball, checked at all sixteen vertices of the affine coordinate change
or by a bound for their maximum. Each local normal form is
Qi(wi) = pi(wi) + Xizi(wi),
pi(wi) = Q0i + Uiwi + 1
2H2i[wi, wi],
∥zi∥≤τi.
(A.93)
Containment must also identify the original analytic branch. At a seed interior to parent p and child c, align the lifted
seeds using a peripheral row/column permutation Π preserving the corner and an integer phase matrix N. Verify
∥X+
p (Πpc(wc) + 2πh(N) −pp(wp))∥+ ∥X+
p ΠXc∥τc < τp,
X+
p = (XT
p Xp)−1XT
p .
(A.94)
Equal lifted seeds put the difference in ran Xp; the inequality puts the child’s actual Hadamard in the parent’s
uniqueness tube. The reconstructions agree near this seed, hence throughout their connected common interior by
the analytic identity theorem, and on its boundary by continuity. At a record’s own center its correction is zero;
parent and child may be interchanged. For boundary-only contact, repeat the parent’s contraction on a slightly larger
auxiliary ball and identify its branch by the same argument. This changes no original domain. These rules cover every
original boundary point and apply also to leaves using the original local classifier.

## Page 24

24
3.
Proof of the classification of all MUB sets
On 2,771 seed balls and the Fourier chart every triple is classified; on the other four, the triples whose first transition
minimizes the score ΓF of Eq. (A.97) among their three transitions, ties included, are classified. Lemma S.1 shows
that this suffices to classify every triple. On each piece of the cover, a pattern is excluded, classified by the order-three
symmetry, or discharged by a strict comparison that rules out a minimizing first transition. The symmetric triples
are exactly the two known types. Section 3 a sets up the patterns and the triple equations. Sections 3 b– 3 d give
the tests that exclude a pattern or force its symmetry: column tubes, basis exclusions, the symmetry criterion, and
the normal-form localisation near the family. Section 3 e solves the symmetric triples exactly, Sec. 3 f treats the two
crossings in the Fourier chart, and Sec. 3 g states the certificate and proves the theorem. Section 3 h gives the seeds of
every triple.
Theorem 3 (Classification of all MUB sets; restated; computer-assisted)
Up to equivalence, every nonempty set of MUBs in C6 is a single basis {I6}; a pair {I6, H/
√
6}, where H is Tao’s
matrix, F6, or H+(θ) for a strict seed θ; or a triple in the continuous two-parameter family, or the isolated Fourier
triple. No set contains four or more bases.
a.
Patterns and the triple equations
We use the same 2,775 seed balls and Fourier chart, with their original centers, frames and radii. Each ball’s radius
rH bounds its framed four seed coordinates, not all entry phases. Triple equivalence allows a common ambient unitary,
independent column phases and permutations, and permutation of the three bases. The complete vector cover retains
every column of every completing K. Labels contain no orthogonal pair, so enumeration of every six-clique retains
every basis. If labels are grouped into colors, each color must be an independent set of this necessary orthogonality
graph. A six-column choice is a pattern; it may be phantom because pairwise compatibility need not be realizable
at one common H. Deleting labels lacking a compatible label in another required color preserves actual bases by
induction; the remaining enumeration must be complete.
Write Hrc = eiQrc, Krc = eiVrc, x = (Q, V ) ∈R72, and define
OH
ab =
X
r
ei(Qrb−Qra),
OK
ab =
X
r
ei(Vrb−Vra),
a < b,
F mix
ab
= | P
r ei(Vrb−Qra)|2 −6
6
,
F = (Re OH, Im OH, Re OK, Im OK, F mix).
(A.95)
Thus F has 96 real components, and F = 0 exactly characterizes the triple (I6, H/
√
6, K/
√
6). All phases below are in
radians. Each pattern is excluded, classified by symmetry, or discharged by the strict ordering test below.
Ordering the three transitions.
For a real phase array Q, define the 225 plaquette differences
(RQ)ik;jl = Qij + Qkl −Qil −Qkj,
i < k, j < l.
(A.96)
Let a, b range over permutations of the labels 0, . . . , 5, assigned to the six rows and columns, with a1 = b1 = 0. Write
v(a, b)ik;jl = (ai −ak)(bj −bl) and let dist2π take the distance of each entry to 2πZ. The score used throughout the
certificates is
ΓF (eiQ) = 1
15 min
a,b



dist2π

RQ −π
3 v(a, b)



2 .
(A.97)
There are 1202 = 14,400 label pairs. Plaquettes remove row and column phases. Permutations relabel the minimum;
translating all row or column labels modulo six restores a1 = b1 = 0 without changing a circular distance. Negating
one set of labels and interchanging the two sets proves invariance under conjugation, transpose and adjoint. Thus
ΓF is independent of the representative and of the direction of a transition. Since ∥RX∥2 = 6∥h(X)∥F and circular
distance is 1-Lipschitz,
|ΓF (eiQ) −ΓF (eiP )| ≤2
5∥h(Q −P)∥F .
(A.98)
Lemma S.1 (Minimum transition). Suppose the cover classifies every triple (I6, H/
√
6, K/
√
6) whose transition H
satisfies
ΓF (H) ≤ΓF (K),
ΓF (H) ≤ΓF (H†K/
√
6).
(A.99)
Then it classifies every triple. Ties are included.

## Page 25

25
Proof. Choose a pair of bases whose transition minimizes the same score among the three pairs. Order this pair
first and apply the adjoint of its first basis to all three bases. The resulting H satisfies Eq. (A.99), since reversing a
transition takes its adjoint and preserves the score. Tao’s class admits no third basis, so H lies in the non-Tao cover.
The assumed classification applies. The conjugation and transpose transfers of the cover preserve both recognized
types, as shown in Sec. 3 e. They also preserve Eq. (A.99): each permutes the three scores while fixing the first, since
conjugation maps (H, K, L) to ( ¯H, ¯K, ¯L) and exchanging the first two bases maps it to (H†, L, K).
For a given pattern, choose M ∈{K, H†K/
√
6}. Certify a lower bound gH for ΓF (H) and an upper bound gM for
ΓF (M) throughout that pattern. An ordering discharge requires
gM < gH.
(A.100)
Then no triple in the pattern can satisfy Eq. (A.99). If H ties for the minimum, the strict inequality cannot hold.
A center lower bound minimizes over all 14,400 alignments; a center upper bound may use any one alignment.
Equation (A.98) extends them to the whole phase enclosure. For L = H†K/
√
6, first enclose this product using
the same H and column tubes, bound its arguments on disks avoiding zero, and then apply the score bound. All
comparisons and enclosure errors must be certified. No Fourier-neighborhood classification threshold is used in this
reduction.
b.
Uniform phase bounds and column tubes
Lemma S.2 (Fourier bounds). For a finite Fourier sum, derivatives are obtained termwise, and for real t

eit −
m
X
j=0
(it)j
j!

≤
|t|m+1
(m + 1)!.
(A.101)
If a phase increment along a segment is bounded by (1 −s)β0 + sβ1, its integrated quadratic remainder is at most
(β2
0 + β0β1 + β2
1)/6.
Both statements follow by integrating the Taylor remainder and using |eit| = 1. Overlaps in Eq. (A.95) have
two-entry frequencies; mixed components are 1
3
P
r<s cos(Vrb −Vsb −Qra + Qsa). For mean-zero six-vectors d, the
cubic remainder bounds are ∥d∥3/6 and
√
2∥d∥3/3, respectively, since P
r<s(dr −ds)2 = 6∥d∥2 and |dr −ds| ≤
√
2∥d∥.
Signed terms sharing variables are combined before norms are taken.
Column enclosures share the same seed parameter w:
Vc = vc + Tcw + ec,
1T ec = 0,
∥ec∥≤ϵc.
(A.102)
Initially take the full union of retained bins; width 2π/M gives mean-zero radius (π/M)
p
29/6. For column unbiasedness,
optionally augmented by orthogonality to enclosed columns, expand in orthonormal mean-zero coordinates as f =
f0 + Jee + Jww + Jnn + R. Any zero satisfies, for any real A,
e = −Af0 −AJww −AJnn + (I −AJe)e −AR.
(A.103)
Enclosing this identity refines the tube; using all six errors refines the full basis. Iteration uses established bounds only,
retaining residuals, inverse defects, center/carrier changes and reference-column errors. The common quadratic terms,
including JHH2[w, w]/2, are combined; Lemma S.2 bounds the tails.
If the tubes leave a pattern unresolved, each colour is replaced by its retained closed fine bins at M = 96, of
mean-zero radius (π/96)
p
29/6, and the pair tests of Sec. 2 d are repeated on pairs of bins with the same whole-ball
enclosure. Arc consistency then removes a bin only if some other column has no compatible bin, so every bin of an
actual basis survives, and an exhaustive six-clique search that finds none excludes the pattern.
c.
Basis exclusions and symmetry
For a full-basis test of yT F, put q = (Q0, v1, . . . , v6), J = DF(q), B = D2(yT F)(q), L = (U; T1; . . . ; T6) and
B2 = yT JHH2, reshaped into a 4 × 4 matrix. Let IH, IK insert the horizontal H error and the six mean-zero column

## Page 26

26
errors, and set NH = ∥H2∥r2
H/2 + ∥X∥τ, NK = (P
c ϵ2
c)1/2. Expansion gives
|yT F(q)| ≤rH∥yT JL∥+ τ∥yT JHX∥+
X
c
ϵc∥yT JKc∥+ 1
2r2
H∥LT BL + B2∥
+ rH
X
a∈{H,K}
Na∥LT BIa∥+ 1
2
X
a,b∈{H,K}
NaNb∥IT
a BIb∥+ R3.
(A.104)
For each complex overlap, multiply d3/6 by the norm of its two real weights; for each mixed equation multiply
√
2d3/3
by its absolute weight, and sum for R3. Bound d from the relevant column differences of the normal form and tubes,
combining Ub −Ua, Tb −Ta or Tb −Ua before norms. The quadratic JHH2 term is likewise combined before bounding.
A strict failure excludes the pattern. Replacing yT by each row of a left inverse proposal A for the six columns gives the
same bound for every component of the six column errors; their norms refine all six tubes together, as in Eq. (A.103).
Remove common row phases and independent column phases of H, K with the rank-55 orthogonal projector
W(b,r,c),(d,s,j) = (δrs −1/6)(δbdδcj −1/12),
b, d ∈{H, K}.
(A.105)
Joint phase norms refer to this slice, with explicit integer 2π windings. A proposed physical symmetry fixes the rays of
an anchor basis and permutes each other basis in two three-cycles, with eigenvalues 1, ω, ω2 each twice. Let R, S, T be
the row, H-column and K-column permutations; P acts on phases by these permutations. For an identity anchor,
R = I, S, T have two three-cycles, and bH
rc = −2πℓrpS(c)/3, bK
rc = −2πℓrpT (c)/3, with two row labels of each 0, 1, 2 and
p advancing around each cycle. For an H anchor, S = I, R, T have two three-cycles and bH
rc = 2πpR(r)ℓc/3, bK = 0;
exchange H, K for a K anchor. The affine map x 7→b + P(x −b) exponentiates to common row and independent
column operations. It induces F(b + P(x −b)) = Y F(x): on overlaps, permute pairs, conjugate reversed pairs and
apply the cubic-root column phase; on mixed equations, permute indices. Thus P 3 = Y 3 = I, Y T Y = I, PW = WP,
checked over Q(
√
3).
Put G = (I + P + P 2)/3, E = (I −G)W, QY = I −(I + Y + Y 2)/3 and A = EA0QY for any real inverse proposal
A0. For a covered zero, ¯x = b + G(x −b) and e = x −¯x satisfy Ee = e and AF(¯x) = 0 by covariance, although ¯x need
not solve F = 0. Hence
0 = A
Z 1
0
DF(¯x + se)e ds,




E −A
Z 1
0
DF(¯x + se)E ds




 ≤q < 1
=⇒
e = 0.
(A.106)
This is ∥e∥≤q∥e∥, proving exact physical symmetry. To bound q, write x = b + W(q0 −b) + W(Lw + n), ∥nH∥≤NH,
∥nKc∥≤ϵc. Set a = b + GW(q0 −b), m = EW(q0 −b), C = (I + G)W/2 and B(v) = AD2F(a)[v, E ·]. The mean
segment displacement is m/2 + C(Lw + n), giving
D0 = ∥B(m/2)∥+ rH∥[B(CL1) · · · B(CL4)]∥.
(A.107)
If h, hH, hK bound the flattened signed map n 7→B(Cn) on the whole error space and its two blocks, take D1 =
min{h
p
N 2
H + N 2
K, hHNH + hKNK}. In F(x) = Re P
ν aνeiℓν·x, bound endpoint phase increments from a by β0ν, β1ν.
Apply GW to the averaged endpoint’s carrier and errors, and W with constant displacement m to the solution endpoint.
The row support on the errors is
1
2r2
H∥ℓHH2∥+ τ∥ℓHX∥+
X
c
∥ℓKc(I −11T /6)∥ϵc.
(A.108)
Lemma S.2 bounds the integrated Jacobian remainder entrywise by
Mij =
X
ν
|(Aaν)i| |(ℓνE)j|(β2
0ν + β0νβ1ν + β2
1ν)/6,
(A.109)
q = ∥E −ADF(a)E∥+ D0 + D1 + ∥M∥< 1.
(A.110)
Thus the test includes the inverse defect and every phase error on every averaging segment, without assuming a or ¯x is
a solution.

## Page 27

27
d.
Normal-form localisation near the family
Close to the continuous family the triple equations are nearly degenerate, and the tests above need very small cells.
The following test localizes every solution in coordinates adapted to the degeneracy. Fix a cell and a pattern with its
retained fine bins. Let F now denote the 66 real orthogonality and mixed unbiasedness equations as a function of the
phases q of H and the column-centred phases y of K, and write
y = y∗+ ETζ,
G(ζ) = BF(q∗, y∗+ ETζ),
ζ = (ζs, ζw) ∈R28 ⊕R2,
(A.111)
Here E ∈R36×30 is the block Helmert isometry onto mean-zero column phases, T ∈R30×30 is invertible, and
B ∈R30×66 is a left preconditioner; these local symbols are separate from the corner block and symmetry projectors
used earlier. A Gauss–Newton search in (u, y), with q = Q0 + Uu, proposes a reference (q∗, y∗) near a triple of the
family; the invertible frame T and the left preconditioner B are proposed from the singular value decomposition of
DyF there, with the weak block ζw along its two smallest singular directions. No proposal is assumed to be exact.
For the H displacement u across the cell, ∥u∥≤r, put ζ = z + Λu with Λw = 0 and define the cubic normal-form
coordinate
˜zs = zs −q2(zw) −q3(zw),
q2(w) = −1
2D2
wwGs(0)[w, w],
q3(w) = −D2
swGs(0)[q2(w), w] −1
6D3
wwwGs(0)[w, w, w].
(A.112)
The shear (zs, zw) 7→(˜zs, zw) is invertible, so every zero is retained. The derivative at a proposed reference need not
be the identity. Put L = DG(0) −I and N(ζ) = G(ζ) −G(0) −DG(0)ζ. At u = 0, writing w = zw gives the exact
strong equation
0 = Gs(0) + ˜zs + Lss
 ˜zs + q2(w) + q3(w)

+ Lsww
+ Ns(ζ) + q2(w) + q3(w).
(A.113)
Only the pure weak terms of degrees two and three in Ns + q2 + q3 cancel. The terms Lssq2, Lssq3, Lsww, the strong
linear defect and the corresponding weak-block defects remain. To define the slacks without omitting any terms, set
E(u, t, w) = BF
 q(u), y∗+ ET

(t + q2(w) + q3(w), w) + Λu

−G(0) −(t, w).
(A.114)
For a = s, w, let σa(s, w) be a non-decreasing certified upper bound for ∥Ea(u, t, v)∥on the portion of the retained
bin domain being tested, with ∥t∥≤s, ∥v∥≤w, ∥u∥≤r, using the entire certified enclosure of q(u), including its
reconstruction error. Thus residuals, derivative defects, carrier errors and the motion of H are all retained. Every zero
with ∥ζ∥≤R and ∥ζs∥≤scap satisfies
∥˜zs∥≤∥Gs(0)∥+ σs(∥˜zs∥, ∥zw∥),
∥zw∥≤∥Gw(0)∥+ σw(∥˜zs∥, ∥zw∥).
(A.115)
The bounds on Eq. (A.114) combine the defect terms above with the nonlinear terms and the Taylor tails of Lemma S.2.
Homogeneous weak polynomials use the identity ∥(wd
1, . . . ,
 d
j
1/2wd−j
1
wj
2, . . . , wd
2)∥= ∥w∥d. Derivative tensors use
Gram flattenings across the strong and weak blocks. For the mixed second derivative, sixteen equally spaced weak
directions modulo sign give an upper bound only after multiplication by sec(π/32), which covers the angles between
them.
In particular, if q(u) = q∗+ Uu + 1
2H2[u, u] + eH(u), the pure quadratic carrier term before bounding is
1
2BFqH2[u, u] + 1
2BFqq[Uu, Uu]
+ BFqy[Uu, ETΛu] + 1
2BFyy[ETΛu, ETΛu],
(A.116)
with derivatives at (q∗, y∗) and the eH contribution bounded separately. The mixed term has a positive sign. Signed
coefficients are combined before norms are taken.
Let W = min(R, wcap), where wcap bounds the weak norm on the retained bins. From Eq. (A.112) and ∥qj(v)∥≤
κj∥v∥j for j = 2, 3, the initial box for (∥˜zs∥, ∥zw∥) is
[0, min(R, scap) + ∥Λs∥r + κ2W 2 + κ3W 3] × [0, W].
(A.117)
For a box [sl, su] × [wl, wu], use ∥ζs∥≤min(scap,
p
R2 −w2
l ). Monotonicity bounds each slack on the retained domain
in the box by its value at (su, wu). We therefore discard the box only if
sl > ∥Gs(0)∥+ σs(su, wu)
or
wl > ∥Gw(0)∥+ σw(su, wu).
(A.118)

## Page 28

28
Otherwise it is retained or subdivided. Both comparisons are strict, so boundary points are retained.
The cap scap comes from the retained bins after their mean-zero phase displacements y −y∗have been mapped
to the 30 coordinates ET (y −y∗). For any proposed weak point w0, put x0 = T(0, w0) in those coordinates. Every
point of the product of bins has ∥ζs∥≤∥T −1∥(P
c r2
c)1/2 + ∥T −1x0 −(0, w0)∥, where rc is the largest distance of a
transformed bin center from the corresponding five-coordinate block of x0, plus its transformed bin radius. The last
term is exactly zero for T −1; retaining its outward-rounded enclosure is harmless. If some boxes survive, the retained
bins are partitioned by their reach into a core and outer parts, recursively. Every six-clique lies in exactly one part, and
arc consistency within a part preserves it. Each part is excluded by Eq. (A.115), emptied, or passed to the symmetry
test with the per-column tubes
∥ec∥≤ns
 su + κ2w2
u + κ3w3
u

+ nwwu
(A.119)
about the moving reference y∗+ ETΛu, where ns, nw bound the strong and weak column blocks of T and κ2, κ3
bound q2, q3. There the symmetry test may also use the u-dependent preconditioner (I −P
k ukVk)A, with VkE = Vk
chosen to cancel the part of AM(u)E linear in u; with ν and µ the norms of [V1 · · · V4] and [VjVk]j,k, it gives
q = µr2 + (1 + νr)q0, where q0 bounds the other defects of Eq. (A.110). A pattern passes this test only if every part is
excluded or classified. All of its bounds are evaluated in outward-rounded interval arithmetic. A record using the
cubic test must be replayed with Eq. (A.113), the positive mixed term in Eq. (A.116), and the strict rule (A.118).
The reported classification run used the cubic normal-form verifier on 151,156 leaves across all 402 refined seed-ball
certificates.
e.
Algebraic recognition of the symmetric triples
Move the anchor to the identity by a common unitary and order its eigenspaces as three coordinate pairs. With
t, s ∈Z3, a, b ∈Z2, normalizing the column orbits gives
Hta,sb = ωts(−1)abxb
t,
Kta,sb = ωts(−1)abyb
t
(
ut,
a = 0,
vt,
a = 1,
(A.120)
with twelve unit phases. Indeed Fourier-transforming orbit orthogonality in s makes the generators orthogonal in each
two-dimensional eigenspace; equal entry moduli give the signs (−1)ab. Apply the same normalizing row phases to
H, K. These formulas make both Hadamard; the remaining condition is flatness of H†K/
√
6.
The transition has four circulant 3 × 3 blocks. Divide by
√
6 and diagonalize their shifts to obtain unitary blocks
Ct =
 αt
βt
zt ¯βt −zt¯αt

,
|zt| = 1,
αt =
1
√
6
X
s
asωst,
βt =
1
√
6
X
s
bsωst,
(A.121)
where as, bs are the top circulants’ unit entries.
Put γ = P
s as+1¯as, q = |γ|2, p = Re(γ3).
Unitarity gives
P
s bs+1¯bs = −γ. The consecutive unit ratios have product one and polynomial z3 −γz2 + ¯γz −1; their squared
Vandermonde is nonpositive real. Applying this to a, b gives
27 −18q −q2 ± 8p ≥0,
q ≤6
√
3 −9 < 3
2,
|αt|2 = 3+2 Re(γωt)
6
,
|βt|2 = 1 −|αt|2.
(A.122)
Thus no αt, βt vanishes, including repeated-root boundaries. For At = ¯αtαt+1, Bt = ¯βtβt+1 and wt = zt¯zt+1, flatness
gives
X
t
At =
X
t
Bt = 0,
X
t
wtAt =
X
t
wtBt = 0,
Y
t
wt = 1.
(A.123)
If A, B are independent, their common kernel is span(1, 1, 1); hence wt is a constant cubic root. An orbit shift and
scalar phase make zt = 1, giving the unitary transition 6−1/2  C(a)
C(b)
C(b)† −C(a)†

, C(a)rs = ar−s. Its flat factorization is,
for rt = |αtβt|,
xt = iαtβt/rt,
yt = −i¯αtβt/rt,
ut = αt + xt ¯βt,
vt = αt −xt ¯βt.
(A.124)
These entries have modulus one. Solving the two-dimensional factorization equations gives these choices and their
signs; each sign change is a common coordinate-pair swap. This is the continuous construction of Sec. 3 h.

## Page 29

29
If A, B are dependent, (|αt|2/|βt|2)(|αt+1|2/|βt+1|2) is constant. Positivity and the amplitude sums force |αt|2 =
|βt|2 = 1/2, hence γ = 0. The three consecutive ratios are therefore the cubic roots in some order, giving, after
scalar normalization, as = ωεs2+ls, bs = ωηs2+ms, ε, η = ±1, l, m ∈Z3. The Gauss sums are αt = iεω−ε(t+l)2/
√
2 and
βt = iηω−η(t+m)2/
√
2; dependence requires ε = η. The remaining zero-sum equation has three equal-modulus terms,
hence an equilateral triple. Every permutation of cubic roots is affine, giving exactly wt = ωj or wt = ωjωεt. The first
returns the continuous family. The second gives zt = z0ω−jt−εt(t−1)/2. For general unit zt, the lift is explicitly
xt = i¯ztαtβt/rt,
yt = −i¯αtβt/rt,
ut = αt + ztxt ¯βt,
vt = αt −ztxt ¯βt.
(A.125)
Thus only the output xt of Eq. (A.124) changes by z−1
t
; its previously computed yt, ut, vt stay fixed. Quadratic
characters cancel in xt, yt, and vt = −iut; orbit shifts and scalar phases remove the linear characters, leaving a
tensor-product qubit–qutrit triple.
Both signs give one isolated class by unitary equivalence. For bF3 = F3/
√
3, Dσ = diag(ωσt2) and Pσes = eσs, direct
summation gives
bF3Dσ bF3 = iσD−σ bF3PσD−σ,
σ = ±1.
(A.126)
The common unitary bF2 ⊗bF3 and exchange of the first two bases relate the signs up to column monomials. At the
product triple the Jacobian of Eq. (A.95) has rank 55 on the 55 dephased variables, so the inverse function theorem
isolates its equivalence class. This covers both coefficient cases and all boundary parameters. The basis formulas
in Methods Eqs. (30) and (31), and the diagonalization in Sec. 3 h, use normalized factors bFn = Fn/√n; transition
Hadamards have unit entries. Common row operations, independent column operations and basis exchange transport
the symmetry unitary. Simultaneous conjugation preserves both classified types, and a transpose transfer is basis
exchange followed by conjugation. Recognition therefore applies to the original triple.
f.
The two crossings in the Fourier chart
Translate each exact crossing to x = 0 in the horizontal slice. The certificate gives its two commuting order-three
actions, the orthogonal two-dimensional kernel planes K0, K1 fixed by the respective actions, a normal inverse A with
range V = (K0 ⊕K1)⊥, and an obstruction map B. For J = DF(0) and K = K0 ⊕K1, verify
JK = 0,
BJ = 0,
BD2F(0)[u, v] = u ⊗v
(u ∈K0, v ∈K1).
(A.127)
Independent kernel vectors and the inverse bound below give rank 51. Average A over the nine-element group and
replace B by 1
9
P
g S−1
g BYg, where Sg acts on K0 ⊗K1. This makes both maps equivariant, preserving the identities
and norm bounds. For H = AF, G = BF, the bounds used at both crossings are
∥IV −AJ|V ∥≤d = 10−14,
∥D2H(0)∥≤h2 = 1167/500,
∥D2G(0)∥≤g2 = 147/20,
∥D3H∥≤63,
∥D3G∥≤105,
∥D3H[R72, K0, K1]∥≤7,
∥D3G[R72, K0, K1]∥≤12,
∥D3H[R72, R72, K]∥≤29,
∥D3G[R72, R72, K]∥≤47.
(A.128)
These are Euclidean multilinear norms, bounded by matrix flattenings. For the 720 Fourier frequencies, set Dij = ℓi ·ℓj,
Uij = ℓiΠK0ℓT
j , Vij = ℓiΠK1ℓT
j . Exact summation gives
max
i
X
j
|Dij|3 = 308,
max
i
X
j
|DijUijVij| < 7
2,
max
i
X
j
|D2
ij(Uij + Vij)| < 61.
(A.129)
The coefficient-amplitude matrices after A, B have norms at most 63/
√
308 and 105/
√
308. Multiplication by the
square roots of these row-sum bounds gives the third-derivative bounds; differentiating and summing signed terms gives
the center Hessians. Thus finite matrix and frequency checks verify every input, without a local-solution assumption.
Choose ρ = 1/50, R = 201/10000, η = 1/1000. The product ∥k∥≤ρ, ∥y∥≤η, k ∈K, y ∈V , lies in ∥k + y∥< R.
For y 7→y −H(k + y),
q = d + h2R + 63R2/2 = 0.05963971500001 < 1,
h2ρ2/2 + 63ρ3/6 + qη < η.
(A.130)

## Page 30

30
Contraction gives a unique analytic equivariant graph y = ϕ(k) containing every zero in the product. With D = 1 −q,
r = ∥k∥, comparison with zero gives ∥ϕ(k)∥≤(h2r2/2 + 63r3/6)/D ≤Cr2, C = 3/2, and ∥k + ϕ(k)∥≤χr,
χ = 1001/1000. Every zero in the full ball ∥x∥≤ρ belongs to this product: Taylor’s theorem gives (1 −d)∥y∥≤
h2ρ2/2 + 63ρ3/6, hence ∥y∥< 0.000551 < η.
For f(u, v) = G(u + v + ϕ(u + v)), equivariance gives f(u, 0) = f(0, v) = 0, since the action fixing each axis has
no nonzero fixed vector in the obstruction output. The graph axes need not themselves consist of physical triples.
Implicit differentiation gives, with X = χr,
t(r) = (h2X + 29X2/2)/D,
s(r) = [h2 + 7X + 2(h2 + 29X)t(r) + (h2 + 63X)t(r)2]/D,
m(r) = g2X + X(47r + 105Cr2)/2,
ε(r) = 12X + 2(g2 + 47X)t(r) + (g2 + 105X)t(r)2 + m(r)s(r).
(A.131)
These bound respectively Dϕ, D2ϕ[K0, K1], DG|V on the graph, and the defect of D2f[u, v] from u ⊗v for unit
u, v. The last expression is the chain rule: mixed-Hessian change, two single graph-derivative terms, the double
graph-derivative term, and DG D2ϕ. The resulting polynomial ε(r) = P8
n=1 cnrn has nonnegative rational coefficients.
Integrating over the rectangle from (0, 0) to (u, v) yields
∥f(u, v) −u ⊗v∥≤δ∥u∥∥v∥,
δ =
7
12c1ρ +
8
X
n=2
cnρn
n + 1 < 0.885229 < 1.
(A.132)
Indeed the first radial moment is at most ρ/
√
3 < 7ρ/12; for n ≥2, convexity in ∥u∥2/(∥u∥2 + ∥v∥2) bounds it by
ρn/(n + 1). The displayed constants verify δ by rational arithmetic. Since ∥u ⊗v∥= ∥u∥∥v∥, a zero has u = 0 or
v = 0; graph equivariance then supplies one of the two physical symmetries, and recognition applies.
In the Fourier core ∥w∥≤rH/16, fourteen of the sixteen patterns pass the ordinary symmetry test. The other two
have full joint phase-distance bounds below 0.018312 < 1/50, after common gauge and integer-winding alignment with
the exact crossings. The crossing theorem therefore covers their entire enclosures. For each closed shell cube B in the
subdivision, the local tests cover B ∩{∥w∥≤rH}. Checking every shell leaf and every core-containment and outside
decision covers the original Fourier ball of radius approximately 0.13, including its boundary. The separate quartet
radius 7/40 is not used for triple classification.
g.
Arithmetic and the global conclusion
Numerical searches propose centers, multipliers, inverses and frames; their stored binary values are exact rational
inputs whose defects are verified. The verifier uses outward-rounded interval arithmetic and, for some comparisons
in the initial vector cover, binary64 arithmetic with explicit error bounds. For example, ∥M∥< b and λmin(S) > a
follow from interval LDLT factorizations of b2I −M T M and S −aI with positive pivots. Cell geometry, windings,
permutations and graph enumerations are exact.
The numerical tests in Stage C discard a vector box or remove an edge only if a strict comparison survives a margin
of 10−7. We use binary64 arithmetic rounded to nearest with gradual underflow. Dot products use binary64 products
and sums, possibly fused. The complex modulus uses a scaled sum of squares or a hypot routine with error at most
one ulp. For u = 2−53 and η = 2−1075, a correctly rounded basic operation with finite result and no overflow satisfies
| fl(z) −z| ≤u|z| + η.
(A.133)
We use the outward bounds on the radii from the phase enclosure, including the error in converting the center to
cycles. Frame entries and normalized real weights have magnitude at most one, the input radii in cycles are at most
one, and the supplied operator-norm bound K is at most three. A finite proposed weight is used as its exact binary
value because the support inequalities hold for every such weight. The bin and center exponentials have complex
absolute error at most 8u.
For each real or complex intermediate x, carry bounds |x| ≤A and |bx −x| ≤E, where bx is its computed value.
Write (B, F) for a second input and ε = 2−140. Before rounding a sum or difference, its error is at most E + F. Before
rounding a product, its error is at most
AF + BE + EF.
(A.134)
For division by a positive real scalar y ≥d > F, the error before rounding is at most (E + AF/d)/(d −F). After each
of these operations, for an ideal magnitude bound M and the propagated error e, use e + 16u(M + e) + ε. This covers

## Page 31

31
the real operations and the real-component evaluation of complex products and scalings in these comparisons. For a
sum of n ≤36 terms with bounds (A, E) per term, we use nE + 64nu n(A + E) + nε, allowing any addition order.
Absolute values of real numbers and selection of minima or maxima do not amplify the largest input error.
For norms we first hold the floating-point inputs fixed. Let N 2 be a sum of at most 36 squared components, including
the weighted norm N 2 = P
ij y2
i J2
ij, for which the implementation squares the two factors separately. The computed
nonnegative sum differs from N 2 by at most γ40N 2 + 250η, where γ40 = 40u/(1 −40u). Indeed, each summand
passes through at most three multiplications and 35 additions. Each input factor is below 216 in magnitude, so an
additive error in its square is multiplied by at most 233 before accumulation. Summing these additive errors gives
the stated allowance. Taking a square root gives error at most 128uN + ε, including rounding the square root, since
|√a −
√
b| ≤
p
|a −b| for the additive part. For uncertain inputs we add their Euclidean error using the triangle
inequality. In the weighted norm each component yiJij uses the product error above. This also bounds norms at zero.
We propagate these bounds through the expressions for Si, qji, Jij, Bik and the remainders in Eqs. (A.85)–(A.86)
and (A.88)–(A.90). In particular, the matrix product for Si sums six complex products before division by
√
6. In the
joint test we bound JT
AyA + DT ye, JT
ByB −DT ye and BT
AyA + BT
ByB before taking their respective norms. For each
test the table bounds the sum of the absolute errors of the two compared sides. The exact threshold includes the
intended decimal margin at the position where the code adds it.
comparison
combined absolute error
single-vector component, squared norm and scalar Taylor tests
2.1 × 10−11
weighted vector test
3.1 × 10−11
orthogonal and unbiased edge tests
2.4 × 10−12
joint vector and edge test
6.3 × 10−11
(A.135)
Every bound is strictly below 10−7. Thus a computed rejection implies that the exact necessary inequality fails. For
label containment we separately check the integer grid indices and the radius. Before nearest-integer conversion, each
computed midpoint times 192 differs from its exact integer by less than 1.9 × 10−12. The wrapped index differences
are then exact. Propagating through division by 192, mean subtraction, the norm and the construction of the inflated
radius gives error below 1.5 × 10−13. The stored radius therefore contains every assigned bin because its additive
allowance is 10−9. The native cover repeats the bin assignment with cutoff 1/50. For an exact centered distance d,
6 · 1922d2 is an integer. Since 6 · 1922/502 = 88.4736 and d + 1/50 < 2, the distance is more than 10−6 from the
cutoff, so both evaluations assign the same bins. The Stage C bounds also apply to pair tests on retained fine bins.
Inconclusive tests, arithmetic failures, resource limits and incomplete enumerations remain unresolved.
A certificate contains the original ball’s center, frame, radius and reconstruction choice, its complete subdivision,
and each non-outside leaf’s record, whose containment and branch are checked as in Sec. 2 e. A leaf closed by the
tests of the preceding subsections stores nothing else; they are rerun from the record. A normal-form leaf also stores
its reference completion, frames and preconditioners and the boxes, parts and tubes used by its normal-form tests.
Every bound is recomputed from these exact binary proposals, in Arb or exact arithmetic except for the margined
binary64 tests of Stage C bounded above, and symmetry and crossing matrices satisfy the exact identities above. For
each ordering discharge, the certificate stores the choice of transition M and the row and column alignment (a, b). The
verifier recomputes both score bounds and checks Eq. (A.100) with the same ΓF throughout. A certificate using this
discharge is restricted to triples satisfying Eq. (A.99).
Proposition S.7 (Finite triple-classification certificate; computer-assisted). Suppose the original atlas covers the
non-Tao Hadamard classes, every one of its 2,775 original seed balls has a complete certificate classifying at least the
triples satisfying Eq. (A.99), and the entire original Fourier chart has the core and shell certificates just described.
Then every MUB triple in C6 is equivalent to a member of the continuous construction or the isolated Fourier triple.
Proof. By Lemma S.1, order the triple as (I6, H/
√
6, K/
√
6) with H minimizing ΓF . If H is in Tao’s class there is no
completing basis [29]; otherwise the atlas, closed subdivisions, branch identifications and column covers retain H, K. A
zero satisfies neither a strict exclusion nor a strict ordering discharge. Symmetry or crossing and recognition therefore
identify the triple, proving the proposition and Conjecture 1 under its finite certification condition.
The verification reports all original seed balls closed, four with minimum-transition scope (ball IDs 1035, 1217, 1622
and 2705), and a separate complete Fourier-chart calculation.
Proof of Theorem 3. Up to equivalence every set of MUBs contains I6, and every pair is {I6, H/
√
6} with H complex
Hadamard; by Theorem 1, H is Tao’s matrix, F6 or H+(θ) for a strict seed θ. Proposition S.7 classifies the triples. Both
types of triple contain a pair whose transition lies in the Fourier family, and no such pair extends to four MUBs [28].
Hence no set contains four bases; Sec. 2 d gives a second, direct exclusion of quartets.

## Page 32

32
h.
Seeds of all mutually unbiased triples
Methods Eqs. (30) and (31) give the isolated Fourier triple and continuous family, with ω = e2πi/3. We now specify
the diagonal matrices D, R, S and the four-phase seeds. All phases are modulo 2π. For
√
6U †
2U3, take the upper-left
corner; for
√
6U †
3, take rows (1, 4, 2) and columns (1, 2, 3), dephasing before reading the seed.
The isolated triple tensors corresponding qubit and qutrit MUB bases; all three transition Hadamards are equivalent
to F6. Its two specified seeds are (2π/3, −2π/3, −2π/3, 2π/3) and (0, 0, −2π/3, 2π/3), respectively; conjugation negates
both. For the continuous family start from (θ1, θ2, θ1 −θ2, θ1) and, for ℓ= 1, 2, 3, set
β = θ2 −2θ1 + 2π(ℓ−1)
3
,
γ = −θ1 + θ2 + 2π(ℓ−1)
3
,
σ = e−iβ + ei(β−γ) + eiγ.
(A.136)
The allowed parameter pairs are exactly those satisfying
|σ|4 + 18|σ|2 + 8 Re(σ3) −27 ≤0.
(A.137)
Then the roots ρ1, ρ2, ρ3 of t3 + σt2 −¯σt −1 = 0, counted with multiplicity, have unit modulus. For every ordering,
form
A =



1
eiβ eiγ
eiγ
1
eiβ
eiβ eiγ
1


,
B =



1
ρ−1
1
ρ3
ρ3
1
ρ−1
1
ρ−1
1
ρ3
1


,
H =
 
A
B
B† −A†
!
.
(A.138)
These functions of θ1, θ2 give a Hadamard matrix. With the normalized Fourier factors specified in Sec. 3 e, compute
λk = ( bF3A bF †
3 )kk/
√
6,
µk = ( bF3B bF †
3 )kk/
√
6,
Dkk = iϵkλkµk/|λkµk|,
Rkk = λk + Dkk¯µk,
Skk = λk −Dkk¯µk,
k = 1, 2, 3,
ϵk = ±1.
(A.139)
The denominators are nonzero and the diagonal entries have unit modulus throughout the allowed domain. Substitution
in Methods Eq. (31) gives
√
6U †
2U3 = H, whose upper-left corner has the prescribed seed. The second specified corner
has seed (θ′
1, θ′
2, −2π/3, 2π/3), where
θ′
1 = arg R22S22D11
R11S11D22
,
θ′
2 = arg R33S33D11
R11S11D33
.
(A.140)
All root orderings, independent signs and repeated-root boundary cases are retained; coincident seed coordinates need
not represent equivalent triples.
4.
Fourier vanishing
This section proves the Fourier vanishing conjecture of Matolcsi, Ruzsa and Weiner from the reconstruction and
linear algebra. Sec. 4 a derives identities between complementary blocks, and Sec. 4 b uses them to make every row
and column moment vanish.
For an order-six Hadamard H and a three-element row set I, define [42, Sec. 3]
MI(H) = 1
6
6
X
j=1
Y
i∈I
Hij
Y
k/∈I
Hkj.
(A.141)
Vanishing means that the entrywise products of complementary row triples are orthogonal. Column phases cancel and
row phases give a common unit factor, so simultaneous vanishing respects equivalence.
Proposition S.8 (Fourier vanishing). If H is not equivalent to Tao’s matrix, then MI(H) = MI(HT ) = 0 for every
three-element set I.
For Tao’s symmetric representative S6 [64, Eq. (10)], three summands are 1 and three ω2, so M{1,2,3}(S6) =
(1 + ω2)/2 = −ω/2 ̸= 0. We prove the conjecture [71, Conjecture 2.3] from reconstruction and linear algebra,
independently of the numerical atlas.

## Page 33

33
a.
Complementary-block identities
For H = ( E B
C D ), B, C have the same g, η, χ. Their Ψ values vanish if g = 0, coincide and are real if g > 0, R = 0,
and are conjugate if R > 0 by Proposition S.4. Exchanging column halves gives, in every case,
Ψ(H[I, J]) = Ψ(H[Ic, Jc]),
|I| = |J| = 3.
(A.142)
Write X[2] for entrywise squaring and PX = Q
a,b Xab. Cayley’s identity [82, Theorem 1.2] gives, for any 3 × 3 matrix
whose entries have magnitude one,
det X[2] = perm(X) det X −2PXdet X,
Ψ(X) = 2| det X|2 + det X det X[2]
PX
.
(A.143)
The even and odd permanent terms each have product PX, and their pairwise-product sums are PX times their
conjugate sums. Subtract their sums of squares, using P a2 = (P a)2 −2 P
i<j aiaj, for the first formula; multiply by
det X/PX for the second. A singular block therefore has a singular entrywise square.
Define (AI)ij = H2
ij/ Q
r∈I Hrj, i ∈I, write AI,J for its columns in J, and set σ(I, J) = P
i∈I i + P
j∈J j. Jacobi’s
identity with H−1 = H†/6, then Eqs. (A.142)–(A.143), give
det H[Ic, Jc] = (−1)σ(I,J) det H
216 det H[I, J],
det AI,J = (−1)σ(I,J) det H
216 det AIc,Jc.
(A.144)
For det H[I, J] ̸= 0, cancel this factor after substitution. Otherwise Jacobi’s identity and Eq. (A.143) make both
complementary minors of the entrywise squares zero, proving the same relation.
b.
Vanishing of the row and column moments
If AI has rank three, Eq. (A.144) makes AIc rank three. Permute columns to make the first three of AI nonsingular;
the complementary three of AIc are then nonsingular. Invertible row changes give A = (I3 U) and C = (V I3).
At J0 = {1, 2, 3} both pivot minors equal one, so det AJ = (−1)
P
j∈J j−6 det CJc. Exchanging columns 1, 4 gives
U11 = −V11, and the nine exchanges give V = −UT . Undoing the row changes yields
AIA†
Ic = 0,
(AIA†
Ic)ik = 6M{i,ℓ,m}(H),
i ∈I,
Ic = {k, ℓ, m}.
(A.145)
These nine moments and their conjugates MSc = MS give all eighteen mixed row triples; only MI, MIc remain.
A nonsingular H[2][I, J] supplies such a rank-three AI. Its rows form a basis, so any nonzero row H[2][k, J], k /∈I,
can replace some row i ∈I while preserving nonsingularity. For the resulting triple I′, Eq. (A.145) using rows k, i
gives MIc; its conjugate gives MI.
If H is not equivalent to F6, Proposition S.5 gives a strict corner. Its block B has nonreal Ψ(B), so Eq. (A.143)
forces det B[2] ̸= 0. For the Fourier matrix we obtain directly
6MI(F6) =
6
X
j=1
e2πi(2P
i∈I i−21)(j−1)/6 = 0,
(A.146)
because 2 P
i∈I i −21 is odd and therefore not divisible by six. Finally, apply the row result to HT . Transposition
preserves equivalence and Tao’s representative is symmetric, so HT is non-Tao whenever H is. This proves the column
moments as well, and with them Proposition S.8.
5.
Mutually unbiased constellations
Each constellation contains {e1, . . . , e5} from the identity basis. The other vectors are listed without their normal-
ization factor 1/
√
6. Put ω = (−1 + i
√
3)/2, 1 = (1, 1, 1, 1, 1, 1)T , and define
Λ = diag(1, 1, ω, ¯ω, ω, ¯ω),
h = (1, −1, T, Q, −T, −Q)T ,
x′ = (¯x2, −1, T ¯ω¯x5, Qω¯x6, −T ¯ω¯x3, −Qω¯x4)T ,
x = b, c.
(A.147)

## Page 34

34
The three additional groups are
{5, 3, 3, 3}6 :
{1, Λ1, Λ21},
{b, Λb, Λ2b},
{c, Λc, Λ2c},
{5, 4, 3, 1}6 :
{1, h, Λ2h, Λ1},
{b, Λb, Λ2b},
{c},
{5, 5, 2, 2}6 :
{1, h, Λh, Λ2h, Λ21},
{b, b′},
{c, c′}.
(A.148)
The entries are specified separately for each case.
{5, 3, 3, 3}6.
Take
a = 1 + i
√
15
4
,
b = (1, ¯ω, 1, a, ω, a)T ,
c = (1, ¯ω, ¯a, ω, ¯a, 1)T .
(A.149)
{5, 4, 3, 1}6.
Take T = Q = 1 and
b = (1, −i, ω, 1, −iω, −i)T ,
c = (1, e, p, pq, ipde, dpq)T .
(A.150)
The four fixed phases are d = F(β), e = F(¯ωβ), p = G(β) and q = G(¯ωβ), where
R =
s√
5 −1
2
,
κ =
√
3 R3,
η = R −1 + iR2
2R2
,
β3 = R2
4 (−1 + iR3),
Y (t) = 2R Im t,
F(t) = −(Y (t) + 1)(2Y (t) −1)
κ
+ iY (t),
G(t) = (1 −i)t
R
t + η
t + η .
(A.151)
The real square roots are positive; any cube root β gives a constellation.
{5, 5, 2, 2}6.
Write b = (1, b2, . . . , b6)T , c = (1, c2, . . . , c6)T and set
(T, Q, b2, . . . , b6, c2, . . . , c6) =
1 + itj
1 −itj
12
j=1
.
(A.152)
The real vector t is the unique solution of
|z†b|2 = |z†c|2 = 6
 z ∈{1, h, Λh, Λ2h, Λ21}

,
|b†c|2 = |b†c′|2 = 6
(A.153)
in the rational box
∥t −m/107∥∞≤10−6,
m = (88191, −12383399, −17366867, −6227352, −15603052, −1112587,
34985264, 13037208, 17392983, 1296019, −22919921, 7181585)T .
(A.154)
We first find an approximate solution numerically, then use interval arithmetic to prove that the stated box contains
exactly one solution of the overlap equations, which specifies the vector entries as exact algebraic numbers. The
remaining overlaps follow from the antiunitary map Jx = (¯x2, −¯x1, T ¯ω¯x5, Qω¯x6, −T ¯ω¯x3, −Qω¯x4)T , for which x′ = Jx
when x1 = 1. Since J2 = −I and ⟨Ja, Jb⟩= ⟨b, a⟩, ⟨x, Jx⟩= 0, so b ⊥b′ and c ⊥c′. J permutes, up to phases, the
rays of the orthonormal basis completing the five-vector group, so the first line of Eq. (A.153) carries over to b′, c′, the
sixth vector by Parseval. Finally |⟨Jb, Jc⟩| = |⟨b, c⟩| and |⟨Jb, c⟩| = |⟨b, Jc⟩| give the remaining cross overlaps.
Strong unextendibility.
Every classified triple is strongly unextendible: no unit vector is unbiased to all three bases.
For the continuous normal form this is Ref. [66, Corollary 9.1]; for the isolated Fourier triple, equivalent to a product
triple, it is Ref. [31]. This resolves Problem 10.3 of Ref. [61]. In a hypothetical {5, 5, 5, 1}6, complete each five-vector
set by its unique orthogonal ray. A unit vector unbiased to the first five members is also unbiased to the sixth, since
|⟨b6|v⟩|2 = 1 −P5
r=1 |⟨br|v⟩|2 = 1/6. Applying this successively gives three MUBs and a vector unbiased to all three,
contradicting strong unextendibility.
