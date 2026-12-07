---
id: LIB-016573
index: '016573'
title: Exact Fourier Certificates for Complex Hadamard Matrices of Order Six
domain: quantum_mechanics
subdomain: complex_hadamard_matrices
key_concepts:
- fourier_vanishing_conjecture
- matolcsi_ruzsa_weiner
- complex_hadamard
- rational_certificates
summary: Proves the Matolcsi-Ruzsa-Weiner Fourier-vanishing conjecture for order-6
  complex Hadamard matrices; gives exact certificate bound N(6) <= 5.
source_pdf: Exact-Fourier-certificates-for-complex-Hadamard-matrices-of-order-six-September-24-2026.pdf
relative_pdf_path: omega_engine_library/coda_library/downloads/openai_math/family_266_mub6/Exact-Fourier-certificates-for-complex-Hadamard-matrices-of-order-six-September-24-2026.pdf
content_fingerprint: f1bb6579712fe78b50b9c356a99538f3
sha256: 6bc2448ff13557610112e91ae6e713d0b469588cd9e1e3f9b44c04fc422fd612
thin: false
slug: exact_fourier_certificates_mub6
omega_relevance:
  tower_layer: Finite QM / MUB6
  mechanism_binding: MUB(6)=3 exact Fourier certificates
  authority_effect: None
---

# Exact Fourier Certificates for Complex Hadamard Matrices of Order Six

**Source File:** `Exact-Fourier-certificates-for-complex-Hadamard-matrices-of-order-six-September-24-2026.pdf`  
**Repository Location:** `omega_engine_library/coda_library/downloads/openai_math/family_266_mub6/Exact-Fourier-certificates-for-complex-Hadamard-matrices-of-order-six-September-24-2026.pdf`  
**SHA-256:** `6bc2448ff13557610112e91ae6e713d0b469588cd9e1e3f9b44c04fc422fd612`  
**AuthorityEffect:** `None`

---

<!-- Page 1 -->
Exact Fourier certificates for complex Hadamard matrices of order six
OpenAI
September 24, 2026
Abstract
We prove the Fourier-vanishing conjecture of Matolcsi, Ruzsa, and Weiner: every complex Hadamard
matrix of order six outside Tao’s cubic equivalence class has a vanishing character sum at every permutation
of (1, 1, 1, −1, −1, −1). We also give an exact certificate excluding seven mutually unbiased bases in C6;
by Weiner’s completion theorem, this yields an upper bound of five. Both certificates use only integer and
rational arithmetic, and the complete verifier is included.
1
Introduction
A complex Hadamard matrix of order six is a matrix 𝐻∈T6×6 with 𝐻∗𝐻= 6𝐼, where T = {𝑧∈C : |𝑧| = 1}.
Its columns become an orthonormal basis after normalization by 1/
√
6. The same columns are also points of
the torus T6, and their character sums record constraints that orthogonality places on their phases. We study
the normalized sums
𝑔𝐻(𝑎) = 1
6
5
∑︂
𝑘=0
5
∏︂
𝑖=0
𝐻(𝑖, 𝑘)𝑎𝑖,
𝑎∈Z6,
5
∑︂
𝑖=0
𝑎𝑖= 0.
(1)
The balancing condition makes these sums invariant under multiplying individual columns by phases. Write
𝑒0, . . . , 𝑒5 for the standard coordinate vectors. Orthogonality gives 𝑔𝐻(𝑒𝑖−𝑒𝑗) = 0 for 𝑖≠𝑗. A more
restrictive vanishing at the charge
𝛼= (1, 1, 1, −1, −1, −1)
was conjectured by Matolcsi, Ruzsa, and Weiner [15, Conjecture 2.3]. It links a degree-six character to the
structure of an individual Hadamard matrix, without assuming that the matrix belongs to a larger family of
unbiased bases.
The conjecture has one exceptional equivalence class. Here two Hadamard matrices are equivalent if they
differ by row and column permutations and by multiplication of individual rows and columns by elements of
T. Put 𝜔= exp(2𝜋i/3), and define 𝑇= (𝜔𝑡𝑖𝑗)5
𝑖, 𝑗=0 by
𝑡𝑖𝑗=
⎧⎪⎪⎪⎨
⎪⎪⎪⎩
0,
𝑖= 0 or 𝑗= 0 or 𝑖= 𝑗,
1,
𝑖, 𝑗∈{1, . . . , 5},
𝑖−𝑗≡±1
(mod 5),
−1,
otherwise.
(2)
This is the cubic matrix in Tao’s construction [23, p. 254]; the same representative already appears in
Moorhouse’s study of 2-transitive complex Hadamard matrices [18, Example 1.1]. Its five noninitial indices
form a cycle: adjacent indices carry the exponent 1 and nonadjacent distinct indices carry −1. The matrix
and its entrywise square are both Hadamard.
1

<!-- Page 2 -->
Theorem 1.1 (Fourier vanishing). Let 𝐻be a complex Hadamard matrix of order six. If 𝐻is not equivalent
to the cubic matrix 𝑇in (2), then
𝑔𝐻(𝜋𝛼) = 0
for every coordinate permutation 𝜋.
Theorem 1.1 proves the conjecture for arbitrary complex Hadamard matrices. The normalization in
(1) divides the character sums used in [15] by six and therefore leaves the vanishing assertion unchanged.
Multiplying rows by phases multiplies each character by a unit scalar; together with the balancing condition,
this shows that the assertion respects the stated equivalence relation.
1.1
Fourier methods and mutually unbiased bases
Two orthonormal bases in C𝑑are mutually unbiased if every inner product between their vectors has modulus
𝑑−1/2. Such bases describe complementary measurements and arise in quantum state determination [7, 25].
A family contains at most 𝑑+ 1 bases, and complete families attaining that bound exist in prime-power
dimensions [25]. The first dimension outside that construction is six. Write 𝑁(6) for the maximum size of a
mutually unbiased family in C6.
Fixing one basis identifies every other unbiased basis with a complex Hadamard matrix. Matolcsi
developed a Fourier and Delsarte approach to the resulting constraints on torus points [13]. Matolcsi, Ruzsa,
and Weiner developed identities for the associated character sums and formulated the vanishing conjecture
addressed here [15]. Maxwell and Brierley proved that vanishing for the Karlsson family [17, Theorem 4.1].
Theorem 1.1 removes the family restriction. The exceptional matrix is usually denoted 𝑆6 in the Hadamard
literature [22, Section 5.6.4]; Section 4 gives the precise identification with (2).
The structural step has a separate antecedent. Lisoněk introduced S-Hadamard matrices, for which both 𝐻
and 𝐻◦2 are Hadamard [12, Definition 2.1]. Phangara conjectured that every order-six S-Hadamard matrix is
equivalent to the cubic example [21, Conjecture 3.1.6]. Proposition 4.1 proves this assertion. The uniqueness
of the cube-root class itself appears in the Butson classification of Lampio, Östergård, and Szöllősi [10,
Theorem 4.1 and Table 2] and in Liang, Chen, Long, and Qiu [11, Lemma 10]. The additional step here
derives cube-root entries from the two Hadamard conditions on arbitrary phases.
There is also a substantial history of positive certificates for the MUB problem. Brierley and Weigert
formulated polynomial and semidefinite approaches [3]. Matolcsi and Weiner strengthened the Delsarte
witness method for prescribed Hadamard families [16], and Kolountzakis, Matolcsi, and Weiner developed
the positive-definite-function approach on compact groups [9]. Gribling and Polak applied permutation
symmetry to positive moment matrices in a tracial noncommutative formulation of the MUB problem [6].
Our finite invariant-moment certificates belong to this line of work. Their specific character identities and
shared-column test functions are described below.
Bandeira, Doppelbauer, and Kunisky proved that positive-definite polynomials of degree at most six in
the entries of a single unitary transition matrix and their conjugates cannot improve the seven-basis bound in
dimension six [1, Theorem 1.10]. That result concerns its specified single-matrix relaxation. The mixed
certificate here uses products of character sums from several transitions and relations of higher total order.
The individual-matrix statement also supplies an input to a second exact certificate within this paper. It
yields the following complete-family obstruction.
Theorem 1.2 (No complete family). There do not exist seven orthonormal bases 𝐵𝑟= (𝑏𝑟,0, . . . , 𝑏𝑟,5) of C6,
1 ≤𝑟≤7, such that
||⟨𝑏𝑟,𝑖, 𝑏𝑠, 𝑗⟩
||2 = 1
6
(𝑟≠𝑠, 0 ≤𝑖, 𝑗≤5).
By Weiner’s completion theorem, any 𝑑mutually unbiased bases in C𝑑extend to a complete family [24,
Corollary 3.4]. Theorem 1.2 therefore gives 𝑁(6) ≤5. Under its stated binary64 arithmetic and compiler
2

<!-- Page 3 -->
conditions and complete-execution certificate contract, the companion paper [19, Theorem 1.1, Section 7 and
Appendix A] gives the sharper value 𝑁(6) = 3. The Fourier theorem concerns each individual Hadamard
matrix; its content is distinct from a bound on the number of bases. For transitions in MUB triplets, Matolcsi,
Matszangosz, Varga, and Weiner conjecture both this vanishing and a further condition coupling characters at
3𝛼for 𝐻and 𝐻∗[14, Conjecture 2]. Their route to 𝑁(6) = 3 also uses a separate conjecture excluding the
Szöllősi family from quadruplets [14, Conjecture 3 and Proposition 4.2].
1.2
Proof strategy
The main difficulty is to obtain a universal statement about phases from orthogonality without restricting the
matrix to a parametrized family. We average monomials in its entries over distinct row and column indices.
Summing a row with one exponent +1 and one exponent −1 against orthogonality expresses its moment
in terms of moments with merged rows. A formal seven-row version has no unused physical row; it gives
a homogeneous relation among six-row moments. Products of character sums expand into these injective
moments by grouping column samples according to which indices coincide.
The first certificate adds an auxiliary absolute square to a product |𝑔𝐻(𝛼)𝑔𝐻(𝑞)|2 and proves that their
finite average is zero. Every summand is nonnegative, so the product vanishes for every row ordering. Two
choices of 𝑞force a dichotomy: either all permuted 𝛼characters vanish, or the entrywise square 𝐻◦2 is
Hadamard. In the latter case, Newton’s identities constrain every row ratio to two rotated triples of cube roots.
An orthogonality argument then forces the whole dephased matrix to be cubic, and a five-cycle classifies it as
𝑇. This proves Theorem 1.1.
The complete-family obstruction requires more than the vanishing condition on one matrix. We first
exclude a cubic transition matrix from such a family by an exact finite character calculation. For the remaining
case, we average products of character sums over ordered basis pairs and triples. Sampling one additional
column shared by all test functions expresses their Gram entries as combinations of three-factor moments.
Six explicitly specified positive quadratic forms have a combined expansion whose constant term dominates,
with negative sign, the sum of the absolute values of all other coefficients. Since every retained moment has
absolute value at most one, this contradicts positivity.
The certificates are finite rational identities. Modular elimination locates candidate substitutions, and
exact integer multiplication proves that they hold for every actual moment vector. The calculation does
not require those moment values to be rational. Section 7 explains this distinction and traces the verifier’s
operations back to the sampled variables.
Section 2 fixes the character notation. Section 3 constructs the single-matrix certificate and its dichotomy.
Section 4 classifies the cubic alternative and proves Theorem 1.1. Section 5 derives the complete-family
identities and excludes a cubic pair. Section 6 constructs the shared-column Gram certificate and proves
Theorem 1.2. Section 7 verifies both exact calculations, and Appendix A prints the complete standard-library
Python verifier, including all integer weights.
2
Characters and phase invariance
The Hermitian inner product is conjugate-linear in its first argument. We index the coordinates of C6 by
0, . . . , 5, and write 𝑒0, . . . , 𝑒5 for the standard coordinate vectors. For a square Hadamard matrix, 𝐻∗𝐻= 6𝐼
also implies 𝐻𝐻∗= 6𝐼. The equivalence relation and normalized character 𝑔𝐻are those of Section 1. Every
Hadamard matrix can be dephased, meaning that its first row and first column are all ones, by multiplying
rows and columns by elements of T.
3

<!-- Page 4 -->
A charge is a vector 𝑎∈Z6 with ∑︁
𝑖𝑎𝑖= 0. Its order and character are
ord(𝑎) =
∑︂
𝑎𝑖>0
𝑎𝑖,
𝑥𝑎=
5
∏︂
𝑖=0
𝑥𝑎𝑖
𝑖
(𝑥∈T6).
For the column characters in (1), put
𝐷= {𝑒𝑖−𝑒𝑗: 0 ≤𝑖, 𝑗≤5, 𝑖≠𝑗}.
We retain 𝛼= (1, 1, 1, −1, −1, −1) from the introduction. In particular, |𝑔𝐻(𝑎)| ≤1, 𝑔𝐻(0) = 1, and
𝑔𝐻(−𝑎) = 𝑔𝐻(𝑎). A permutation 𝑝acts by (𝑃𝑝𝑎)𝑖= 𝑎𝑝(𝑖). When we write a permuted charge, all
coordinates are permuted together; we also abbreviate 𝑃𝑝𝑎as 𝑝𝑎.
Balanced charges make 𝑔𝐻invariant under column phases. Multiplying row 𝑖by 𝑢𝑖multiplies 𝑔𝐻(𝑎)
by 𝑢𝑎. Thus products whose total charge is zero are unchanged by row phases as well. These elementary
observations will justify dephasing and the invariant moments below.
3
Injective moments and a dichotomy for one Hadamard matrix
For a matrix 𝐻and a row permutation 𝜋, write 𝐻𝜋(𝑖, 𝑘) = 𝐻(𝜋(𝑖), 𝑘). The following dichotomy is the
single-matrix step in the proof of Theorem 1.1.
Corollary 3.1 (Dichotomy). For every 6 × 6 Hadamard matrix 𝐻, at least one of the following conditions
holds:
(M) 𝑔𝐻𝜋(𝛼) = 0 for every row permutation 𝜋;
(C) the entrywise square 𝐻◦2 is a Hadamard matrix.
Condition (M) is the Fourier condition in Matolcsi, Ruzsa, and Weiner’s conjecture [15, Conjecture 2.3];
Section 4 will classify condition (C). We prove the dichotomy from an exact identity between averages of
nonnegative quantities, using only orthogonality and unimodularity of one matrix.
3.1
Injective moments
Fix a 6 × 6 Hadamard matrix 𝐻. An exponent matrix is an integer matrix 𝐴= (𝐴𝑢𝑣) whose row sums and
column sums are all zero. For 𝐴of size 𝑝× 𝑞, with 𝑝, 𝑞≤6, define
𝑚𝐻(𝐴) = E Re
[︄𝑝−1
∏︂
𝑢=0
𝑞−1
∏︂
𝑣=0
𝐾(︁𝜌(𝑢), 𝜅(𝑣))︁𝐴𝑢𝑣
]︄
.
(3)
Here 𝐾is 𝐻or 𝐻T with probability 1/2 each, 𝜌: {0, . . . , 𝑝−1} →{0, . . . , 5} and 𝜅: {0, . . . , 𝑞−1} →
{0, . . . , 5} are uniformly chosen injections, and these three choices are independent. Negative exponents are
well defined because every matrix entry has modulus one. We set 𝑚𝐻(∅) = 1 for the empty exponent matrix.
In particular,
|𝑚𝐻(𝐴)| ≤1.
(4)
Permuting the rows or columns of 𝐴leaves this expectation unchanged. Replacing 𝐴by −𝐴conjugates
the monomial and therefore leaves its real part unchanged. Also 𝑚𝐻(𝐴T) = 𝑚𝐻(𝐴): transposition exchanges
the two injections and interchanges the equally weighted choices of 𝐾. Finally, a zero row or column can be
deleted. Indeed, its factor is one, and deleting a coordinate of a uniformly chosen injection leaves a uniformly
4

<!-- Page 5 -->
chosen injection on the remaining coordinates. These facts justify all the identifications of exponent matrices
used below.
For a balanced integer row 𝑎, its order is ord(𝑎) = ∑︁
𝑗:𝑎𝑗>0 𝑎𝑗, consistently with the notation for charges.
The following relation eliminates any row of order one.
Lemma 3.2 (Contraction of an order-one row). Let 𝐴be a balanced exponent matrix with 𝑝rows and 𝑞≤6
columns, and suppose row 𝑖has order one. For ℓ≠𝑖, let 𝐴𝑖→ℓbe obtained by adding row 𝑖to row ℓand then
deleting row 𝑖. If 𝑝≤6, then
(7 −𝑝)𝑚𝐻(𝐴) = −
∑︂
0≤ℓ<𝑝
ℓ≠𝑖
𝑚𝐻(𝐴𝑖→ℓ).
(5)
If 𝑝= 7, the valid relation is instead
∑︂
0≤ℓ<7
ℓ≠𝑖
𝑚𝐻(𝐴𝑖→ℓ) = 0.
(6)
Every moment in (6) has at most six rows; no moment with seven injectively sampled rows is defined or used.
The analogous relations hold for columns by transposition.
Proof. Since row 𝑖is balanced and has order one, it has a +1 in one column 𝑣+, a −1 in another column 𝑣−,
and zeros elsewhere. Fix 𝐾, the column injection 𝜅, and an injective assignment of the other 𝑝−1 rows.
Write 𝑀for the product of the factors contributed by those rows. The columns 𝜅(𝑣+) and 𝜅(𝑣−) are distinct,
so column orthogonality gives
𝑀
5
∑︂
𝑡=0
𝐾(︁𝑡, 𝜅(𝑣+))︁𝐾(︁𝑡, 𝜅(𝑣−))︁= 0.
Both choices of 𝐾are Hadamard matrices: for a square matrix, column orthogonality also gives row
orthogonality.
When 𝑝≤6, there are 7 −𝑝row labels not yet assigned. The sum over those labels is 7 −𝑝times the
conditional expectation obtained by assigning row 𝑖uniformly to an unused label. Averaging the already
fixed assignments produces (7 −𝑝)𝑚𝐻(𝐴). For each occupied label, say that of row ℓ, the corresponding
monomial adds the exponents of row 𝑖to those of row ℓ. Its average is 𝑚𝐻(𝐴𝑖→ℓ). Taking real parts and
averaging also over 𝐾and 𝜅proves (5). If a contraction creates a zero row or column, deletion is justified by
the marginal argument preceding the lemma.
When 𝑝= 7, the six other rows occupy all six available labels. There is no unused-label contribution.
The same orthogonality equation is therefore precisely the sum of the six contractions in (6).
□
Repeatedly applying Lemma 3.2 to rows or columns of order one expresses any moment with both
dimensions at most six as a rational linear combination of the empty moment and moments whose nonzero
rows and columns all have order at least two. Each contraction reduces the number of rows or columns, so
this procedure terminates. Choosing representatives under the symmetries above introduces no additional
mathematical relation.
3.2
From products of characters to injective moments
For a permutation 𝜋of {0, . . . , 5}, write 𝐾𝜋(𝑖, 𝑘) = 𝐾(𝜋(𝑖), 𝑘). We use the notation
⟨︁
𝐹( ˜︁
𝐻)
⟩︁
𝐻=
1
2 · 6!
∑︂
𝐾∈(𝐻,𝐻T)
∑︂
𝜋∈𝑆6
𝐹(𝐾𝜋)
(7)
5

<!-- Page 6 -->
for the average over the two orientations and all row permutations. The ordered pair (𝐻, 𝐻T) in this formula
is counted with multiplicity even when its entries coincide. Column permutations do not change 𝑔˜︁
𝐻and need
not be included.
Let (6)𝑘= 6 · 5 · · · (6 −𝑘+ 1), with (6)0 = 1.
Lemma 3.3 (Equality-pattern expansion). Let 𝑎1, . . . , 𝑎𝑛∈Z6 be balanced charges satisfying ∑︁𝑛
𝑗=1 𝑎𝑗= 0,
and let 𝐴be the matrix with these columns. For a set partition S of {1, . . . , 𝑛}, form 𝐴S by replacing the
columns in each block 𝑆∈S by their sum ∑︁
𝑗∈𝑆𝑎𝑗. Then
⟨︄
Re
𝑛
∏︂
𝑗=1
𝑔˜︁
𝐻(𝑎𝑗)
⟩︄
𝐻
=
∑︂
S a set partition of {1,...,𝑛}
|S|≤6
(6)|S|
6𝑛
𝑚𝐻(𝐴S).
(8)
The ordering of the blocks of S is immaterial.
Proof. Expanding the product of characters samples 𝑛columns independently and uniformly from the six
columns of ˜︁
𝐻. Group the summands by their equality pattern: two positions belong to the same block
precisely when their column labels coincide. For a specified partition with 𝑘blocks, the distinct block labels
have (6)𝑘possible assignments, each with probability 6−𝑛. Conditional on this pattern, the block labels form
a uniform injection. Multiplying the factors with the same column label adds their exponents, giving 𝐴S.
Averaging over the row permutation, the orientation, and the real part gives exactly its injective moment.
Partitions with more than six blocks have no assignments and contribute nothing.
□
The hypotheses on the charges ensure that every matrix in (8) has both row and column sums zero.
Moreover, 𝑔𝐻(𝑎) = 𝑔𝐻(−𝑎), so absolute squares of products are covered by the lemma. A zero charge may
be omitted before applying the expansion, since its factor is 𝑔𝐻(0) = 1; equivalently, integrating out its
independently sampled column does not change the distribution of the remaining columns.
For example, if 𝑎is a balanced charge and [𝑎, −𝑎] denotes the two-column exponent matrix, the two
possible equality patterns give
⟨︁
|𝑔˜︁
𝐻(𝑎)|2⟩︁
𝐻= 1
6 + 5
6𝑚𝐻([𝑎, −𝑎]).
The first term comes from equal sampled columns, where all exponents cancel; the second comes from two
distinct columns. The certificate below uses the same expansion for products with up to four factors.
3.3
An exact identity and its consequence
The auxiliary expression below is chosen so that orthogonality yields a sum of nonnegative terms equal to
zero. The resulting vanishing products will force the dichotomy.
Retain 𝛼= (1, 1, 1, −1, −1, −1) and put
𝑤= (−3, −2, 0, 1, 2, 2),
𝑎1 = (−1, −1, 0, 0, 1, 1),
𝑎2 = (−2, 0, 0, 0, 1, 1),
𝑎3 = (−1, −1, 0, 1, 0, 1),
𝑎4 = (−1, −1, 0, 1, 1, 0).
Define
𝐿𝐻= −𝑔𝐻(𝑤) +
4
∑︂
𝑗=1
𝑐𝑗𝑔𝐻(𝑎𝑗)𝑔𝐻(𝑤−𝑎𝑗),
(𝑐1, 𝑐2, 𝑐3, 𝑐4) = (2, 1, 1, 1),
(9)
and the two charges
𝑞cross = (2, 0, 0, −2, 0, 0),
𝑞same = (2, −2, 0, 0, 0, 0).
6

<!-- Page 7 -->
Every term defining 𝐿𝐻has total charge 𝑤. The nonzero entries of 𝑞cross lie in opposite sign triples of 𝛼,
whereas those of 𝑞same lie in the same triple. These two choices will supply the squared-row inner products in
the proof of the dichotomy.
Proposition 3.4 (Single-matrix certificate). For every 6 × 6 Hadamard matrix 𝐻and for each 𝑞∈
{𝑞cross, 𝑞same},
3
⟨︁
|𝐿˜︁
𝐻|2⟩︁
𝐻+
⟨︁
|𝑔˜︁
𝐻(𝛼)𝑔˜︁
𝐻(𝑞)|2⟩︁
𝐻= 0.
(10)
Proof. Expand the two absolute squares and apply Lemma 3.3 to each resulting product. Every product
has total charge zero, at most four factors, and sum of the orders of its charges equal to ten. Consequently
the resulting expression is a rational linear combination of injective moments. Apply Lemma 3.2 until all
remaining nonzero row and column orders are at least two, and choose representatives under row and column
permutations, negation, and transposition.
The relations used to reduce this expression further are (6), generated from exponent matrices with seven
rows, two through four columns, positive row orders, column orders at least two, and total order at most eleven,
with a chosen row of order one. The total order of an exponent matrix is the sum of its row orders, equivalently
the sum of its column orders. The right sides of these relations are reduced by the same contraction procedure.
Thus all relations used are consequences of Lemma 3.2 and the stated symmetries.
Section 7 verifies in exact rational arithmetic that substitution of these relations makes every coefficient of
the expanded left side of (10) zero, for each of the two specified charges 𝑞. In particular, its elimination rules
hold for every moment vector satisfying those relations, whether or not there are further relations between
the moments. The complete finite computation, including the two coefficient comparisons, is included in
Appendix A. The resulting identity therefore holds for the moment vector of every Hadamard matrix 𝐻, which
proves the proposition.
□
Proof of Corollary 3.1. The average in (10) is finite, and each choice of orientation and row permutation
has positive weight. Every summand is nonnegative. Proposition 3.4 therefore implies, separately for every
ordering of the rows of 𝐻,
𝑔𝐻𝜋(𝛼)𝑔𝐻𝜋(𝑞cross) = 0,
𝑔𝐻𝜋(𝛼)𝑔𝐻𝜋(𝑞same) = 0.
Suppose (M) fails. The ordering witnessing its failure divides the row indices into two triples 𝐼+ and 𝐼−on
which the charge is +1 and −1, respectively. Permutations within either triple do not change this nonzero
character. By placing any chosen 𝑖∈𝐼+ and 𝑗∈𝐼−in positions 0 and 3, the first product identity gives
𝑔𝐻(2(𝑒𝑖−𝑒𝑗)) = 0. By placing any two distinct indices of 𝐼+ in positions 0 and 1, the second product identity
gives the same vanishing for that pair. Interchanging the two triples conjugates the nonzero character, since
𝑔𝐻(−𝑎) = 𝑔𝐻(𝑎). The same argument therefore treats pairs within 𝐼−and all remaining ordered cross pairs.
Hence
𝑔𝐻
(︁2(𝑒𝑖−𝑒𝑗))︁= 0
for every 𝑖≠𝑗.
For distinct rows 𝑖, 𝑗, this says
5
∑︂
𝑘=0
𝐻(𝑖, 𝑘)2𝐻( 𝑗, 𝑘)2 = 6𝑔𝐻
(︁2(𝑒𝑖−𝑒𝑗))︁= 0.
Every row of 𝐻◦2 has squared norm six. Thus 𝐻◦2(𝐻◦2)∗= 6𝐼, which for a square matrix also implies
(𝐻◦2)∗𝐻◦2 = 6𝐼. Its entries are unimodular, so (C) holds.
□
7

<!-- Page 8 -->
4
The cubic alternative
We now classify the second alternative of Corollary 3.1 and complete the proof of Theorem 1.1. Throughout
this section, put 𝜔= exp(2𝜋𝑖/3). Matrices satisfying the two Hadamard conditions are called S-Hadamard
matrices [12, Definition 2.1]. The following proposition proves the order-six classification conjectured by
Phangara [21, Conjecture 3.1.6]. Its representative is the matrix in Tao’s construction [23, p. 254].
Proposition 4.1 (Classification of the cubic alternative). Suppose that 𝐻and its entrywise square 𝐻◦2 are
Hadamard matrices of order six. By multiplying rows and columns by unit complex numbers and permuting
rows and columns, one can transform 𝐻into the matrix 𝑇in (2). In particular, every entry of the transformed
matrix is a cube root of unity.
Proof. Let 𝑣= (𝑣0, . . . , 𝑣5) be the entrywise ratio of two distinct rows of 𝐻, and set 𝑝𝑘(𝑣) = ∑︁
𝑖𝑣𝑘
𝑖. The two
Hadamard conditions give 𝑝1(𝑣) = 𝑝2(𝑣) = 0. If 𝑒𝑘denotes the 𝑘th elementary symmetric function of these
six coordinates, Newton’s identities give 𝑒1 = 𝑒2 = 0. Since |𝑣𝑖| = 1,
𝑒6−𝑘= 𝑒6𝑒𝑘,
so 𝑒4 = 𝑒5 = 0 as well. Consequently
5
∏︂
𝑖=0
(𝑧−𝑣𝑖) = 𝑧6 −𝑒3𝑧3 + 𝑒6.
Factoring this as a quadratic in 𝑧3 shows that the multiset of coordinates of 𝑣is the union of two rotated
cube-root triples. The triples may coincide. Thus the cubed coordinates have either one value six times or
two distinct values three times each. The same conclusion holds for ratios of columns, because both matrices
also have orthogonal columns.
Dephase 𝐻, making its initial row and column equal to one. This preserves both Hadamard conditions.
Every row of 𝐻◦3 is now either all ones or has the value 1 three times and a value 𝑥≠1 three times. For a
nonconstant row, call the three positions carrying 𝑥its support; its support excludes column zero.
All nonconstant rows have the same support. Indeed, suppose two distinct supports 𝑆,𝑈have respective
values 𝑥, 𝑦≠1, and put 𝑘= |𝑆∩𝑈|. As 𝑆,𝑈are three-element subsets of five positions, 𝑘∈{1, 2}. The
cubed row ratio has the following values and multiplicities:
value
1
𝑥
𝑦−1
𝑥𝑦−1
multiplicity
𝑘
3 −𝑘
3 −𝑘
𝑘.
Every multiplicity is positive, whereas this ratio can have at most two distinct cubed values. The three
values 1, 𝑥, 𝑦−1 therefore force 𝑥= 𝑦−1. Next 𝑥𝑦−1 = 𝑥2 must equal 1 or 𝑥, which forces 𝑥= 𝑦= −1. The
two multiplicities would then be 2𝑘and 6 −2𝑘, namely 2 and 4 in some order, contradicting the required
multiplicities 3 and 3. Applying the same argument to columns proves the corresponding assertion for their
supports.
Suppose that 𝐻◦3 is not all ones. Its common nonconstant-row support consists of three columns. Each
of those columns has exactly three non-one entries, so exactly three rows are nonconstant. Comparing their
values in any one of these columns shows that their non-one values coincide. After arranging these two
classes of rows and columns, the cubed matrix therefore has the form
𝐻◦3 =
(︃𝐽3
𝐽3
𝐽3
𝑥𝐽3
)︃
,
𝑥≠1,
(11)
where 𝐽3 is the all-ones matrix of order three.
8

<!-- Page 9 -->
Restrict each row of 𝐻to the three columns of the 𝑥𝐽3 block. For rows from opposite classes, the ratio
cubes to 𝑥or 𝑥−1 on these columns and to 1 on the other three. The two rotated triples in that ratio are
therefore separated by this division of the columns. Their sums are zero, so the restrictions of rows from
opposite classes are mutually orthogonal.
Each class spans a space of dimension at least two on these three columns. To see this, suppose that the
three restrictions in one class span a line. Each has squared norm three, so the inner product of any two has
modulus three. Orthogonality of the full rows forces their complementary restrictions to have inner product
of modulus three as well. Equality in Cauchy–Schwarz makes these complementary restrictions proportional.
The three full rows would then lie in a space of dimension at most two, contrary to their orthogonality. Thus
the two mutually orthogonal restricted spans have dimensions at least two, which is impossible in C3. This
excludes (11). Every entry of the dephased 𝐻is consequently a cube root of unity.
In each noninitial row and column, orthogonality to the initial one implies that each cube root occurs
twice. There is therefore exactly one additional entry equal to one in each noninitial row and column. These
entries form a matching and may be placed on the diagonal by a column permutation. Write the other entries
as 𝜔𝑠𝑖𝑗, where 𝑠𝑖𝑗∈{−1, 1} and 𝑖, 𝑗∈{1, . . . , 5} are distinct. Each such row has two plus signs and two
minus signs.
For two distinct noninitial rows 𝑖, 𝑗, their ratio contains each root twice. They agree at column zero,
disagree at columns 𝑖, 𝑗, and hence agree at exactly one of the remaining three columns. There are thus two
sign mismatches among those three columns, giving
∏︂
𝑘∉{0,𝑖, 𝑗}
𝑠𝑖𝑘𝑠𝑗𝑘= 1.
The product of the four signs in each complete noninitial row is also one. It follows that 𝑠𝑖𝑗𝑠𝑗𝑖= 1, so
𝑠𝑖𝑗= 𝑠𝑗𝑖. The plus signs define a simple undirected graph of degree two on five vertices. Its components are
cycles of length at least three; therefore it is a single five-cycle. A simultaneous permutation of the noninitial
rows and columns now gives (2); Figure 1 shows its two off-diagonal exponent classes. For completeness, the
displayed 𝑇is itself Hadamard: every difference of distinct exponent rows contains each residue modulo three
twice, as seen by separating an initial-row pair, an adjacent pair on the cycle, and a nonadjacent pair. Its
entrywise square is 𝑇and is Hadamard as well.
□
1
2
3
4
5
𝑡𝑖𝑗= 1
𝑡𝑖𝑗= −1
Figure 1: The five-cycle determining the noninitial off-diagonal entries of the cubic matrix 𝑇. Solid edges
contribute 𝜔and dashed edges contribute 𝜔−1. The diagonal and the initial row and column consist of ones.
The classification also settles the Fourier-vanishing conjecture of Matolcsi, Ruzsa, and Weiner [15,
Conjecture 2.3]. Here equivalence means multiplication of rows and columns by unit complex numbers and
permutation of rows and columns. The matrix 𝑇is equivalent to the spectral matrix 𝑆6 displayed in [22,
(93)–(94)]: with our zero-based indices, 𝑇𝑖𝑗= (𝑆6)𝑝(𝑖),𝑝( 𝑗) for (𝑝(0), . . . , 𝑝(5)) = (0, 1, 2, 5, 4, 3).
Proof of Theorem 1.1. If 𝑔𝐻(𝜋𝛼) were nonzero for some coordinate permutation 𝜋, Corollary 3.1 would
imply that 𝐻◦2 is Hadamard. Proposition 4.1 would then make 𝐻equivalent to 𝑇, a contradiction.
□
9

<!-- Page 10 -->
5
Complete families and the cubic obstruction
We turn to Theorem 1.2. The first step is to exclude the cubic alternative from a complete family. We begin
with the character identities that record mutual unbiasedness and completeness.
5.1
Character identities of a complete family
Suppose that 𝐵1, . . . , 𝐵7 are mutually unbiased orthonormal bases. For 𝑟≠𝑠, define their transition matrix by
𝐻𝑟𝑠(𝑖, 𝑘) =
√
6 ⟨𝑏𝑟,𝑖, 𝑏𝑠,𝑘⟩.
Unbiasedness and orthonormality imply that 𝐻𝑟𝑠is Hadamard and that 𝐻𝑠𝑟= 𝐻∗
𝑟𝑠. With a reference basis 𝑟
fixed, we abbreviate 𝐻𝑟𝑠and 𝑔𝐻𝑟𝑠to 𝐻𝑠and 𝑔𝑠.
Lemma 5.1. For each fixed reference basis the following identities hold. First,
𝑔𝑠(𝑑) = 0
(𝑑∈𝐷),
∑︂
𝑠≠𝑟
𝑔𝑠(𝑎) = 0
(ord(𝑎) = 2).
(12)
For arbitrary charges 𝑎, 𝑏and each coordinate 𝑖,
5
∑︂
𝑗=0
𝑔𝑠(𝑎+ 𝑒𝑖−𝑒𝑗)𝑔𝑠(𝑏−𝑒𝑖+ 𝑒𝑗) = 𝑔𝑠(𝑎+ 𝑏).
(13)
The same identity holds with both shifts reversed. For distinct external bases 𝑠, 𝑡≠𝑟,
∑︂
𝑑∈𝐷
𝑔𝑠(𝑎+ 𝑑)𝑔𝑡(𝑏−𝑑) = 0.
(14)
The complete-set projector identity used in the proof is the second-moment identity for a complex
projective 2-design; see Zauner [26, Satz 2.19] and Klappenecker–Rötteler [8, Theorem 3]. We give the
projection argument in our normalization. The character identities are part of the Fourier approach [13, 15].
Proof. The first assertion in (12) is row orthogonality. For the second, let 𝑃𝑠,𝑘= 𝑏𝑠,𝑘𝑏∗
𝑠,𝑘, and let D0
𝑠be the
complex space of traceless matrices diagonal in 𝐵𝑠. If 𝑠≠𝑡, then
Tr(︁(𝑃𝑠,𝑘−𝐼/6)(𝑃𝑡,𝑙−𝐼/6))︁= 0.
The spaces D0
𝑠are therefore pairwise orthogonal for the Hilbert–Schmidt inner product. Each has dimension
five, and their dimensions sum to 35 = 62 −1, the dimension of the traceless matrix space. Orthogonal
projection consequently gives
Tr(𝑋𝑌) =
7
∑︂
𝑠=1
5
∑︂
𝑘=0
Tr(𝑋𝑃𝑠,𝑘) Tr(𝑌𝑃𝑠,𝑘)
(Tr 𝑋= Tr𝑌= 0).
(15)
This is a complex bilinear identity: it follows by pairing the complex-linear projection formula for 𝑋with 𝑌.
Any order-two charge is a sum 𝑑1 + 𝑑2 of two members of 𝐷. For 𝑠≠𝑟, write ℎ𝑘for the 𝑘th column of 𝐻𝑠.
In basis 𝐵𝑟, choose off-diagonal matrix units 𝑋,𝑌whose traces against 𝑃𝑠,𝑘, for 𝑠≠𝑟, are respectively ℎ𝑑1
𝑘/6
and ℎ𝑑2
𝑘/6. For example, 𝑑1 = 𝑒𝑖−𝑒𝑗corresponds to 𝑋= 𝐸𝑗𝑖. Since 𝑑1 + 𝑑2 has order two, 𝑑2 ≠−𝑑1, so
Tr(𝑋𝑌) = 0. The reference basis contributes zero to (15), and each external basis contributes 𝑔𝑠(𝑑1 + 𝑑2)/6.
This proves the second identity in (12).
10

<!-- Page 11 -->
For (13), expand the two character sums and write 𝑥, 𝑦for their sampled columns. The left-hand side is
1
36
∑︂
𝑥,𝑦
𝑥𝑎𝑦𝑏𝑥𝑖
𝑦𝑖
5
∑︂
𝑗=0
𝑦𝑗
𝑥𝑗
.
The inner sum is 6 when 𝑥= 𝑦and zero otherwise, by column orthogonality. The result is 𝑔𝑠(𝑎+ 𝑏).
Conjugating the inner orthogonality relation proves the version with reversed shifts.
Finally, if 𝑥is a column of 𝐻𝑠and 𝑦a column of 𝐻𝑡, their inner-product squared modulus is six. Hence
∑︂
𝑑∈𝐷
(𝑥/𝑦)𝑑=
|||||
5
∑︂
𝑖=0
𝑥𝑖
𝑦𝑖
|||||
2
−6 = 0.
Expanding the products of 𝑔𝑠and 𝑔𝑡proves (14).
□
The identities for one matrix hold for every Hadamard matrix. The order-two sum in (12) uses the
completeness of the seven-basis set. The later mixed identities retain this completeness information through
averaging over the six external bases.
5.2
The cubic-pair obstruction
Brierley and Weigert proved the stronger fact that the standard basis and the basis defined by 𝑇/
√
6 cannot be
extended by a third mutually unbiased basis [2, Section 4.1 and Table 1]. The following proposition gives an
exact Fourier derivation of the complete-family exclusion needed here.
Proposition 5.2. In a set of seven mutually unbiased bases in C6, no transition Hadamard matrix 𝐻can have
𝐻◦2 Hadamard.
To prove the proposition, suppose that such a pair occurs. By Proposition 4.1, rephasing and reordering
its basis vectors allows us to take its transition matrix to be 𝑇. These operations preserve every mutual
unbiasedness condition. Use the first basis of this pair as reference, and call the other five transition matrices
𝐾1, . . . , 𝐾5. Define
𝑓(𝑏) = 1
5
5
∑︂
𝑠=1
𝑔𝐾𝑠(𝑏),
𝐺(𝑏) = 𝑔𝑇(𝑏).
Lemma 5.1 gives 𝑓(𝑏) = 𝐺(𝑏) = 0 at order one, and Equation (12) gives
𝑓(𝑏) = −1
5𝐺(𝑏)
(ord(𝑏) = 2).
(16)
Equation (14), applied with its second charge equal to −𝑐and then averaged over 𝐾1, . . . , 𝐾5, gives
∑︂
𝑑∈𝐷
𝑓(𝑎+ 𝑑)𝐺(𝑐+ 𝑑) = 0
for all balanced 𝑎, 𝑐.
(17)
Let
𝑆(𝑏) = 1
6!
∑︂
𝜋∈𝑆6
Re(︁𝑓(𝜋𝑏)𝐺(𝜋𝑏))︁.
(18)
Because 𝑓(−𝑏) = 𝑓(𝑏) and likewise for 𝐺, this average also equals the average over the distinct elements of
the signed permutation orbit of 𝑏.
11

<!-- Page 12 -->
Every entry of 𝑇has cube one, so 𝐺(3𝑑) = 1 for 𝑑∈𝐷. The signed permutation orbit of 3(𝑒5 −𝑒0) is
precisely {3𝑑: 𝑑∈𝐷}. If 𝑧is a uniformly sampled column of a uniformly sampled matrix among 𝐾1, . . . , 𝐾5,
then E𝑧𝑏= 𝑓(𝑏). Consequently
0 ≤E
|||||
5
∑︂
𝑖=0
𝑧3
𝑖
|||||
2
= 6 +
∑︂
𝑑∈𝐷
𝑓(3𝑑) = 6 + 30𝑆(︁3(𝑒5 −𝑒0))︁.
(19)
Thus this orbit average must be at least −1/5. We will use (17) to compute it and contradict this lower bound.
The next lemma concerns 𝑇alone; it lets us calculate the coefficients of those identities one permutation orbit
at a time.
5.3
Symmetries of the cubic matrix
The row-permutation symmetry below also follows from the semilinear automorphism group determined by
Gillespie, Ó Catháin, and Praeger [5, Proposition 2]. We give a direct proof using the five-cycle classification.
Lemma 5.3. Every permutation of the rows of 𝑇can be completed to a symmetry of 𝑇by column permutations,
row and column phase factors, and, if necessary, complex conjugation. Consequently |𝐺(𝑏)| is constant on
each orbit of balanced charges under permutations and negation.
Proof. A symmetry operation consists of row and column permutations, a choice of whether to conjugate,
and row and column phase factors that send 𝑇to itself. Normalize the phase factor of output row zero to
one. The all-one output row and column then determine all the other phase factors, removing the freedom to
multiply the row factors by a common phase and the column factors by its inverse.
Choose an initial row and column in 36 ways, choose whether to conjugate, and dephase at the chosen
row and column. Proposition 4.1 applies again. After matching the additional ones on the diagonal, there
are exactly 10 orders of the remaining rows that, together with the matching column orders, make the plus
graph the specified five-cycle: choose its initial vertex and its direction. This constructs 36 · 2 · 10 = 720
symmetry operations. Their row and column permutations recover the chosen initial row and column as the
source indices sent to position zero; together with the conjugation choice, their remaining orders recover the
chosen cycle isomorphism. Thus these are distinct normalized operations.
We show that their induced row permutations are distinct. Work with exponents modulo three, and
write 𝑡𝑗= (𝑡𝑖𝑗)5
𝑖=0 for column 𝑗of the exponent matrix. A symmetry fixing the row order acts on the set
𝑋= {𝑡0, . . . , 𝑡5} as
𝑋↦−→𝑠𝑋+ 𝑢,
𝑠∈{1, −1}.
Indeed, because row zero has only zero exponents, the column phase factors are common and may be absorbed
into the row factors. The remaining row factors have exponents modulo three, and the image of the zero
column shows that 𝑢∈𝑋.
For 𝑗≠0, column 𝑡𝑗has exactly one zero in its noninitial positions, at position 𝑗. Hence −𝑡𝑗∉𝑋: its
zero would force it to equal 𝑡𝑗, which it does not. A nonzero translation preserving 𝑋would contain both 𝑢
and 2𝑢= −𝑢, and is therefore impossible. Negation with 𝑢= 0 is impossible for the same reason.
Finally suppose 𝑠= −1 and 𝑢= 𝑡𝑥≠0. Choose a neighbor 𝑦of 𝑥on the five-cycle, and let 𝑧be their
common non-neighbor. Directly from (2), 𝑡𝑥−𝑡𝑦has its unique noninitial zero at position 𝑧: at the other
two positions outside {𝑥, 𝑦, 𝑧}, exactly one of 𝑥, 𝑦is adjacent to that vertex, so the differences are ±2, hence
nonzero modulo three. Were 𝑡𝑥−𝑡𝑦a column, it would have to be 𝑡𝑧. But at positions 𝑥, 𝑦the former has
entries −1, 1, while 𝑡𝑧has entries −1, −1, a contradiction modulo three. Thus the only symmetry fixing the
row order is the identity, after the irrelevant common phase normalization. Two of the 720 operations with the
same row permutation would have such a quotient, so their row permutations are all distinct. They exhaust
the 720 possible row permutations.
12

<!-- Page 13 -->
For a balanced charge, column phases cancel in the defining character, while row phases multiply it by a
unit complex number. Conjugation conjugates the character. These observations prove the last assertion,
including negation since 𝐺(−𝑏) = 𝐺(𝑏).
□
5.4
Coefficients of the cross identities
Let
𝑎= (−1, −1, 0, 0, 1, 1),
𝑐= (0, 0, 0, 0, −1, 1),
and let O be the set of distinct simultaneous permutations (𝐴, 𝐶) of (𝑎, 𝑐). Apply (17) to every (𝐴, 𝐶) ∈O,
multiply by 𝐺(𝐴−𝐶), sum, and take real parts. To record the coefficients explicitly, set
𝑄(𝑏) =
∑︂
(𝐴,𝐶)∈O
𝑏−𝐴∈𝐷
𝐺(𝐴−𝐶)𝐺(𝑏−𝐴+ 𝐶).
The resulting equality is
∑︂
𝑏
Re(︁𝑓(𝑏)𝑄(𝑏))︁= 0,
where the sum is finite. For a complex number 𝑧, write 𝑧[1] = 𝑧and 𝑧[−1] = 𝑧. Conjugacy of 𝑓permits
symmetrizing the coefficient as 𝑅(𝑏) = (𝑄(𝑏) + 𝑄(−𝑏))/2: replacing 𝑏by −𝑏in the finite sum above and
averaging leaves it unchanged. Explicitly,
𝑅(𝑏) = 1
2
∑︂
(𝐴,𝐶)∈O, 𝜖∈{−1,1}
𝜖𝑏−𝐴∈𝐷
[︁
𝐺(𝐴−𝐶)𝐺(𝜖𝑏−𝐴+ 𝐶)
]︁[𝜖].
(20)
We have therefore obtained the weighted cross identity
∑︂
𝑏
Re(︁𝑓(𝑏)𝑅(𝑏))︁= 0.
(21)
Its coefficients depend only on 𝑇. We now calculate them.
The following table lists representatives 𝑤𝑗of every balanced charge of order at most three, up to
permutation and negation. The integer triples in its last two columns satisfy
6𝐺(𝑤𝑗) =
2
∑︂
𝑚=0
𝑁𝑚𝜔𝑚,
72𝑅(𝑤𝑗) =
2
∑︂
𝑚=0
𝑈𝑚𝜔𝑚.
(22)
Here is an explicit summation rule reproducing Table 1. Put
𝑣(𝑏, 𝑘) =
5
∑︂
𝑖=0
𝑏𝑖𝑡𝑖𝑘
(mod 3),
with residues in {0, 1, 2}. For each input 𝑏= 𝑤𝑗, initialize two separate arrays 𝑁,𝑈of three zero integers
and apply these loops:
for k = 0,...,5:
N[v(b,k)] += 1
for p,q = 0,...,5 with p != q:
for 0 <= h < i <= 5 with {h,i} disjoint from {p,q}:
13

<!-- Page 14 -->
𝑗
𝑤𝑗
(𝑁0, 𝑁1, 𝑁2)
(𝑈0,𝑈1,𝑈2)
0
(−3, 0, 0, 0, 0, 3)
(6, 0, 0)
(0, 0, 0)
1
(−3, 0, 0, 0, 1, 2)
(2, 2, 2)
(0, 0, 0)
2
(−3, 0, 0, 1, 1, 1)
(3, 0, 3)
(0, 0, 0)
3
(−2, −1, 0, 0, 1, 2)
(4, 1, 1)
(60, 42, 42)
4
(−2, −1, 0, 1, 1, 1)
(2, 2, 2)
(144, 144, 144)
5
(−2, 0, 0, 0, 0, 2)
(2, 2, 2)
(0, 0, 0)
6
(−2, 0, 0, 0, 1, 1)
(3, 3, 0)
(180, 180, 72)
7
(−1, −1, −1, 1, 1, 1)
(3, 3, 0)
(540, 540, 216)
8
(−1, −1, 0, 0, 1, 1)
(4, 1, 1)
(480, 336, 336)
9
(−1, 0, 0, 0, 0, 1)
(2, 2, 2)
(576, 576, 576)
10
(0, 0, 0, 0, 0, 0)
(6, 0, 0)
(0, 0, 0)
Table 1: Exact cube-root counts for 𝐺and 𝑅.
A = e_p + e_q - e_h - e_i
u = 2*e_p - e_h - e_i
for s in {-1,1} with s*b - A in D:
for k,l = 0,...,5:
U[(s*(v(u,k) + v(s*b-u,l))) mod 3] += 1
Indeed, the 30(︁4
2
)︁= 180 pairs in O are uniquely parametrized by
𝐴= 𝑒𝑝+ 𝑒𝑞−𝑒ℎ−𝑒𝑖,
𝐶= 𝑒𝑞−𝑒𝑝,
with precisely the conditions used in the loops; thus 𝑢= 𝐴−𝐶. Each product of two 𝐺terms contributes 36
cube roots with coefficient 1/36, and the factor 1/2 in (20) accounts for the denominator 72 in (22).
For example, row 3 gives 𝐺(𝑤3) = (4 + 𝜔+ 𝜔2)/6 = 1/2 and 𝑅(𝑤3) = (60 + 42𝜔+ 42𝜔2)/72 = 1/4.
Using 1 + 𝜔+ 𝜔2 = 0 in every row gives
𝑅(𝑏) = 𝜆𝑗𝐺(𝑏),
𝜆3 = 1
2,
𝜆6 = 3,
𝜆7 = 9,
𝜆8 = 4,
(23)
on the signed permutation orbit of 𝑤𝑗, and 𝑅(𝑏) = 0 on all other orbits. To justify extending the representative
calculation, observe that every factor in (20) has a balanced charge. Its column phases therefore cancel. The
two charges in each product add to 𝜖𝑏, so after the prescribed conjugation its row phase factor is exactly
the factor for 𝐺(𝑏). Row permutations preserve the full set O, and conjugation conjugates both 𝑅and 𝐺.
Lemma 5.3 therefore gives the asserted covariance on every orbit; also 𝑅(−𝑏) = 𝑅(𝑏). No other orders can
occur in the support of 𝑅, since 𝜖𝑏= 𝐴+ 𝑑with ord(𝐴) = 2 and 𝑑∈𝐷implies ord(𝑏) ≤3.
5.5
The contradiction
Completion of the proof of Proposition 5.2. Write 𝑆𝑗= 𝑆(𝑤𝑗) for the representatives in Table 1. The orbit
sizes for 𝑗= 3, 6, 7, 8 are respectively 360, 120, 20, 90. By (23), their coefficients in (21) are 180, 360, 180, 360.
Dividing by 180 proves
𝑆3 + 2𝑆6 + 𝑆7 + 2𝑆8 = 0.
(24)
Table 1 and Lemma 5.3 imply
𝑆1 = 𝑆4 = 𝑆5 = 𝑆9 = 0.
At types 6 and 8 the squared modulus of 𝐺is 1/4, so (16) gives
𝑆6 = 𝑆8 = −1
20.
(25)
14

<!-- Page 15 -->
Next take 𝑎= 𝑐= 𝑤5 in (17) and average over coordinate permutations. Do the same with 𝑎= 𝑐= 𝑤8.
Classifying the 30 charges 𝑤𝑗+ 𝑑, 𝑑∈𝐷, by their signed permutation orbits gives the following counts:
0
1
3
4
6
7
8
9
𝑤5 + 𝐷
1
8
12
0
8
0
0
1
𝑤8 + 𝐷
0
0
4
8
4
2
8
4.
These counts can be obtained simply by adding each of the 30 vectors 𝑒𝑖−𝑒𝑗to the displayed representatives
and sorting the coordinates, allowing a simultaneous change of sign. Averaging over permutations turns each
resulting charge into its orbit average in (18). Substituting the known values gives
𝑆0 + 12𝑆3 = 2
5,
4𝑆3 + 2𝑆7 = 3
5.
(26)
Together, (24), (25), and (26) yield
𝑆3 = 𝑆7 = 1
10,
𝑆0 = −4
5.
Since 𝑤0 = 3(𝑒5 −𝑒0), equation (19) now gives
E
|||||
5
∑︂
𝑖=0
𝑧3
𝑖
|||||
2
= 6 + 30𝑆0 = −18,
contradicting nonnegativity. This proves the proposition.
□
6
Mixed moments and the remaining case
Suppose that a complete set of seven mutually unbiased bases exists and that its transition matrices satisfy
𝑔𝐻𝑟𝑠(𝑃𝛼) = 0
(𝑟≠𝑠, 𝑃a coordinate permutation).
(27)
We seek a nonnegative averaged quadratic form whose expansion in bounded moments has a strictly negative
upper bound. Corollary 3.1 and Proposition 5.2 will then exclude a complete set.
6.1
Sampling and positive forms
Choose a reference basis index 𝑟uniformly from the seven indices. Given 𝑟, choose independently a uniform
permutation 𝜎of its six coordinates and a uniform bijection 𝜋from {0, . . . , 5} to the six other basis indices.
In this section write
𝐻𝑠(𝑖, 𝑘) =
√
6 ⟨𝑏𝑟,𝜎(𝑖), 𝑏𝜋(𝑠),𝑘⟩,
𝑔𝑠= 𝑔𝐻𝑠.
The column order within each basis may remain fixed: each 𝑔𝑠already averages over all six columns. For
labels s = (𝑠1, . . . , 𝑠𝑛) and balanced charges a = (𝑎1, . . . , 𝑎𝑛) with ∑︁
𝑗𝑎𝑗= 0, define
M(s; a) = E Re⎛⎜
⎝
𝑛
∏︂
𝑗=1
𝑔𝑠𝑗(𝑎𝑗)⎞⎟
⎠
.
(28)
Equal labels always denote the same matrix. The marginal assignment of any 𝑙distinct labels is a uniform
injection into the six nonreference bases. Thus the definition does not depend on which unused labels are
included in the sampled bijection. The empty product has moment 1.
15

<!-- Page 16 -->
We also use the ordered-pair average of the injective moments of Section 3:
𝑚(𝐴) = 1
42
∑︂
𝑟≠𝑠
𝑚𝐻𝑟𝑠(𝐴),
𝐻𝑟𝑠(𝑖, 𝑘) =
√
6 ⟨𝑏𝑟,𝑖, 𝑏𝑠,𝑘⟩.
(29)
Here 𝑚𝐻is the real injective moment with the transpose averaging specified there. All these actual moments
obey
|𝑚(𝐴)| ≤1,
|M(s; a)| ≤1.
(30)
For the first inequality the integrand has modulus one. For the second, each 𝑔𝑠(𝑎) is an average of six numbers
of modulus one.
The next construction expresses the real parts of Gram entries as linear combinations of three-factor
mixed moments. The third factor comes from one column shared by all the functions.
In addition to the preceding sampling, choose a uniform column 𝑧of 𝐻0. For every balanced charge 𝑎,
define functions on this probability space by
𝐹0(𝑎) = 𝑔0(𝑎)𝑧−𝑎,
𝐹1(𝑎) =
(︄
1
5
5
∑︂
𝑠=1
𝑔𝑠(𝑎)
)︄
𝑧−𝑎.
(31)
The same sampled column 𝑧is used in every function 𝐹𝑡(𝑎). This use of moments and positive Gram forms
follows the broader polynomial-optimization approach to MUBs [3, 6]; the shared-column functions above
specify the particular forms used here.
In the formulas below, an index 1 on 𝐹denotes the average over five bases in (31); a label 1 in M denotes
a representative of those bases after taking expectation.
Lemma 6.1 (Gram entries). For balanced 𝑎, 𝑣, put b = (𝑎, −𝑣, 𝑣−𝑎). If (𝑠, 𝑡) ∈{0, 1}2 and (𝑠, 𝑡) ≠(1, 1),
then
Re E(︁𝐹𝑠(𝑎)𝐹𝑡(𝑣))︁= M((𝑠, 𝑡, 0); b).
(32)
For the remaining case,
Re E(︁𝐹1(𝑎)𝐹1(𝑣))︁= 1
5M((1, 1, 0); b) + 4
5M((1, 2, 0); b).
(33)
Proof. Conditioning first on all the matrices and averaging over 𝑧gives E𝑧𝑧𝑣−𝑎= 𝑔0(𝑣−𝑎). In a term with
exactly one 𝐹1, the five summands have the same expectation by label exchangeability. In a term with two 𝐹1
factors, expand the two sums independently. Of the 25 ordered choices of labels from {1, . . . , 5}, five have
equal labels and twenty have distinct labels. Their marginal distributions give (33). This averaging removes
the auxiliary column completely. A zero charge contributes 𝑔𝑠(0) = 1 and may be deleted; removing any
unused label preserves the uniform injection law already described.
□
6.2
Reducing the Gram entries
The three-factor moments in Lemma 6.1 can be simplified using symmetry, character vanishing, and the
identities of a complete family. When all factors refer to one matrix, the injective moments and equations
from Section 3 apply as well.
16

<!-- Page 17 -->
Lemma 6.2 (Mixed-moment reductions). Under (27), the following operations and identities are valid.
(i) A common coordinate permutation of all charges, simultaneous negation of all charges, a simultaneous
reordering of factors and their labels, and an arbitrary injective renaming of the used labels preserve
(28). A zero charge factor may be omitted. Coordinates on which every charge is zero may also be
omitted, with the remaining coordinates interpreted as a uniform injection into the six row positions.
(ii) The moment vanishes if any charge has order one or is a coordinate permutation of 𝛼.
(iii) Suppose that 𝑎𝑗has order two and its label 𝑠𝑗occurs only once. Let 𝑆be the set of distinct used labels
and 𝑙= |𝑆|. For each 𝑡∈𝑆\ {𝑠𝑗}, let s 𝑗→𝑡be obtained from s by replacing 𝑠𝑗with 𝑡. Then
M(s; a) = −
1
7 −𝑙
∑︂
𝑡∈𝑆\{𝑠𝑗}
M(s𝑗→𝑡; a).
(34)
(iv) If all labels are equal, the moment is a linear combination of the pair moments (29). More precisely,
let 𝐴have columns 𝑎1, . . . , 𝑎𝑛, after removing its zero rows. For a set partition P of {1, . . . , 𝑛}, let 𝐴P
have one column ∑︁
𝑗∈𝐵𝑎𝑗for each block 𝐵∈P. Then
M((𝑠, . . . , 𝑠); a) =
∑︂
P a set partition
| P|≤6
(6)| P|
6𝑛
𝑚(𝐴P),
(35)
where (6)𝑘= 6 · 5 · · · (6 −𝑘+ 1). Zero rows or columns in 𝐴P may be deleted as in Section 3.
(v) For balanced 𝑎, 𝑏, 𝑐with 𝑎+ 𝑏+ 𝑐= 0,
5
∑︂
𝑗=0
M(︁(𝑠, 𝑠, 𝑢); (𝑎+ 𝑒𝑖−𝑒𝑗, 𝑏−𝑒𝑖+ 𝑒𝑗, 𝑐))︁= M(︁(𝑠, 𝑢); (𝑎+ 𝑏, 𝑐))︁,
(36)
∑︂
𝑑∈𝐷
M(︁(𝑠, 𝑡, 𝑢); (𝑎+ 𝑑, 𝑏−𝑑, 𝑐))︁= 0
(𝑠≠𝑡).
(37)
Equation (36) also holds with the signs of both shifts reversed. The third label 𝑢may coincide with
another label.
Proof. Uniform sampling gives the coordinate and label symmetries in (i), while commutativity gives
factor reordering. Simultaneous negation conjugates the whole product, leaving its real part unchanged. A
zero charge gives 𝑔𝑠(0) = 1. Removing unused labels or coordinates leaves a uniform injection on those
retained. Part (ii) follows from Hadamard orthogonality and (27). In particular, a permuted 𝛼has six nonzero
coordinates; deleting zero coordinate rows cannot change whether a charge is of this type.
For (iii), fix 𝑟, the row permutation, and the bases assigned to the 𝑙−1 other used labels. There are
6 −(𝑙−1) = 7 −𝑙available bases for the singleton label. For this fixed row order, let ˜︁𝑔𝑣denote the character
average for the external basis 𝑣. Equation (12) gives
∑︂
𝑣≠𝑟
𝑣not already assigned
˜︁𝑔𝑣(𝑎𝑗) = −
∑︂
𝑡∈𝑆\{𝑠𝑗}
𝑔𝑡(𝑎𝑗),
with the same row order throughout. Multiply by the other factors and average over the remaining choices.
The marginal distribution of the 𝑙−1 retained labels is exactly the distribution defining each moment on the
right of (34).
17

<!-- Page 18 -->
For (iv), expand each 𝑔𝑠as its column average and group the resulting 𝑛column choices by their equality
partition. A partition with 𝑘blocks has (6)𝑘distinct assignments to its blocks, out of 6𝑛choices, giving the
displayed coefficient. The retained rows are sampled injectively. It remains to justify the transpose averaging
in 𝑚(𝐴). The marginal ordered pair of bases is uniform, and 𝐻𝑠𝑟= 𝐻𝑟𝑠
T. Exchanging 𝑟and 𝑠exchanges
the row and column injections and sends an exponent matrix 𝐴to −𝐴T. Negating all exponents conjugates
the monomial, leaving its real part unchanged. Thus the ordered-pair average is already invariant under
transposition. This proves (35), including the transpose convention in (29).
Finally, multiply (13) or (14) by 𝑔𝑢(𝑐) and take real expectations. These pointwise identities give (v).
□
In the finite calculation below, a mixed key consists of its factor labels and the matrix whose columns
are its charges. The reductions in Lemma 6.2 apply to these keys. Single-label keys are expanded into the
moments 𝑚(𝐴), and the pair relations from Section 3 may then be used. If a single-label expression vanishes
by part (ii), its expansion also gives a valid homogeneous relation among the 𝑚(𝐴). These steps preserve the
interpretation of every remaining symbol as an actual moment.
6.3
The six positive forms
Here are the finite collections of functions and integer weights used in the certificate. The exact data are the
literal list named data in Appendix A, also supplied in the companion file certificate/verify.py. Each
record has the form
(𝜆, ws, 𝑒𝜆, a).
The list ws = ((𝑡0, 𝑣0), . . . , (𝑡𝑚−1, 𝑣𝑚−1)) specifies 𝑚pairs with 𝑡𝑖∈{0, 1} and balanced 𝑣𝑖∈Z6. The integer
list a specifies a symmetric 𝑚× 𝑚matrix 𝑍𝜆by its lower triangle in row order: with zero-based list indices,
(𝑍𝜆)𝑖𝑗= (𝑍𝜆) 𝑗𝑖= a 𝑖(𝑖+1)/2+ 𝑗
(0 ≤𝑗≤𝑖< 𝑚).
(38)
Thus the data define the matrices and lists without any optimization or choice of numerical tolerances. Their
sizes and scales are
𝜆
𝑚
𝑒𝜆
(1, 1, 1, 2)
5
14
(1, 1, 3)
21
13
(1, 2, 2)
11
13
(1, 4)
27
14
(2, 3)
22
14
(5)
12
15
For each of these six lists of row lengths 𝜆, place the positions 1, . . . , 5, in order, in successive left-justified
rows of lengths 𝜆1, 𝜆2, . . .. Let 𝑅𝜆consist of permutations within these rows, and let 𝐶𝜆consist of permutations
within the resulting columns. Both groups act on {0, . . . , 5} by fixing position 0. Our convention for their
action on charges is
(𝑃𝑝𝑣)𝑖= 𝑣𝑝(𝑖).
These signed row and column permutation sums are the usual Young-symmetrizer construction. Symmetry
reduction of positive Gram forms is developed generally in [4] and for MUB moment problems in [6]. Here
the finite sums are given explicitly, so their use requires no representation-theoretic decomposition theorem.
Define the vector 𝑌𝜆by
(𝑌𝜆)𝑖=
∑︂
𝑝∈𝑅𝜆
𝑞∈𝐶𝜆
sgn(𝑞) 𝐹𝑡𝑖(𝑃𝑝𝑃𝑞𝑣𝑖)
(0 ≤𝑖< 𝑚).
(39)
18

<!-- Page 19 -->
In particular, (𝑃𝑝𝑃𝑞𝑣)𝑖= 𝑣𝑞( 𝑝(𝑖)), which is the order implemented by perm(perm(v,q),p) in the appendix.
Formula (39) defines a finite linear combination of the functions (31) for every listed pair.
Proposition 6.3 (Mixed-moment certificate). Each matrix 𝑍𝜆specified above is positive definite. Under the
mixed-moment identities of Lemma 6.2, the forms (39) satisfy
5
∑︂
𝜆
1015−𝑒𝜆E(︁𝑌∗
𝜆𝑍𝜆𝑌𝜆
)︁≤−613302797399911 + 179721388988719
6480
(40)
= −2007321335237
30
< 0.
Proof. The exact finite calculations establishing the matrix and coefficient claims are detailed in Section 7,
with their full integer and rational arithmetic in Appendix A. We specify here the mathematical expansion to
which those checks apply.
First expand each 𝑌𝜆by (39), and replace every real Gram entry using Lemma 6.1. Multiplication by
five makes its weights either 5 or the pair (1, 4). Because 𝑍𝜆is real symmetric, summing its diagonal
contributions and twice its lower off-diagonal contributions gives the real quantity E(𝑌∗
𝜆𝑍𝜆𝑌𝜆). The factor
1015−𝑒𝜆is retained for each block.
Apply the mixed reductions and the homogeneous relations (36)–(37), using the finite selection of relations
with total charge order at most 11 described in Section 7. That selection only restricts which valid relations
are used. The exact substitutions give
5
∑︂
𝜆
1015−𝑒𝜆E(︁𝑌∗
𝜆𝑍𝜆𝑌𝜆
)︁= 𝑓+
∑︂
𝜌∈R
𝛽𝜌𝑋𝜌,
(41)
where each 𝑋𝜌is a nonconstant symbol representing one of the original moments 𝑚(𝐴) or M(s; a), and
𝑓= −613302797399911
6480
,
∑︂
𝜌∈R
|𝛽𝜌| = 179721388988719
6480
.
(42)
The linear-algebra verification in Section 7 proves that these substitutions follow from the chosen equations.
The bounds (30) applied to (41) now prove (40).
For each 𝑍𝜆, the exact Schur-complement calculation in Section 7 verifies positive pivots and hence
positive definiteness.
□
Completion of the proof of Theorem 1.2. If seven mutually unbiased bases existed, Corollary 3.1 would give
case (M) or case (C) for each transition matrix. Proposition 5.2 excludes case (C), so all pairs satisfy (27) and
the preceding construction applies. For a complex vector 𝑌= 𝑥+ i𝑦and a real symmetric positive definite
matrix 𝑍,
𝑌∗𝑍𝑌= 𝑥T𝑍𝑥+ 𝑦T𝑍𝑦≥0.
Consequently the left side of (40) is nonnegative. Its strictly negative upper bound is a contradiction. This
proves Theorem 1.2.
□
7
Exact verification of the two certificates
We now give the finite calculations establishing Propositions 3.4 and 6.3. The complete program and all its
data are printed in Appendix A. It specifies the integer matrices, coordinate orders, and finite enumerations
used below. All arithmetic that certifies an equality or inequality is integer or rational arithmetic. Modular
arithmetic supplies candidate substitutions, whose validity is then checked exactly. Rational Gram certificates
19

<!-- Page 20 -->
and exact positivity checks are established methods; see Peyrl–Parrilo [20, Section 3]. Our input matrices are
specified integers, and the proof below certifies the displayed identities directly from those data.
The calculation has three steps. First, expand each expression in named moments using the identities
already proved. Next, use a finite set of true linear equations to substitute for some of these moments.
Finally, check either that every coefficient vanishes, for the pair certificate, or that the constant coefficient
plus the absolute sum of the remaining coefficients is negative, for the mixed certificate. We first justify the
substitutions for arbitrary real moment values, then specify the equations and coefficient checks for each
certificate.
7.1
Exact certification of linear substitutions
Both certificates use finite systems of linear equations in their moment coordinates. The same substitution
procedure applies to either system. Include the constant moment as a coordinate, so that every moment
equation is homogeneous in the enlarged coordinate vector. Clearing denominators turns the equations into
integer rows. The lists called I in the program specify a fixed priority order on the coordinates. This choice
affects the form of the answer and, in the mixed calculation, the size of its residual coefficient sum; it does not
add any relation.
Lemma 7.1 (Exact substitutions). Let𝑊∈Z𝑟×𝑁consist of selected moment equations after their denominators
have been cleared. Suppose a set 𝐽of 𝑟columns gives a square submatrix 𝑊𝐽invertible modulo a prime. Put
𝐹= {1, . . . , 𝑁} \ 𝐽. If a rational matrix 𝑃∈Q𝑁×𝑁satisfies
𝑃𝐹,𝐹= 𝐼,
𝑃∗,𝐽= 0,
𝑊𝑃= 0,
then every real vector m satisfying 𝑊m = 0 obeys m = 𝑃m. Thus the rows of 𝑃give valid substitutions for
all coordinates in terms of the coordinates indexed by 𝐹.
Proof. Invertibility modulo the prime implies that the integer det𝑊𝐽is nonzero. In the coordinate order 𝐽, 𝐹,
write
𝑊= (︁𝑊𝐽
𝑊𝐹
)︁,
𝑃=
(︃0
𝑃𝐽,𝐹
0
𝐼
)︃
.
The exact equality 𝑊𝑃= 0 gives 𝑃𝐽,𝐹= −𝑊−1
𝐽𝑊𝐹. Every solution of 𝑊m = 0 consequently satisfies
m𝐽= 𝑃𝐽,𝐹m𝐹, while the free coordinates of 𝑃m are already m𝐹. This proves the claim over R, regardless
of whether the moment values are rational. Equivalently, 𝑃has rank 𝑁−𝑟, its image equals ker𝑊, and its
identity rules make it the identity on that kernel.
□
Here is how eliminate verifies the hypotheses of the lemma. Its first modular elimination uses the prime
1000000007. The routine echelon retains an original integer equation whenever that equation supplies a
new pivot. These retained equations form 𝑊. Each pivot is at the largest remaining coordinate of its row;
normalized elimination therefore proves that 𝑊𝐽is invertible modulo the prime. Back substitution processes
pivot coordinates in ascending order. When a smaller pivot is removed, its already reduced row contains only
that pivot and free coordinates. The final rule for a pivot thus has no other pivot on its right side.
The program then works modulo the further moduli listed in the source, retaining matching pivot sets,
combines coefficients by the Chinese remainder algorithm, and uses rat to propose rational rules. These
steps preserve the absence of other pivot coordinates. All nonpivot coordinates receive explicit identity rules.
Finally, for each retained integer equation the program substitutes every proposed rule, clears all denominators,
and checks that every integer coefficient is zero. This is the exact check 𝑊𝑃= 0 in Lemma 7.1.
Every actual moment vector satisfies the selected equations, so this check suffices even if additional
generated equations have not been used. In particular, the modular pivot count is not asserted to be the full
20

<!-- Page 21 -->
rational rank of the original system. A prime that conceals an additional independent equation merely leaves
that true equation unused. The rational reconstruction and its size threshold are ways to find a candidate 𝑃;
the exact check and the lemma establish its validity.
7.2
Pair equations and the vanishing identity
For an integer array 𝐴with zero row and column sums, put
wt(𝐴) =
∑︂
𝑖
ord(𝐴𝑖,∗).
This also equals the sum of the column orders. Arrays name the real injective moments 𝑚𝐻(𝐴) of Section 3;
the empty array names the constant moment 1. A formal linear expression in these moments is stored as
a finite list of rational coefficients indexed by arrays. Coefficients at the same index are added, and zero
coefficients are discarded. These are the operations add and lin in the program.
The routine canonpair selects a representative using precisely the symmetries of 𝑚𝐻: permutation of
either axis, removal of zero rows and columns, global negation, and transposition. More explicitly, after
removing zero axes it considers 𝐴, −𝐴, 𝐴T, −𝐴T, retains orientations with at least as many rows as columns,
orders columns by their positive-part orders, and minimizes over the remaining column permutations after
lexicographically sorting the rows. Each operation preserves the moment by its definition and Lemma 3.2.
The degree orders and lexicographic choices serve only to select consistent names.
Define 𝑈0(𝐴) recursively as a linear expression in representatives whose nonzero row and column orders
are all at least two. If a row of 𝐴, or of 𝐴T, has order one, apply Lemma 3.2 in that orientation:
𝑈0(𝐴) = −
1
7 −𝑝
∑︂
ℓ≠𝑖
𝑈0(𝐴𝑖→ℓ),
𝑝≤6.
(43)
Canonicalize each contracted array before continuing. If no such row exists on either axis, retain its moment
as a single coordinate. The empty array is retained in the same way. Every contraction reduces the sum of the
two axis lengths, so this recursion terminates. This is evpair; expand_degree1 supplies the unsigned sum
of contractions. The program checks that every evaluated array has both dimensions at most six and has zero
sums on both axes.
The pair table is formed from formal seven-row equations. The exact enumeration restrictions are as
follows:
(i) Choose a total weight 𝑘∈{7, 8, 9, 10, 11} and a column count 𝑞with 2 ≤𝑞≤min(4, ⌊𝑘/2⌋).
(ii) Choose nondecreasing sequences of seven row orders (𝑟0, . . . , 𝑟6) and 𝑞column orders (𝑐0, . . . , 𝑐𝑞−1).
Both sequences sum to 𝑘, and
1 ≤𝑟𝑖≤⌊𝑘/2⌋,
2 ≤𝑐𝑗≤⌊𝑘/2⌋.
(iii) Enumerate integer 7 × 𝑞arrays with zero row and column sums and exactly these orders. Rows of equal
order may be put in lexicographic order, and arrays with the same canonical representative may be
skipped.
The routines parts, comps, and allAB implement this enumeration. A row is generated as the difference
of disjointly supported nonnegative compositions of its prescribed order, within the remaining positive and
negative column capacities. The capacities enforce the prescribed column orders. The first row has order one:
seven positive integer row orders with sum at most eleven cannot all be at least two, and the orders are sorted.
21

<!-- Page 22 -->
For each retained array, the seven-row boundary case of Lemma 3.2 gives the equation
6
∑︂
ℓ=1
𝑈0(𝐴0→ℓ) = 0.
(44)
Here 0, . . . , 6 index the formal rows, not coordinates of a charge. Only the contracted arrays, which have at
most six rows, are evaluated. The checks in pairtable verify the balance, number of formal rows, and order
of the first row before forming this equation. Skipping an array can only omit an available true equation; the
proof does not require a complete set of moment relations.
Apply Lemma 7.1 to these equations. Write 𝑈(𝐴) for the resulting expansion of 𝑈0(𝐴) in the retained
moment coordinates. For a product used here, with charge columns 𝑎1, . . . , 𝑎𝑛and 𝑛≤4, let 𝐴S be the array
obtained by adding the columns in each block of a set partition S of {1, . . . , 𝑛}. The final pair expansion is
∑︂
S a set partition
|S|≤6
(6)|S|
6𝑛
𝑈(𝐴S).
(45)
This is exactly Lemma 3.3. The routine partition enumerates set partitions by numbering blocks in order of
first occurrence, and rep_pair implements (45). The routine apair first forms the array of charge columns.
It may remove a zero charge before the expansion, since that removes the factor 𝑔𝐻(0) = 1. Deletion of zero
coordinate rows is also legitimate: a uniform injection on the retained positions has the required uniform
marginal.
For the pair certificate, check_pair forms the displayed polynomial 𝐿𝐻of Proposition 3.4, with
coefficients −1, 2, 1, 1, 1. It multiplies each monomial by the conjugate of every monomial, expanding 3|𝐿𝐻|2
through (45). For each of the two stated charges 𝑞, it adds the expansion with charge columns (𝛼, 𝑞, −𝛼, −𝑞).
After the exact pair substitutions, the result has no nonzero coefficient, for either 𝑞. This proves the identity in
Proposition 3.4; all expressions used in the check have been identified with their actual averaged moment
values above.
7.3
Mixed keys and the finite mixed table
We use the notation M(s; a) and 𝑚(𝐴) from Section 6. The latter is the average of 𝑚𝐻(𝐴) over the ordered
basis pairs. A mixed key consists of a label tuple s and an array 𝐴whose columns are the charges. The
array has at most six nonzero coordinate rows. Its rows and columns sum to zero. The routine cmix chooses
representatives by simultaneous factor and label permutations, renaming labels by order of first occurrence,
sorting the common coordinate rows, global negation, and removing zero factors and zero coordinate rows.
These are exactly the symmetries justified in Lemma 6.2. The separate tag (∅, 𝐴) names the pair moment
𝑚(𝐴); the completely empty key names 1.
The routine evmix supplies the following recursive expansion of a key into named moment coordinates:
(i) If a charge has order one or is a permutation of 𝛼, the mixed moment is zero.
(ii) When at most one label remains, expand the product by (45), now using the averaged pair moments
𝑚(𝐴), and attach the pair tag to its coordinates. If this single-label expression was zero by the preceding
rule, also record its pair expansion as a zero equation. These recorded equations are stored in rows0.
(iii) Otherwise, if an order-two charge has a label occurring exactly once among the factors, let 𝑙be the
number of labels in use and replace that label in turn by each of the other 𝑙−1 labels. The original
moment is −1/(7 −𝑙) times the sum of the resulting moments. Apply the same rules recursively to
each term.
22

<!-- Page 23 -->
(iv) If none of these rules applies, retain the key as an original mixed-moment coordinate.
The zero rules and the singleton coefficient follow from Lemma 6.2. Each singleton replacement decreases
the number of distinct labels. The single-label use of the pair table is legitimate because the real average over
ordered pairs includes the required transpose symmetry, as proved in that lemma.
The finite enumeration of triples is given by triples(11). For precision, it generates balanced charges
𝑎, 𝑏, 𝑐∈Z6 with
𝑎+ 𝑏+ 𝑐= 0,
0 ≤ord(𝑐) ≤ord(𝑏) ≤ord(𝑎) ≤5,
ord(𝑎) + ord(𝑏) + ord(𝑐) ≤11.
Choose 𝑎up to a coordinate permutation and sign by taking the lesser of its sorted entries and the sorted
entries of −𝑎. Enumerate all balanced 𝑏of orders at most ord(𝑎), put 𝑐= −𝑎−𝑏, and retain those
meeting the displayed restrictions. Sorting the six rows of the array (𝑎, 𝑏, 𝑐) removes common-coordinate
duplicates. Balanced vectors of a given order are generated by subtracting two disjointly supported nonnegative
compositions of that order, which is the routine vecs.
For each generated array, mixeq first evaluates all five equality patterns on its three labels, registering any
single-label zero equations. It then considers the distinct permutations of the three charge columns, choosing
𝑎≤𝑏lexicographically to avoid duplicated first-two-column orderings. Write
𝑎𝑖𝑗= 𝑎+ 𝑒𝑖−𝑒𝑗,
𝑏𝑖𝑗= 𝑏−𝑒𝑖+ 𝑒𝑗
(0 ≤𝑖, 𝑗≤5).
The following equations are included after applying evmix to every term:
• For different first two labels, sum the moments with charges (𝑎𝑖𝑗, 𝑏𝑖𝑗, 𝑐) over all 𝑖≠𝑗, obtaining zero
by (14). For nonzero 𝑐, use the label tuples (0, 1, 2), (0, 1, 0), and (0, 1, 1); for 𝑐= 0, use (0, 1, 0).
Include this equation only if all 36 shifted triples have total order at most eleven.
• For equal first two labels, fix 𝑖, sum over all six 𝑗, and subtract the moment with charges (−𝑐, 𝑐) and
labels (0, 𝑢), by (13). Use (0, 0, 𝑢) with 𝑢= 0, 1 when 𝑐≠0, and 𝑢= 0 when 𝑐= 0. Also use the
reversed shifts (𝑎+ 𝑒𝑗−𝑒𝑖, 𝑏−𝑒𝑗+ 𝑒𝑖, 𝑐). Include each equation only if all its six shifted triples have
total order at most eleven.
The third charge is unchanged in these sums because the equations have been multiplied by its factor. On
the right side of the equal-label equation, 𝑎+ 𝑏= −𝑐, which explains both remaining charges and the labels
selected by s[-2:] in the source.
Finally add the pair equations recorded in rows0. All coordinates encountered by these reductions are
registered, including coordinates that cancel in a particular equation. With the specified coordinate order,
mixtable applies Lemma 7.1 to the nonzero equations. A vanishing expression encountered later may still
be replaced by zero: its vanishing is an independently proved rule, whether or not its pair expansion was
used to strengthen this table. No completeness of the enumeration, and no vanishing of unlisted higher-order
moments, is assumed.
The exact table dimensions are as follows. The witness column counts the independent equations used in
Lemma 7.1.
Table
Nonzero equations
Coordinates
Witness rows
Pair
8871
909
897
Mixed
46041
3429
2767
7.4
Positive matrices and the negative bound
For the mixed certificate, the literal data in Appendix A specify the six lists and lower triangles of the
symmetric integer matrices 𝑍𝜆. The routine makeZ checks the number of entries and reconstructs each
23

<!-- Page 24 -->
symmetric matrix. Positive definiteness is verified without eigenvalue approximation. At each step, posdef
writes the remaining matrix as
𝐵=
(︃𝐶
𝑢
𝑢T
𝑝
)︃
,
𝑝> 40000,
and replaces it by the exact Schur complement 𝐶−𝑢𝑢T/𝑝. The identity
(︃𝑥
𝑡
)︃∗
𝐵
(︃𝑥
𝑡
)︃
= 𝑥∗(𝐶−𝑢𝑢T/𝑝)𝑥+ 𝑝
||||𝑡+ 𝑢T𝑥
𝑝
||||
2
shows inductively that positive pivots prove positive definiteness, also for complex vectors. All 98 pivots in
the six matrices satisfy the asserted rational inequality.
The routines permsign and polynomial implement the signed permutation sums defining𝑌𝜆in Section 6.
The convention (𝑃𝑝𝑣)𝑖= 𝑣𝑝(𝑖) gives (𝑃𝑝𝑃𝑞𝑣)𝑖= 𝑣𝑞( 𝑝(𝑖)), exactly perm(perm(v,q),p). The routine
tagmom uses the Gram charges (𝑎, −𝑣, 𝑣−𝑎) of Lemma 6.1. After multiplying the entire form by five,
product assigns weight five unless both function types are one; in that case the weights for equal and different
external labels are one and four. The lower-triangle summation in gaps doubles the off-diagonal terms. Since
the polynomial coefficients and 𝑍𝜆are real, its real-moment expansion equals the full quadratic form for
complex 𝑌𝜆.
Consequently the expression formed by gaps is exactly
Q = 5
∑︂
𝜆
1015−𝑒𝜆E(︁𝑌∗
𝜆𝑍𝜆𝑌𝜆
)︁.
Apply evmix and then the certified mixed substitutions. On combining coefficients, we obtain the residual
expansion in (41), now indexed by the program’s moment keys:
Q = 𝑐0 +
∑︂
𝐾≠∅
𝑐𝐾𝜇𝐾,
𝑐0 = −613302797399911
6480
,
∑︂
𝐾≠∅
|𝑐𝐾| = 179721388988719
6480
.
(46)
Here 𝜇𝐾denotes the original moment named by a retained coordinate; the notation 𝐾≠∅excludes the
completely empty constant key. Both equalities of rational coefficients in (46) are checked exactly by the
program, as is their strictly negative sum.
It remains to justify the bound on these residual coordinates. A tagged pair coordinate is a real average of
unit-modulus monomials, so |𝑚(𝐴)| ≤1. A mixed coordinate is a real average of products of 𝑔𝑠(𝑎), each of
absolute value at most one, so |M(s; a)| ≤1. Every coordinate retained by the substitutions is one of these
original moments. The new linear combinations occur as expressions in the coordinates, not as newly named
coordinates to which a bound is assigned. The constant coordinate is exactly one. Hence
0 ≤Q ≤𝑐0 +
∑︂
𝐾≠∅
|𝑐𝐾| = −2007321335237
30
< 0.
This proves Proposition 6.3. Together with the pair coefficient check, it completes the exact verification of
both certificates using only the finite equations and integer data specified in Appendix A.
24

<!-- Page 25 -->
A
Complete exact verifier
This appendix gives the exact verifier for Propositions 3.4 and 6.3. The cubic character counts are specified
by the finite sums and loops following Table 1.
The program below uses only the Python standard library and runs with Python 3.8 or later, with
assertions enabled.
Its standalone file is verification/verify.py.
The accompanying wrapper
verification/run.py checks that assertions are enabled and that the verifier has the expected checksum
before running it. From the paper directory, execute
python3 verification/run.py
The complete expected output is
rank table: 8871 909 897
rank table: 46041 3429 2767
-613302797399911/6480 179721388988719/6480 5000000000000000
In each rank table line, the three entries give the number of nonzero equations, the number of moment
coordinates, and the number of independent witness rows used for substitution, respectively. The final line
gives the constant coefficient, the sum of the absolute values of all nonconstant coefficients, and the overall
normalizing scale 5·1015. Dividing the first two entries by this scale gives the constant and residual coefficient
norm for ∑︁
𝜆10−𝑒𝜆E(𝑌∗
𝜆𝑍𝜆𝑌𝜆). Every assertion in the program is checked in integer or rational arithmetic.
For reference, the SHA-256 checksum of verification/verify.py is
104a7306205b8544c8f913f6afdb59603f2e04a207c9ac592c383b80eb0e2aa9
The literal data near the end specifies each shape, its ordered list of function types and charges, its decimal
scale exponent, and the lower triangle of its symmetric integer matrix, in row order.
Equation numbers in the code comments use the original numbering: the reference in expand_degree1
is to the contractions of Lemma 3.2, and those in mixeq are to (13) and (14).
Listing 1: Complete exact verifier
1 # Exact computations on invariant moments
2 import itertools
3 from functools import lru_cache
4 from fractions import Fraction as Q
5 from math import gcd
6 from collections import Counter
7 memo = lru_cache(None)
8 memo1 = lru_cache(80000)
9
10 # tuples of tuples for matrices; "order" is the positive part norm
11 def tr(A):
12
return tuple(zip(*A))
13 def neg(a):
14
return tuple(-x for x in a)
15 def opposite(A):
16
return tuple(map(neg,A))
17 def plus(a,b):
18
return tuple(x+y for x,y in zip(a,b))
19 def order(a):
20
return sum(x for x in a if x>0)
21 def wt(L):
22
return sum(map(order,L))
23 def basic(A):
24
return tuple(sorted(a for a in A if any(a)))
25
26 @memo
27 def perms(m):
28
return tuple(itertools.permutations(range(m)))
25

<!-- Page 26 -->
29 def perm(a,p):
30
return tuple(a[i] for i in p)
31 @memo
32 def pp(c):
33
# Permute columns of like degree, and sort by degree
34
return tuple(p for p in perms(len(c)) if perm(c,p)==tuple(sorted(c)))
35 def canon1(A):
36
B=tr(A); c=tuple(map(order,B)); C=tuple(sorted(c))
37
return C, min(tuple(sorted(tr(perm(B,p)))) for p in pp(c))
38 @memo1
39 def canonpair(A):
40
A=basic(tr(basic(tr(A))))
41
if not A:return ()
42
B=tr(A)
43
L=[]
44
for C in (A,opposite(A),B,opposite(B)):
45
if len(C)>=len(C[0]):
46
L.append(canon1(C))
47
return min(L)[1]
48
49 @memo
50 def parts(k,n,lo,hi):
51
if not n:return ((),) if k==0 else ()
52
return tuple((i,)+L for i in range(lo,min(k//n,hi)+1) for L in parts(k-i,n-1,i,hi))
53 @memo
54 def comps(k,n,cap):
55
if not n:return ((),) if k==0 else ()
56
return tuple((i,)+L for i in range(max(0,k-sum(cap[1:])),min(k,cap[0])+1)
57
for L in comps(k-i,n-1,cap[1:]))
58 def vecs(k,n):
59
for u in comps(k,n,(k,)*n):
60
for v in comps(k,n,tuple(k*(i==0) for i in u)):
61
yield plus(u,neg(v))
62 # sparse vectors
63 def add(d,g,s=1):
64
for a,x in g.items():
65
v=x*s+d.get(a,0)
66
if v:d[a]=v
67
elif a in d:del d[a]
68 def lin(g,F):
69
r={}
70
for a,x in g.items():add(r,F(a),x)
71
return r
72
73 def expand_degree1(B,i):
# sum on the right of (5), not signed
74
a=B[i]
75
C=B[:i]+B[i+1:]
76
v={}
77
for j,b in enumerate(C):add(v,evpair(canonpair(C[:j]+(plus(a,b),)+C[j+1:])))
78
return v
79
80 @memo
81 def evpair(A):
# not projected yet
82
for B in (A,tr(A)):
83
assert len(B)<=6 and not any(map(sum,B))
84
for B in (A,tr(A)):
85
for i,a in enumerate(B):
86
if order(a)==1:
87
r={}
88
add(r,expand_degree1(B,i),-Q(1,7-len(B)))
89
return r
90
return {A:1}
91
92 def allAB(r,c,output):
93
m=len(c);seen=set()
94
@memo1
95
def steps(i,s,t,key):
96
if i==7:return ()
97
k=r[i];rest=sum(r[i+1:]);w=[]
98
for u in comps(k,m,s):
99
ss=plus(s,neg(u))
26

<!-- Page 27 -->
100
for v in comps(k,m,tuple(j if h==0 else 0 for h,j in zip(u,t))):
101
a=plus(u,neg(v))
102
if a<key:continue
103
tt=plus(t,neg(v))
104
if max(plus(ss,tt))>rest:continue
105
st=(i+1,ss,tt,a if i+1<7 and r[i+1]==k else ())
106
if i==6 or steps(*st):w.append((st,a))
107
return w
108
def visit(state,A):
109
for st,a in steps(*state):
110
C=A+(a,)
111
if len(C)<7:visit(st,C)
112
else:
113
# uniqueness optional
114
B=canonpair(C)
115
if B not in seen:
116
seen.add(B);output(C)
117
visit((0,c,c,()),())
118
119 def lcm(a,b): return a*(b//gcd(a,b))
120 def intscale(s):
121
d=1
122
for a in s.values():d=lcm(d,a.denominator)
123
return d,{i:(d//a.denominator)*a.numerator for i,a in s.items()}
124
125 def inv(a,p):return pow(a,-1,p)
126 def minusmod(s,t,b,p):
# subtract b*t
127
for i,z in t.items():
128
h=(s.get(i,0)-z*b)%p
129
if h:s[i]=h
130
elif i in s:del s[i]
131
132 def echelon(E,p):
# normalize at last nonzero column; wit stores source rows giving pivots
133
rel={};wit=[]
134
for vec in E:
135
s={i:x%p for i,x in vec.items() if x%p}
136
while s:
137
k=max(s);b=s[k]
138
if k not in rel:
139
b=inv(b,p)
140
rel[k]={i:z*b%p for i,z in s.items()};wit.append(vec)
141
break
142
minusmod(s,rel[k],b,p)
143
for k in sorted(rel):
144
s=rel[k]
145
for i,z in list(s.items()):
146
if i!=k and i in rel:minusmod(s,rel[i],z,p)
147
return rel,wit
148 def rat(z,T):
# propose short rational coefficients (checked exactly later)
149
M=T; w=z
150
u,v=0,1
151
while w*w>T//2:M,w,u,v=w,M%w,v,u-M//w*v
152
return Q(w,v)
153
154 def eliminate(rows,keys=None):
155
E0=[]
156
for row in rows:
157
g=intscale(row)[1]
158
if g:E0.append(g)
159
p=1000000007
160
if keys is None:
161
keys=sorted(set(k for g in E0 for k in g))
162
num={k:i for i,k in enumerate(keys)}
163
assert len(num)==len(keys)
164
E=[{num[a]:x for a,x in g.items()} for g in E0]
165
R,small=echelon(E,p)
166
M=p
167
proj={}
168
for q in (1000000009,998244353,1000003,2013265921,754974721,32452843,86028121):
169
if proj:break
170
S,_=echelon(small,q)
27

<!-- Page 28 -->
171
if R.keys()!=S.keys():continue
172
iq=inv(M,q)
173
def combine(x,y):return x+((y-x)*iq%q)*M
174
for k,v in list(R.items()):
175
u=S[k]
176
R[k]={i:combine(v.get(i,0),u.get(i,0)) for i in v.keys()|u.keys()}
177
M*=q
178
rel=[]
179
for i,k in enumerate(keys):
180
if i in R:
181
f={j:-rat(z,M) for j,z in R[i].items() if j!=i}
182
if max((max(abs(x.numerator),x.denominator) for x in f.values()),default=0)**2>M//200:
183
proj={};break
184
else:f={i:1}
185
proj[k]={keys[j]:x for j,x in f.items()}
186
rel.append(intscale(f))
187
assert proj and len(proj)==len(keys) and len(R)==len(small)
188
# Verify exactly enough equations of projection and therefore its validity
189
for g in small:
190
m=1
191
for i in g:m=lcm(m,rel[i][0])
192
s={}
193
for i,x in g.items():
194
d,f=rel[i];add(s,f,(m//d)*x)
195
assert not s
196
print("rank table:",len(E0),len(keys),len(R),flush=True)
197
return proj
198
199 def pairtable():
200
rows=[]
201
def out(A):
202
# sorted r so A[0] has order 1
203
assert order(A[0])==1 and len(A)==7
204
assert not any(map(sum,A)) and not any(map(sum,tr(A)))
205
rows.append(expand_degree1(A,0))
206
for k in range(7,12):
207
for n in range(2,min(4,k//2)+1):
208
for c in parts(k,n,2,k//2):
209
for r in parts(k,7,1,k//2):
210
allAB(r,c,out)
211
keys=sorted(set(k for g in rows for k in g),key=lambda A:(wt(A),A))
212
I=[0,1,2,5,4,6,7,8,9,55,80,228]
213
keys=[keys[i] for i in I]+[k for i,k in enumerate(keys) if i not in I]
214
return eliminate(rows,keys)
215
216 @memo
217 def partition(n):
# equality patterns encoded by first-use indexing
218
if not n:return ((),)
219
return tuple(a+(j,) for a in partition(n-1) for j in range(max(a,default=-1)+2))
220 def fall(n,k):
221
return n*fall(n-1,k-1) if k else 1
222
223 @memo
224 def rep_pair(A):
# average with replacement on the column side only
225
if not A:return lin(evpair(A),Epair.__getitem__)
226
n=len(A[0]);v={}
227
for s in partition(n):
228
k=1+max(s)
229
B=tuple(tuple(sum(x for i,x in zip(s,a) if i==j) for j in range(k)) for a in A)
230
add(v,evpair(canonpair(B)),Q(fall(6,k),6**n))
231
return lin(v,Epair.__getitem__)
232 def sortleft(A):
233
return basic(tr(basic(tr(A))))
234 def apair(*args):
235
return rep_pair(sortleft(tr(args)))
236
237 alpha=(1,1,1,-1,-1,-1)
238 def check_pair():
239
w=(-3,-2,0,1,2,2)
240
gammas=[(-1,-1,0,0,1,1),(-2,0,0,0,1,1),(-1,-1,0,1,0,1),(-1,-1,0,1,1,0)]
241
poly={(w,):-1};poly.update({(g,plus(w,neg(g))):1 for g in gammas})
28

<!-- Page 29 -->
242
poly[tuple([gammas[0],plus(w,neg(gammas[0]))])]=2
243
f={}
244
for a,x in poly.items():
245
for b,z in poly.items():add(f,apair(*(a+opposite(b))),3*x*z)
246
for b in ((2,0,0,-2,0,0),(2,-2,0,0,0,0)):
247
eq=f.copy();add(eq,apair(alpha,b,neg(alpha),neg(b)))
248
assert not eq
249
250 def normalize(c):
251
new={}
252
return tuple(new.setdefault(s,len(new)) for s in c)
253 @memo1
254 def cmix(c,A):
255
B=tr(A)
256
keep=tuple(i for i,b in enumerate(B) if any(b))
257
K=[]
258
for p in itertools.permutations(keep):
259
T=tr(perm(B,p))
260
K.append((normalize(perm(c,p)), min(basic(T),basic(opposite(T)))))
261
return min(K)
262 def mk(c,*args):
263
return cmix(c,basic(tr(args)))
264 def special(a):
265
return sorted(a)==sorted(alpha)
266 rows0={}
267 @memo
268 def evmix(K):
269
c,A=K
270
assert len(A)<=6 and not any(map(sum,A)) and not any(map(sum,tr(A)))
271
B=tr(A); zero=any(order(b)==1 or special(b) for b in B)
272
types=sorted(set(c))
273
if len(types)<=1:
274
v=rep_pair(A)
275
v={((),a):x for a,x in v.items()}
# pairwise-average variables by special name
276
if zero:rows0[K]=v;return {}
277
return v
278
if zero:return {}
279
for i,b in enumerate(B):
280
if order(b)==2 and c.count(c[i])==1:
281
v={}
282
for t in types:
283
if t!=c[i]:add(v,evmix(cmix(c[:i]+(t,)+c[i+1:],A)),-Q(1,7-len(types)))
284
return v
285
return {K:1}
286
287 def shift(a,i,j):
288
return tuple(x+(t==i)-(t==j) for t,x in enumerate(a))
289 def mixeq(A,rows,used,limit):
# (2),(3) times a third factor, A has cols a,b,c
290
def val(S,args):
291
v=evmix(mk(S,*args));used.update(v);return v
292
for s in partition(3):val(s,tr(A)) # register zero conditions
293
for a,b,c in sorted(set(itertools.permutations(tr(A)))):
294
if a>b:continue
295
combs={(i,j):(shift(a,i,j),shift(b,j,i),c) for i in range(6) for j in range(6)}
296
if max(map(wt,combs.values()))<=limit:
297
sets= ((0,1,2),(0,1,0),(0,1,1)) if any(c) else ((0,1,0),)
298
for s in sets:
299
v={}
300
for (i,j),q in combs.items():
301
if i!=j:add(v,val(s,q))
302
if v:rows.append(v)
303
for s in (((0,0,0),(0,0,1)) if any(c) else ((0,0,0),)):
304
for i in range(6):
305
for inv0 in range(2):
306
comb=[combs[(j,i) if inv0 else (i,j)] for j in range(6)]
307
if max(map(wt,comb))<=limit:
308
v={}
309
for B in comb:add(v,val(s,B))
310
add(v,val(s[-2:],(neg(c),c)),-1)
311
if v:rows.append(v)
312
29

<!-- Page 30 -->
313 def sortedv(a):
314
return min(tuple(sorted(a)),tuple(sorted(neg(a))))
315 def triples(limit):
316
g=[list(vecs(k,6)) for k in range(limit//2+1)]
317
for n,ga in enumerate(g):
318
for a in sorted(set(map(sortedv,ga))):
319
s=set()
320
for gb in g[:n+1]:
321
for b in gb:
322
c=neg(plus(a,b))
323
if order(c)<=order(b) and wt((a,b,c))<=limit:s.add(tuple(sorted(zip(a,b,c))))
324
yield from sorted(s)
325
326 def mixtable(limit):
327
rows=[];keys=set()
328
for A in triples(limit):mixeq(A,rows,keys,limit)
329
for g in rows0.values():
330
keys.update(g);rows.append(g)
331
keys=sorted(keys,key=lambda t:(bool(t[0]),wt(t[1]),t))
332
I=[0, 1, 3, 4, 5, 6, 8, 9, 10, 11, 13, 16, 20, 24, 25, 27, 31, 35, 36, 42, 44, 45, 46, 47, 57, 59,
333
60, 61, 62, 63, 64, 66, 67, 75, 76, 77, 78, 82, 85, 92, 104, 105, 123, 125, 126, 127, 128, 129,
334
132, 133, 141, 143, 144, 145, 147, 151, 153, 158, 159, 161, 162, 165, 166, 167, 172, 173, 174,
335
193, 201, 203, 209, 219, 223, 226, 229, 231, 234, 240, 241, 249, 258, 259, 265, 281, 282, 293,
336
304, 311, 316, 317, 323, 340, 341, 342, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 420,
337
421, 422, 423, 425, 429, 442, 446, 447, 449, 450, 452, 457, 458, 461, 465, 467, 470, 472, 473,
338
474, 476, 484, 499, 500, 501, 502, 503, 506, 507, 514, 524, 526, 528, 535, 539, 542, 545, 550,
339
551, 552, 554, 555, 558, 559, 560, 561, 567, 575, 582, 583, 588, 591, 597, 598, 600, 601, 602,
340
603, 604, 605, 606, 607, 608, 609, 610, 613, 616, 631, 632, 633, 634, 640, 649, 650, 654, 657,
341
658, 660, 672, 674, 680, 685, 686, 693, 695, 696, 763, 764, 778, 780, 784, 795, 801, 811, 825,
342
832, 840, 847, 870, 880, 893, 897, 900, 904, 924, 948, 949, 967, 1011, 1012, 1013, 1015, 1018,
343
1019, 1021, 1022, 1026, 1028, 1031, 1042, 1060, 1075, 1078, 1080, 1083, 1087, 1105, 1120, 1122,
344
1140, 1218, 1219, 1220, 1221, 1224, 1226, 1235, 1237, 1238, 1239, 1240, 1241, 1242, 1243, 1244,
345
1246, 1247, 1248, 1250, 1251, 1252, 1253, 1254, 1255, 1258, 1259, 1260, 1261, 1263, 1268, 1271,
346
1272, 1275, 1278, 1279, 1283, 1287, 1288, 1290, 1291, 1294, 1295, 1297, 1299, 1301, 1303, 1305,
347
1309, 1311, 1318, 1319, 1320, 1323, 1326, 1327, 1330, 1338, 1339, 1341, 1344, 1346, 1350, 1352,
348
1355, 1376, 1380, 1381, 1383, 1384, 1386, 1387, 1396, 1398, 1399, 1402, 1404, 1408, 1410, 1412,
349
1417, 1421, 1423, 1426, 1427, 1430, 1431, 1432, 1441, 1444, 1446, 1447, 1448, 1452, 1458, 1459,
350
1461, 1462, 1468, 1471, 1475, 1479, 1481, 1482, 1485, 1489, 1491, 1493, 1494, 1510, 1525, 1537,
351
1539, 1542, 1549, 1554, 1565, 1567, 1573, 1575, 1577, 1585, 1588, 1591, 1593, 1595, 1597, 1599,
352
1600, 1601, 1606, 1609, 1612, 1623, 1625, 1627, 1670, 1671, 1674, 1678, 1679, 1683, 1684, 1685,
353
1687, 1693, 1694, 1695, 1696, 1702, 1706, 1715, 1728, 1731, 1738, 1745, 1749, 1751, 1754, 1756,
354
1762, 1767, 1776, 1798, 1799, 1808, 1809, 1816, 1817, 1819, 1821, 1823, 1826, 1827, 1836, 1844,
355
1845, 1849, 1859, 1868, 1882, 1892, 1895, 1896, 1899, 1901, 1908, 1909, 1921, 1946, 1960, 1961,
356
1965, 1970, 1971, 1972, 1976, 1981, 1982, 1983, 1997, 2003, 2004, 2008, 2011, 2014, 2015, 2018,
357
2019, 2024, 2025, 2039, 2040, 2076, 2077, 2096, 2099, 2100, 2105, 2107, 2108, 2109, 2110, 2183,
358
2206, 2212, 2235, 2239, 2241, 2259, 2272, 2280, 2296, 2321, 2370, 2375, 2377, 2379, 2380, 2395,
359
2396, 2403, 2479, 2483, 2508, 2608, 2610, 2655, 2745, 2831, 2832, 2833, 2834, 2841, 2845, 2849,
360
2850, 2851, 2856, 2864, 2868, 2917, 2922, 2927, 3036, 3037, 3038, 3039, 3040, 3041, 3043, 3044,
361
3045, 3046, 3047, 3048, 3049, 3050, 3051, 3052, 3053, 3054, 3055, 3056, 3057, 3058, 3059, 3061,
362
3062, 3063, 3064, 3066, 3067, 3068, 3069, 3070, 3072, 3074, 3075, 3076, 3077, 3082, 3089, 3093,
363
3095, 3096, 3098, 3099, 3101, 3102, 3103, 3104, 3105, 3106, 3107, 3109, 3110, 3111, 3112, 3113,
364
3114, 3115, 3119, 3120, 3121, 3122, 3125, 3126, 3128, 3130, 3132, 3133, 3134, 3141, 3142, 3143,
365
3144, 3145, 3147, 3148, 3149, 3150, 3152, 3154, 3158, 3160, 3162, 3163, 3165, 3168, 3169, 3170,
366
3172, 3173, 3175, 3176, 3177, 3178, 3179, 3182, 3186, 3187, 3188, 3189, 3190, 3191, 3192, 3193,
367
3194, 3195, 3197, 3198, 3199, 3200, 3201, 3204, 3211, 3212, 3221, 3231, 3232, 3233, 3235, 3236,
368
3237, 3238, 3239, 3240, 3241, 3246, 3251, 3252, 3261, 3271, 3273, 3275, 3282, 3283, 3284, 3285,
369
3292, 3293, 3295, 3296, 3299, 3300, 3301, 3303, 3311, 3316, 3317, 3318, 3320, 3321, 3325, 3327,
370
3329, 3338, 3341, 3346, 3350, 3359, 3365, 3370, 3393, 3405, 3407, 3408]
371
keys=[keys[i] for i in I]+[k for i,k in enumerate(keys) if i not in I]
372
return eliminate(rows,keys)
373
374 def permsign(L):
375
pp=[itertools.permutations(s) for s in L]
376
for ls in itertools.product(*pp):
377
p=list(range(6));invn=0
378
for a,b in zip(L,ls):
379
for i,z in enumerate(b):
380
p[a[i]]=z;invn+=sum(x>z for x in b[:i])
381
yield tuple(p), (-1)**invn
382
383 def polynomial(lam,t,v):
30

<!-- Page 31 -->
384
L=[];h=1
385
for r in lam:L.append(tuple(range(h,h+r)));h+=r
386
H=[tuple(s[j] for s in L if len(s)>j) for j in range(max(lam))]
387
f={}
388
for q,sgn in permsign(H):
389
for p,_ in permsign(L):
390
add(f,{(t,perm(perm(v,q),p)):sgn})
391
return f
392
393 def posdef(B):
394
B=[list(map(Q,a)) for a in B]
395
while B:
396
q=B.pop()
397
p=q.pop()
398
assert p>40000
399
B=[[x-y*a/p for x,a in zip(b,q)] for b,y in zip(B,q)]
400
401 def makeZ(m,a):
402
assert len(a)*2==m*(m+1)
403
itera=iter(a)
404
Z=[[0]*m for _ in range(m)]
405
for i in range(m):
406
for j in range(i+1):Z[i][j]=Z[j][i]=next(itera)
407
posdef(Z)
408
return Z
409
410 @memo1
411 def tagmom(X,Y):
# keys for the two F types
412
s,a=X;t,v=Y;b=neg(v)
413
args=a,b,neg(plus(a,b))
414
K=mk((s,t,0),*args)
415
if not s*t:return K,None
416
return K,mk((1,2,0),*args)
417
418 def product(h,x,y,z):
419
for X,p in x.items():
420
for Y,q in y.items():
421
K,L=tagmom(X,Y)
422
s=z*p*q
423
if L is None:h[K]+=5*s
424
else:h[K]+=s;h[L]+=4*s
425
426 def gaps(data,Emix):
427
E=max(e for lam,ws,e,a in data)
428
h=Counter()
429
for lam,ws,e,a in data:
430
assert sum(lam)==5 and all(t in (0,1) and len(v)==6 and sum(v)==0 for t,v in ws)
431
B=[polynomial(lam,t,v) for t,v in ws]
432
m=len(B);Z=makeZ(m,a)
433
for i in range(m):
434
for j in range(i+1):
435
product(h,B[i],B[j],Z[i][j]*(1+(i!=j))*10**(E-e))
436
ans=lin(lin(h,evmix),Emix.__getitem__)
437
f=ans.pop(((),()))
438
v=sum(abs(y) for y in ans.values())
439
print(f,v,5*10**E,flush=True)
440
assert 6480*f == -613302797399911 and 6480*v == 179721388988719
441
assert f+v<0
442
443 data=[((1, 1, 1, 2), [(0, (2, 0, -1, -2, 1, 0)), (1, (1, 0, -1, -2, 1, 1)), (1, (1, 0, -1, -2, 2, 0)),
444
(0, (1, 0, -1, -2, 1, 1)), (1, (2, 0, -1, -2, 1, 0))], 14, [7856995, -2793048, 5486181, 8971673,
445
-1693736, 37455549, 4076125, -2967341, -242661, 7655001, -23581960, 9048932, -37895129, -9254062,
446
86753990]), ((1, 1, 3), [(1, (1, 0, -1, 1, -2, 1)), (0, (3, 0, -1, -2, 0, 0)), (1, (1, 0, -1, -2,
447
0, 2)), (0, (1, 0, -3, 2, 0, 0)), (1, (3, 0, -1, -2, 0, 0)), (0, (1, 0, -1, 2, 0, -2)), (1, (1,
448
0, -1, 2, -1, -1)), (0, (1, 0, -1, -2, 0, 2)), (0, (2, 0, -3, 1, 0, 0)), (1, (1, 0, -2, 1, -1,
449
1)), (1, (1, 0, -3, 2, 0, 0)), (1, (2, 0, -3, 1, 0, 0)), (1, (2, 0, -1, -2, 0, 1)), (0, (-1, 0,
450
-1, 2, 0, 0)), (1, (1, 0, -3, 1, 0, 1)), (1, (1, 0, -1, 2, 0, -2)), (1, (2, -1, -2, 1, 0, 0)),
451
(0, (2, 0, -1, 1, 0, -2)), (1, (2, 0, -1, 1, 0, -2)), (0, (1, 0, -2, 1, 0, 0)), (1, (1, 0, -1,
452
-2, 1, 1))], 13, [8281974, 317457, 670055, -4538959, -459927, 7528052, 591578, -52372, 113157,
453
274017, -3564906, 303397, 3208427, -181761, 3093541, -1637779, -104535, 1798169, 94961, 792287,
454
4872019, 2692899, -981918, -1474042, 300328, -2353153, -2061591, 3943670, -164059, -162011,
31

<!-- Page 32 -->
455
-1709009, -195608, -496914, 173690, -132639, 1557465, 144765, -485696, 445414, 174240, -366545,
456
-125916, 1112745, -199316, 574590, -6253927, -1175469, -425014, -1057177, 263008, -3017686,
457
1793037, 1053902, 419757, 16546248, -1632149, 154981, 581829, -69659, 835313, 991536, -1169740,
458
-85533, -184323, 681453, 1080797, -1203380, 419927, 158367, -55345, 637100, 1695692, -1576236,
459
-178234, -374293, -488773, 996503, 1840985, 208493, 3385699, -2343572, -724852, 3794703, 1212441,
460
-8279149, 1114705, -3151845, -9664796, 1912285, 3483873, 33924189, 1265023, -52654, -1105957,
461
26271, -673257, -2053220, 1211833, -133074, 175194, 1241050, -343789, -606873, -474182, 1191495,
462
-3980129, -72835, 1559599, -167456, 1902740, 2143288, -2161046, 339938, -218282, 2081231,
463
1767463, 1777812, 3152718, -785273, 4167901, 4968645, -1358640, -2556995, 610565, -4006041,
464
-3714554, 6223125, -371680, 1575701, 2667867, -2335848, -3265860, -16306805, 1774465, -4625257,
465
12672461, -5318840, -1304244, 940149, -578406, -316085, -137926, 1708504, 979706, 691622,
466
11353138, 174111, -757413, -13773212, -563678, 1019431, 3981236, 12230833, -2763722, -320066,
467
2067282, 64222, 1025294, 5235805, -2418137, 808468, -213776, -1846105, 1098524, 1395572, -390763,
468
-2506791, 2549610, -3562699, 1826615, 6914992, 2313302, -1529579, -1719750, 300878, -4308765,
469
250358, 5095570, 201825, 1306896, 4400021, -1981023, -2418328, -23030655, -760335, -4161086,
470
12375243, 10606059, 1990541, 22638314, 1101122, -252593, -678125, 153302, -921008, -1888253,
471
1712829, -403513, 427205, 1567125, -498704, -838818, -3874823, 897209, -1143525, 3263582, 842121,
472
-2100658, 2123881, 1293251, -8259767, -1803981, 2527166, -720802, 1327786, 3409136, -299969,
473
1677944, 660976, 10741408, 1464376, 905478, -9593464, -1728565, 4379858, -1351879, 10905753,
474
5534083, 5457071, -963816, 15446253]), ((1, 2, 2), [(1, (1, 0, -1, 0, -2, 2)), (0, (1, 0, -1, 0,
475
-2, 2)), (1, (2, 0, -1, 0, -2, 1)), (0, (1, 0, -3, 0, 1, 1)), (1, (1, 0, -3, 0, 1, 1)), (1, (1,
476
0, -1, -2, 1, 1)), (0, (2, 0, -1, 0, -2, 1)), (1, (1, 0, -1, 0, 2, -2)), (1, (1, 0, -2, -1, 1,
477
1)), (0, (1, 0, -1, 0, 1, -1)), (0, (-1, 0, -1, 0, 1, 1))], 13, [4921588, 1243280, 1259868,
478
-7309127, -2872973, 13379731, -624690, -210702, 1150717, 690108, 1603998, 1253342, -3887583,
479
8436, 1940509, -2795071, -2034588, 6470784, 557254, -2484968, 4332981, 3367935, 1682712,
480
-6302383, -693384, 1935441, -3363650, 3298003, -1583320, -885538, 2324542, -181298, -879724,
481
1243475, -1116848, 1720010, 2340968, 2724267, -6055529, 1653368, 3975384, -4427358, 2778884,
482
-3611042, 15022074, -248222, -409660, 725259, -526328, -709322, 537643, -234978, 821982,
483
-3403183, 873834, 702355, 794, -836950, -588904, -233345, -211242, 508720, 282809, -2223239,
484
642996, 680229]), ((1, 4), [(1, (1, 0, 1, 0, -3, 1)), (0, (3, 0, -3, 0, 0, 0)), (0, (1, 0, -3, 0,
485
0, 2)), (1, (3, 0, -1, 0, 0, -2)), (1, (1, 0, -3, 0, 0, 2)), (1, (1, 0, -1, 0, -2, 2)), (1, (3,
486
0, -3, 0, 0, 0)), (1, (1, -1, -2, 0, 0, 2)), (0, (1, 0, -1, 0, -2, 2)), (1, (1, 0, 2, 0, -1,
487
-2)), (0, (3, 0, -1, 0, 0, -2)), (1, (2, -3, 1, 0, 0, 0)), (1, (1, -3, 2, 0, 0, 0)), (0, (-1, 0,
488
-1, 0, 0, 2)), (0, (1, -3, 2, 0, 0, 0)), (1, (2, 0, -3, 0, 0, 1)), (1, (3, -1, -2, 0, 0, 0)), (1,
489
(1, 0, -1, -2, 1, 1)), (0, (1, 0, 1, 0, -3, 1)), (1, (3, 0, -1, 0, -1, -1)), (0, (-2, 0, 2, 0, 0,
490
0)), (1, (2, 0, 1, 0, -1, -2)), (1, (2, 0, -1, 0, -2, 1)), (1, (1, 0, -3, 0, 1, 1)), (0, (2, 0,
491
-2, 0, 0, 0)), (1, (2, 0, 1, -1, -1, -1)), (0, (0, 0, 1, 0, -2, 1))], 14, [21638825, 1103969,
492
944580, -366698, 262232, 4372564, 4472903, -1282119, 3731369, 19481819, 4675758, 95477, -407706,
493
-144329, 6492797, -348911, 1215062, 2092458, -427246, -1491868, 6691737, -1653142, -564931,
494
-1007026, -3175977, 817068, -614723, 3480564, -6679308, -35356, 873692, -1883385, -4627001,
495
2447831, -1569264, 7383368, 8323724, -831071, -2456751, -68139, 7215886, -2470731, 3004866,
496
-7671834, 20205267, 7441570, 337531, -216243, -3526786, 5805250, -3927318, 1839889, -6735967,
497
10681732, 16547778, 4676581, -143710, -1563203, 3743961, -1305636, 469732, -1954425, 118611,
498
909816, -2924799, 7987018, 5623964, 302472, 1156547, 6685420, 2952474, -959011, -3083192,
499
-3301327, 2492242, 3946206, 2298496, 11293001, 8331635, 204411, 42736, 1352597, 3939166,
500
-1289212, -381717, -3540810, 4317945, 5011875, 670012, 3855450, 5397378, -2350116, -65538,
501
737006, 2280274, -1359246, 420869, -777936, 1566438, -3579665, -2276717, 1060859, 207606,
502
-1102075, 2217189, 1781770, 56758, 2315448, 2706754, 1532955, 995398, 548165, -1531264, 2295640,
503
1384567, -1536421, 919586, 962591, -487516, 3205882, 196990, -848390, -2604186, -11269051,
504
5894401, -3671401, 7957870, -6992208, 13833571, 12642667, -6516193, -1479887, 2637949, -4116005,
505
2761862, 32801715, -196597, -1894747, 830681, 4787889, -29611, -3970214, 1340972, -99872, 730101,
506
479639, -3482292, -1937263, 188406, -24349, 1941024, 4724490, 12353120, 6566227, 1697129,
507
2358685, -3225514, 6202189, 728173, 1639448, -5499711, 6141615, 12059339, -6804900, 3041223,
508
4768294, -2063816, 3868069, 10794029, 774544, 17833685, -8510275, 37861, 4672623, 3611637,
509
-2291217, 1583616, -1148157, 4157406, -9345834, -4897979, -6889389, -1958480, -3725397, 1117744,
510
2452580, -6316274, 4523372, 2066116, 15960711, 4751159, -2357894, -140249, 21924365, -481138,
511
-2751073, -5852439, 380152, -1057876, -9757133, 9482366, 5974596, 446791, 3592223, -1000408,
512
-25027763, 3167390, -13574800, 902133, 41963642, 70965, -256571, 456406, 2276614, 684539,
513
-341589, -380245, -257758, -83947, -304344, -31994, 1576779, 474966, 593484, 392906, -614355,
514
1143666, 196572, 788329, 2913559, 935757, 14265487, -1198268, -1590279, 2837114, 6508035,
515
-2391480, 3554996, -8817786, 11010772, 4755447, 1772760, 4701210, 7981741, -3987844, 3595017,
516
16030892, 3762949, 4428060, -8554511, -1690663, 954088, 32392892, 26849611, 1132197, -234365,
517
17953246, 2071984, 1842073, -10414524, -4896596, 7616015, -1246459, 18979737, 16943621, 9023959,
518
-147587, -827728, -22856504, -9242889, -8076457, -16299324, 32194445, 1261245, 11308744,
519
76533185, -9014352, -1361624, -483957, -685263, 3406557, -3406562, 2933849, -1431032, 5283323,
520
4687144, -5584492, -736999, -1518183, 115748, 802693, 8622411, 3957804, 3932306, 3279438,
521
-2228810, 918772, -3684421, -18865439, 14224969, 2605212, 449476, -124524, 1227195, 1483542,
522
619147, -467475, -1723883, 2916394, 2310344, 2189272, 2493931, 1177088, 503866, -106086, -639546,
523
-3010232, 1121311, -3450350, 1782706, 233548, -299084, 7037228, 472, 2520573, -9952367, 312826,
524
5876220, 2993143, -1112872, 869639, -1973233, 4284472, -10448615, -1413894, -9602945, 458016,
525
-3205049, 1956747, 2607707, -4918260, 6368365, 6669123, 17682257, -1930609, 1646149, -12045329,
32

<!-- Page 33 -->
526
-20572372, 6264265, -3319037, 24934572, -3848880, 206227, -1320981, -2602804, -1483981, -393268,
527
-1032694, 2854925, -3097019, -2054950, -1745575, -1738479, -1956856, 242711, -1763362, -4211536,
528
344604, -1006711, 3152538, 618762, -428236, -8338454, -5290054, 1201176, -1287392, 4540900,
529
5497571]), ((2, 3), [(1, (1, 0, 0, 1, 1, -3)), (0, (1, 0, 0, -3, 2, 0)), (1, (1, 0, 0, -3, 2,
530
0)), (1, (3, 0, 0, -1, -2, 0)), (0, (2, 0, 0, -3, 1, 0)), (0, (1, 0, 0, 1, 1, -3)), (1, (1, 0, 0,
531
-1, 2, -2)), (1, (3, 0, 0, -1, -1, -1)), (1, (2, 0, 0, -3, 1, 0)), (0, (3, 0, 0, -1, -1, -1)),
532
(1, (2, 0, 0, -1, 1, -2)), (0, (0, 0, 0, -2, 2, 0)), (1, (1, 0, -3, 1, 1, 0)), (1, (1, 0, 0, -1,
533
-2, 2)), (1, (1, -1, 0, -2, 2, 0)), (1, (2, -1, 0, -2, 1, 0)), (1, (1, 0, -1, 1, 1, -2)), (0, (0,
534
0, 0, -1, -1, 2)), (0, (1, 0, -1, -1, 2, -1)), (0, (-2, 0, 0, 1, 1, 0)), (0, (1, 0, 0, -1, -1,
535
1)), (1, (2, 0, -1, -1, 1, -1))], 14, [17001745, 2527050, 4519314, 5536296, 4041704, 9649493,
536
-6681691, -1483567, -6443349, 10582467, 1894258, 3743702, 4926450, -4013447, 8001862, -1068497,
537
-2156927, -2350703, 507536, -2149155, 2095556, 2181374, 6647397, 8255371, -4628999, 3463174,
538
-4702242, 48094530, 2283451, -394829, 1999663, -2274383, 2764593, 354131, -7277099, 6526673,
539
5870760, 5057136, 9422497, -3889906, 3803854, -3195150, 8611573, -281, 15645334, 5122348,
540
-292814, 1200964, -2349413, -683505, 90661, -158959, 1533901, 1309529, 3394404, 11944156,
541
8387639, 9488222, -3559336, 5967631, -5369286, 32218355, -160327, 13559036, 3491225, 44787203,
542
4278803, 3154912, 3809106, 112700, 3481743, -2205269, 4328739, 1671992, 5861827, 854563,
543
11712236, 7193374, -12939117, -8313712, -16699012, 12695356, -11947838, 5002923, -12463162,
544
-4900936, -17607260, -1013940, -18233209, -8643946, 39243904, -653324, 3042363, 533958, 3371581,
545
2934355, -1757350, -826686, 1492337, 2684271, -1050249, 11108282, 4853940, -2209331, 12676281,
546
12048267, 10815796, 15992020, -7453387, 4800575, -6415795, 42159577, -4093860, 21938238, 2839721,
547
40989979, 9853406, -28830365, 3479938, 58430304, -1896215, 10377904, 16606019, -14511117,
548
22116163, -6460067, 30525040, 4067062, 11639620, -5240018, 22667693, 7247397, -39888927, 4913859,
549
28297024, 88538092, 4000099, -11676267, -11528195, -146963, -8882925, 6777335, -26700880,
550
6927530, -17209683, 8303639, -18516868, -7480837, 26441031, -8763480, -34667430, -40418461,
551
62053757, -814376, 1579557, 1552071, 189281, 1039608, -1444903, 5748703, -917759, 2061355,
552
-457001, 5024836, 1622012, -2442740, 2169781, 6272171, 5471920, -6575663, 1995295, -2263423,
553
804909, 1207709, -767850, 3446947, -396942, 677023, 331917, 52682, -2183598, -2050110, 505346,
554
-4212976, -175103, -1826502, 12508886, -6508672, 135130, 4058466, -227986, -14681, 97824, 318017,
555
-11230, 65585, -524585, -100234, 294656, -290864, -579570, 410918, -270161, 28798, -293742,
556
-287708, -977591, -105331, 292521, 332991, -7748966, 236179, -2753502, 4576468, -4019963, -74307,
557
9575677, -6691783, -2279851, -4392796, -2671294, -3651298, 6351203, -575196, 4188233, -1840193,
558
-15271475, 1847776, 298837, 64677, 13948174, -15099711, 6258575, 220430, 7350062, 3505349,
559
-3345646, 17455872, -8777026, 2493568, -11111890, 2653116, 787079, -3952727, 7485003, 11611437,
560
25550802, -47014529, 5047208, 6360316, 847534, 20619430, 50740836]), ((5,), [(1, (1, 0, 0, 0, -3,
561
2)), (0, (3, 0, 0, 0, 0, -3)), (1, (1, 0, 0, -1, -2, 2)), (1, (3, 0, 0, 0, 0, -3)), (0, (1, 0, 0,
562
0, -3, 2)), (1, (1, 0, 0, -3, 1, 1)), (1, (2, 0, 0, 0, -3, 1)), (1, (3, 0, 0, 0, -1, -2)), (0,
563
(-2, 0, 0, 0, 0, 2)), (1, (3, 0, 0, -1, -1, -1)), (0, (0, 0, 0, 0, -2, 2)), (0, (1, 0, 0, -1, -2,
564
2))], 15, [3616397, -219419, 858064, 1005407, -20456, 3980209, 842091, -237640, -871566, 1225103,
565
186248, 8632, 1228704, -1032886, 2523431, 5630326, -668374, 3015305, 1787740, 415506, 14075688,
566
3598595, -719533, -741592, 2550956, -2373762, 6490324, 11111814, -2799721, 1972640, -4624965,
567
1845322, -4715938, -6536077, 2309105, 20933543, -212971, 472837, -846239, 193740, -791330,
568
-885101, -369038, 2515724, 1454109, 17130, -55599, -3742225, 3000641, -4758384, 729531, 7029198,
569
11792046, 1090081, 14915142, 919824, -551864, 946245, -537616, 1140990, 1366079, -149445,
570
-5705771, -502420, -4206760, 3573400, -418081, -740155, -2217477, 2123549, -3681887, -804,
571
5321306, 8194820, -325129, 10354295, -4063238, 10569070])]
572
573 Epair=pairtable()
574 check_pair()
575 Emix=mixtable(11)
576 gaps(data,Emix)
33

<!-- Page 34 -->
References
[1] Afonso S. Bandeira, Nikolaus Doppelbauer, and Dmitriy Kunisky. Dual bounds for the positive definite
functions approach to mutually unbiased bases. Sampling Theory, Signal Processing, and Data Analysis,
20(2):18, 2022.
[2] Stephen Brierley and Stefan Weigert. Constructing mutually unbiased bases in dimension six. Physical
Review A, 79:052316, 2009. Preprint: arXiv:0901.4051v2.
[3] Stephen Brierley and Stefan Weigert. Mutually unbiased bases and semi-definite programming. Journal
of Physics: Conference Series, 254(1):012008, 2010.
[4] Karin Gatermann and Pablo A. Parrilo. Symmetry groups, semidefinite programs, and sums of squares.
Journal of Pure and Applied Algebra, 192(1–3):95–128, 2004.
[5] Neil I. Gillespie, Padraig Ó Catháin, and Cheryl E. Praeger. Construction of the outer automorphism of
S6 via a complex Hadamard matrix. Mathematics in Computer Science, 12:453–458, 2018. Preprint:
arXiv:1805.01273v1.
[6] Sander Gribling and Sven Polak. Mutually unbiased bases: polynomial optimization and symmetry.
Quantum, 8:1318, 2024.
[7] I. D. Ivanović.
Geometrical description of quantal state determination.
Journal of Physics A:
Mathematical and General, 14(12):3241–3245, 1981.
[8] Andreas Klappenecker and Martin Rötteler. Mutually unbiased bases are complex projective 2-designs.
In Proceedings of the 2005 IEEE International Symposium on Information Theory, pages 1740–1744,
2005.
[9] Mihail N. Kolountzakis, Máté Matolcsi, and Mihály Weiner. An application of positive definite functions
to the problem of MUBs. Proceedings of the American Mathematical Society, 146(3):1143–1150, 2018.
[10] Pekka H. J. Lampio, Patric R. J. Östergård, and Ferenc Szöllősi. Orderly generation of Butson Hadamard
matrices. Mathematics of Computation, 89(321):313–331, 2020. Preprint: arXiv:1707.02287v1.
[11] Mengfan Liang, Lin Chen, Fengyue Long, and Xinyu Qiu. Some special complex Hadamard matrices
of order six. arXiv:2110.12206v1, 2021.
[12] Petr Lisoněk. Kochen–Specker sets and Hadamard matrices. Theoretical Computer Science, 800:142–145,
2019.
[13] Máté Matolcsi. A Fourier analytic approach to the problem of mutually unbiased bases. Studia
Scientiarum Mathematicarum Hungarica, 49(4):482–491, 2012.
[14] Máté Matolcsi, Ákos K. Matszangosz, Dániel Varga, and Mihály Weiner. Triplets of mutually unbiased
bases. Journal of Algebraic Combinatorics, 63, 2026. Article 26. Preprint: arXiv:2503.14752v2, 19
July 2025.
[15] Máté Matolcsi, Imre Z. Ruzsa, and Mihály Weiner. Systems of mutually unbiased Hadamard matrices
containing real and complex matrices. Australasian Journal of Combinatorics, 55:35–47, 2013.
[16] Máté Matolcsi and Mihály Weiner. An improvement on the Delsarte-type LP-bound with application to
MUBs. Open Systems & Information Dynamics, 22(1):1550001, 2015.
34

<!-- Page 35 -->
[17] Andrew Maxwell and Stephen Brierley. On properties of Karlsson Hadamards and sets of mutually
unbiased bases in dimension six. Linear Algebra and its Applications, 466:296–306, 2015.
[18] G. Eric Moorhouse. The 2-transitive complex Hadamard matrices, 2001. Preprint dated January 1,
2001.
[19] OpenAI. The maximum number of mutually unbiased bases in dimension six. OpenAI Math Release
preprint OAI:The-maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026,
2026.
[20] Helfried Peyrl and Pablo A. Parrilo. Computing sum of squares decompositions with rational coefficients.
Theoretical Computer Science, 409:269–281, 2008.
[21] Jasleen Phangara. Constructions of S-Hadamard matrices. Msc thesis, Simon Fraser University, 2026.
[22] Wojciech Tadej and Karol Życzkowski. A concise guide to complex Hadamard matrices. Open Systems
& Information Dynamics, 13(2):133–177, 2006.
[23] Terence Tao. Fuglede’s conjecture is false in 5 and higher dimensions. Mathematical Research Letters,
11(2):251–258, 2004.
[24] Mihály Weiner. A gap for the maximum number of mutually unbiased bases. Proceedings of the
American Mathematical Society, 141(6):1963–1969, 2013.
[25] William K. Wootters and Brian D. Fields. Optimal state-determination by mutually unbiased measure-
ments. Annals of Physics, 191(2):363–381, 1989.
[26] Gerhard Zauner. Quantendesigns: Grundzüge einer nichtkommutativen Designtheorie. PhD thesis,
Universität Wien, 1999.
35
