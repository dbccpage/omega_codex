# Triplets of mutually unbiased bases in dimension six

Manvir Jaswal · 6 November 2026 · 75 pages. [Uploaded edition at Zenodo](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf) · [Paper Ripper review](5_dissection.md)

This full-text reading copy follows the uploaded PDF page by page. Running titles, references, appendices and tables are retained. Indented displays use fixed-width text. In PDF extraction, a superscript, overbar or fraction can move to an adjacent text line. Each page links to the typeset original. These are the two conventions most relevant to the review:

- In equation (1.2), the three bases are $I$, $D_1F^T(x_1,y_1)/\sqrt{6}$, and $D_2F^T(x_2,y_2)/\sqrt{6}$. The diagonal matrices and the common equivalence of the triplet matter.
- In Proposition 9.12(b), $M=\begin{pmatrix}A&B\\ B^*&-A^*\end{pmatrix}$ with circulant $A,B$ and unit-modulus entries. For $\gamma_1=(1,1,1,-1,-1,-1)$ and $\gamma_2=3\gamma_1$, both $g_M(\pi\gamma)$ and $g_{M^T}(\pi\gamma)$ vanish for every permutation. Jaswal defines $g$ as a sum over columns.

PDF SHA-256 `3bf535cb3fbbdd18bd3ba7bcd9bf2b87ca9866e29850f0f24c9dd9eb38e51165`.

## Contents

- [1. Introduction](#pdf-page-2)
- [2. Triplets, clocks and the construction](#pdf-page-6)
- [3. The reduction to finitely many sets of matrices](#pdf-page-14)
- [4. Records: the cover and the list](#pdf-page-17)
- [5. Records near two-circulant matrices](#pdf-page-19)
- [6. Records of Fourier type](#pdf-page-23)
- [7. The records near the point D](#pdf-page-35)
- [8. The records near F6](#pdf-page-37)
- [9. Proof of Theorem 1.2 and its consequences](#pdf-page-47)
- [Appendix A. Computations](#pdf-page-60)
- [Appendix B. The Fourier fiber](#pdf-page-62)
- [Appendix C. Statements from the earlier computation](#pdf-page-70)
- [Declarations](#pdf-page-72)
- [References](#pdf-page-72)

## PDF page 1

[Typeset page 1](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=1)

TRIPLETS OF MUTUALLY UNBIASED BASES IN DIMENSION SIX

~~~text
                                             MANVIR JASWAL
~~~

~~~text
        Abstract. We prove that every triplet of mutually unbiased bases of C6 is equivalent, by
        a unitary map and a relabeling of the bases and of their vectors, up to phases, to a triplet
        from Zauner’s construction. This is Conjecture 1 of Matolcsi, Matszangosz, Varga and
        Weiner, which we call the Budapest conjecture: up to equivalence, each such triplet lies in
        exactly one of two cases, the two-parameter family described by Szöllősi or one isolated
        triplet. The four authors’ Conjecture 2, which they regard as the main conjecture of their
        paper, holds as well. Cárdenes Wuttig and Tindall have posted a different computer-assisted
        proof of the Budapest conjecture. We show without a computer that a triplet comes from
        the construction exactly when it has a unitary symmetry of order three up to a scalar that
        fixes every vector of one basis up to a phase and permutes the vectors of the other two up
        to phases; we call such a symmetry a clock, as Sun does for the Fourier family. To show
        that every triplet has a clock, we follow it through a finite cover of the complex Hadamard
        matrices of order six up to equivalence by certified balls, along an acyclic directed graph, to
        a ball near the Fourier family, where its clock is certified. In addition, we determine which
        pairs of bases lie in a triplet, and we recover that there are no four mutually unbiased bases
        in C6 . The proof is computer-assisted and assumes stated hypotheses on the computations
        (Appendix A).
~~~

~~~text
                                                Contents
  1. Introduction                                                                                          2
  2. Triplets, clocks and the construction                                                                 6
  3. The reduction to finitely many sets of matrices                                                      14
  4. Records: the cover and the list                                                                      17
  5. Records near two-circulant matrices                                                                  19
  6. Records of Fourier type                                                                              23
  7. The records near the point D                                                                         35
  8. The records near F6                                                                                  37
  9. Proof of Theorem 1.2 and its consequences                                                            47
  Appendix A. Computations                                                                                60
  Appendix B. The Fourier fiber                                                                           62
  Appendix C. Statements from [19]                                                                        70
  Declarations                                                                                            72
  References                                                                                              72
~~~

Date: November 6, 2026.

2020 Mathematics Subject Classification. Primary 15B34; Secondary 81P15, 05B20, 65G30.

Key words and phrases. Mutually unbiased bases, complex Hadamard matrices, Fourier family, computer-
assisted proof, ball arithmetic.

~~~text
                                                       1
~~~

## PDF page 2

[Typeset page 2](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=2)

~~~text
2                                       MANVIR JASWAL
~~~

~~~text
                                      1. Introduction
~~~

Two orthonormal bases B and C of Cd are mutually unbiased if |⟨b, c⟩|2 = 1/d for all b ∈ B
and c ∈ C. At most d + 1 bases of Cd can be pairwise mutually unbiased, and d + 1 is
reached when d is a prime power [16, 55, 1]. Six is the smallest dimension that is not a prime
power. Three pairwise mutually unbiased bases of C6 come from C2 ⊗ C3 [26, Lemma 3],
and Zauner conjectured that there are no four [56, Vermutung 5.8], [57, 58]; the review of
McNulty and Weigert gives the history and the evidence [36]. Two recent computer-assisted
proofs, neither of which has appeared in a refereed journal, conclude that there are no four:
a preprint of OpenAI [43], whose C++ source, numerical records and a Python program that
checks those records are public [41], and our computation by its method, with independently
written programs [19].

Matolcsi, Matszangosz, Varga and Weiner proposed a different approach to this bound:
to determine all triplets of mutually unbiased bases of C6 [29, Section 4]. After a unitary √
change of√coordinates a triplet consists of the standard basis and the columns of H1 / 6
and H2 / 6, where H1 and H2 are complex   √ Hadamard matrices, matrices with entries of
modulus one and HH ∗ = 6I, and H1∗ H2 / 6 is complex Hadamard as well. The construction
they recall [29, Section 4] is due to Zauner [56, Proposition 5.6], [57, Section 3.3]. Szöllősi
restated it [47, Proposition 4.2] and used it to construct a two-parameter family of triplets
[47, Theorem 4.3]. The construction takes H1 and H2 in the two-parameter Fourier family.

~~~text
Write ω = e2πi/3 and T for the unit circle, and let
                           ⎛                                  ⎞
                             1 1   1   1  1     1
                            ⎜1 ω 2 ω   x ω2x   ωx ⎟
                            ⎜                       ⎟
                            ⎜
                             1 ω   ω 2 y ωy    ω 2y ⎟
               F T (x, y) = ⎜                                        (x, y ∈ T),          (1.1)
                            ⎜                       ⎟
                            ⎜1 1   1 −1  −1    −1 ⎟
                                                    ⎟
                            ⎝1 ω 2 ω −x −ω 2 x −ωx ⎠
                            ⎜                       ⎟
~~~

~~~text
                             1 ω ω 2 −y −ωy −ω 2 y
~~~

the matrix displayed in [29, (4.1)]. We call the family of the matrices F T (x, y) the Fourier
family, as [18, Section 1] does; [29, Section 4] calls it the transposed Fourier family and its
transposes F (x, y) the Fourier family. The construction [29, (4.4)], which we read with the
matrix (1.1) (Remark 2.5), takes

~~~text
                        H1 = D1 F T (x1 , y1 ),     H2 = D2 F T (x2 , y2 ),                (1.2)
                                                 ∗
                                                      √
with D1 , D2 diagonal unitary, such that H1 H2 / 6 is complex Hadamard. It is then 2-
~~~

circulant, a 2 × 2 array of circulant 3 × 3 blocks (Theorem 2.4), and every 2-circulant complex
Hadamard matrix is equivalent to one arising in this way [47, Proposition 4.2], after Zauner
[56, Proposition 5.6]. Two triplets are permutationally unitarily equivalent if a unitary map
of C6 carries one onto the other, up to the order of the three bases and the order and phases
of the vectors in each basis. In these terms, Conjecture 1 of Matolcsi, Matszangosz, Varga
and Weiner, which we call the Budapest conjecture, begins as follows.
Conjecture 1.1 ([29, Conjecture 1]). Every triplet of mutually unbiased bases of C6 is
permutationally unitarily equivalent to a triplet obtained by the construction (1.2).

The Budapest conjecture continues with an “in particular” sentence that describes the
triplets of the construction in two cases, a two-parameter family and an isolated triplet.
Matolcsi, Matszangosz, Varga and Weiner observe that the Budapest conjecture implies that
there are no four mutually unbiased bases in C6 , through the theorem of Jaming, Matolcsi,

## PDF page 3

[Typeset page 3](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=3)

~~~text
                 TRIPLETS OF MUTUALLY UNBIASED BASES IN DIMENSION SIX                         3
                                                                   √
Móra, Szöllősi and Weiner that no pair {I, F T (x, y)/ 6} lies in four mutually unbiased
~~~

bases [18, Theorem 1.4]. The four authors’ evidence is numerical: each of 20,000 triplets
found by optimization is, up to numerical tolerance, equivalent to one of the construction

~~~text
                                                                                   F T (1, 1), a
~~~

[29, Empirical observation 4.1]. Earlier work settles special cases. We write F6 = √
row and column permutation of the Fourier matrix (e2πijk/6 )j,k . The pair {I, F6 / 6} lies in
exactly 16 triplets [12, Theorem 2], and the pair formed by the standard basis and Tao’s
matrix S6 [50] lies in none [3, Section 4.1]. McNulty and Weigert showed that every triplet
of product bases is equivalent to one of two [34, Theorem 3] and that no vector is unbiased
to the three bases of such a triplet [34, Theorem 4], [35, Theorem 1]; the two lie in different
cases of the “in particular” sentence (Section 9.2).
Theorem 1.2 (computer-assisted). Every triplet of mutually unbiased bases of C6 is

~~~text
permutationally unitarily equivalent to a triplet
                           (︂                                                 )︂
                                I, √16 D1 F T (x1 , y1 ), √16 D2 F T (x2 , y2 )
~~~

with D1 , D2 diagonal unitary and x1 , y1 , x2 , y2 ∈ T. That is, Conjecture 1.1 holds.

Like every statement marked computer-assisted, Theorem 1.2 assumes the hypotheses of
Appendix A.1.

The proof rests on a reformulation that does not involve the parameters. A clock of a
triplet is a unitary map U of C6 , not a scalar multiple of the identity, with U 3 scalar, that
fixes every vector of one of the three bases up to a phase and maps every vector of each
of the other two bases to a multiple of a vector of the same basis. The name follows Sun,
whose clock of the Fourier pairs [46, (6.1)] is, in other coordinates, the matrix Z below, and
who studies the triplets whose third basis it preserves [46, Section 8].
Theorem 1.3 (the clock criterion). A triplet of mutually unbiased bases of C6 is permu-
tationally unitarily equivalent to a triplet of the construction (1.2) if and only if it has a
clock.
  Theorem 1.3 answers, for triplets, the question of Matszangosz and Szöllősi how to decide
whether a triplet comes from Zauner’s construction [32, Section 1]; at the level of transition
matrices, they characterize the Fourier family and the family of 2-circulant matrices through
entries equal to −1 [32, Theorem 1.1]. The proof of Theorem 1.3 in Section 2 uses no
computer. Every triplet of the construction has the clock

~~~text
                                   Z = diag(1, ω, ω 2 , 1, ω, ω 2 ),
                                         √
a symmetry of every pair {I, F T (x, y)/ 6} [18, Section 4.3], and conversely a clock fixing the
~~~

standard basis forces both transition matrices from it into the form (1.1) up to equivalence.
The clock also explains why the Fourier pairs extend to triplets at all: together with an
antiunitary map J with J 2 = −I that preserves the two bases, it√completes every vector
v unbiased to the standard basis and to the columns of F T (x, y)/ 6 to a third basis, the
six vectors Z a v, Z a Jv (a = 0, 1, 2) (Proposition 2.6; this completion is due to Sun [46,
Theorem 6.1], and we include a short proof). Such a vector v exists for every pair [46,
Corollary 6.2], by a theorem of Idel and Wolf [14, Theorem 2], so every Fourier pair lies in
a triplet, as the searches of [18, Numerical Evidence 1.3] had found. A computer-assisted
argument (Theorem 2.8) shows that every third basis of a Fourier pair is one of these
completions

~~~text
        √     {Z a v, Z a Jv}, except at the twelve points at which the pair is equivalent to
~~~

{I, F6 / 6}. Theorem 1.2 is therefore the statement that every triplet has a clock, and the
rest of the paper proves it.

## PDF page 4

[Typeset page 4](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=4)

~~~text
4                                             MANVIR JASWAL
~~~

By Theorem 1.2, the “in particular” sentence holds as well, up to equivalence (Remark 9.11):
its two cases are exhaustive and exclusive, the class of the exceptional triplet of [29, Section 4]
is an isolated point of the space of classes, and the triplets of the first case are parametrized
up to equivalence, continuously, by Szöllősi’s parameter and include a disc of dimension two
of pairwise inequivalent triplets (Theorem 9.8). For every triplet with a clock, which includes
the triplets of the construction, Proposition 9.12 proves the four authors’ Conjecture 2, on
the Hadamard cubes of the triplets, which they regard as the main conjecture of their paper
[29, Section 4], and the identity [29, (4.9)]; by Theorem 1.2, both hold for every triplet of
mutually unbiased bases of C6 .
No four mutually unbiased bases.
Corollary 1.4. There are no four mutually unbiased bases in C6 .
Proof. Four such bases would contain√a triplet, and by Theorem 1.2 and Lemma 3.1 (d)

~~~text
one of its transition matrices, H = 6 √     U ∗ V for two of its bases U and V , is ∼ = some
  T
F (x, y). With x = e   2πia and y = e 2πib , 6 times the matrix F (a, b) of [18, (3)] is a row
~~~

and column√permutation of F T (x, y) (the proof of the counts after Proposition 2.10), so
H = P1 D1 ( 6 F (a, b))D2 P2 with permutation matrices Pi and diagonal unitary matrices Di .
The unitary map (P1 D1 )−1 U ∗ carries the lines of U onto those of the standard basis and the
lines of V onto those of the columns of F (a, b). As unbiasedness depends only on the lines,
the standard basis, the columns of F (a, b) and the images of the other two bases are four
mutually unbiased bases, contradicting [18, Theorem 1.4], which is computer-assisted. □

As in the work of Cárdenes Wuttig and Tindall [5], described below, Corollary 1.4
reaches√ Zauner’s bound through the triplets; it also gives [29, Conjecture 3], that no pair
{I, S/ 6} with S in Szöllősi’s family X(α) lies in four mutually unbiased bases, and so do
the conclusions of [43, Theorem 1.1], [19, Theorem 1.1] and a second argument of [5], which

~~~text
exclude a fourth basis for every pair of bases at once. By an improvement of √    Delsarte’s
~~~

linear programming bound, Matolcsi and Weiner show that no pair {I, F T (x, y)/ 6} lies in
a complete set of seven mutually unbiased bases [31, Theorem 4.1].
Pairs that lie in a triplet. Let circ(a, b, c) denote the circulant matrix with the rows

~~~text
(a, b, c), (c, a, b) and (b, c, a).
                                                                                          √
Corollary 1.5. Let H be a complex Hadamard matrix of order six. The pair {I, H/ 6}
~~~

lies in a triplet of mutually unbiased bases if and only if permutations of the rows and of the
columns of H and multiplication of its rows and columns by numbers of modulus one carry

~~~text
H to a matrix F T (x, y) or to its transpose F (x, y) for some x, y ∈ T, or to
                               (︄                                                 )︄
                                     circ(1, x̄, xy)      circ(1, x′ , x′ y ′ )
                                                                                             (1.3)
                                   circ(1, x′ , x′ y ′ )∗ − circ(1, x̄, xy)∗
~~~

for some x, y, x′ , y ′ ∈ T with

~~~text
                                    x + y + xy + x′ + y ′ + x′ y ′ = 0.                      (1.4)
~~~

The “if” direction holds without Theorem 1.2.

The matrices (1.3) are those of Szöllősi’s form [47, (1) and (5)] with circulant blocks whose
first entries are 1, and (1.4) is his condition [47, (7)] for them to be complex Hadamard. In
the notation of [36] (Section 9.1), Corollary 1.5 is the conjecture that McNulty and Weigert
base on the numerical evidence of [29] [36, Conjecture 8.1]; with Theorem 9.8 it answers [36,

## PDF page 5

[Typeset page 5](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=5)

~~~text
                 TRIPLETS OF MUTUALLY UNBIASED BASES IN DIMENSION SIX                            5
~~~

~~~text
Problem 10.5] up to√permutational unitary equivalence: for√complex        √ Hadamard matrices
~~~

H1 , H2 with H1∗ H2 / 6 complex Hadamard, the triplet (I, H1 / 6, H2 / 6) is permutationally
unitarily equivalent to the exceptional triplet of [29, Section 4] or to one of√Szöllősi’s triplets
[47, Proposition 4.2 and Theorem 4.3], and the matrices H1 , H2 , H1∗ H2 / 6 that occur are

~~~text
those of Corollary 1.5. With a computed lower bound on the Haagerup set of one of its
                                                                                                (2)
members, Corollary 1.5 implies that the two-dimensional regions of Karlsson’s family K6
~~~

in which Goyeneche found triplets numerically [11, Fig. 1] consist, up to a set of measure
zero, of approximate triplets (Remark 9.3).
The idea

√ of √  the proof. Fix a triplet and make one of its bases standard, so√that it reads

~~~text
{I, H/ 6, B/ 6} with H and B complex Hadamard. Its transition matrices,      √       6 times U ∗ V
for two of its bases U and V written as unitary√ matrices, are H,      H B/ 6 and B ∗ in cyclic
                                                                         ∗
~~~

order, and moving the standard basis to B/ 6 replaces H by B ∗ . Every complex Hadamard
matrix of order six may a priori be a transition matrix, and we use no explicit description of
these matrices, such as the classification of [4], which leaves the joint conditions on transition
matrices sharing a basis [4, Section 6]. Our computation excluding four mutually unbiased
bases [19], which carries out the method of [43], built on the discretization of [18, Section 3]
and [17, Sections 2–4], provides finitely many records, certified balls in phase coordinates
whose members cover every complex Hadamard matrix of order six up to equivalence [19,
Sections 4.2 and 4.3]. We extend its cover to 8,630 records of the common radius 0.016
cycles (Proposition

~~~text
             √       4.1) and run on every record its exhaustive search for third bases of the
~~~

pairs {I, H/ 6}, H a member. On 7,065 records it finds none, so no member of them is a
transition matrix of a triplet; the other 1,565 form the list L+ (Proposition 4.3) and are of
three kinds.
 (a) The 978 records whose centers are close to 2-circulant matrices: the transition B ∗ of a

triplet through such a record is expected near the Fourier family, and certified distances

give a directed graph without cycles (Theorem 5.1) on these and the 48 other records

with centers within 0.05 of the point D of (b).
 (b) Thirty records near the point D of the Fourier family where it meets Szöllősi’s family

X(α) [47], sorted into three tiers: every triplet through a member has a clock, or its

transition B ∗ is close to F6 and so lies in no record of (a) and in none of the same or a

later tier (Theorem 7.3).
 (c) The remaining 557 records, near the Fourier family (Remark 4.4), are closed: every

triplet through a member has a clock (Sections 6 and 8).
A descent lemma (Lemma 3.2), a minimal-counterexample argument on a directed graph
without cycles whose vertices are the 1,008 records of the first two kinds, turns these three
facts into the theorem: as one follows the transition matrices around a triplet, each step
either finds a clock or moves along an edge of this graph, so the descent ends at a clock.

The closures of the third kind rest on a rigidity of the clock (Proposition 6.2): near a
triplet of the Fourier family that has the clock Z and at which the derivative of the triplet
equations is injective on the deformations that break Z (rephasings aside), every triplet
in an explicit neighborhood, its tube (Section 6.2), has the clock Z. On a record of the
third kind, Stage C of the search (Section 4.3) produces candidate sets of six lines for every
third basis of every member, and each candidate is excluded or matched to a branch of lines,
certified by a Krawczyk test [27], that lies in such a tube (Theorem 6.12). At F6 , where the
Fourier family meets the family of its transposes, a certified chart in which both families are
coordinate planes replaces the tube (Section 8.2).

## PDF page 6

[Typeset page 6](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=6)

~~~text
6                                        MANVIR JASWAL
~~~

While this paper was being completed, Cárdenes Wuttig and Tindall [5] posted a different
computer-assisted classification of the triplets, by which every triplet is equivalent to
a member of a two-parameter family or to an isolated triplet; as they state, it proves
Conjecture 1.1. The triplets of their family [5, (31)] have a clock, their symmetry [5, (32)],
and their isolated triplet [5, (30)] is equivalent to the exceptional triplet of [29, Section 4],
as they state [5, p. 1] (Section 9.2); so their classification also determines the triplets of
[36, Problem 10.5] up to permutational unitary equivalence. They also state, from their
classification, that every triplet is strongly unextendible in the sense of [36, Definition 6.4] and
that this resolves [36, Problem 10.3] [5, Section IV.A]. Their proof rests on the connectedness,
which they formalize in Lean, of the space of equivalence classes of complex Hadamard
matrices of order six other than Tao’s; it covers this space by balls in four phase coordinates
and a chart at F6 , and certifies by computer that every triplet has an order-three symmetry,
which up to a permutation of the coordinates is the clock Z. Our proof covers the complex
Hadamard matrices of order six by the records of [19], extended in Proposition 4.1, in the
phase coordinates of [43], without their connectedness theorem; both proofs use the local
tests of [43].
The computation. The computer-assisted steps use Arb’s ball arithmetic [22], exact
arithmetic and, in some steps, binary64 arithmetic. The computations for the exclusions
of Proposition 4.3 and for Propositions 6.13 and 8.10 and Theorem 7.3 are checks: an
independent program decides a finite list that a search proposed, so a wrong proposal can
only make a check fail; Appendix A.2 names the computations that have no independent
check. The proof assumes that the computers and their software worked as specified and that
the deposit [21] holds the programs of the runs and the outputs that the proofs read, together
with three hypotheses on the computed values (Appendix A.1). Appendix C restates the
statements of [19] that we use, and Lemma 6.8 proves what we use of its Stage C; where
[19] uses a statement of [43], it proves it or a replacement, and we use neither the programs
[41] nor the outputs of [43].
Plan of the paper. Section 2 proves the clock criterion and the completion of Fourier
pairs. Section 3 proves the descent lemma, without a computer, for any finite cover by
sets of matrices. Section 4 states the cover and the list, Sections 5, 6, 7 and 8 treat the
three kinds of records (Section 7 uses the tools of Section 6), Section 9 assembles the proof
of Theorem 1.2 and proves Corollary 1.5, and Appendix A describes the computations.
The argument can be followed in Sections 2 and 3, Sections 6.1 and 6.2, the openings of
Sections 5, 7 and 8 and the proof of Theorem 1.2; the rest of Sections 4, 5, 6, 7 and 8 states
the finite checks and proves the lemmas that make them sufficient.

~~~text
                    2. Triplets, clocks and the construction
~~~

This section proves the clock criterion (Theorem 2.4) and the completion of Fourier pairs
(Proposition 2.6), both without a computer. Section 2.4 states what is known about all third
bases of a Fourier pair; of this, the proof of Theorem 1.2 uses only part (b) of Theorem 2.8,
proved by an exact computation, for the records near F6 (Section 8).
2.1. Conventions. A basis of C6 is an orthonormal basis, written as the unitary matrix
whose columns are its vectors. Its lines are its vectors up to a factor of modulus one. A
triplet is an unordered set of three pairwise mutually unbiased√bases. If √one basis of a
triplet is the standard basis, the other two are the columns of H/   √ B/ 6 for complex

~~~text
                                                                √ 6 and
~~~

Hadamard matrices H and B, and we write the triplet {I, H/ 6, B/ 6}. For two complex

## PDF page 7

[Typeset page 7](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=7)

~~~text
                 TRIPLETS OF MUTUALLY UNBIASED BASES IN DIMENSION SIX                            7
                                                        √                                 √
Hadamard matrices H and B, the columns√      of B/ 6 form a third√basis of the pair {I, H/ 6}
~~~

if they are unbiased to the columns of H/ 6, that is, if H ∗ B/ 6 is complex Hadamard as
well. Let H be the set of complex Hadamard matrices of order six.

Throughout, ω = e2πi/3 ,

~~~text
                                   Z = diag(1, ω, ω 2 , 1, ω, ω 2 ),                      (2.1)
         jk                 1 1          T
                         (︁     )︁
F3 = (ω )0≤j,k≤2 , F2 = 1 −1 , and F (x, y) is the matrix (1.1). In blocks,
                                      (︄           )︄
                           T           F3 E F3
                         F (x, y) =             ,             E = diag(1, x, y).             (2.2)
                                       F3 −E F3
~~~

Multiplying row j of F3 by ω j replaces its column k by its column k − 1, so

~~~text
                                  Z F T (x, y) = F T (x, y) (I2 ⊗ S),                        (2.3)
~~~

where S is the permutation matrix with Sek = ek−1 , the cyclic shift k ↦→ k − 1 of {0, 1, 2}.
This identity is [18, Section 4.3], where Z is the matrix U 2 and (2.3) reads U 2 fk = fk+2 for
the columns fk of their matrix F (a, b).
2.2. Clocks. A unitary map U is a symmetry of a set of bases if it maps every vector of
each basis to a multiple of a vector of the same basis. It then permutes the lines of each
basis. A clock of a triplet is a symmetry U of the triplet that is not a scalar multiple of the
identity, has U 3 scalar and fixes every line of one of the three bases. Multiplying a clock by
a scalar of modulus one gives a clock, so a clock may be normalized to U 3 = I.
Lemma 2.1. Let B and C be mutually unbiased bases and U a unitary map that fixes every
line of B and one line of C. Then U is a scalar multiple of the identity.
  If U fixes every line of C as well, the lemma is the injectivity statement of [18, Theorem 4.4].

~~~text
Proof. Write U = b∈B µb bb∗ and U c = νc for the fixed line c. Then µb ⟨b, c⟩ = ⟨U ∗ b, c⟩ =
                    ∑︁
~~~

~~~text
⟨b, U c⟩ = ν⟨b, c⟩, and ⟨b, c⟩ ̸= 0, so µb = ν for every b.                                □
~~~

So a clock with U 3 = I that fixes the lines of one basis permutes the lines of each of the
other two bases without fixed points, in two cycles of length three.
Lemma 2.2. Let U be unitary with U 3 = I, and let C be a basis of C6 whose lines U
permutes in two cycles of length three. Then the vectors of C can be multiplied by scalars of
modulus one so that C = {U a c1 , U a c2 : a = 0, 1, 2}, and each of 1, ω, ω 2 is an eigenvalue of
U of multiplicity two.
Proof. If c is a vector of C in one cycle, the vectors c, U c, U 2 c represent the three lines of
the cycle, and U (U 2 c) = c. On their span U is the cyclic permutation of this orthonormal
triple, with eigenvalues 1, ω, ω 2 . The spans of the two cycles are orthogonal and together

~~~text
make up C6 , so each eigenvalue has multiplicity two.                                          □
~~~

Proposition 2.3. Let H ∈ H, and let U be a unitary map with U 3 = I that fixes every line
of the standard basis and permutes the lines of the columns of H in two cycles of length three.
Then there are a permutation matrix P , diagonal unitary matrices ∆ and ∆′ , a permutation
matrix Q and x, y ∈ T such that

~~~text
                         P H = ∆ F T (x, y) ∆′ Q        and      P U P −1 = Z 2 .
~~~

Moreover P may be chosen as any permutation matrix with P U P −1 = Z 2 .

## PDF page 8

[Typeset page 8](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=8)

~~~text
8                                              MANVIR JASWAL
~~~

Proof. Since U fixes the lines of the standard basis, U = diag(λ0 , . . . , λ5 ) with λ3i = 1. By
Lemma 2.2 applied to the columns of H, each cube root of unity occurs twice among the
λi , and after the columns are permuted and multiplied by scalars of modulus one they
read p, U p, U 2 p, q, U q, U 2 q with p, q ∈ T6 . Row i of H is then (pi , λi pi , λ2i pi , qi , λi qi , λ2i qi ).

~~~text
                 p and U k q are orthogonal for k = 0, 1, 2, that is m ω mk Gm = 0 with
                                                                                    ∑︁
The columns
Gm = λi =ωm pi qi , and the Vandermonde matrix of 1, ω, ω 2 is invertible, so Gm = 0 for each
       ∑︁
~~~

m. If im and i′m are the two indices with λi = ω m , this says that tm := qim /pim = −qi′m /pi′m .
Divide row i by pi , put the rows in the order i0 , i2 , i1 , i′0 , i′2 , i′1 , and multiply the last three
columns by t0 . The result is F T (x, y) with x = t2 /t0 and y = t1 /t0 , and the eigenvalues of
U in the new order of the rows are 1, ω 2 , ω, 1, ω 2 , ω, the diagonal of Z 2 . The orthogonality
relations not used here hold automatically. Any permutation P with P U P −1 = Z 2 orders
the rows as i0 , i2 , i1 , i′0 , i′2 , i′1 for some choice of the labels im , i′m within each eigenvalue,
and the argument holds for every such choice, since exchanging im and i′m replaces tm by

~~~text
−tm .                                                                                                          □
Theorem 2.4 (the clock criterion).
                                                                                               ∗
                                                                                                     √
                                                                        Dr F T (x√
    (a) Let D1 , D2 be diagonal unitary, x1 , y1 , x2 , y2 ∈ T and Hr = √        r , yr ). If H1 H2 /√6
        is complex Hadamard, then Z is a clock of the triplet (I, H1 / 6, H2 / 6), and H1∗ H2 / 6
        is 2-circulant.
~~~

(b) A triplet with a clock is permutationally unitarily equivalent to such a triplet, with the

~~~text
        clock’s fixed basis as the standard basis.
~~~

Hence a triplet is permutationally unitarily equivalent to a triplet of the construction (1.2)
if and only if it has a clock, and Conjecture 1.1 holds if and only if every triplet of mutually
unbiased bases of C6 has a clock.
Proof. (a) Z is diagonal, so it fixes the lines of the standard basis; Z 3 = I and Z is not scalar.

~~~text
Since Z commutes with Dr , (2.3)         √ gives  √ ZHr = Hr (I2 ⊗ S), so Z permutes the columns
~~~

of each Hr . The matrix H1∗ H2 / 6 = 6 H1−1 H2 therefore commutes with I2 ⊗ S, which
says that each of its four 3 × 3 blocks commutes with S, that is, is circulant, as in [47,
Proposition 4.2] and [56, Proposition 5.6].

~~~text
   (b) Let U be a clock fixing the lines√of the √             basis B0 , normalized to U 3 = I. The
             ∗
unitary B0 maps the triplet to {I, H1 / 6, H2 / 6} with H1 , H2 ∈ H, and maps U to
~~~

U ′ = B0∗ U B0 , a symmetry of the new triplet that fixes the lines of the standard basis.
By Lemma 2.1, U ′ permutes the lines of the columns of H1 and of H2 in two cycles of
length three. Fix a permutation matrix P with P U ′ P −1 = Z 2 , possible by Lemma 2.2.
By Proposition 2.3, applied to H1 and to H2 with this P , P Hr = ∆r F T (xr , yr )∆′r Qr for
r = 1, 2. The unitary P fixes the set of lines of the standard basis, and right multiplica-

~~~text
tion by ∆′r Qr only reorders and rephases√the columns. So √                 the triplet is permutationally
unitarily equivalent to (I, ∆1√        F T (x1 , y1 )/ 6, ∆2 F T (x2 , y2 )/ 6), whose transition matrix
~~~

(∆1 F T (x1 , y1 ))∗ ∆2 F T (x2 , y2 )/ 6 is complex Hadamard since the two bases are unbiased.

For the last sentence: a unitary map W carries a clock U of a triplet to the clock W U W −1
of the image, and relabeling bases or their vectors does not change which maps are clocks. □

The matrix U 2 = Z of [18, Section 4.3] is a clock of the triplets of [18, Theorem 2.4] with
t≠ π/4: it maps column k of their F (0, b) to column k + 2 modulo 6, and column k of C(t)
to column k + 2 modulo 3 within each half of the columns. For   √ m = 3 the matrices E1 and  √
E2 of Zauner’s triplets [18, Appendix B] are F T (x1 , y1 )∆1 Q/ 6 and D2 F T (x2 , y2 )∆2 Q/ 6,
with D2 , ∆r diagonal unitary and Q a permutation matrix. So, by Theorem 2.4, the two

## PDF page 9

[Typeset page 9](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=9)

~~~text
                 TRIPLETS OF MUTUALLY UNBIASED BASES IN DIMENSION SIX                            9
~~~

families compared in [18, Remark 2.5] are, up to permutational unitary equivalence, triplets
of the same construction (1.2).
Remark 2.5. The second arXiv version and the journal text of [29] write Fi = Di F (xi , yi )
with “members F (x1 , y1 ) and F (x2 , y2 ) of the Fourier family (4.1)”, but their (4.1) displays
F T (x, y) and the next sentence calls its transpose F (x, y). The first arXiv version calls the
displayed matrix F (x, y) in its construction, numbered (4.3) there, and the factorization of
[47, (24) and Proposition 4.2] uses the same matrix. We therefore read (1.2) with F T .
2.3. The completion of Fourier pairs. For x, y ∈ T and E = diag(1, x, y) define the

~~~text
antiunitary map             (︃ )︃ (︃     )︃
                              p      Er
                          J      =          (p, r ∈ C3 ).                      (2.4)
                              r     −E p
~~~

Then J 2 = −I and JZ = Z −1 J.
Proposition 2.6 (after [46, Theorem 6.1]). Let x, y ∈ T√and let v be a unit vector unbiased

~~~text
to the standard basis and to the columns of F T (x, y)/ 6. Then    √  the six vectors Z a v and
~~~

Z a Jv (a = 0, 1, 2) form a third basis of the pair {I, F T (x, y)/ 6}, and Z is a clock of the
triplet it makes with the pair.

The first assertion is Sun’s prescribed-ray completion [46, Theorem 6.1] for m = 3 and
η = (1, x, y), in the coordinates of (1.1); the clock assertion is not part of Sun’s statement, and
follows from [46, (6.2) and (6.3)]. That v, Zv and Z 2 v are orthonormal is [18, Corollary 4.7].
We include the short proof in these coordinates, since the clock Z and the map J are used
again in Section 6.
Proof. Both Z and J map the lines of the standard basis to lines of the standard basis.
By (2.3) Z permutes the columns of F T (x, y). Write the columns of (2.2) as ck = (gk ; gk )
and c′k = (Egk ; −Egk ), where gk is column k of F3 , so that gk = g−k . Then Jck = c′−k and
Jc′k = −c−k , so J permutes the column lines as well. Unitary and antiunitary maps preserve
|⟨u, w⟩|, so the

~~~text
             √ six vectors are unbiased to both bases. Every     coordinate of v and of Jv has
modulus 1/ 6, so ⟨Z a v, Z b v⟩ and ⟨Z a Jv, Z b Jv⟩ equal 13 2j=0 ω (b−a)j = δab . For v = (p; r),
                                                             ∑︁
~~~

~~~text
                                          2
                                         ∑︂
                     ⟨Z a v, Z b Jv⟩ =         ω (b−a)j pj Ejj rj − rj Ejj pj = 0.
                                                      (︁                   )︁
~~~

~~~text
                                         j=0
~~~

So the six vectors are orthonormal. The basis is invariant under Z, which is therefore a

~~~text
clock of the triplet.                                                                 □
~~~

Remark 2.7. The map J is a quaternionic structure (J 2 = −I) that maps each of the two
bases to itself up to phases, and the third bases of Proposition 2.6, the bases Eη (g) of [46,
(6.2)], which we call Kramers bases, are exactly the orbits of the group generated by Z and J
on the common unbiased lines: the orbit of the line of v consists of the six lines of Z a v and

~~~text
Z a Jv. The name recalls Kramers’ theorem, whose key step is that an antiunitary map  √ with
                                                                              T
square −I, such as J, maps every vector to an orthogonal one. A pair {I, F (x, y)/ 6} has
at most 48 common unbiased lines (Theorem 2.8), hence at most eight Kramers bases.
                                                                     T
2.4. The Fourier
            √                                   √ set of the pairs (F (x, y), B), x, y ∈ T,
                  fiber. The Fourier fiber is the
                                        T
such that B/ 6 is a third basis of {I, F (x, y)/ 6}: the fiber over
                                                                √ the√Fourier family of
~~~

the map (H, B) ↦→ H on the set of (H, B) ∈ H2 for which {I, H/ 6, B/ 6} is a triplet.

## PDF page 10

[Typeset page 10](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=10)

~~~text
10                                        MANVIR JASWAL
~~~

~~~text
Theorem 2.8 (computer-assisted).
                                                                                             √
                                   / {(1, 1), (ω, ω 2 ), (ω 2 , ω)}, the pair {I, F T (x, y)/ 6} has at
~~~

(a) For x, y ∈ T with (x2 , y 2 ) ∈

most 48 common unbiased lines, and every third basis of the pair is a Kramers basis

{Z a v, Z a Jv}; in particular Z is a clock of the triplet it forms with the pair.
 (b) At the twelve

~~~text
                 √ remaining points,    those with x, y ∈ µ6 and xy = ±1, the pair is equivalent
                                    T
     to {I, F6 / 6} with F6 = F (1, 1); it has exactly 48 common unbiased lines and exactly
~~~

16 third bases. At (1, 1), ten of them are invariant under Z, eight of these being Kramers

bases, and the other six are invariant under T3 = I2 ⊗ S, which fixes every column line

of F T (1, 1); at the other eleven points the same holds for the images of Z and T3 under

the equivalence.

~~~text
 (c) Every triplet of mutually unbiased bases √      that contains a√pair mapped by a unitary or
                                     T
     antiunitary map onto {I, F (x, y)/ 6} or {I, F (x, y)/ 6}, for some x, y ∈ T, has a
~~~

clock.

Appendix B proves Theorem 2.8: part (a) by hand and by a computation in ball arithmetic
(Proposition B.7), part (b) by an exact computation, and part (c) from (a), (b) and
Lemma 3.1. The counts of (b) are known: the 48 lines were counted by Björck and Fröberg
and by Haagerup, as unimodular cyclic 6-roots (see [2, Section 6] and [36, Section 7.3 and
Theorem 7.6]), and Grassl found the 48 lines and the 16 bases by computer algebra [12,
Theorem 2]. That there are 48 lines near (1, 1) is [18, Theorem 4.6]; numerically there
are 48 at every sampled parameter, with eight third bases at generic ones [18, Numerical
Evidence 1.3], [3, Section 4.2 and Table 2]. √

Of the triplets containing {I, (e2πijk/6 )j,k / 6} that Bengtsson et al. list [2, Section 6],
the two for which they had no explanation, those whose third basis is equivalent to their
FT (1/6, 0), have Kramers bases as third bases (after the√permutation n ↦→ 3(n mod 2) +
(n mod 3) of Z/6, which carries this pair onto {I, F T (1, 1)/ 6}); as these are invariant under
Z, Lemma 2.1 and Proposition 2.3 show that these bases are equivalent to members of the
Fourier family. For each entry of their list, the deposit [21] records which kind of third basis
of Theorem 2.8 (b) it is.

Two complex Hadamard matrices X and Y are equivalent in the usual sense, written
X ∼ = Y , if Y = P1 D1 XD2 P2 with permutation matrices P1 , P2 and diagonal unitary
matrices D1 , D2 [29, (2.2)], [48, Definition 2.2]; the equivalence ∼ of Section 3.1 also allows
transposition and complex conjugation. If the entries of a matrix M all have modulus ρ > 0,

~~~text
the numbers mij mkl mil mkj /ρ4 form the Haagerup set of M [13]; it does not change under
∼
= or under transposition [48, (11), Lemma 2.5 and the remark after it]. For a triplet whose
~~~

bases, in the order √ (X1 , X2 ,√X3 ), are written

~~~text
                                                √ as unitary matrices, the transition matrices in
~~~

cyclic order are 6X1∗ X2 , 6X2∗ X3 and 6X3∗ X1 . The triplet has property P if, of these
three, one

~~~text
       (︁ isBequivalent     in the usual sense to a complex Hadamard matrix of the form [29,
(4.2)], BA∗ −A
                 )︁
               ∗    with A and B circulant 3 × 3 matrices (equivalently, by Lemma 9.2 (c),
~~~

to a matrix (1.3)√with (1.4)),

~~~text
                             √      another to some F (x, y), and the third to some F T (x′√ , y ′ ).
~~~

Let Tb = (I, F6 / 6, Bb / 6), b = 0, . . . , 15, be the 16 triplets that contain {I, F6 / 6}

~~~text
(Theorem 2.8 (b)), with the bases in this order and   √ numbered   as in the deposit [21]. Their
                                                   ∗
transition matrices in cyclic order are F6 , F6 Bb / 6 and Bb . ∗
~~~

## PDF page 11

[Typeset page 11](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=11)

~~~text
                  TRIPLETS OF MUTUALLY UNBIASED BASES IN DIMENSION SIX                               11
~~~

Proposition 2.9 (computer-assisted).

~~~text
 (a) Exactly two of the triplets Tb , namely T0 and T3 , have all three transition matrices
     ∼
     = F6 . T3 is the complex conjugate of T0 , and T0 and T3 are permutationally unitarily
     equivalent. For both, every entry of√the Hadamard     √       cube of [29, (3.3)] (that is, of [29,
~~~

(4.6)] evaluated with the bases I, F6 / 6, Bb / 6 and multiplied by 63/2 ; its entries have

modulus one) is a 24th root of unity: wjkl = (F6 )jk (F6∗ Bb )kl (Bb )jl satisfies wjkl  24 = 612 .

(b) Each of the other 14 has property P. They form two classes under permutational unitary

~~~text
     equivalence:
                                                         √
       (i) {T1 , T2 }: one transition =   ∼ F6 ; F ∗ Bb / 6 is ∼ = F T (x, y) exactly at the 24 points
                                                  6
           x, y ∈ µ6 , xy =    ̸ ±1, among them (e    iπ/3 , 1) and (ω, ω), and ∼= no F (x, y); Bb∗ is
           ∼
           = F (x, y) exactly at the same 24 points and ∼        = no F (x, y); both are ∼
                                                                         T
                                                                                           = matrices
                                  ∼
           (1.3), neither is = F6 .
~~~

(ii) {T4 , . . . , T15 }: two transitions ∼

~~~text
                                                = F6 ; the third is ∼= a matrix (1.3), its Haagerup
                                               ∼         T
           set has 16 elements, and it is = no F (x, y) and no F (x, y).
~~~

Allowing antiunitary maps merges none of the three classes. Every Tb is permutationally

unitarily equivalent to its complex conjugate.
 (c) F6 is ∼

~~~text
           = no matrix (1.3) with x, y, x′ , y ′ ∈ T satisfying (1.4); hence it is ∼
                                                                                   = no complex
~~~

Hadamard matrix of the form [29, (4.2)]. So T0 and T3 do not have property P.
 (d) Property P and “all three transition matrices ∼  = F6 ” are invariant under permutational

unitary equivalence and under complex conjugation. Hence every triplet of mutually

unbiased bases of C6 one of whose transition matrices is ∼  = F6 either is permutationally

unitarily equivalent to T0 or has property P, and not both. The triplets permutationally

unitarily equivalent to T0 form one class, closed under complex conjugation.
Proof. A program in the deposit [21] checks each statement below about explicit matrices in
exact arithmetic, over the field Q(ζ12 , 121/4 ) of degree 8, which contains the entries of F6
and of the matrices Bb built from the 16 bases of the proof of Theorem 2.8 (b), and over
Q(ζ18 ).

Two tests. The Haagerup set of F6 lies in µ6 , so a matrix whose Haagerup set does

~~~text
not is not ∼      = F6 . The matrix F T (x, y) has first row and first column equal to 1. If
~~~

M = P1 D1 F T (x, y)D2 P2 and (r, c) is the position in M of the entry (0, 0) of F T (x, y), the
matrix Nij = Mij Mrc /(Mic Mrj ) does not depend on D1 and D2 , and it is F T (x, y) with
its rows and columns permuted, row r and column c going to 0. The program tries all 36
positions (r, c) and all 5! orders of the other columns and reads x and y off the rows; so it

~~~text
finds every (x, y) with M ∼     = F T (x, y) and, applied to M T , every (x, y) with M ∼   = F (x, y).
                                                  ′         T                 ′
It checks each match as an identity D1 M D2 = F (x, y), with M a row and column
permutation of M and D1 , D2 diagonal. A match at (1, 1) shows M ∼         = F6 ; the Haagerup set,
or the absence of such a match, shows M ̸∼      = F6 .
~~~

(a) and (b). The two tests give the statements of (a) and (b) on ∼   = F6 , F T (x, y) and F (x, y)
for the three transition matrices of every Tb , and the program computes the Haagerup sets
with 16 elements. The 24 points in (b) are those of Proposition 2.10. Each Tb is invariant
under Z or under T3 (Theorem 2.8 (b)): the four with b ≤ 3 under both, T4 , T8 and
T12 , . . . , T15 under Z only, the other six under T3 only. Z fixes the standard lines and T3 the
column lines of F6 , and each permutes the lines of the other two bases in two cycles of length
three; after the monomial changes of√basis built from these cycles, the transition matrix
between the other two bases, F6∗ Bb / 6 for Z and Bb for T3 , is 2-circulant. The program

## PDF page 12

[Typeset page 12](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=12)

~~~text
12                                            MANVIR JASWAL
~~~

follows the proof of Lemma 9.2 for this matrix and for its adjoint: where the numbers εk
there are ε0 ω nk , it reads off x, y, x′ , y ′ , checks that monomial matrices carry the matrix to

~~~text
(1.3), and checks (1.4). This happens for every clock of T1 , T2 and T4 , . . . , T15 , and        √ for no
clock of T0 and T3 . So each Tb with b =        ̸ 0, 3 has property P: in T1 and T2 , F6∗ Bb / 6 is =      ∼a
                  ∗ ∼
matrix (1.3), Bb = F (e     iπ/3                      T
                                 , 1) and F6 = F (1, 1); in the other twelve, the transition matrix
in cyclic order that the clock makes 2-circulant is ∼           = a matrix (1.3) and the other two are
∼
= 6F  , which  is F T (1, 1) and F (1, 1). For T and T the program computes the 216 numbers
                                                      0       3
~~~

wjkl and checks wjkl  24 = 612 .

The classes. Let G be√the group of unitary maps, modulo scalars, that map the set of
the lines of I and of F6 / 6 onto itself. Lines of different bases are not orthogonal, so an
element of G maps the standard lines onto the standard lines or onto the column lines of
F6 ; one that maps them onto themselves is monomial and maps (1, . . . , 1), a column of F6 ,

~~~text
to a multiple of a column of F√       6 ; the program tests all 6 · 720 such monomial matrices     √       and
finds a group G1 of 72. As F6 / 6 exchanges the two sets of lines, G = G1 ⊔ (F6 / √                  6)G1 has
144 elements. A permutational      √ unitary               √ Φ∗ from Tb to Tb′ maps {I, F6 / 6} onto
                                                   equivalence
                                          ∗  ∼
two bases X, Y of Tb′ with 6X Y = F6 , say 6X Y = P1 D1 F6 D2 P2 . The unitary map
~~~

W = (P1 D1 )−1 X ∗ carries X to the standard lines and Y to the column lines of F6 , hence
Tb′ onto some Tb′′ , and W Φ ∈ G, so b′′ lies in the orbit of b under G. So the classes are the
connected components of the graph on {0, . . . , 15} with the edges {b, gb}, g ∈ G, and {b′ , b′′ }

~~~text
for every pair of bases of Tb′ whose transition matrix is ∼          = F6 . The program computes each
~~~

edge as an explicit map and finds the components {0, 3}, {1, 2} and {4, . . . , 15}. Complex
conjugation maps both sets of lines onto themselves and acts on the 16 bases by 0 ↔ 3,
4 ↔ 8, 6 ↔ 7, 9 ↔ 11, 12 ↔ 13, 14 ↔ 15, fixing 1, 2, 5 and 10; so it joins no two components,
T3 = T0 , and every Tb is permutationally unitarily equivalent to its complex conjugate.

~~~text
    (c). Let S be a matrix (1.3) with x, y, x′ , y ′ ∈ T and S ∼         = F6 ; then the Haagerup set of
~~~

S lies in µ6 . Numbering rows and columns from 0, its elements with (i, j, k, l) = (0, 0, 1, 1)
and (0, 0, 1, 2) are x2 y and xy 2 , and those with (0, 3, 1, 4) and (0, 3, 1, 5) are x′2 y ′ and x′ y ′2 .
So x3 = (x2 y)2 (xy 2 )−1 ∈ µ6 , likewise y 3 , x′3 , y ′3 ∈ µ6 , and x, y, x′ , y ′ ∈ µ18 . The program
runs over all 184 quadruples, in integer exponents modulo 18, keeps the 36 with these four
elements in µ6 that satisfy (1.4) (decided in Q(ζ18 )), and finds by the search above, run

~~~text
in exponents against F6 , that none of them is ∼             = F6 . By Lemma 9.2 (c) every complex
                                                        ∼
Hadamard matrix of the form [29, (4.2)] is = a matrix (1.3) with (1.4).
~~~

(d). By Lemma 3.1 (d), the transition matrices in cyclic order of two permutationally

~~~text
unitarily                                 ∼         other or ∼
(︁ A B )︁ equivalent triplets are = each                       = each other’s adjoints. The adjoint of
  B ∗ −A∗   has  the  same   form,    with  A ∗   for  A; and  F T (x, y)∗ ∼
                                                                           = F (x̄, ȳ), F (x, y)∗ ∼
                                                                                                   = F T (x̄, ȳ)
~~~

and F6∗ ∼ = F6 , since F T (x, y) is F T (x̄, ȳ) with its columns permuted (proof of Lemma B.5).
Complex conjugation of a triplet conjugates its transition matrices, and the conjugate of a

~~~text
matrix of each of these kinds is of the same kind.         √ So both properties are invariant.
    Now let a triplet have a transition matrix 6X ∗ Y = P1 D1 F6 D2 P2 ∼                   = F6 . As above,
~~~

the unitary map W = (P1 D1 )−1 X ∗ carries the triplet onto some Tb . By (a)–(c) and the
invariance, Tb , and hence the triplet, is permutationally unitarily equivalent to T0 or has
property P, and not both. The triplets permutationally unitarily equivalent to T0 form one

~~~text
class, which is closed under complex conjugation since T0 = T3 lies in it.                                    □
~~~

## PDF page 13

[Typeset page 13](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=13)

~~~text
                   TRIPLETS OF MUTUALLY UNBIASED BASES IN DIMENSION SIX                                      13
                                                                                                         √
Proposition 2.10 (computer-assisted). At (x, y) = (eiπ/3 , 1) the pair {I, F T (x, y)/ 6}
~~~

has exactly 42 common unbiased lines and lies in exactly 7 triplets. Its third bases are the
Kramers bases {Z a v, Z a Jv}, which partition the 42 lines, and Z is a clock of each triplet.
The same holds, up to a unitary or antiunitary map, at each of the 24 points x, y ∈ µ6 with
xy ≠ ±1, among them (x, y) = (1, eiπ/3 ), where F T (x, y) has, in another order, the columns
of the matrix D of Section 7, and for the pairs formed by the standard basis and the matrix
F (1/6, 0) of [18, (3)] and of [3, Appendix A.2, (35)] or its transpose.

At the matrix F (1/6, 0) of [18, (3)], Proposition 2.10 gives 42 common unbiased lines and
7 triplets. There the computer-algebra search of Brierley and Weigert reports 48 unbiased
vectors and at most 70 triplets [3, Section 4.2 and Table 2]; Durt, Englert, Bengtsson and
Życzkowski list both numbers from that search [10, Section 5.8 and Table 3], and 70 is given
as the number of third bases at this point in [18, Numerical Evidence 1.3], which credits
Brierley and Weigert in its footnote 2, and in [36, Section 7.3]. Crooks’s numerical recount
at the matrix of [3, Appendix A.2, (35)] finds 42 distinct unbiased vectors, 48 when six
pairs of merging roots are counted twice, and 7 bases [6, Results 3 and 4]. This answers the
conjecture of [18, Section 3] that the number is 48 at every point of the family: it is at most
48 (Theorem 2.8) and equals 42 at the 24 points of Proposition 2.10.
Proof of the counts. At (x, y) = (eiπ/3 , 1) we have (x2 , y 2 ) = (ω, 1), not an F6 -type point
(these are the points excluded in Theorem 2.8 (a); see Appendix B), and η = ( 12 , 12 , − 12 ) in
the notation of Appendix B.1. By Lemma B.1 (d) the number of common unbiased lines is
three times the number of real solutions of Σ( 12 , 12 , − 12 ). This system is solved exactly: its
ideal in Q[C0 , C1 , C2 , S0 , S1 , S2 ] is zero-dimensional of degree 92, with 38 distinct complex
solutions, of which exactly 14 are real: the characteristic polynomial of multiplication by the
linear form of the proof of Theorem 2.8 (b) on the quotient by the radical is squarefree of
degree 38 and has 14 real roots. They are C = 0, S = ±(1, −1, 1), with N0 = N1 = N2 = 32 ,

~~~text
and, with ε, ε′ ∈ {±1},
       √                        √                              √                           √
C = ε 1421 (1, 1, −2), S = ε′ 147 (5, −5, −4);          C = ε 1421 (−1, 2, −1), S = ε′ 147 (−5, −4, −5);
                                     √                           √
                              C = ε 1421 (2, −1, −1), S = ε′ 147 (4, 5, −5),
with N0 = N1 = N2 = 75         . So there are 42 common unbiased lines. An exact computation
                       √ 98
~~~

in the field Q(ζ12 , 7), which contains the ratio vectors of the lines (Appendix B) and in
which the orthogonality of two of the lines is decided, finds exactly 159 orthogonal pairs
among the 861 pairs of lines and exactly seven six-cliques; these are the third bases. By
Proposition 2.6 every Kramers basis is one of them, and by Lemma B.2 the Kramers bases
partition the 42 lines, so there are seven of them, and they are the seven third bases. Each
is invariant under Z, and Z is a clock of each triplet by Proposition 2.6.

~~~text
     The 24 points x, y ∈ µ6 with xy =    ̸ ±1 are the points of π3 Z2 modulo 2πZ2 outside the
~~~

lattice Λ of Appendix B. As Λ has index 3 in π3 Z2 and ( π3 , 0) ∈ / Λ, they form the two classes
( π3 , 0) + Λ and −( π3 , 0) + Λ. The translations by Λ and the map (α, β) ↦→ (−α, −β) lie in W,
so by Lemma B.5 each of the 24 pairs is carried onto the pair at (eiπ/3 , 1) by a unitary or
antiunitary map that preserves lines, orthogonality, third bases and orbits of Z, and clocks
go along by Lemma 3.1 (a). The matrix F (a, b) of [18, (3)] is √16 times the matrix with the

~~~text
                     mod 2 , j, k = 0, . . . , 5, with d = (1, e2πia , e2πib ); since e2πijk/6 = (−1)jk ω −jk ,
~~~

entries e2πijk/6 djk mod 3
the latter is the matrix F √   T (e2πia , e2πib ) with the row and the column 3(j mod 2) + (j mod 3)

moved to position j. So 6 F ( 16 , 0) is a row and column permutation of F T (eiπ/3 , 1). The

## PDF page 14

[Typeset page 14](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=14)

~~~text
14                                       MANVIR JASWAL
~~~

~~~text
matrix F ( 16 , 0) of [3, (35)], built from the Fourier matrix of [3, (15)] without the factor √16 ,
                        √
is the transpose of 6 F ( 16 , 0). By Lemma 3.1 (b) a unitary or antiunitary map carries the
                                                                                         √
pair formed by the standard basis and any of these matrices onto {I, F T (eiπ/3 , 1)/ 6}. □
~~~

~~~text
             3. The reduction to finitely many sets of matrices
~~~

This section reduces Theorem 1.2 to statements about finitely many sets of complex
Hadamard matrices, without a computer. The sets will be the records of Section 4, but
here they are arbitrary: the reduction uses only that they cover H up to equivalence. Its
conclusion is Lemma 3.2, which Section 9 applies.
3.1. Equivalence and transport. Let G be the group of maps of 6 × 6 matrices generated
by the permutations of rows, the permutations of columns, transposition and complex
conjugation. For X, Y ∈ H write X ∼ Y , and call X and Y equivalent, if Y = D1 g(X)D2
for some g ∈ G and diagonal unitary D1 , D2 . This is coarser than the usual equivalence
of complex Hadamard matrices, which allows only permutations and rephasings, and it is
the equivalence of [19, Section 2.2]. A map of C6 is antiunitary if it is the composition of a
unitary map with coordinatewise complex conjugation.
Lemma 3.1.
 (a) A unitary or antiunitary map W carries every triplet T to a triplet W T , and T has a

clock if and only if W T has one.
 (b) If H, H ′ ∈ H and H ′ ∼ H, a unitary √or antiunitary map carries the lines of the

~~~text
     standard basis and √  of the columns of H/ 6 onto the lines of the standard basis√and of
                         ′
     the columns of H / 6, possibly exchanging        the two bases. In particular {I, H/ 6} has
                                             √
     a third basis if and only if {I, H ′ / 6} has one, and every triplet containing the first
~~~

pair is carried to a triplet containing the second.
 (c) For a triplet {U1 , U√2 , U3 } √

~~~text
                                    of bases written√ as ∗unitary matrices,
                                                                          √ the    unitary map U1∗
     carries it to {I, H/ 6, B/ 6} with H = 6 U1 U2 and B = 6 U1 U3 in H.      ∗
~~~

(d) Let a unitary map W carry a triplet with bases X1 , X2 , X3 (unitary matrices) onto a

triplet with bases Y1 , Y2 , Y3 , up to the order of the bases and the order and phases of

~~~text
     the vectors: W Xi = Yσ(i) Pi Di with σ a permutation of {1, 2, 3}, permutation matrices
                                                        √ ∗                      √
     Pi and diagonal unitary matrices Di . Then 6 Yσ(i)           Yσ(j) = Pi Di ( 6 Xi∗ Xj )Dj∗ PjT ∼
                                                                                                    =
     √                                             √
        6 Xi∗ Xj for i ̸= j. Hence each matrix 6 V ∗ V ′ for two different bases V, V ′ of one
                ∼ such a matrix for the other; the transition matrices in cyclic order of the
~~~

triplet is =

~~~text
     second triplet are, in some order, ∼   = those of the first if σ preserves the cyclic order and
     ∼
     = their adjoints otherwise. If W is antiunitary, the same holds with Xi∗ Xj replaced by
~~~

its entrywise conjugate.
Proof. (a) Unitary and antiunitary maps preserve |⟨u, v⟩|, hence orthonormality and un-
biasedness. If U is a clock of W T , then W −1 U W is unitary, it is not scalar, its cube is
W −1 U 3 W , a scalar, and it fixes or permutes lines of the bases of T exactly as U does on
their images.
  (b) It suffices to treat the generators. For H ′ = DP H with D diagonal unitary and P a

~~~text
permutation matrix, the  √ unitary DP maps′ the√ lines of the
                                                           ′
                                                              standard basis onto themselves
~~~

and the columns of H/ 6 onto those of H / 6. For H = HP D the identity serves, since

~~~text
the columns of H ′ are those of H reordered and rephased. For H ′ = H the coordinatewise
                                                                      √
conjugation serves. For H ′ = H T the antiunitary map v ↦→ H ∗ v/ 6 serves: the unitary
~~~

## PDF page 15

[Typeset page 15](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=15)

~~~text
                 TRIPLETS OF MUTUALLY UNBIASED BASES IN DIMENSION SIX                         15
     √                              √
H ∗ / 6 maps the √  columns   of H/   6 to the standard basis and
                                                                √ the standard basis to the
~~~

columns of H ∗ / 6, whose conjugates are the columns of H T / 6. The rest follows√from (a).

(c) U1∗ U1 = I, and U1∗ U2 and U1∗ U3 are unitary with all entries of modulus 1/ 6, since
their bases are unbiased to U1 .

(d) Pi Di is unitary with inverse Di∗ PiT , so Yσ(i) = W Xi Di∗ PiT and Yσ(i)  ∗ Y

~~~text
                                                                                      σ(j) =
        ∗   ∗       ∗  T             ∗      ∗  T
~~~

Pi Di Xi W W Xj Dj Pj = Pi Di (Xi Xj )Dj Pj ; the outer factors are products of permu-

~~~text
tation and diagonal unitary matrices, so the two matrices are ∼        =. The statement is
~~~

symmetric, as W −1 carries the second triplet onto the first. If σ preserves the cyclic order,
(σ(i),√σ(i + 1)) runs√over the cyclic pairs (k, k + 1); otherwise over the pairs (k + 1, k),

~~~text
and 6 Yk∗ Yk+1 = ( 6 Yk+1  ∗ Y )∗ , while ∼ commutes with taking adjoints. For antiunitary
                               k          =
W = W0 ◦ κ (κ coordinatewise conjugation, W0 unitary), W Xi = W0 Xi and the computation
          ∗
gives Xi Xj = Xi∗ Xj .                                                                     □
~~~

3.2. Covers and the descent lemma. A cover is a finite set R of subsets of H, called
records, whose elements are their members, such that every X ∈ H is equivalent to a member
of some record. A matrix X ∈ H lies in a record R if it is equivalent to a member of R;
records may overlap, and X may lie in several. A list   √ for R is a subset L ⊆ R that contains

~~~text
every record with a member H for which {I, H/ 6} has a third basis. √             A triplet
                                                                                        √ passes
through a member√    H   of a record,
                               √      or is a triplet through H,  if it is {I, H/  6, B/  6} for
                                                                                              √ a
third basis B/ 6 of {I, H/ 6}; so no triplet passes through H exactly when {I, H/ 6}
has no third basis.                                    √      √
~~~

The idea of the descent is this.√  A triplet {I, H/ 6, B/√ 6} with H a member of a record
R is carried by the unitary B ∗ / 6 to the triplet {I, B ∗ / 6, B ∗ H/6}, whose first transition
matrix is B ∗ . If B ∗ is known to lie only in records to which R points in a finite directed
graph without cycles, repeating the step must end, since such a graph has no infinite path.
The conditions are universal over the records in which a matrix lies, so overlaps of records
do no harm.
Lemma 3.2 (descent). Let R be a cover, L a list for R, M ⊆ L, and E ⊆ M × M such that
the directed graph (M, E) has no directed cycle (a loop (R, R) counts as a cycle). Suppose

~~~text
that
                                                                            √            √
  (i) for every R ∈ L \√M, every
                               √ member   H  of R and every  third basis B/   6 of {I, H/  6},
      the triplet {I, H/ 6, B/ 6} has a clock, and
                                                                           √             √
 (ii) for every R ∈ M,  √ every√member H of R and every     third basis B/ 6 of {I, H/ 6},
~~~

the triplet {I, H/ 6, B/ 6} has a clock or (R, R′ ) ∈ E for every R′ ∈ M in which B ∗

lies.

~~~text
Then every triplet of mutually unbiased bases of C6 has a clock.
                                                                   √      √
Proof. Every triplet is carried by a unitary map onto some {I, W/ 6, C/ 6} (Lemma    √ 3.1 √(c)),
~~~

and then, since R is a cover, by a unitary or antiunitary map onto a triplet {I, H/ 6, B/ 6}
with H a member of a record R (Lemma 3.1 (b)); as H has a third basis, R ∈ L. Suppose
some triplet has no clock, and call a record bad if a unitary or antiunitary map carries a
triplet without a clock onto a triplet through one of its members. Then some record is bad.
A bad record lies in L, since a triplet passes through one of its members, and so in M by (i)

~~~text
and Lemma 3.1 (a). As (M, E) is finite and has no directed cycle, some bad record    √ R has√no
~~~

edge to a bad record. Let a triplet without a clock be carried onto T = {I, H/ 6, B/ 6}

~~~text
with H a member of R. By Lemma 3.1 (a),√T has no clock, so by √      (ii) (R, R′ ) ∈ E for every
~~~

R′ ∈ M in which B ∗ lies. The unitary B ∗ / 6 carries T to {I, B ∗ / 6, B ∗ H/6}, and, as R is

## PDF page 16

[Typeset page 16](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=16)

~~~text
16                                     MANVIR JASWAL
~~~

a cover, B ∗ ∈ H is equivalent to a member H ′ of some record R′ ,√in which B ∗ therefore lies;
by Lemma 3.1 (b) a unitary or antiunitary map carries {I, B ∗ / 6, B ∗ H/6} onto a triplet
through H ′ . As a composite of unitary and antiunitary maps is unitary or antiunitary, R′ is
bad, hence R′ ∈ M, and (R, R′ ) ∈ E: an edge from R to a bad record, a contradiction. □
3.3. The aligned distance. Theorem 5.1 (a) and Theorem 7.3 say that a matrix lies in no
record of a set. They are certified through a distance on phase matrices that does not see the
equivalences. Phases are measured in cycles: for a real 6 × 6 matrix A, the phase matrix, let
e(A) be the matrix with entries e2πiAjk . Phases written in an exponent eiφ , from Section 6
on, are in radians. Identify real 6 × 6 matrices with R36 , with the Euclidean norm. Let
L ⊂ R36 be the subspace of matrices (aj + bk )j,k and Π the orthogonal projection onto L⊥ ,
the double centering; a matrix in L⊥ , one whose row and column sums vanish, is horizontal
[19, Section 2.2]. Define

~~~text
                                  d(A) = min ∥Π(A − N )∥,
                                         N ∈Z36
                                                                               1 36
~~~

the distance from A to the closed subgroup Z36 + L (a minimum, since Π(Z36 ) ⊆ 36 Z is

~~~text
                                 36
~~~

discrete). The group G acts on R : permutations of rows and columns and transposition
permute entries, and conjugation acts as A ↦→ −A, so that e(gA) = g(e(A)). For phase
matrices A, B and a fixed phase matrix Y , the landmark, put

~~~text
                    dG (A, B) = min d(gA − B),        fY (A) = dG (A, Y ).
                                 g∈G
~~~

So dG (A, B) is the least, over g ∈ G and N ∈ Z36 , of ∥Π(gA − B − N )∥. For one g and N
this norm is an aligned distance in the sense of [43, Lemma 4.15] and [19, Section 2.4], which
write it for matrices dephased at row and column 0, a change by an element of L that Π
removes. We call dG the aligned distance. A phase ball with center P and radius r is the set
of matrices e(P + δ) ∈ H with δ horizontal and ∥δ∥ ≤ r; the records of Section 4 are phase
balls.
Lemma 3.3.
 (a) dG is symmetric, satisfies the triangle inequality, and dG (gA, B) = dG (A, B) for g ∈ G.
 (b) If e(A), e(B) ∈ H and e(A) ∼ e(B), then dG (A, B) = 0.
 (c) If e(A) ∈ H lies in a phase ball with center P and radius r, then dG (A, P ) ≤ r.
 (d) |fY (A) − fY (B)| ≤ dG (A, B) for every landmark Y .
Proof. Each g ∈ G is linear, preserves Z36 , L and the norm, and commutes with Π;
hence d(gA) = d(A), d(−A) = d(A), d(A + N + t) = d(A) for N ∈ Z36 and t ∈ L, and
d(A + B) ≤ d(A) + d(B). (a) d(gA − B) = d(A − g −1 B) = d(g −1 B − A) gives symmetry,
and d(hgA − C) ≤ d(hgA − hB) + d(hB − C) = d(gA − B) + d(hB − C) gives the triangle
inequality, and invariance holds because G is a group. (b) If e(B) = D1 g(e(A))D2 , then
e(B) = e(gA + t) for the matrix t ∈ L of the phases of D1 and D2 , so B = gA + t + N with
N ∈ Z36 , and d(gA − B) = 0. (c) If e(A) ∼ e(P + δ) with δ horizontal and ∥δ∥ ≤ r, then

~~~text
dG (A, P + δ) = 0 by (b), and dG (P + δ, P ) ≤ d(δ) ≤ ∥Πδ∥ = ∥δ∥ ≤ r. (d) follows from
(a).                                                                                   □
   So a matrix X = e(A) does not lie in the phase ball (P, r) as soon as dG (A, P ) > r, or as
~~~

soon as |fY (A) − fY (P )| > r for some landmark Y . The second test needs only the distances
of A and of the centers to a few landmarks, and Section 5 uses both tests, Section 7 the
second.

## PDF page 17

[Typeset page 17](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=17)

~~~text
                 TRIPLETS OF MUTUALLY UNBIASED BASES IN DIMENSION SIX                       17
~~~

~~~text
                       4. Records: the cover and the list
~~~

This section gives the cover of Section 3 explicitly: 8,630 records of one radius (Propo-
sition 4.1), and a list L+ of 1,565 of them outside which no member has a third basis
(Proposition 4.3). The second also provides the graphs that Section 5 uses.
4.1. Records. We use the records of [19, Section 2.4], which follow [43, Definitions 4.1
and 4.14]. A Root certificate consists of a center P ∈ R36 , a matrix T ∈ R36×k , its frame,
whose k columns approximate tangent directions of the set of phase matrices of complex
Hadamard matrices at P , and seven constants. It is certified if the inequalities of [19,
Section 2.4] (Appendix C (U1)) hold, and then every horizontal δ with e(P + δ) ∈ H lies
close to the span of the columns of T , by an explicit quadratic bound in ∥δ∥. A record is a
certified Root certificate with a radius r, and its members are the matrices e(P + δ) ∈ H
with δ horizontal and ∥δ∥ ≤ r, the phase ball of Section 3.3. Apart from the records of the
earlier computation named in the proof of Proposition 4.1 (atlas, mid, fine at radius 0.02
and their finer children), all records in this paper have the radius

~~~text
                          τ = fl(0.016) = 1152921504606847 · 2−56 ,                       (4.1)
~~~

the binary64 number [15] nearest to 0.016, the fine radius of [43, Section 5.6], which exceeds
0.016 by less than 4 · 10−19 . Every statement below holds for all members at this radius.
4.2. The cover.
Proposition 4.1 (computer-assisted). There are 8,630 records of radius τ such that every
complex Hadamard matrix of order six is equivalent to a member of one of them: the 5,934
fine records of [19], followed by 2,696 records made here. Of these records, 8,629 have k = 4,
and one, about Tao’s matrix S6 [50], has k = 0.

We number the records 0, . . . , 8629 in this order. The records of [19] keep their numbers
0, . . . , 5933, and record 5933 is the one with k = 0. The defect of Tadej and Życzkowski,
an upper bound for the dimension of a smooth family of inequivalent complex Hadamard
matrices through a given one, is 4 at F6 and 0 at S6 [49].
Proof. By Appendix C (U7), which follows the proof of [19, Theorem 1.1] and checks it from
the stored files, every complex Hadamard matrix of order six is equivalent to a member
of one of the 46,040 records of the atlas of that computation, and so to a member of one
of its 1,406 mid records, of radius fl(0.07). That computation refined the mid records to
its fine records at radius 0.02, except for one mid record refined at τ , and excluded√ every
fine record, directly or through finer children: for no member H does {I, H/ 6} lie in
four mutually unbiased bases [19, Section 4.2]. To have one radius throughout, we ran the
refinement step of [19, Section 2.6] once more on all 1,406 mid records with children of radius
τ , taking the 5,934 fine records, each with radius τ , as the initial store of children and no
other covering records. The step completed every mid record and made 2,696 new children.
By Appendix C (U6), the solution sets of the children then contain, up to equivalence, those
of the mid records.

An independent check, the program of [19, Section 5] for the refinement step (Stage B
there; its source is in [20], used unchanged), recomputes in Arb ball arithmetic at 128 bits
every relation between a parent and a child, every decision on a box of a parent’s tangent
grid (of half-size 15 for every parent, read from the refinement’s log), every subdivision,
every grid and the order in which children were used, and confirms all of them; the stores
of children that it builds equal those of the run. The Root certificates of the 2,696 new

## PDF page 18

[Typeset page 18](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=18)

~~~text
18                                        MANVIR JASWAL
~~~

records pass the sufficient conditions for certification of [19, Lemma C.23] (Appendix C (U2)),
checked in Arb, each at its stored coordinates or after transposition, which suffices by [19,
Lemma C.24] (Appendix C (U3)). The Root certificates of the mid records and of the 5,934

~~~text
fine records passed the same check in [19, Section 5].                                              □
                                              √
4.3. The list. A third basis of {I, H/ 6} consists of six pairwise   √      orthogonal unit vectors,
~~~

each unbiased to the standard basis and to the columns of H/ 6. Stage C of [19, Section 2.7]
encloses all such vectors, for all members H of a record at once, and records which of them
may be orthogonal. We use it with one six-clique in place of two.

~~~text
   For a record,   √ write every vector   unbiased to the standard basis, up to a factor of modulus
                                   6
one, as e(β)/ 6 with β ∈ R and β0 = 0. Stage C divides the range of (β1 , . . . , β5 ) into bins
~~~

in L layers, of resolutions 12, 24, . . . , M = 12 · 2L−1 bins per phase as in [43, Section 6.3]; it
keeps the bins that pass the necessary tests (SC1)–(SC3) for the record’s members, groups
the kept bins of the last layer into vector balls of radius less than 0.1, and joins two balls by
an edge of the graph O unless a necessary test, (SC4) or (SC5), shows that they contain no
two orthogonal vectors. Two vectors in one ball are never orthogonal. These are the tests
of [19, Appendix A.7], restated in Section 6.4. For each bin that it assigns to a ball, the
program makes the ball’s radius s at least ∥h∥ + XM , as in Lemma 6.8 (c), and it reports
the run unresolved unless every radius is below 0.1 [19, Appendix A.7]. For the members of
a record, Lemma 6.8 (i) proves the statements made here about the tests: (a) and (b) for
the bins, (c) for the balls and (d) for the edges. How the kept bins are grouped into balls is
decided by a parameter, the target radius, which is 0.042 in [43, Section 6.3]. A full step is
a run of Stage C with L layers and target radius 0.042. A core step keeps the bins of the
balls that lie in some six-clique of O, groups them into balls of a smaller target radius, and
rebuilds the edges. Our search runs, on each record, the schedule of three full steps, with
L = 4, 5, 6, followed by two core steps at L = 6 with target radii 0.021 and 0.0105. It stops

~~~text
at the first step whose graph has no six-clique, and six-cliques are searched exhaustively.
                                                               √                           √
Lemma 4.2. Let H be a member of a record and B/ 6 a third basis of {I, H/ 6}, with
~~~

lines x1 , . . . , x6 . After every step of the schedule, each xj lies in a kept bin, the six bins lie
in six distinct balls of that step, and these six balls are pairwise joined by edges of O. In
particular, if the search stops at a step whose graph has no six-clique, no member of the
record has a third basis.
Proof. By induction over the steps. The bin tests  √ are necessary conditions for a bin to
contain a vector unbiased to the columns of H/ 6 for some member H, so each xj lies in
a kept bin. Each kept bin lies in a ball, and two of the xj lie in distinct balls since they
are orthogonal. The edge tests are necessary conditions for two balls to contain orthogonal
vectors, so the six balls are pairwise joined. They then form a six-clique, so a core step keeps

~~~text
their bins, and the argument repeats.                                                         □
~~~

Proposition 4.3 (computer-assisted). Let L+ be the set of 1,565 records listed in the deposit
[21]. No member of a record of Proposition 4.1 outside L+ has a third basis. So L+ is a list
for the cover of Proposition 4.1.
Proof. On each of the 7,065 records outside L+ the schedule stops at a step whose graph has
no six-clique (the deposit gives the number excluded at each step), and Lemma 4.2 applies.
The search uses the binary64 interval arithmetic [39] of the Stage C program of [19]. An
independent check proves each of the 7,065 exclusions again, at the step where the search
stopped, as in the proof of Lemma 4.2, taking the records of Proposition 4.1, with their

## PDF page 19

[Typeset page 19](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=19)

~~~text
                  TRIPLETS OF MUTUALLY UNBIASED BASES IN DIMENSION SIX                          19
~~~

certified constants, as given: it regenerates the bins, derives each discarded bin, each ball
and each missing edge from (SC1)–(SC5) and Lemma 6.8 in Arb ball arithmetic and exact
arithmetic, and decides the clique questions exactly. The code that proposes (Appendix A.2)
chooses only which test, direction and ball to use and which balls a core step keeps, so a

~~~text
wrong proposal can only make the check fail.                                               □
~~~

Remark 4.4. The record about S6 is not in L+ . For the work of Sections 5, 6, 7 and 8, the
records of L+ were sorted in floating point by whether their centers are close to a 2-circulant
matrix or to the Fourier family. The sorting enters the proofs only through the explicit sets
of records it produced, which are deposited and on which every statement is checked. We
say that a record of L+ is of Fourier type if it lies neither in the set K of Section 5 nor in
the set S of Section 7. There are 557 such records (Proposition 9.1).

~~~text
                     5. Records near two-circulant matrices
~~~

This section proves Theorem 5.1, the property of a set K of 978 records of the list L+
that the descent of Section 9 uses. In floating point, these are the records of L+ whose
nearest√triplet√from the construction has its clock fixing the third basis. For such a triplet
{I, H/ 6, B/ 6}, Theorem 2.4 applied at the fixed basis shows that B ∗ is equivalent to a
member F T (x, y) of the Fourier family, while H, the transition between the two bases that
the clock moves, is equivalent to a 2-circulant matrix. So one expects B ∗ to lie far from the
records of K, except near the point D where the families meet. Theorem 5.1 replaces this

~~~text
expectation by a weaker exact statement that suffices, for every member of every record of
K.
   Let K be the 978 records listed in the deposit [21], and T the 48 records of L+ outside K
~~~

whose centers lie, in floating point, within 0.05 of the point D (Section 7) in the distance of
Section 3.3, also listed there. The 1,026 records of K ∪ T are the targets.
Theorem 5.1 (computer-assisted). There are sets N (R) ⊆ K ∪ T for R ∈ K and ranks

~~~text
ρ : K ∪ T → {1, . . . , 5}, equal to 1 exactly on T , listed in the deposit, such that:
                                                                             √          √
 (a) for every R ∈ K, every member H of R and every third basis B/ 6 of {I, H/ 6}, the
~~~

matrix B ∗ lies in no record of (K ∪ T ) \ N (R);
 (b) ρ(R′ ) < ρ(R) for every R ∈ K and every R′ ∈ N (R).
The directed graph with an edge from R to each R′ ∈ N (R) has 231,210 edges.

Sections 5.1, 5.2 and 5.3 give the three ingredients of the proof: Stage C’s graph holds
every third basis, the graph encloses the transition B ∗ , and aligned distances are bounded
in exact arithmetic. Section 5.4 puts them together.

~~~text
5.1. The graph of a record. For v ∈ R6 and s ≥ 0 let
                       {︂          √                                       }︂
          Bvec (v, s) = λ e(v + y)/ 6 : |λ| = 1, y ∈ R6 , j yj = 0, ∥y∥ ≤ s ,
                                                         ∑︁
~~~

where e(v) is the vector with entries e2πivj , as in [19, Appendix A.1]; a line lies in this vector
ball if its unit vectors do. Let R be a record of K. The search of Section 4.3 did not stop
on R, so its last step, the core step of target radius 0.0105, ended with a graph GR that
has a six-clique. The vertices of GR are vector balls Bvec (vβ , sβ ), with binary64 centers vβ
and radii sβ , and its edges are those of O. Let KR be the set of balls of GR that lie in
some six-clique. It is computed from GR by an exhaustive search in integer arithmetic. By
Lemma 4.2, applied to the last step (for the stored GR the conditions of the last three steps
are proved again in the proof of Theorem 5.1, under the hypotheses of Appendix A.1):

## PDF page 20

[Typeset page 20](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=20)

~~~text
20                                          MANVIR JASWAL
                                                      √                          √
Lemma 5.2. √ Let  R  ∈ K,  H  a member    of R and B/   6 a third basis of {I, H/  6}. The six
~~~

lines of B/ 6 lie in six distinct balls of KR that form a six-clique of GR .
  The six-cliques themselves are not listed. They are covered by boxes. A box is a 6-tuple
(P1 , . . . , P6 ) of pairwise disjoint subsets of KR , and it covers the six-cliques that have one
ball in each Pk . A grouping is a partition of KR into groups such that no edge of GR joins two
balls of the same group. Then a six-clique has its six balls in six distinct groups, and these
groups are pairwise joined in the quotient graph, so the boxes formed by the six-cliques of
the quotient graph, in any order of their groups, cover every six-clique of GR . Two operations
keep the covering:
  (i) pruning: remove from a set Pk of a box a ball with no neighbor in some other set Pl ,

and drop a box with an empty set. The removed ball lies in no clique that the box

covers;
 (ii) splitting: replace a box by the two boxes obtained by dividing one of its sets into two

parts. Every clique the box covers is covered by exactly one of the two.
5.2. An enclosure of the transition. Write Π6 for the orthogonal projection of R6 onto
the vectors with vanishing sum.
Lemma 5.3. Let (P1 , . . . , P6 ) be a box of a record R, and let c1 , . . . , c6 ∈ R6 and ρ1 , . . . , ρ6 ≥
0 satisfy

~~~text
                 ρk ≥ ∥Π6 (vβ − ck − nβ )∥ + sβ            for every β ∈ Pk ,
for some nβ ∈ Z6 . Let X0 be the matrix with rows −c1 , . . . , −c6 and σ = ( k ρ2k )1/2 . If the
                                                                                        ∑︁
~~~

k-th column of B spans a line in a ball of Pk , for k = 1, . . . , 6, then every phase matrix A with
e(A) = B ∗ satisfies d(A − X0 ) ≤ σ, and so dG (A, X0 ) ≤ σ. The same bound dG (A, X0 ) ≤ σ

~~~text
holds for every ordering of the columns of B.
                                                                          √
Proof. Let β ∈ Pk be √ the ball of the k-th line. Its unit vector bk / 6, bk the k-th column of
B, is λk e(vβ + yk )/ 6 with |λk | = 1, j yk,j = 0 and ∥yk ∥ ≤ sβ . Put w = vβ − ck − nβ and
                                       ∑︁
~~~

write w = Π6 w + µ1. Since e(nβ ) = 1,

~~~text
          bk = λk e2πiµ e(ck + zk ),       zk = Π6 w + yk ,        ∥zk ∥ ≤ ∥Π6 w∥ + sβ ≤ ρk .
                             T
The k-th row of B ∗ is bk , so A = X0 − z + t + N , where z has rows zk , t ∈ L holds the
~~~

phases of λk e−2πiµ in its rows, and N ∈ Z36 . Hence d(A − X0 ) = d(−z) ≤ ∥z∥ ≤ σ, and
dG (A, X0 ) ≤ d(A − X0 ). Reordering the columns of B permutes the rows of B ∗ , which does

~~~text
not change dG (·, X0 ) by Lemma 3.3 (a).                                                 □
~~~

5.3. Computed aligned distances. For a phase matrix A let A′ be A dephased at row and
column 0, that is A′jk = Ajk − Aj0 − A0k + A00 , and for N ∈ Z36 put cN (A) = ∥Π(A′ − N )∥.
Lemma 5.4. d(A) ≤ cN (A) for every N ∈ Z36 . If d(A) < 1/4, every entry of A′ lies within
2d(A) < 1/2 of an integer, and for the integer matrix N0 of these integers cN0 (A) = d(A).
Proof. Since A′ − A ∈ L, d(A) = d(A′ ) ≤ ∥Π(A′ − N )∥. Let N ∗ attain d(A) and ∆ =
Π(A − N ∗ ) = A − N ∗ − t with t ∈ L, so ∥∆∥ = d(A). Dephasing is linear and vanishes on
L, so ∆′ = A′ − N ∗′ , where the dephased matrix N ∗′ is an integer matrix. For j, k ≥ 1,
|∆′jk | = |∆jk − ∆j0 − ∆0k + ∆00 | ≤ 2(∆2jk + ∆2j0 + ∆20k + ∆200 )1/2 ≤ 2∥∆∥, and ∆′ , A′ , N ∗′
vanish in row and column 0. So every entry of A′ lies within 2d(A) of the corresponding
entry of N0 := N ∗′ , and Π(A′ − N0 ) = Π∆′ = Π∆ = ∆, since ∆′ − ∆ ∈ L and ∆ ∈ L⊥ . □

## PDF page 21

[Typeset page 21](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=21)

~~~text
                 TRIPLETS OF MUTUALLY UNBIASED BASES IN DIMENSION SIX                          21
~~~

We bound dG from both sides in exact arithmetic, for Theorem 7.3 and for the transition
sets of Section 5.4. In this paragraph cN (A) is taken with N a matrix of nearest integers to
the entries of A′ (any choice at ties). Then d(A) ≤ cN (A), and d(A) ≥ min(1/4, cN (A)): if
d(A) < 1/4, Lemma 5.4 shows that N = N0 , so cN (A) = d(A). Moreover |d(A)−d(A+E)| ≤
d(E) ≤ ∥E∥, and ∥gE∥ = ∥E∥ for g ∈ G (proof of Lemma 3.3). For a matrix W vanishing
in row and column 0, with row sums Rj , column sums Ck and total S,

~~~text
                       ∥ΠW ∥2 = ∥W ∥2 − 16         2   1 ∑︁
                                                j Rj − 6
                                                               2   1 2
                                              ∑︁
                                                            k Ck + 36 S .                   (5.1)
~~~

Let X and Y be phase matrices with rational entries of absolute value at most 4, let X̂
and Ŷ be X and Y with their entries rounded to multiples of 2−24 , and let δ ≥ ∥X −
X̂∥ + ∥Y − Ŷ ∥ be rational. A program in the deposit [21] computes, for every g ∈ G, the
integer 36 · 424 cN (g X̂ − Ŷ )2 exactly, by (5.1), in 64-bit integer arithmetic in which every
intermediate value is below 257 in absolute value, and chooses(︁ an integer T ≥ 0. Every

~~~text
g for which this integer is at least T has d(gX − Y ) ≥ min 1/4, (T /(36 · 424 ))1/2 − δ;
                                                                                           )︁
~~~

for every other g the program computes cN (gX − Y )2 in exact rational arithmetic, and
min(1/4, cN (gX − Y )) ≤ d(gX − Y ) ≤ cN (gX − Y ). The least of these lower bounds,
rounded down to a multiple of 2−64 , is a lower bound f − (X, Y ) for dG (X, Y ). If some g has
its integer below T , as for every pair (X, Y ) used here, the least of the cN (gX − Y ) over
these g, rounded up, is an upper bound f + (X, Y ) for dG (X, Y ). With a landmark Y we
write fY± (X) = f ± (X, Y ), bounds for fY (X) = dG (X, Y ).
5.4. Transition sets.
Proposition 5.5. Let (P1 , . . . , P6 ) be a box of a record R with X0 and σ as in Lemma 5.3,
and let R′ be a record with center P ′ and radius r′ . Suppose that for some landmark Y one
of the following holds:
(S1) fY+ (X0 ) + σ < fY− (P ′ ) − r′ ;
(S2) fY− (X0 ) − σ > fY+ (P ′ ) + r′ ;

~~~text
(S3) f − (X0 , P ′ ) > σ + r′ , the lower bound for dG (X0 , P ′ ).
                                                              √     √
Then for every member H of R and every third basis B/ 6 of {I, H/ 6} whose lines lie in
~~~

a six-clique covered by the box, B ∗ does not lie in R′ .
Proof. Let A be a phase matrix of B ∗ . By Lemma 5.3, dG (A, X0 ) ≤ σ. If B ∗ lay in R′ ,
then dG (A, P ′ ) ≤ r′ by Lemma 3.3 (c), so dG (X0 , P ′ ) ≤ σ + r′ and, by Lemma 3.3 (d),
|fY (X0 ) − fY (P ′ )| ≤ σ + r′ for every landmark Y . Each of (S1)–(S3) contradicts one of

~~~text
these inequalities, since f − ≤ f ≤ f + .                                                □
~~~

The transition set N (R) of a record R ∈ K is produced by a branch and bound over boxes.
The run on R is given a list of targets and a sublist F of free targets, which go into N (R)
untested. Free targets save work: a target that stays in the pending sets keeps a box from
being accepted, so the box is split until leaves are declared.
 (1) Compute KR , a grouping (any partition such that no edge joins two balls of a group,

a condition checked exactly), and the initial boxes of the six-cliques of the quotient

graph, and prune.
 (2) For each box, choose binary64 centers ck and integer vectors nβ (any choice is admissible)

and compute ρk and σ in exact rational arithmetic, with square roots rounded up to

multiples of 2−64 . Every box carries a pending set of targets, initially all targets outside

F , and for a box obtained by splitting, the pending set of its parent.

## PDF page 22

[Typeset page 22](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=22)

~~~text
22                                      MANVIR JASWAL
~~~

(3) Remove from the pending set each target R′ for which (S1) or (S2) holds with the one

of 33 fixed landmarks that a floating-point comparison picks for it, or, when few targets

remain, (S3) holds. These tests are comparisons of rational numbers; the runs make

them on binary64 approximations, and the independent check of Theorem 5.1 makes

them exactly.
 (4) A box with an empty pending set is accepted. Otherwise it is split at its set of largest

ρk and both halves are pruned and treated in the same way, or it is declared a leaf ;

leaves are declared by rules on the depth, the number of boxes and the progress of the

pending set.
 (5) N (R) is F together with the pending sets of all leaves.
The landmarks are 33 binary64 phase matrices close to members of the Fourier family, listed
in the deposit; any matrices would do, and the choice affects only how many targets each
test removes.
Proposition 5.6. Let R ∈ K, and let N (R) be produced by a run with a list of targets, and
suppose that every test by which

~~~text
                              √ a target √  was removed holds exactly. For every member H of
R and every third basis B/ 6 of {I, H/ 6}, if B ∗ lies in a target R′ , then R′ ∈ N (R).
                                                                             √
Proof. If R′ is free, R′ ∈ N (R). Otherwise, by Lemma 5.2 the lines of B/ 6 form a six-clique
~~~

Q of GR in KR . Some initial box covers Q, pruning keeps it covered, and a split box has
exactly one half that covers Q. The boxes form a finite tree, so there is a chain of boxes,
each covering Q, from an initial box to an accepted box or a leaf. A target removed from the
pending set of a box of this chain satisfies one of (S1)–(S3) for that box, so by Proposition 5.5
it does not hold B ∗ . Hence R′ is never removed along the chain. So the chain does not end
in an accepted box, and it ends in a leaf whose pending set contains R′ ; thus R′ ∈ N (R). □
Proof of Theorem 5.1. For each record R of K, N (R) is the union of the sets produced by
the branch and bound of Section 5.4 against target lists whose union is K ∪ T ; the lists and
the sets are in the deposit. In each of them the records of T among the targets are free, so
T ⊆ N (R).

An independent check, computing its bounds with the program of Section 5.3, verifies the
tree of the branch and bound on each record of K: its grouping of KR , that its initial boxes
against each list are those of all the six-cliques of the quotient graph, that each split keeps
every clique its box covers in one of its halves, that the radii ρk and σ of each box satisfy
the hypotheses of Lemma 5.3, that every test by which a target was removed holds with
these bounds, and that the pending set of each leaf lies in N (R). It also proves Lemma 5.2
for the stored graph GR . For this it shows that every pair of balls of GR without an edge
fails (SC4) or (SC5) for E = O, except one pair on each of records 5465 and 5883, which
a second test, in ball arithmetic, proves fails (SC5). So the argument of Proposition 5.6
applies to N (R): a target belongs to one of the lists, and against that list every six-clique is
covered by an initial box. This is (a).

In the directed graph of the theorem, on the vertices K ∪ T , the records of T have no
outgoing edges. A program finds that its 1,026 strongly connected components are single
vertices and that it has no loops, so it is acyclic. Hence ρ(R) = 1 for a record without
outgoing edges and ρ(R) = 1 + maxR′ ∈N (R) ρ(R′ ) otherwise defines ρ, and ρ satisfies (b). The
program computes ρ and the counts, and an independent program, by Kahn’s elimination
[23] of vertices without outgoing edges, rebuilds the edges from the listed sets N (R) and
confirms them, the acyclicity, the ranks and the counts; the number of records of each rank

~~~text
is listed in the deposit. Since T ⊆ N (R) for every R ∈ K, ρ equals 1 exactly on T .           □
~~~

## PDF page 23

[Typeset page 23](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=23)

~~~text
                    TRIPLETS OF MUTUALLY UNBIASED BASES IN DIMENSION SIX                          23
~~~

The arithmetic of each step, the programs, and the counts of boxes, leaves and separations
of every run are in the deposit.

~~~text
                                  6. Records of Fourier type
~~~

This section proves a criterion, Theorem 6.12, that closes a record near the Fourier family:
every triplet through a member has the clock Z, up to a relabeling. It rests on a local
rigidity statement at the triplets of the family (Proposition 6.2), on certified continuations
of the common unbiased lines (Section 6.3), and on Stage C of the search run on small cubes
of a record (Section 6.4). Proposition 6.13 applies the criterion to 483 records, four of them
through its analogue Theorem 8.9 near F6 .
6.1. Triplets of the Fourier family in phase coordinates. Index the rows of a 6 × 6
matrix by r = (a, i) ↦→ 3a + i and its columns by c = (h, k) ↦→ 3h + k, with a, h ∈ {0, 1} and

~~~text
i, k ∈ Z/3. For d ∈ T3 let
                                                               (︃           )︃
                                                             F3 ∆F3
     H(d)(a,i),(h,k) = (−1)ah dhi ω ik ,   that is    H(d) =         ,            ∆ = diag(d).
                                                             F3 −∆F3
~~~

Then H(1, x, y) and F T (x, y) have the same columns, in another order (column k of F3
is column −k of F3 ), so they define the same basis. For s = (α, β) ∈ R2 we write
d(s) = (1, eiα , eiβ ). Let

~~~text
                         √ V (d) be the set of lines unbiased to the standard basis and to
~~~

the columns of H(d)/ 6. For a vector v = (p; q), p, q ∈ C3 , put Θv = (−∆q̄; ∆p̄) and
let K(v) be the matrix whose column (0, k) is Z k v and whose column (1, k) is Z k Θv.

~~~text
Since Θv = −Jv for the map J of (2.4)√ with E = ∆, Proposition 2.6               √ shows that for
~~~

v ∈ V (d) with unimodular entries, K(v)/ 6 is a third basis of {I, H(d)/ 6}. The matrix
T3 of Theorem 2.8 (b) satisfies (M T3−1 )r,(h,k) = Mr,(h,k+1) for every 6 × 6 matrix M . From
ω i ω ik = ω i(k+1) ,

~~~text
                         Z H(d) = H(d) T3−1 ,      Z K(v) = K(v) T3−1 .                         (6.1)
                                              √      √
    Fix d and v ∈ V (d), and let T = {I, H/ 6, K/ 6} with H = H(d) and K = K(v). For
~~~

x = (φ, ψ) ∈ R36 × R36 let Hx = H ◦ eiφ and Kx = K ◦ eiψ (entrywise), and let FT (x) ∈ R96

~~~text
have as components the real and imaginary parts of (Hx Hx∗ )rs and √     (Kx Kx∗ )rs√ for r < s, and
     ∗         2               ′
|(Hx Kx )cc′ | − 6 for all c, c . So FT (x) = 0 exactly when {I, Hx / 6, Kx / 6} is a triplet.
~~~

Let Ltriv ⊂ R72 be the space of vectors (ρr + γc , ρr + γc′ ) with ρ, γ, γ ′ ∈ R6 , of dimension 17:
a row phase common to Hx and Kx and column phases of each. It is the triplet analogue of
the trivial directions removed by dephasing in the defect [48, Definition 3.2]. Let S act on
R72 by (Sx)r,(h,k) = xr,(h,k−1) in both halves. By (6.1),

~~~text
                                 Z Hx T3 = HSx ,     Z Kx T3 = KSx ,                           (6.2)
~~~

so FT ◦ S = A ◦ FT , where the orthogonal map A rotates the plane of the equation
(r, s) = ((a, i), (b, j)) by ω i−j and permutes the moduli by (c, c′ ) ↦→ (c + 1, c′ + 1) in the
second index of c = (h, k) and c′ . The fixed space of A is spanned by the planes of the
equations with i = j and by the moduli that are constant on the 12 orbits. Let Π1 be the
orthogonal projection onto its orthogonal complement, of dimension 72, and F1 = Π1 FT . If
Sx = x then FT (x) = AFT (x), so

~~~text
                           F1 (x) = 0    whenever Sx = x.                             (6.3)
         72
Finally R = Ltriv ⊕Z0 ⊕Y1 orthogonally, where Y1 is the space of x with k xr,(h,k) = 0 and
                                                                       ∑︁
∑︁
  r xr,c = 0 for all r, h, c in both halves (dimension 40), and Z0 is the space of x independent
~~~

of k and orthogonal to Ltriv (dimension 15).

## PDF page 24

[Typeset page 24](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=24)

~~~text
24                                            MANVIR JASWAL
~~~

6.2. The tube.
Lemma 6.1. For q ∈ R72 with ∥q∥ ≤ ϱ and unit vectors u, v, w ∈ R72 , ∥D3 FT (q)[u, v, w]∥ ≤
L3 (ϱ), where

~~~text
                         )︁1/2                   √ √                   √       √         √              √
  L3 (ϱ) = 24 + B(ϱ)2
              (︁
                               ,     B(ϱ) = 12 2( 6 + ϱ) + 2( 6 + 12 ϱ)( 6 + ϱ + 3/ 2).
                                           √                                                   φ
Proof. Write H ′ = Hq , K ′ = Kq , N2 = 6+ϱ. Then ∥H ′ ∥2 ≤ ∥H∥2 +∥H√◦(eiq −1)∥F ≤ N2 ,
                                                                                                     √
and likewise for K ′ . For u ∈ R72 let Pu = ∥uφ ∥2 , Qu = ∥uψ ∥2 , pu = Pu , qu = Qu , so
~~~

Pu + Qu = 1.

~~~text
   Hadamard equations. D3 (H ′ H ′∗ )rs [u, v, w] = −i c Hrc        ′ H ′ δ u δ v δ w with δ u = u − u , so
                                                           ∑︁
                                                                       sc c c∑︁c            c ∑︁ (︁rc∑︁ sc
~~~

its modulus is at most (ars ars ars ) , where ars = c (δc )2 . Now r<s aurs = c 6 r u2rc −

~~~text
                             u    v w 1/2            u            u
                                                           ∑︁
~~~

~~~text
( r urc )2 ≤ 6Pu and aurs ≤ 2Pu , so r<s (aurs )3 ≤ 24Pu3 . With the same for K ′ , Hölder’s
 ∑︁        )︁                             ∑︁
~~~

~~~text
inequality with exponents 3, 3, 3 over the 30 pairs, applied to the numbers aurs , avrs , aw            rs and
~~~

their analogues for K ′ , together with P 3 + Q3 ≤ (P + Q)3 = 1, shows that the squares of

~~~text
                                                                 )︁1/3
these components sum to at most u,v,w 24(P 3 + Q3 )
                                              (︁
                                                                       ≤ 24.
                                       ∏︁
                           ′∗    ′
   Moduli. Let L = H K and m = |L| − 6 entrywise. Then D3 m[u, v, w] = 2 Re(L̄ ·
                                                 2
~~~

~~~text
D3 L[u, v, w]) + 2 Re DL[u] · D2 L[v, w], entrywise, the sum over the three ways of singling
                       ∑︁
                                      √      ∑︁ ψ           φ
                                                                     √      √                              √
out one of u, v, w. Here |Lcc′ | ≤ 6 + r |qrc          ′ − qrc | ≤     6 + 12 ϱ,     √ since |Lcc′ (0)| = 6;
~~~

∥DL[u]∥F = ∥ − i(H ′ ◦ uφ )∗ K ′ + iH ′∗ (K ′ ◦ uψ )∥F ≤ N2 (pu + qu ) ≤ 2N2 ; |D2 Lcc′ [v, w]| ≤

~~~text
(pv +qv )(pw +qw ) ≤ 2; and D3 L[u, v, w] is a sum of eight terms ±i(H ′ ◦ s∈Σ sφ )∗ (K ′ ◦ s∈Σ              ψ
                                                                                    ∏︁               ∏︁
                                                                                                         / s )
over the subsets Σ ⊆ {u, v, w},√of Frobenius norm at most       √ (N   √2 − 1)(pu pv pw√+ qu qv q√  w ) + (pu +
                                                   3
qu )(pv +qv )(pw +qw ) ≤ N2 +3/ 2. Hence ∥D m∥ ≤ 2( 6+ 12ϱ)(N2 +3/ 2)+6· 2N2 ·2 =
B(ϱ), and ∥D3 FT ∥2 ≤ 24 + B(ϱ)2 .                                                                           □
~~~

Proposition 6.2. Let σ, M, M ′ > 0 satisfy σ ≤ ∥DF1 (0)y∥, M ≥ ∥D2 F1 (0)[y, y ′ ]∥ and
M ′ ≥ ∥D2 F1 (0)[z, y]∥ for all unit y, y ′ ∈ Y1 and z ∈ Z0 . Let x ∈ R72 with FT (x) = 0, write
x = t + x0 + y1 with t ∈ Ltriv , x0 ∈ Z0 , y1 ∈ Y1 , and put a = ∥x0 ∥, b = ∥y1 ∥, ϱ = (a2 + b2 )1/2 .

~~~text
If
                                                     L3 (ϱ) (︁ 2   2 )︁
                                 σ > M ′a + M 2 b+ 2          a + b3 ,                         (6.4)
                                                          √        √
then y1 = 0, and Z is a clock of the triplet {I, Hx / 6, Kx / 6}.
~~~

Proof. (1) A vector of Ltriv with row phases ρ changes FT by an orthogonal map (it
rotates the plane of the equation (r, s) by ei(ρr −ρs ) , and column phases change nothing), so
FT (x0 + y1 ) = 0. (2) Sx0 = x0 , so F1 (x0 ) = 0 by (6.3). (3) Let pt = x0 + ty1 . Then

~~~text
                                                      ∫︂ 1∫︂ 1
                     F1 (x0 + y1 ) = DF1 (0)y1 +        D2 F1 (λpt )[pt , y1 ] dλ dt.
                                                    0 0
~~~

Write D2 F1 (λpt ) = D2 F1 (0)+(D2 F1 (λpt )−D2 F1 (0)). The first part gives ∥D2 F1 (0)[x0 , y1 ]+
tD2 F1 (0)[y1 , y1 ]∥ ≤ M ′ ab + tM b2 , and the second at most L3 (ϱ)λ∥pt ∥2 b by Lemma 6.1 and
the mean value inequality, since ∥λpt ∥ ≤ ϱ and ∥Π1 ∥ ≤ 1. As ∥pt ∥2 = a2 + t2 b2 , integrating

~~~text
                                                         L3 (ϱ) 2    b2
gives ∥F1 (x0 + y1 ) − DF1 (0)y1 ∥ ≤ b M ′ a + M
                                          (︁                              )︁
                                                   2 b+    2 (a + 3 ) , while ∥DF1 (0)y1 ∥ ≥ σb.
~~~

Since F1 (x0 + y1 ) = 0, (6.4) forces b = 0. (4) Let t0 be the average of t over k and ξ = x0 + t0 ,
so Sξ = ξ and x = ξ + (t − t0 ), where t − t0 consists of column phases only. By (6.2), Z
maps the columns of Hξ and Kξ to columns of the same matrices, and it fixes the lines of I;
column phases do not change lines, so the same holds for Hx and Kx . As Z is not scalar

~~~text
and Z 3 = I, it is a clock.                                                              □
~~~

## PDF page 25

[Typeset page 25](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=25)

~~~text
                     TRIPLETS OF MUTUALLY UNBIASED BASES IN DIMENSION SIX                                         25
~~~

The condition (6.4) involves only the norms a and b, and holds when both are small.
We call the set of vectors x = t + x0 + y1 as in Proposition 6.2, with t ∈ Ltriv arbitrary
and a, b√satisfying  √ (6.4) the tube about T ; by Proposition 6.2, Z is a clock of every triplet
{I, Hx / 6, Kx / 6} with x in the tube.

At a family triplet the constants are computed as follows, in ball arithmetic: the Jacobian
and the 96 Hessians of FT at 0, from enclosures of H and K; orthonormal bases QY
of Y1 and QZ of Z0 ; and interval LDLT factorizations with all pivots positive of G −

~~~text
σ 2 I, M 2 I − QT   Y W QY and          M ′2 I − QT                                              T
                                                       Z W QZ , where G = (Π1 JT QY ) (Π1 JT QY ) for the
Jacobian JT and W = j Aj QY QT
                                  ∑︁
                                                  Y Aj for the Hessians Aj of the components of Π1 FT
~~~

in an orthonormal basis. By the Cauchy–Schwarz inequality, ∥D2 F1 (0)[y, y]∥2 ≤ y T W y
and ∥D2 F1 (0)[z, y]∥2 ≤ z T W z for unit y ∈ Y1 , z ∈ Z0 . The bound for y = y ′ gives it
for all unit y, y ′ ∈ Y1 by polarization: for unit e, the form be = ⟨e, D2 F1 (0)[·, ·]⟩ satisfies

~~~text
4be (y, y ′ ) = be (y + y ′ , y + y ′ ) − be (y − y ′ , y − y ′ ), so |be (y, y ′ )| ≤ M        ′ 2        ′ 2
                                                                                       4 (∥y + y ∥ + ∥y − y ∥ ) = M ;
~~~

take the supremum over e. The family triplets used below are taken at binary64 points s
of the family, with v the unique zero of the unbiasedness equations in a box certified by
Lemma 6.3; the constants depend on s and v. At a family triplet with s = (−0.3, 0.6), for
example, σ = 1.4654, M = 12.736 and M ′ = 20.913 (rounded outward), and (6.4) holds
whenever ϱ < 0.0614.

The rest of the section turns Proposition 6.2 into a criterion for a record, in three steps.
First, every line that can occur in a third basis for a member of the record is enclosed,
by Stage C on small cubes of the record (Section 6.4). Second, on cells of these cubes,
the enclosed lines are continued uniquely over the parameters as certified zeros of the
unbiasedness equations (Sections 6.3 and 6.5). Third, a cell is excluded if no six-tuple of
these lines can be pairwise orthogonal, and decided if the triplet of each such six-tuple is
shown to lie in the tube about a family triplet. Theorem 6.12 is the criterion that combines
the three steps.
6.3. The lines of a matrix. For a complex Hadamard matrix H with columns hc and
θ ∈ R5 let w(θ) = (1, eiθ1 , . . . , eiθ5 ), zc (θ) =√⟨hc , w(θ)⟩ and Rc (θ; H) = |zc (θ)|2 − 6. The line
of w(θ) is unbiased to the columns of H/ 6 if and only if Rc (θ; H) = 0 for c = 0, . . . , 4,

~~~text
since 5c=0 |zc |2 = ∥H ∗ w∥2 = 36. Every line unbiased to the standard basis has such a
      ∑︁
~~~

representative, and θ and θ + 2πm, m ∈ Z5 , give the same line.

The next lemma is the Krawczyk test [27, 40] of interval analysis [39], in Rump’s form
[45, Theorem 13.3], with a parameter.
Lemma 6.3 (parametric Krawczyk test). Let X = xc + [−ϵ, ϵ]n , let G(·, p) be C 1 near X
for p in a set P, let [G] be an interval vector containing G(xc , p) and [J] an interval matrix
containing ∂x G(x, p) for all x ∈ X and p ∈ P, and let Y be a real matrix with

~~~text
                                  −Y [G] + (I − Y [J])[−ϵ, ϵ]n ⊂ (−ϵ, ϵ)n
~~~

in interval arithmetic. Then for every p ∈ P, G(·, p) has exactly one zero x(p) in X, and
∂x G(x(p), p) is invertible. The same holds if Y = Y (p) depends on p and the inclusion holds
for each p with [G] and [J] replaced by enclosures valid for that p.

~~~text
Proof. Row i of the inclusion gives max |(Y [G])i | + ϵ j max |(I − Y [J])ij | < ϵ, so ∥I −
                                                                      ∑︁
~~~

Y A∥∞ < 1 for every real A ∈ [J], and Y and A are invertible. For x ∈ X, G(x, p)−G(xc , p) =
Ã(x − xc ) with Ã ∈ [J] (the mean value theorem, row by row), so κ(x) = x − Y G(x, p) maps
X into X and has a fixed point, a zero of G(·, p). Two zeros x, x′ in X give Ã(x − x′ ) = 0

~~~text
for some Ã ∈ [J], so x = x′ .                                                             □
~~~

## PDF page 26

[Typeset page 26](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=26)

~~~text
26                                         MANVIR JASWAL
~~~

Lemmas 6.4 and 6.6 are arguments of Newton–Kantorovich type with an approximate
inverse Y , as in [45, Section 13] and in the radii polynomials of [7].
Lemma 6.4 (contraction on a ball). Let F be a C 1 map from an open subset of Rn to
Rn , let x0 ∈ Rn and ϵ > 0, let Y be a real n × n matrix, and let b, κ ≥ 0; vector norms
are Euclidean and ∥ · ∥2 is the induced matrix norm. Assume that the closed Euclidean ball
B̄ = B̄(x0 , ϵ) lies in the domain of F , that ∥Y F (x0 )∥ ≤ b, that ∥I − Y DF (x)∥2 ≤ κ for
x ∈ B̄, and that κ < 1 and b + κϵ ≤ ϵ. Then F has exactly one zero in B̄. If moreover
∥I − Y DF (x)∥2 ≤ κ′ < 1 for every x in a closed ball B̄(x0 , ϵ′ ) ⊇ B̄ in the domain of F , this
zero is the only zero of F in B̄(x0 , ϵ′ ).
Proof. Y is invertible, since ∥I − Y DF (x0 )∥2 < 1, so the zeros of F are the fixed points of
T (x) = x−Y F (x). On a closed ball about x0 on which ∥I−Y DF ∥2 ≤ k, the segment between

~~~text
two points x, x′ of the ball lies in it, and T (x)−T (x′ ) = 01 (I −Y DF (x′ +t(x−x′ ))) dt (x−x′ ),
                                                            ∫︁
~~~

so ∥T (x) − T (x′ )∥ ≤ k∥x − x′ ∥. For x ∈ B̄ this gives ∥T (x) − x0 ∥ ≤ ∥T (x) − T (x0 )∥ +
∥Y F (x0 )∥ ≤ κϵ + b ≤ ϵ, so T is a contraction of B̄ into itself and has exactly one fixed
point there. Two zeros x, x′ in B̄(x0 , ϵ′ ) satisfy ∥x − x′ ∥ = ∥T (x) − T (x′ )∥ ≤ κ′ ∥x − x′ ∥, so

~~~text
x = x′ .                                                                                           □
                                         5     3
                                                                      √
Lemma 6.5. For unit x, y, v ∈ R , ∥D R(θ; H)[x, y, v]∥ ≤ 2 6 (3 + maxc |zc (θ)|), where
~~~

R = (Rc )4c=0 .
Proof. Extend vectors of R5 by a zero coordinate 0 and put Ac (x) =

~~~text
                                                                                ∑︁       iθl
                                                                                  l Hlc e xl .   Then
~~~

∂x zc = iAc (x) and ∂y Ac (x) = iAc (x ◦ y), so

~~~text
     D3 Rc [x, y, v] = 2 Re −iAc (y ◦ v)Ac (x) + iAc (y)Ac (x ◦ v)
                          (︁                                         )︁
                                                         (︁                                       )︁
                                                  − 2 Re −iAc (v)Ac (x ◦ y) + iz̄c Ac (x ◦ y ◦ v) .
~~~

Now |Ac (u)| ≤ ∥u∥1 , c |Ac (u)|2 ≤ ∥H ∗ (w ◦ u)∥2 = 6∥u∥2 , ∥y ◦ v∥

~~~text
                                                                   √1 ≤ 1 and ∥x ◦ y ◦ v∥ ≤ 1.
                         ∑︁
~~~

√ each of the first three terms has 2-norm over c at most 2 6, and the last at most

~~~text
So
2 6 maxc |zc |.                                                                            □
~~~

Lemma 6.6. Let θ∗ be a zero of R(·; H), Y a real 5 × 5 matrix, κ ≥ ∥I − Y DR(θ∗ )∥2 with

~~~text
κ < 1, MY ≥ sup∥e∥=1 ∥Y D2 R(θ∗ )[e, e]∥, and ϱ > 0 with
                                                        √        √     √
             1 − κ > M2Y ϱ + ∥Y ∥2 L(ϱ)
                                    6   ϱ2
                                           ,   L(ϱ) = 2   6 (3 +   6 +   5 ϱ).
Then θ∗ is the only zero of R(·; H) with ∥θ − θ∗ ∥ ≤ ϱ.
                                                              1
Proof. Let 0 < ∥e∥ = s ≤ ϱ. Then Y R(θ∗ +e) = Y DR(θ∗ )e+                   2 R(θ ∗ +te)[e, e] dt
                                                                          ∫︁
                                                          √   0 (1−t) Y D √         √
and ∥Y DR(θ      ∗ )e∥ ≥ (1 − κ)s. On the segment, |z | ≤   6 + ∥te∥1 ≤ 6 + 5s, since
             √                                       c
|zc (θ∗ )| = 6; so by Lemma 6.5 ∥Y (D2 R(θ∗ + te) − D2 R(θ∗ ))[e, e]∥ ≤ ∥Y ∥2 L(ϱ)ts3 . With
∫︁ 1                          ∗
                                       (︁        MY          L(ϱ) 2 )︁
  0 (1 − t)t dt = 1/6, ∥Y R(θ + e)∥ ≥ s (1 − κ) − 2 s − ∥Y ∥2 6 s      > 0.                    □
~~~

6.4. Cubes of a record. Let R be a record with center P , Root certificate (T, n0 , ι, C, ω, . . . )
with k = 4 (here ω is a real constant, not the cube root of unity), and radius r, and put
rH = (1 + ω)1/2 r and nR = n0 + ιr + Cr2 . For a member e(P + δ) let η = T T δ, its tangent
coordinate; then ∥η∥ ≤ rH and ∥(I − T T T )δ∥ ≤ nR [19, Lemma C.36] (Appendix C (U5)).
For c ∈ R4 and h > 0 let Q(c, h) = c + [−h, h]4 , and call the members with η ∈ Q(c, h) the
members of the cube Q(c, h). The closed cubes Q((2m + 1)h, h), m ∈ Z4 , that meet the ball
∥η∥ ≤ rH contain every member, and the 16 cubes Q(c ± h/2, h/2) cover Q(c, h). A cube is
described more sharply from a Root certificate of its own. Here Π is the projection of R36
onto the horizontal matrices (Section 3.3).

## PDF page 27

[Typeset page 27](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=27)

~~~text
                   TRIPLETS OF MUTUALLY UNBIASED BASES IN DIMENSION SIX                                                   27
~~~

Lemma 6.7. Let Q(c, h) be a cube of R, and let (Ps , Ts , n0,s , ιs , Cs , ωs , . . . ) be a certified
Root certificate with k = 4; put ns (t) = n0,s + ιs t + Cs t2 , τs = (I − Π)(P − Ps ), c0 =
c − T T Π(Ps − P ), M = T T Ts and g = ∥M T M − I∥, and assume g < 1. Call x > 0

~~~text
admissible if ∥Π(P + δ − Ps )∥ ≤ x for every member δ of the cube. Then:
                        √
 (a) x0 = (1 + ω)1/2 h 4 + nR + ∥P + T c − Ps ∥ is admissible;
~~~

(b) if x is admissible, so is x′ = ((1 + ωs )a2 + ns (x)2 )1/2 , where a = (1 − g)−1/2 (2h + ∥c0 ∥ +

(1 + ω)1/2 ns (x));
 (c) if x is admissible, every member of the cube satisfies P + δ = Ps + δ ′′ + τs , where

δ ′′ is horizontal, e(Ps + δ ′′ ) ∈ H, ∥δ ′′ ∥ ≤ x and δ ′′ = Ts η ′ + ν ′′ with ∥η ′ ∥ ≤ a and

∥ν ′′ ∥ ≤ ns (x).
Proof. Let δ be a member, η = T T δ, ν = (I − T T T )δ, and δ ′′ = Π(P + δ − Ps ). Since δ is
horizontal, P + δ − Ps = δ ′′ + τs with τs a sum of row and column phases, so e(Ps + δ ′′ )
differs from e(P + δ) by diagonal unitary factors and is complex Hadamard. (a) P + δ − Ps =
T (η − c) + ν + (P + T c − Ps ), ∥η − c∥ ≤ 2h and ∥T ∥ ≤ (1 + ω)1/2 [19, Lemma C.32]
(Appendix C (U4)). (b), (c) Let ∥δ ′′ ∥ ≤ x. The Root certificate at Ps gives ν ′′ = (I −Ts TsT )δ ′′
with ∥ν ′′ ∥ ≤ ns (x); with η ′ = TsT δ ′′ , δ ′′ = Ts η ′ + ν ′′ , so T T δ ′′ = M η ′ + T T ν ′′ , while
T T δ ′′ = T T δ + T T Π(P − Ps ) = (η − c) + c0 . By Weyl’s inequality the smallest singular value
of M is at least (1 − g)1/2 , so ∥η ′ ∥ ≤ a, and the second inequality of the Root certificate [19,

~~~text
(A.3)] (Appendix C (U1)) gives ∥δ ′′ ∥2 ≤ (1 + ωs )a2 + ns (x)2 .                                       □
~~~

Starting from x0 and replacing x by min(x, x′ ) a few times gives a small admissible x; we
call Ps with the resulting bounds a sub-root of the cube. Stage C applies to a cube with a
sub-root (Lemma 6.8).
The tests of Stage C. We restate, up to notation and scaling, the bin tests (1)–(3), the edge
tests and the joint test that the Stage C program of [19] makes [19, Appendix A.7]; the
correspondence is listed in the deposit. The data are (P, T, r, rH , n, K): a real 6 × 6 matrix
P , a matrix T ∈ R36×k with k ≥ 0 and numbers r, rH , n, K ≥ 0; when k = 0, R0 = {0}, the
empty vector has norm 0, and T η, Bη and ∥B T y∥ below are 0. A real 6 × 6 matrix δ is a
vector of R36 , with the Euclidean norm ∥δ∥; the row of T with index (j, i) belongs to the
entry (j, i), and δ:,i is column i of δ. For a complex matrix, ∥ · ∥ is the operator norm. We
write 1 = (1, . . . , 1) ∈ R6 . In the tests and in Lemma 6.8 and its proof, X, L and I are
numbers, M is a resolution and s a radius; the identity matrix occurs only in 6I and I − Π,
and a subscript s marks a sub-root’s data. For a center u ∈ R6 put

~~~text
                                 e(uj − Pji )            ∑︂                          |Si |2 − 1
                        qji =        √        ,   Si =           qji ,        ci =              ,
                                       6                     j
                                                                                         4π
                                            (︁     )︁                ∑︂
                                Jij = − Im Si qji ,          Bil =            Jij T(j,i),l ,
                                                                         j
~~~

~~~text
and for y ∈ R6 and X, I ≥ 0 put Gy = maxj |              i yi Si qji |, Ny = (
                                                                                                  2 2 1/2 , S ◦y = (S y )
                                                        ∑︁                              ∑︁
                                                                                             i,j yi Jij )            i i i
and
                           [︂
  E(y; X, I) = nNy + π ∥y∥∞ (KX + r)2 + min{Gy X 2 , K∥S ◦ y∥IX}
                                                                                                                     ]︂
                                                                             + √26 ∥S ◦ y∥Xr + √16 ∥S ◦ y∥∞ r2 .
~~~

## PDF page 28

[Typeset page 28](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=28)

~~~text
 28                                              MANVIR JASWAL
~~~

A bin of resolution M ≥ 1 is the set of β ∈ R6 with β0 = 0 and βj ∈ [bj /M, (bj + 1)/M ]
  for j = 1, . . . , 5, where b ∈ {0, . . . , M − 1}5 ; its midpoint u has u0 = 0, its half side is

~~~text
  ε = 1/(2M ), and we put XM = (29/6)1/2 ε, LM = 5ε and IM = 32 ε. A vector lies in the bin
                    √
  if it is λe(β)/ 6 with |λ| = 1 and β in the bin. With the quantities formed at its midpoint,
  a bin passes the bin tests if
                                                                                     √
(SC1) ∑︁ max{0, 1 − ϑ}2 ≤ |Si |2 ≤ (1 + ϑ)2 for 0 ≤ i ≤ 5, where ϑ = 2π(LM / 6 + r), and
                        2                     2
           i (|Si | − 1) ≤ (2π(KXM + r)) ;
(SC2) for each i, |ci | ≤ ε j>0 |Jij | + r∥Ji,: ∥ + ρ, where, with X = XM , L = LM , I = IM and
                             ∑︁
~~~

~~~text
         Smax = maxi |Si |,
              {︂ [︂                       (︂            2Xr + r2 )︂]︂ [︂(︂ L  )︂2 Smax (X + r)2 ]︂}︂
      ρ = min π (KX + r)2 + Smax KIX +                    √          , π √ +r +        √             ;
                                                            6               6            6
(SC3) |y · c| ≤ ε                T y) | + r ∥B T y∥ + E(y; X , I ) for every y ∈ R6 .
                       j>0 |(J
                      ∑︁
                                     j     H                M M
~~~

For two vector balls (Section 5.1) with centers u, v and radii su , sv put Qj = e(uj − vj ),

~~~text
  Se = j Qj , re = su + sv , let DO ∈ R2×6 have the columns (− Im Qj , Re Qj )T , let DU ∈
        ∑︁
~~~

R1×6 have the entries (Re Se (DO )1j + Im Se (DO )2j )/6, and put qO = (Re Se , Im Se )T /(2π),
  qU = (|Se |2 /6 − 1)/(4π), EO = πre2 , EU = πre2 (1 + |Se |/6), ℓO = 2 and ℓU = 1. The pair

~~~text
  passes the edge tests for orthogonality (E = O) or for unbiasedness (E = U) if
                  √
(SC4) |Se | ≤ 2π 6 re and |Se |2 /(2π) ≤ 6re ∥DU ∥ + EO |Se | (for E = O), respectively ⃓|Se | −
                                                                                         ⃓
       √ ⃓        √
         6⃓ ≤ 2π 6 re and |qU | ≤ re ∥DU ∥ + EU (for E = U);
(SC5) for all y0 , y1 ∈ R6 and ye ∈ RℓE ,
                                            ⃓ ∑︂1 [︂ ⃦                                           ]︂
               ⃓y0 · c0 + y1 · c1 + ye · qE ⃓ ≤     st ⃦(J t )T yt + (−1)t DT ye ⃦ + E ball (yt )
               ⃓                                                                 ⃦
                                                                                 E          t
                                                  t=0
                                                  + rH ⃦(B 0 )T y0 + (B 1 )T y1 ⃦ + EE ∥ye ∥,
                                                         ⃦                       ⃦
~~~

~~~text
        where (v0 , s0 ) = (u, su ), (v1 , s1 ) = (v, sv ), the quantities ct , J t , B t , S t , q t , Gt , N t are
        formed at the center vt , and Etball (y) is E(y; st , ·), formed at vt , with min{Gy X 2 , . . . }
        replaced by Gty s2t .
~~~

Here (SC4) collects the four inequalities of the edge tests, and (SC5) is the joint test. The
 program checks (SC3) and (SC5) in three directions each: for (SC3) y = c and two solutions
 of regularized least-squares problems, for (SC5) three such solutions [19, Section 3.7 and
 Appendix A.7]; any directions would do, since the inequalities that Lemma 6.8 (b) and (d)

~~~text
 give hold for every y, so a failure in one direction excludes the bin or the pair of balls.
                                                                       √
 Lemma 6.8. Let (P, T, r, rH , n, K) be as above with ∥e(P )/ 6∥ ≤ K, and let D be a set
~~~

of real 6 × 6 matrices each of which satisfies ∥δ∥ ≤ r and δ = T η + ν for some η ∈ Rk and

~~~text
 ν ∈ R36 with ∥η∥ ≤ rH and ∥ν∥ ≤ n. For δ ∈ D let V(δ) be the            √ set of unit vectors of C
                                                                                                    6
~~~

~~~text
 unbiased to the standard basis and to the columns of e(P + δ)/ 6. Then:
                                                                         √
  (a) every unit vector unbiased to the standard basis is λe(β)/ 6 with |λ| = 1, β0 = 0 and
~~~

β1 , . . . , β5 ∈ [0, 1); for each M ≥ 1 it lies in the bin bj = ⌊M βj ⌋ of resolution M , and

⌊2M βj ⌋ ∈ {2bj , 2bj + 1};
  (b) if a vector of V(δ), δ ∈ D, lies in a bin, the bin passes (SC1)–(SC3);

~~~text
  (c) if a bin of resolution M with        midpoint u is assigned v ∈ R6 , m ∈ Z6 and s ≥ ∥h∥ + XM ,
                                      1 ∑︁
       where h = u − v − m − 6 j (uj − vj − mj )1, then Bvec (v, s) contains every vector that
~~~

## PDF page 29

[Typeset page 29](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=29)

~~~text
                   TRIPLETS OF MUTUALLY UNBIASED BASES IN DIMENSION SIX                                  29
~~~

lies in the bin; two vectors of one ball Bvec (v, s) with s < 0.1 are neither orthogonal

nor unbiased;
 (d) if f ∈ Bvec (u, su ) and f ′ ∈ Bvec (v, sv ) lie in V(δ) for the same δ ∈ D and are orthogonal,

respectively unbiased, the pair of balls passes (SC4) and (SC5) for E = O, respectively

E = U.
The hypotheses hold, so (a)–(d) apply,
  (i) for the members e(P + δ) of any record, with any number k ≥ 0 of columns, with

its center P , its frame T ∈ R36×k , its radius r and the constants n0 , ι, C, ω, φ of its

Root certificate, where ∥F (P )∥ ≤ φ [19, Sections 2.2 and 2.4], √   with rH = (1 + ω)1/2 r,

n = n0 + ιr + Cr2 (which is nR when k = 4) and K = (1 + 2π 2 φ/6)1/2 , and D the

set of horizontal δ with ∥δ∥ ≤ r and e(P + δ) ∈ H;
 (ii) for the members of a cube of the record R of this subsection (k = 4) with a sub-root as

in Lemma 6.7, written e(Ps + δ ′ ) with δ ′ = P + δ − Ps , with the center Ps , the frame Ts ,

rH = a, n = ns (x) + ∥τs ∥, r = (x2 + ∥τs ∥2 )1/2 and K = (1 + ∥e(Ps )e(Ps )∗ − 6I∥F /6)1/2 ,

where x is the admissible number and a the bound of Lemma 6.7, and D the set of

these δ ′ .
  Nothing in (a)–(d) uses that δ is horizontal, that e(P + δ) is complex Hadamard, that
η = T T δ, or that ν is orthogonal to the columns of T .

~~~text
Proof. Elementary bounds. For real t, |e(t) − 1| = 2| sin πt| ≤ 2π|t|, and R2 (t) = e(t) −
                                                              ∫︁ |t|
1 − 2πit = 0t 2πi (e(σ) − 1) dσ satisfies |R2 (t)| ≤ 0 4π 2 σ dσ = 2π 2 t2 . Fix a center u, a
                ∫︁
~~~

~~~text
vector x ∈ R6 and a real 6 × 6 matrix δ, and put Si′ = j qji e(xj − δji ) and ∆i = Si′ − Si .
                                                                       ∑︁
                                                                                                    √
Let Q be the linear map of C6 with (Qw)i = j qji wj . Then Q = e(P )∗ diag(e(u))/ 6, so
                                                       ∑︁
                   √                            √                                                       √
∥Q∥ = ∥e(P )/ √6∥ ≤ K, and |qji | = 1/ 6. The inner product            √   of column    i of
                                                                                          √  e(P +  δ)/    6
                           1 ∑︁                                      ′
with e(u + x)/ 6 is 6 j e(uj + xj − Pji − δji ) = Si / 6, so λe(u + x)/ 6 (|λ| = 1) is
~~~

unbiased to this column if and only if |Si′ | = 1. Each row of J sums to − Im(Si Si ) = 0.

(a) and √ the vectors of a√ bin. A unit vector f unbiased to the standard basis has
|fj | = 1/ 6, so fj = e(φj )/ 6; take λ = e(φ0 ) and βj ∈ [0, 1) congruent to φj − φ0 modulo
1. Then M βj ∈ [bj , bj + 1) with 0 ≤ bj ≤ M − 1, and 2M βj ∈ [2bj , 2bj + 2). If β lies in

~~~text
a bin with midpoint u, write β = u + d, so d0 = 0 and |dj | ≤ ε, and x = d − 16 ( j dj )1;
                                                                                                 ∑︁
~~~

~~~text
then e(β) = e( 16 j dj ) e(u + x), j xj = 0, and ∥x∥ ≤ XM , ∥x∥1 ≤ LM , ∥x∥∞ ≤ IM .
                      ∑︁                    ∑︁
~~~

~~~text
Indeed, ∥x∥2 = ∥d∥2 − ( j dj )2 /6 and ∥x∥1 are convex in each of d1 , . . . , d5 , so on the box
                             ∑︁
~~~

~~~text
their maxima are attained at vertices, |dj | = ε for j > 0. At a vertex j dj is an odd
                                                                                         ∑︁
~~~

multiple of ε, so ∥x∥2 ≤ 5ε2 − ε2 /6; if p coordinates equal ε and 5 − p equal −ε, then

~~~text
∥x∥1 = |µ| + p|ε − µ| + (5 − p)|ε + µ| with µ = (2p − 5)ε/6, which is 10           6 ε, 4ε, 5ε, 5ε, 4ε, 10
                                                                                                        6 ε
~~~

for p = 0, . . . , 5. Finally |xj | = | 6 dj − 6 l̸=0,j dl | ≤ 6 ε for j > 0, and |x0 | = 6 | j dj | ≤ 56 ε.

~~~text
                                        5      1                 9                         1
                                                 ∑︁                                           ∑︁
~~~

~~~text
   Bin test (SC1). Let ∥x∥ ≤ X, ∥x∥1 ≤ L and ∥δ∥ ≤ r. Then ∆i = j qji (e(xj ) − 1) +
                                                                                    ∑︁
~~~

~~~text
   j qji e(xj )(e(−δji ) − 1). The first sums are the entries of Q(e(x) − 1), a vector √
∑︁
                                                                                                  of norm
at most K · 2π∥x∥ ≤ 2πKX, and each has modulus at most √16 j 2π|xj | ≤ 2πL/ 6. The
                                                                            ∑︁
~~~

~~~text
                               2π
                                             j |δji | ≤ 2π∥δ:,i ∥, and these numbers form a vector of
                                           ∑︁
second sum has modulus at most √ 6
norm at most 2π∥δ∥ ≤ 2πr. So
                                                                  √
                       ∥S ′ − S∥ ≤ 2π(KX + r),       |∆i | ≤ 2π(L/ 6 + r).                 (6.5)
                                                      √                        ′
If a vector
     ⃓      of⃓ V(δ) lies in the bin, it is λe(u + x)/ 6 with x as above, so |Si | = 1 for all i,
and |Si | − 1⃓ ≤ |∆i | gives (SC1) by (6.5) with X = XM , L = LM .
     ⃓
~~~

## PDF page 30

[Typeset page 30](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=30)

~~~text
30                                                MANVIR JASWAL
~~~

~~~text
  An identity. Suppose |Si′ | = 1 and put wj = xj − δji . Then ∆i = j qji (2πiwj + R2 (wj ))
                                                                                        ∑︁
~~~

and Re(Si 2πiqji wj ) = 2πJij wj ; expanding 1 = |Si + ∆i |2 and dividing by 4π gives

~~~text
                                                       1   (︂ ∑︂             )︂ |∆ |2
                     ∑︂              ∑︂                                           i
              ci +        Jij xj −        Jij δji +      Re Si   qji R2 (wj ) +       = 0.                    (6.6)
                     j                j
                                                      2π       j
                                                                                 4π
~~~

Since e(xj − δji ) = e(xj )e(−δji ), R2 (wj ) = R2 (xj ) + R2 (−δji ) + (e(xj ) − 1)(e(−δji ) − 1).

~~~text
   Bin test (SC2). Let x come from a vector of V(δ) ∑︁        in the bin, ∑︁as above, so ∥x∥ ≤ X,
~~~

∥x∥1 ≤ L and ∥x∥∞ ≤ I. As the row Ji,: sums to 0, j Jij xj = j>0 Jij dj , of modulus

~~~text
at most ε j>0 |Jij |, and | j Jij δji | ≤ ∥Ji,: ∥ ∥δ:,i ∥ ≤ r∥Ji,: ∥. By (6.6) it remains to bound
            ∑︁                 ∑︁
~~~

~~~text
ρi = |Si | | j qji R2 (wj )|/(2π) + |∆i |2 /(4π) by both numbers of which ρ is the minimum.
            ∑︁
                                                                                          2 ∑︁
First, |∆i | ≤ ∥S ′ − S∥ ≤ 2π(KX + r), and | j qji R2 (wj )| ≤ ∥Q(R2 (xj ))j ∥ + 2π               2
                                                  ∑︁
                                                                                               j δji +
                                                                                        √
                                                                                         6
4π 2 ∑︁                         2π  2
                       2        √ (r 2 + 2Xr), using ∥Q(R2 (xj ))j ∥ ≤ K∥(R2 (xj ))j ∥ ≤
       j |xj δji | ≤ 2π KIX +
√
  6                                6
K 2π 2 ( j x4j )1/2 ≤ 2π 2 K∥x∥∞ ∥x∥,
                                        ∑︁ 2
                                                  r2 and j |xj δji | ≤ ∥x∥ ∥δ:,i ∥ ≤ Xr; so
                                          j δji ≤ √
         ∑︁                                                 ∑︁
                                                                           √
ρi ≤ π(KX + r)2 + πSmax (KIX + (2Xr + r2 )/ 6). Second, |∆i | ≤ 2π(L/ 6 + r) by (6.5),
                           2               2                     √                      √
~~~

and | j qji R2 (wj )| ≤ 2π

~~~text
                         √ ∥x−δ:,i ∥2 ≤ 2π
                                         √ (X +r)2 ; so ρi ≤ π(L/ 6+r)2 +πSmax (X +r)2 / 6.
      ∑︁
                          6               6                                        √
                         ∈ D, δ = T η + ν ∑︁
  Bin test (SC3). Let δ ∑︁                    in the hypothesis, and let λe(u + x)/
                                           as ∑︁                                    6 ∈ V(δ)
with ∥x∥ ≤ X. Since j Jij (T η)ji = l j Jij T(j,i),l ηl = (Bη)i , we have j Jij δji =
                                                                                 ∑︁
       ∑︁
(Bη)i + j Jij νji ; multiplying (6.6) by yi and summing over i,
                                                       1 ∑︂      (︂ ∑︂             )︂ ∑︂ |∆ |2
                                ∑︂                                                           i
       y · (c + Jx − Bη) =            yi Jij νji −          yi Re Si   qji R2 (wj ) −    yi    .
                                i,j
                                                      2π i           j                 i
                                                                                            4π
~~~

The first sum has modulus at most Ny ∥ν∥ ≤ nNy (Cauchy–Schwarz), and the last at most
∥y∥∞ ∥S ′ − S∥2 /(4π) ≤ π∥y∥∞ (KX + r)2 by (6.5). Split R2 (wj ) as above. The part with

~~~text
             1                                                     1
                                                                      Gy j 2π 2 x2j ≤ πGy X 2 ; it is
                 ∑︁ ∑︁                                                     ∑︁
R2 (xj ) is 2π Re j ( i yi Si qji )R2 (xj ), of modulus at most 2π
      1                                                      1
                                                               ∥S ◦ y∥ K 2π 2 ∥x∥∞ ∥x∥ ≤ πK∥S ◦
            ∑︁
also 2π  Re i yi Si (Q(R2 (xj ))j )i , of modulus at most 2π
                                                                             2
y∥IX if ∥x∥∞ ≤ I. The part with R2 (−δji ) is at most 2π   1              2π        2 √π           2
                                                                i |yi Si | 6 ∥δ:,i ∥ ≤ 6 ∥S ◦y∥∞ r ,
                                                              ∑︁
                                                                          √
                                1                           4π 2 ∑︁              2π                         2π
                                               i |yi Si |          j |xj δji | ≤     X i |yi Si | ∥δ:,i ∥ ≤ √   ∥S ◦
                                             ∑︁                                       ∑︁
and the product part at most 2π                             √
                                                              6
                                                                                 √
                                                                                   6                          6
~~~

y∥Xr. Hence, for every y ∈ R6 ,

~~~text
|y · (c + Jx − Bη)| ≤ E(y; X, I)          if ∥x∥∞ ≤ I,             |y · (c + Jx − Bη)| ≤ E (1) (y; X)
                                                                                             always,
                                                                                                (6.7)
~~~

where E (1) (y; X) is E(y; X, ·) with min{Gy X 2 , . . . } replaced by Gy X 2 . For a vector in a

~~~text
bin, x is as in (a), so j (J T y)j = 0 gives y · Jx = j>0 (J T y)j dj , of modulus at most
                          ∑︁                                 ∑︁
~~~

~~~text
ε j>0 |(J T y)j |, and |y · Bη| ≤ ∥B T y∥ ∥η∥ ≤ rH ∥B T y∥; with (6.7) for X = XM , I = IM this
  ∑︁
~~~

is (SC3).

~~~text
   (c). Let β = u + d lie in the bin and x be as in (a), and put µ = 16 j (uj + dj − vj − mj ).
                                                                           ∑︁
                                                  √                            √
Then u + d = v + m + (h + x) + µ1, so λe(β)/ 6 = λe(µ) e(v + h + x)/√6, and h + x has            √
coordinate sum 0 and norm at most ∥h∥+XM ≤ ∑︁      s. Two vectors λe(v +x)/ 6, λ′ e(v +x′ )/ 6
of Bvec (v, s) have an inner product of modulus | j e(zj )|/6 with z = x − x′ , ∥z∥ ≤ 2s < 0.2,
                                           √                    √                                √
and | j e(zj )| ≥ 6 − 2π∥z∥1 ≥ 6 − 2π 6 ∥z∥ > 6 − 0.4π 6 > 6 − 0.4 · 22            · 52 = 20
      ∑︁
                                                                                              > 6;
                                                                              √  7         7
orthogonality would need j e(zj ) = 0 and unbiasedness | j e(zj )| = 6.
                             ∑︁                                  ∑︁
                                           √                          √
   (d), test (SC4). Write f = λe(u+x)/ 6 and f ′ = λ′ e(v +x′ )/ 6 with j xj = j x′j = 0,
                                                                               ∑︁        ∑︁
~~~

∥x∥ ≤ su , ∥x′ ∥ ≤ sv , and put z = x−x′ , so ∥z∥ ≤ re . Their

~~~text
                                                            √    inner product has modulus |Se′ |/6
with Se′ = j Qj e(zj ), and |Se′ − Se | ≤ 2π∥z∥1 ≤ 2π 6 re . Orthogonality means Se′ = 0,
             ∑︁
~~~

## PDF page 31

[Typeset page 31](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=31)

~~~text
                   TRIPLETS OF MUTUALLY UNBIASED BASES IN DIMENSION SIX                               31
                        √                                    √                         √ ⃓     √
which gives |Se | ≤ 2π 6 re ; unbiasedness means |Se′ | =
                                                                                ⃓
                                                                 6, which gives ⃓|Se |− 6⃓ ≤ 2π 6 re .
Put Re = j Qj R2 (zj ), so Se′ = Se + 2πi j Qj zj + Re and |Re | ≤ 2π 2 ∥z∥2 ≤ 2π 2 re2 . In
           ∑︁                                    ∑︁
~~~

R2 = C the number iQj zj is (DO ):,j zj . If Se′ = 0, dividing by 2π gives qO +DO z = −Re /(2π),

~~~text
so
                                   ∥qO + DO z∥ ≤ πre2 = EO ;                                  (6.8)
                                                                                 2
taking the inner product with (Re Se , Im Se ), which maps qO to |Se | /(2π) and DO z to
~~~

6DU z, gives |Se |2 /(2π) ≤ 6|DU z| + πre2 |Se | ≤ 6re ∥DU ∥ + EO |Se |. If |Se′ |2 = 6, then

~~~text
                             |S ′ |2 /6 − 1          Re Se (Se′ − Se )   |S ′ − Se |2
                                                    (︁             )︁
                         0= e               = qU +                     + e            ,
                                    4π                     12π               24π
and Re(Se 2πi j Qj zj )/(12π) = DU z, since − Im(Se Qj ) = − Re Se Im Qj + Im Se Re Qj =
                    ∑︁
                                                                                        √
6(DU )j . The other terms are at most |Se ||Re |/(12π) ≤ π|Se |re2 /6 and (2π 6 re )2 /(24π) =
~~~

πre2 , so

~~~text
                                               |qU + DU z| ≤ EU ,                                  (6.9)
~~~

and |qU | ≤ |DU z| + EU ≤ re ∥DU ∥ + EU .

(d), test (SC5). Take δ = T η + ν as in the hypothesis, one decomposition for both vectors,
and write x0 = x, x1 = x′ . By (6.7) at the center vt , with X = st , |yt · (ct + J t xt − B t η)| ≤
Etball (yt ) for t = 0, 1, and by (6.8), (6.9) |ye · (qE + DE (x0 − x1 ))| ≤ EE ∥ye ∥. The sum of the
three quantities inside the absolute values is y0 · c0 + y1 · c1 + ye · qE + ((J 0 )T y0 + DETy ) · x +

~~~text
                                                                                                e    0
~~~

((J 1 )T y1 − DE  T y ) · x − ((B 0 )T y + (B 1 )T y ) · η, and ∥x ∥ ≤ s , ∥η∥ ≤ r ; this gives (SC5).

~~~text
                     e     1              0          1             t     t            H
~~~

The two cases. (i) For a member, δ is horizontal, ∥δ∥ ≤ r and e(P + δ) ∈ H, which is the

~~~text
condition F (P + δ) = 0 of √         [19, Section 2.2], so η = T T δ and ν = δ − T η satisfy ∥η∥ ≤ rH
~~~

and ∥ν∥ ≤ n, and ∥e(P )/ 6∥ ≤ K [19, Lemma C.36 (i), (ii)]. (ii) By Lemma 6.7 (c),
P + δ = Ps + δ ′ with δ ′ = δ ′′ + τs , so e(P + δ) = e(Ps + δ ′ ) is the same matrix, with the
same unbiased vectors, and δ ′ = Ts η ′ + (ν ′′ + τs ) with ∥η ′ ∥ ≤ a and ∥ν ′′ + τs ∥ ≤ ns (x) + ∥τs ∥.
As δ ′′ is horizontal and τs = (I − Π)(P − Ps ) lies in the orthogonal complement of the
horizontal space (Section 3.3), ∥δ ′ ∥2 = ∥δ ′′ ∥2 + ∥τs ∥2 ≤ x2 + ∥τs ∥2 . Finally, for a unit√  vector
w, ∥e(Ps )∗√w∥2 = 6 + w∗ (e(Ps )e(Ps )∗ − 6I)w ≤ 6 + ∥e(Ps )e(Ps )∗ − 6I∥F , so ∥e(Ps )/ 6∥ =

~~~text
∥e(Ps )∗ ∥/ 6 ≤ K.                                                                                    □
~~~

A cube cover of R to level L consists of the following. Stage C is first run on R with
the schedule of Section 4.3. If it ends with no six-clique, no member has a third basis
(Lemma 4.2). Otherwise the cubes of level 1 are the cubes Q((2m + 1)h1 , h1 ), h1 = 2−8 , that
meet the ball ∥η∥ ≤ rH . On each cube, with a sub-root, the bins kept at the last step of
the run on R are tested again with the data of the sub-root, as in Lemma 6.8, grouped into
balls with target radius 0.042, and joined by edges; a cube whose graph has no six-clique is
excluded. A cube of level ℓ < L that is not excluded is split into those of its 16 half-cubes of
level ℓ + 1 that meet the ball, which start from its own kept bins; a cube of level L that is
not excluded is a candidate, and its kept bins are grouped into components, the connected
components of the relation “the bins touch”, each with the smallest box of phase vectors
containing its bins.

## PDF page 32

[Typeset page 32](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=32)

~~~text
32                                        MANVIR JASWAL
~~~

Lemma 6.9. Let a cube cover of R to level L be given. Every member of R lies in a cube
excluded at some level or in a candidate cube. Members of excluded cubes have no third  √
basis, and for√a member H of a candidate cube, every line of every third basis of {I, H/ 6},
written e(u)/ 6 with u0 = 0, has u in the box of a component modulo Z5 .
Proof. The cubes of each level cover the members of their parents, so by induction every
member lies in a cube of every level until one is excluded. By Lemma 4.2 the bins kept at
the last step on R contain every line of every third basis of every member. By Lemma 6.8,
the argument of Lemma 4.2 applies on a cube with its sub-root: the retested bins containing
these lines are kept, they lie in distinct balls pairwise joined, so an excluded cube has
no member with a third basis, and the bins handed to the half-cubes, and finally to the

~~~text
components, still contain the lines.                                                     □
~~~

6.5. The interface on a cell. On a cell of a candidate cube, the lines that a third basis
can contain are uniquely continued zeros of the unbiasedness equations; a graph records
which pairs of them can be orthogonal, and a third basis gives a six-clique of this graph; a
cell is excluded if the graph has none, and decided if the triplet of each six-clique is placed in
a tube of Proposition 6.2. We first write the members of a cube as a family over parameters,
in a frame anchored at a point of the Fourier family.

~~~text
    Fix a cube Q(c, h) of R with a sub-root as in Lemma 6.7, and put W = Ts M −1 and
  ′
m ≥ ∥T T (I − Ts TsT )∥.
~~~

Lemma 6.10. Every member of the cube satisfies P + δ = Ps + W (∆ + c0 ) + ς + τs with
∆ = η − c ∈ [−h, h]4 and

~~~text
                        ∥ς∥ ≤ ns (x) 1 + ∥W ∥m′ + ∥W ∥ ∥T ∥ ∥Ts ∥2 ωs x.
                                     (︁            )︁
~~~

Proof. In the notation of the proof of Lemma 6.7, η ′ = M −1 (∆ + c0 − T T ν ′′ ), so δ ′′ =
W (∆ + c0 ) + ς with ς = ν ′′ − W T T ν ′′ . From (I − Ts TsT ) − (I − Ts TsT )2 = Ts (I − TsT Ts )TsT

~~~text
we get T T ν ′′ = T T (I − Ts TsT )ν ′′ + T T Ts (I − TsT Ts )TsT δ ′′ , which gives the bound.     □
~~~

So the members of the cube, as matrices, form a family e(Ps +W (∆+c0 )+ς), up to the fixed
row and column phases τs , over the parameters (∆, ς) in the product of the cube and a ball,
the slab. Fix an anchor, a binary64 point sA of the family, and let HA = H(d(sA )) = e(PA ).
Dephasing Ps − PA at row and column 0, every member e(P + δ) = e(Ps + δ ′′ + τs ) equals

~~~text
HA ◦ eiφ up(︁to row and column       )︁ phases that are the same for all members of the cube,
                                  ′′
with φ = 2π D0 (Ps − PA ) + δ affine in (∆, ς), where (D0 X)jk = Xjk − Xj0 − X0k + X00 .
~~~

Row phases move the phase vector of every line by one constant vector, so the lines of a

~~~text
member correspond to the zeros θ of R(·; HA ◦ eiφ ) by u = θ/2π + σ0 modulo Z5 , with
      (︁                           )︁5
σ0 = (Ps + τs )l0 − (Ps + τs )00 l=1 the same for all members (enclosed in ball arithmetic),
~~~

and its third bases to those of HA ◦ eiφ by a diagonal unitary map, which commutes with Z.
We call this description of the members, their lines and their third bases the anchor frame.

Let Q(c∗ , h∗ ) be a candidate cube of R, with its components, as in Lemma 6.9. A cell
of Q(c∗ , h∗ ), when this cube has a sub-root, consists of the cube Q(c, h) = Q(c∗ , h∗ ), the
sub-root cube of the cell, with its anchor frame as above, and a box C of parameters ∆, by
which we also name the cell; in tangent coordinates the cell’s box is c + C. The cell holds a
point η ∈ R4 if η ∈ Q(c, h) ∩ (c + C), and it holds a member of R if it holds the member’s
tangent coordinate and that coordinate lies in Q(c∗ , h∗ ); for such a member, Lemma 6.10
applied to Q(c, h) gives parameters (∆, ς) with ∆ ∈ C and ς in the slab. A finite set of cells
of Q(c∗ , h∗ ) holds the cube if every member of R whose tangent coordinate lies in Q(c∗ , h∗ )

## PDF page 33

[Typeset page 33](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=33)

~~~text
                  TRIPLETS OF MUTUALLY UNBIASED BASES IN DIMENSION SIX                             33
~~~

is held by one of them. An interface certificate on C, for all (∆, ς) with ∆ ∈ C and ς in the
slab, consists of a finite set JC of indices, those of the cell’s branches, and:
(C1) branches: boxes Xj ⊂ R5 , j ∈ JC , which may move with the parameters, on which

Lemma 6.3, applied to the offset from the center, certifies a unique zero θj (∆, ς) of

the map R(·; HA ◦ eiφ ), given by the formulas of Section 6.3 also where HA ◦ eiφ is not

complex Hadamard;
(C2) uniqueness radii ϱj > 0, j ∈ JC , for which Lemma 6.6 holds at θj (∆, ς) at every

parameter at which HA ◦ eiφ is complex Hadamard, with bounds uniform over the

parameters;
(C3) covering: each component box of Q(c∗ , h∗ ), transported by u ↦→ 2π(u − σ0 ) and lifted

by multiples of 2π, is covered by finitely many boxes each of which either, for some

j ∈ JC , lies within distance ϱj of every point of a box that contains θj (∆, ς) for all

parameters, or contains no zero of R(·; HA ◦ eiφ ) for any parameter at which HA ◦ eiφ

is complex Hadamard;
(C4) pairs: a set of pairs {j, j ′ } ⊂ JC for which ⟨w(θj ), w(θj ′ )⟩ =

~~~text
                                                                       ̸ 0 is certified for all
~~~

parameters, and Γ is the graph on JC whose edges are the other pairs;
and an outcome: excluded, if Γ has no√six-clique,√or decided, if for every six-clique J of Γ
there are a family triplet {I, H(d(s1 ))/ 6, K(v1 )/ 6}, for a binary64 point s1 of the family
and the zero v1 certified as at the end of Section 6.2, with certified constants, and a bijection
µ from J to the columns of K(v1 ), such that, for all parameters, the right side of (6.4) is
smaller than σ for the phase vector x = (φ − φF , ψ), its entries taken with some choice of
representatives modulo 2π. Here φF is the exact phase vector with HA ◦ eiφF = H(d(s1 )),
(φF )(a,i),(h,k) = h(arg di (s1 ) − arg di (sA )), and ψr,µ(j) = θj,r − arg K(v1 )r,µ(j) for j ∈ J and
r = 0, . . . , 5, with θj,0 = 0, so that K(v1 ) ◦ eiψ has column µ(j) equal to w(θj ). Interface
certificates are proposed by the interface program and checked by the interface checker of
Appendix A.3, and an interface run is a run of the two on a cube.
Proposition 6.11. Let C be a cell of a candidate cube Q(c∗ , h∗ ), and let H be a member of
R held by C, with parameters (∆, ς).
 (a) If C carries branches, uniqueness radii and a covering √ as in (C1)–(C3), then in the

~~~text
     anchor frame every line of every third basis of {I, H/ 6} is one of the branches θj (∆, ς).
           √                               √
 (b) If B/ 6 is a third basis of {I, H/ 6} whose six lines are, in the anchor frame, the
~~~

branches θj (∆, ς), j ∈ J , for a set J of six indices, certified as in (C1), and a family

~~~text
     triplet and a bijection µ from J to the columns of√K(v1 ) √    satisfy the condition of the
~~~

outcome decided for J , then Z is a clock of {I, H/ 6, B/ 6}.
 (c) If C carries an interface certificate (C1)–(C4), the lines of every third basis√ are six

branches forming a six-clique of Γ; so if the outcome  √  is  excluded,

~~~text
                                                                    √         {I, H/  6} has no
~~~

third basis, and if it is decided, every triplet {I, H/ 6, B/ 6} has the clock Z.

Part (b) needs no covering, so Proposition 7.1, whose cells carry the covering of (B1)
instead of (C3), can cite it.
Proof. Let Q(c, h) be the sub-root cube of C and η the tangent coordinate of H. As
η ∈ Q(c, h), the anchor frame of Q(c,

~~~text
                                   √h) applies: H = D1√   (HA ◦ eiφ )D2 with D1 , D2 diagonal
                                                                                        √
unitary, the √third bases of {I, H/ 6} are the D1 B0 / 6 for√the third bases B√      0 / 6 of
~~~

{I, HA ◦ eiφ / 6}, and the common unbiased lines of {I, H/ 6}, written e(u)/ 6 with
u0 = 0, correspond to the zeros θ of R(·; HA ◦ eiφ ) by u = θ/2π + σ0 modulo Z5 .

## PDF page 34

[Typeset page 34](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=34)

~~~text
34                                      MANVIR JASWAL
~~~

(a) As η ∈ Q(c∗ , h∗ ), every line of a third basis has, by the conclusion of Lemma 6.9, u in
a component box modulo Z5 , so a representative θ in the transported and lifted component
box, hence in a covering box of (C3). That box contains a zero, so by (C3) it lies, for some
j, within ϱj of θj (∆, ς), and by (C2) the line is the branch θj (∆, ς).

(b) Write B = D1 B0 , and let√θj = θj (∆, ς) and K ′ be  √ the matrix with column

~~~text
                                                                                 √    µ(j)
                                                                                       √ equal
~~~

to w(θj ) for j ∈ J . Then K ′ / 6 has the lines of B0 / 6, so {I, HA ◦ eiφ / 6, K ′ / 6} is a
triplet. By the definitions of φF and ψ, HA ◦ eiφ = H(d(s1 )) ◦ ei(φ−φF ) and K ′ = K(v1 ) ◦ eiψ ;
so, for the family triplet T and x = (φ − φF , ψ), Hx = HA ◦ eiφ , Kx = K ′ and FT (x) = 0, for
any representatives of the entries of x. By hypothesis (6.4) holds for x (it suffices

~~~text
                                                                                  √ that√it hold
~~~

at upper bounds of a and b, since L3 is increasing), so Z is a clock of {I, Hx / 6,√Kx / 6} √ by

~~~text
                                                                                  iφ
~~~

Proposition 6.2. A clock is defined through lines, so√Z is a√clock of {I, HA ◦ e / 6, B0 / 6},
and, as D1 commutes with Z, of its image {I, H/ 6, B/ 6} under D1 .

(c) Distinct lines of a third basis are orthogonal, so by (a) they are six distinct branches,
no two of them in a pair of (C4): a six-clique of Γ. If the outcome is excluded, there is none;

~~~text
if it is decided, (b) applies to this clique.                                                  □
~~~

6.6. The criterion.
Theorem 6.12. Let R be a record of radius τ with k = 4, let πr , πc be permutations
of {0, . . . , 5} with permutation matrices Πr and Πc , and let R′ be the record with center
(Pπr (a)πc (b) )a,b and its frame permuted in the same way. Suppose that no member of R′
has a third basis, or that the conclusion of Lemma 6.9 holds for R′ to some level L ≤ 3
with candidate cubes each of which is held by finitely many cells with interface certificates

~~~text
whose √ outcomes   √ are excluded or decided. Then for every member    H of R, every triplet
{I, H/ 6, B/ 6} has the clock Π−1                               ′
                                      r ZΠr . If no member of R has a third basis, or every
~~~

outcome is excluded, then no member of R has a third basis.

~~~text
Proof. The members of R′ are the matrices           ′            T
                                            √ H = Πr HΠc for the members       √        H of R [19,
                                                                                               √
Lemma C.24] (Appendix
                   √        C (U3)).  If B/   6 is a  third  basis  of {I, H/    6}, then Πr B/ 6
~~~

is one of {I, H ′ / 6}. If no member of R′ has a third basis, there is no such B;√otherwise,
by the conclusion of Lemma 6.9, H ′ lies in an excluded cube, and then {I, H ′ / 6} has no

~~~text
third basis, or in a candidate cube, and then one of the cells of the hypothesis√       holds
                                                                                          √ it; by
Proposition 6.11 (c), either no such√basis exists, or Z  is a clock of {I, H ′ / 6, Π B/ 6}, and
                                           √                                          r
then Π−1
       r ZΠr is a clock of {I, H/ 6, B/ 6}.                                                      □
~~~

The computation that realizes the hypotheses is described in Appendix A.3; it uses the
dyadic grid h1 = 2−8 , whose cube centers are exact binary64 numbers at every level, so that
the cubes cover exactly, and it checks in exact rational arithmetic that the cells of a cube
hold it.
Proposition 6.13 (computer-assisted). For each of the 483 records of L+ listed in the
deposit with permutations πr , πc and an anchor, the hypotheses of Theorem 6.12 hold, or,
for four of them, those of Theorem 8.9 in Section 8. For each of these records, every triplet
through a member has a clock.

Each of the 483 records meets the hypotheses in one of five ways: Stage C on R′ ends
with no six-clique; the cube cover has no candidate cube; every candidate cube is excluded;
some cell is decided (Theorem 6.12); or, for four records, some cell is decided through the
chart (Theorem 8.9). In the first three no member has a third basis, and in the last two
every triplet through a member has a clock. The number of records of each kind, and the
level of each cube cover, are listed in the deposit.

## PDF page 35

[Typeset page 35](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=35)

~~~text
                  TRIPLETS OF MUTUALLY UNBIASED BASES IN DIMENSION SIX                           35
~~~

~~~text
                           7. The records near the point D
~~~

Let D = H(1, 1, eiπ/3 ), one of the 24 points of Proposition 2.10. Up to the order of rows
and columns, D is the matrix F T (ω, ω), in which the family F T (x, y) of (1.1) and Szöllősi’s
family X(α) intersect [29, Section 4]. Indeed, D has the columns of F T (1, eiπ/3 ) (Section 6);
replacing y by −y in (2.2) exchanges the rows (0, 2) and (1, 2), and −eiπ/3 = ω 2 ; and

~~~text
                                                     T (ωx, ω 2 y) = F T (x, y) diag(I , S), so that
since diag(1, ω, ω 2 )F3 = F3 S with S as in (2.3), F√                                3
  T            T       2
~~~

F (ω, ω) = F (1, ω ) diag(I3 , S). The pair {I, D/ 6} has 42 common unbiased lines instead
of 48. As H(1, x,√y) tends to D along the Fourier family, two of the eight Kramers bases
of {I, H(1, x, y)/ 6} tend to the same Kramers basis of D, and their lines come together
in six pairs, each pair formed by lines of these two different Kramers bases (Remark B.8).
Near D the branches of Section 6.3 cannot all be certified, and Theorem 6.12 does not close
the records. Instead, Theorem 7.3 shows for 30 records that a triplet through a member
has a clock or a transition B ∗ in no record of K and in no sink of the same or a later tier
(Section 7.2); when the triplet has no clock, its proof finds B ∗ close to  √ F6 . This alternative
is suggested by Proposition 2.9 (b): at D the Kramers   √   basis  K(v  0 )/  6 of Remark B.8, in
which two Kramers bases merge, makes with {I, D/ 6} a triplet permutationally unitarily
equivalent to T1 and T2 , whose transition B ∗ = K(v0 )∗ is ∼  = F6 ; we do not use this.
7.1. Routing. Let PF6 = (jk/6)j,k , a phase matrix of F6 up to the order of rows and columns,
and let fF6 (A) = dG (A, PF6 ) in the notation of Section 3.3; for a complex Hadamard matrix

~~~text
M we write fF6 (M ) for fF6 of any phase matrix of M , which does not depend on the choice
                                                               1
by Lemma 3.3. A reference is a matrix q with entries in 12       Z, the phases in cycles of the
~~~

columns of a matrix Xref (qk,r the phase of entry r of column k), together with an element
g ∈ G such that g(−q) − PF6 ∈ Z36 + L, checked in exact arithmetic. Then −q is a phase

~~~text
             ∗ and f (−q) = 0.
matrix of Xref        F6
~~~

For a cell of a candidate cube (Section 6.5) and a threshold γ > 0, consider:
(B1) vertices: the cell carries some of the branches of (C1), each certified as there and with a

uniqueness radius as in (C2), and each component box, transported and lifted as in (C3)

(rounded outward), is either declared a box vertex or covered by finitely many boxes

each of which either is matched to one carried branch j, that is, lies within distance ϱj

of every point of a box containing θj (∆, ς) for all parameters of the cell, or is zero-free:

~~~text
     it contains no zero of R(·; HA ◦ eiφ ) for any parameter at which      H ◦ eiφ is complex
                                                                          ∑︁ A
     Hadamard; each box vertex, with half-widths ρr , satisfies 6 − 2 r ρr > 0;
~~~

(B2) pairs: U is a set of carried branches such that each covering box of (B1) is matched

to a branch of U or zero-free, and the graph Γ on the box vertices and the branches

~~~text
     of U has an edge between two vertices unless they are certified non-orthogonal: two
                                                                 ′
     branches as in (C4), any other pair when |1 + 5r=1 ei(cr −cr ) | > r (ρr + ρ′r ) for their
                                                         ∑︁                ∑︁
~~~

boxes c ± ρ and c′ ± ρ′ (for a branch, a box containing it over the cell);
(B3) cliques: every six-clique of Γ either consists of six branches J for which a family triplet

and a bijection µ satisfy the condition of the outcome decided (Section 6.5), or has

routing bound below γ for some bijection, or its six boxes can be bisected repeatedly

into a finite tree each of whose leaves has two boxes certified non-orthogonal as in (B2),

or a zero-free box, or routing bound below γ for some bijection.
The routing bound of six boxes with centers cj ∈ R5 and half-widths ρj (in radians, extended
by cj0 = ρj0 = 0) for a bijection j ↦→ j ′ of {1, . . . , 6} is computed as follows. Let Ac =

## PDF page 36

[Typeset page 36](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=36)

~~~text
36                                       MANVIR JASWAL
~~~

(qj ′ ,r − cj,r /2π)j,r , N its matrix of nearest integers, E = Π(Ac − N ) and ρ̂ = ρ/2π; then

~~~text
                            (︂                                                     )︁1/2 )︂
                 UB = min ∥E∥ + ∥ρ̂∥, ∥E∥2 + 2                                 2
                                           (︁
                                                         j,r |Ejr |ρ̂jr + ∥ρ̂∥
                                                       ∑︁
                                                                                              ,
evaluated in ball arithmetic and rounded up.
~~~

Proposition 7.1. If (B1)–(B3)

~~~text
                        √        hold√on a cell, then for every
                                                            √ member
                                                                 √    H held by the cell
~~~

and every third basis B/ 6 of {I, H/ 6}, the triplet {I, H/ 6, B/ 6} has the clock Z, or
fF6 (B ∗ ) < γ.

~~~text
                                                                        iφ
Proof. Work in the anchor frame: a member is H       √ = D1 (HA ◦ e )D2√with D1 , D2 diagonal
~~~

unitary

√ (Section 6.5), the  √ third bases of {I, H/ 6} are the D1 B0 / 6 for the third bases
B0 / 6 of {I, HA ◦ eiφ / 6}, D1 commutes with Z, and B0∗ = (D1 B0 )∗ D1 differs from
(D1 B0 )∗ by column phases; so neither the clock Z nor fF6 (B ∗ ) changes, and we may take
H = HA ◦ eiφ . Each line of B has a representative in a transported component box
(Lemma 6.9). If that box is a box vertex, send the line to it; otherwise the representative lies
in a covering box of (B1), which therefore contains a zero, so by (B2) the box is matched
to a branch j of U, and by (C2) the line is θj (∆, ς): send it to j. This map is injective:

~~~text
two lines sent to one branch are that branch, and two lines w(θ), w(θ′ ) in one box vertex
                                       ′
satisfy |⟨w(θ), w(θ′ )⟩| ≥ 6 − r |ei(θr −θr ) − 1| ≥ 6 − 2 r ρr > 0, so they are not orthogonal.
                               ∑︁                          ∑︁
                                                                         ′
For lines in boxes c ± ρ and c′ ± ρ′ , |⟨w(θ), w(θ′ )⟩ − (1 + r ei(cr −cr ) )| ≤ r (ρr + ρ′r ), so a
                                                                ∑︁               ∑︁
~~~

certified pair contains no orthogonal lines, and the images form a six-clique. If it is as in the
first case of (B3), the triplet has the clock Z by Proposition 6.11 (b). If it has routing bound
below γ, fix a bijection j ↦→ j ′ for which it does, order the lines like the boxes, and let θj,r
be their angles, θj,0 = 0 and θj,r = cj,r + δj,r with |δj,r | ≤ ρj,r . Row j of B ∗ is the conjugate
of column j of B, so a phase matrix of B ∗ is −(θj,r )j,r /2π + t with t ∈ L, and the difference
A between it and the rows of −q permuted by this bijection is Ac − δ/2π + t. Hence

~~~text
d(A) ≤ ∥Π(A − N )∥ = ∥E − Πδ/2π∥,               ∥E − Πδ/2π∥2 = ∥E∥2 − 2⟨E, δ/2π⟩ + ∥Πδ/2π∥2 ,
since E = ΠE; this is at most       the square of)︁ either expression in UB. A row permutation
lies in G, so fF6 (B ∗ ) ≤ dG −(θj,r )j,r /2π, −q + fF6 (−q) ≤ d(A) ≤ UB < γ by Lemma 3.3.
                              (︁
~~~

In the third case the two halves of a bisected closed box cover it, so the six lines lie in the
boxes of a leaf; a leaf of the first two kinds contains no six orthogonal unbiased lines, and on

~~~text
the others the routing bound applies.                                                          □
~~~

Theorem 7.2. Let R, πr , πc and R′ be as in Theorem 6.12, and γ > 0. Suppose that no
member of R′ has a third basis, or that the conclusion of Lemma 6.9 holds for R′ to some
level L ≤ 3 with candidate cubes each of which is held by finitely many cells on each of
which either an interface certificate gives the outcome excluded  √ or decided,√ or (B1)–(B3)

√ for√every member H of R and every third

~~~text
hold. Then                                               basis B/ 6 of {I, H/ 6}, the triplet
~~~

{I, H/ 6, B/ 6} has the clock Π−1 r  ZΠ r or fF6 (B ∗ ) < γ. If, moreover, γ < f (P ′ ) − r ′ for

~~~text
                                                                                F6
~~~

every record R̃ of a set A, with center P ′ and radius r′ , then in the second case B ∗ lies in
no record of A.
Proof. The first part follows as Theorem 6.12, with Proposition 7.1 on the cells where it

~~~text
is used; Πr B is a third basis of the relabeled member, and (Πr B)∗ = B ∗ ΠT      r , so fF6 is the
same for both. If B ∗ lay in R̃ ∈ A, then fF6 (P ′ ) ≤ fF6 (B ∗ ) + r′ < γ + r′ by Lemma 3.3 (c),
(d).                                                                                             □
~~~

## PDF page 37

[Typeset page 37](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=37)

~~~text
                        TRIPLETS OF MUTUALLY UNBIASED BASES IN DIMENSION SIX                                                                       37
~~~

7.2. The sinks. Let S1 = {2380, 6889, 7271}, S3 = {7558}, and let S2 be the set of 26
records of L+ listed in the deposit. These are records whose centers lie, in floating point,
close to D. Put S = S1 ∪ S2 ∪ S3 , whose records we call the sinks: in the graph of the
descent (Section 9) no edge leads from a record of S to a record outside S. Let λ = i on Si ,
the tier, and let γ1 = 17/100, γ2 = 19/100, γ3 = 39/200.
Theorem 7.3 (computer-assisted). √ With K as√in Section 5, for every√R ∈ S√

~~~text
                                                                          i , every member
~~~

H of R and every third basis B/ 6 of {I, H/ 6}, the triplet {I, H/ 6, B/ 6} has a clock,
or B ∗ lies in no record of K ∪ {S ∈ S : λ(S) ≥ i}.
Proof. For each record of Si , the hypotheses of Theorem 7.2 hold with γ = γi and L = 3,
with a relabeling and a reference listed in the deposit. For i = 1, 2, 3 let Ai = K ∪ {S ∈ S :
λ(S) ≥ i}. For every record of Ai , with center P ′ and radius τ , the exact lower bound of
Section 5.3 for fF6 (P ′ ) = dG (P ′ , PF6 ), computed with PF6 reduced modulo 1 (which does
not change dG ), exceeds γi + τ , with least margins above 6 · 10−3 , 5 · 10−4 and 4 · 10−4 for
i = 1, 2, 3. By Theorem 7.2, a triplet through a member of a record of Si without a clock

~~~text
has B ∗ in no record of Ai .                                                                 □
~~~

~~~text
                                                8. The records near F6
~~~

The 74 records of L+ \(K∪S) not treated in Proposition 6.13 are closed in Proposition 8.10
cube by cube, as in Section 6, with two more ways to settle part of a record. Let H1 = F2 ⊗F3 ,
a matrix equivalent to F6 . At the twelve points of the Fourier family at which H(d) is
a row and column permutation√of H1 , the family {H(d)} meets the family of transposes
{H(d)T }, and the pair {I, H1 / 6} has 16 third bases (Theorem 2.8 (b)); near them the
interface certificates of Section 6 do not decide every cell. There we replace the tube of
Proposition 6.2 by a chart near H1 : matrices HQ (p), for p in boxes Q ⊂ R4 , that solve
21 fixed linear combinations of the 30 real Hadamard equations, so that they need not
be complex Hadamard matrices (Proposition 8.2). Up to row and column phases the two
families are two coordinate planes of the chart, and up to equivalence the chart contains
every complex Hadamard matrix of the ball of Theorem 8.6 (Lemma 8.5 and the proof of
Theorem 8.6). A cell of an interface run may be decided through the chart (Section 8.4), and
a cube all of whose members are equivalent to matrices in that ball is settled by Theorem 8.6
(Lemma 8.7).
8.1. The copies of F6 in the family. In the notation of Section 6.1, H(1, 1, 1)(a,i),(h,k) =
(−1)ah ω ik , so H(1, 1, 1) = H1 . For k ∈ Z/3 let Σk be the permutation matrix with
(XΣk )·,(1,m) = X·,(1,m+k) and (XΣk )·,(0,m) = X·,(0,m) , and for σ ∈ {0, 1}2 let Pσ be the
permutation matrix exchanging the rows (0, i) and (1, i) for i ∈ {1, 2} with σi = 1.
Lemma 8.1. For k ∈ Z/3, σ ∈ {0, 1}2 and g = (1, (−1)σ1 ω k , (−1)σ2 ω 2k ), H(d · g) =
Pσ H(d)Σk for every d ∈ T3 with d0 = 1. In particular H(ḡ) = Pσ H1 Σ−1

~~~text
                                                                     k at the twelve points
~~~

ḡ, and these are the points d(s) with

~~~text
  s/π ∈ (0, 0), (1, 0), (0, 1), (1, 1), ( 13 , 23 ), ( 34 , 23 ), ( 13 , 53 ), ( 43 , 53 ), ( 23 , 13 ), ( 53 , 13 ), ( 23 , 43 ), ( 53 , 43 ) ,
            {︁                                                                                                                              }︁
~~~

pairwise at distance at least π/3 in the maximum norm on the torus.
Proof. H(d · g)(a,i),(h,m) = (−1)ah dhi gih ω im = (−1)(a+σi )h dhi ω i(m+kh) , which is the entry of
H(d) in row (a + σi , i) and column (h, m + kh). The second statement is the first at d = ḡ,

~~~text
and the list is − arg g modulo 2π.                                                                 □
~~~

## PDF page 38

[Typeset page 38](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=38)

~~~text
38                                      MANVIR JASWAL
~~~

8.2. The chart. Phases are now in radians. For φ ∈ R36 put Ĥ(φ) = H1 ◦ eiφ and let
Had(φ) ∈ R30 consist of the real and imaginary parts of the entries (Ĥ(φ)Ĥ(φ)∗ )rs , r < s; so
Ĥ(φ) is a complex Hadamard matrix if and only if Had(φ) = 0. For u, w ∈ R2 let F u, Gw ∈
R36 be the phase vectors with H1 ◦ eiF u = H(1, eiu1 , eiu2 ) and H1 ◦ eiGw = H(1, eiw1 , eiw2 )T ;
these are the two families through H1 , and ΦI , ΦH denote the sets of matrices equivalent to
their members. Let A = Π[F | G] ∈ Q36×4 , with Π the orthogonal projection of Section 3.3,
and let Λ ∈ R36×21 and Ω ∈ R30×21 be two fixed binary64 matrices, given in the deposit,
whose columns approximately span a complement of the tangent space of the Hadamard
matrices at H1 and its image under the derivative of Had (21 = 25 − 4, with 4 the defect
of F6 [49, Table 1]: the derivative of Had at H1 has rank 21 on L⊥ , its kernel there being
spanned by the four columns of A, the tangent planes of the two families). The chart is

~~~text
      φ(p, ξ) = Ap + Λξ,       g(p, ξ) = ΩT Had(φ(p, ξ)),       p = (u, w) ∈ R4 , ξ ∈ R21 .
                                  5
        √ written w(θ), θ ∈ R , as in Section 6.3. The 48 common unbiased lines of
~~~

Lines are
{I, H1 / 6} are numbered once and for all, and B1 , . . . , B16 are the six-sets of numbers of
its 16 third bases, of four kinds, recorded with the numbers in the deposit:

• six transposed, invariant under the clock T3 = I2 ⊗ S of the second family and not

~~~text
        under Z;
~~~

• six plain Kramers, Kramers bases invariant under Z and not under T3 ;

• two crossing, Kramers bases invariant under Z and T3 ;

• two isolated, invariant under Z and T3 and not Kramers bases.
  A chart cell is a box Q ⊂ R4 of parameters in one of five families, listed in the deposit,
whose boxes contain the ones described here (there the half-widths of (Q2), (Q3) and (Q5)
are enlarged by 2−40 , so that each contains the box described here enlarged by 9.09 · 10−13 ,
and the origin cubes have centers ±ho and half-width ho = fl(0.05)/2):
(Q1) the 16 origin cubes of half-width 0.025 tiling [−0.05, 0.05]4 ;
(Q2) 548 narrow cells, products of a u-box and the w-box [−0.05, 0.05]2 , which with the

origin cubes cover [−0.05, 0.05]4 ∪ {∥u∥2 ≤ 0.46, ∥w∥∞ ≤ 0.05};
(Q3) 2,000 wide cells, the 500 u-boxes of the narrow cells that meet {∥u∥∞ > 0.05}, each times

the four quadrants of [−0.1, 0.1]2 , covering {∥u∥2 ≤ 0.46, ∥u∥∞ ≥ 0.05, ∥w∥∞ ≤ 0.1};

~~~text
                                             1 1 2                                 1
(Q4) 988 H-cells, each the product of [− 16    , 16 ] and a closed square of side 64 of the grid
      1 2                                                                               1    3
~~~

64 Z , so that the u-box  contains 0 and the   w-box does not. They tile {∥u∥∞  ≤  16 , 64 ≤

∥w∥∞ ≤ 41 };
(Q5) the ring cells: of the 2,880 boxes formed by 240 u-boxes of half-width 0.02 times

the 12 squares of side 0.1 that tile {0.1 ≤ ∥w∥∞ ≤ 0.2}, 2,848 are ring cells, and

each of the other 32 is divided into 4 ring cells, its sub-cells; together they cover

{0.1 < ∥u∥∞ < 0.3, ∥u∥2 ≤ 0.46, 0.1 ≤ ∥w∥∞ ≤ 0.2}.
That each list covers its region, and that no ring cell meets the plane u = 0 or the plane
w = 0, is checked in exact rational arithmetic.

## PDF page 39

[Typeset page 39](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=39)

~~~text
                  TRIPLETS OF MUTUALLY UNBIASED BASES IN DIMENSION SIX                              39
~~~

Proposition 8.2 (computer-assisted). For every chart cell Q there are polynomials

~~~text
PξQ : R4 → R21 and Pθ,j
                      Q
                        : R4 → R5 , j = 1, . . . , 48, and numbers εQ < εQ         Q     Q
                                                                          U and εj < εU,j ,
~~~

computed by the programs in the deposit, such that for every p ∈ Q, with balls and distances
in the Euclidean norm:

~~~text
  (a) g(p, ·) has exactly one zero ξQ (p) in the ball of radius εQ         Q
                                                                 U about Pξ (p), and it lies within
~~~

εQ of PξQ (p); if Q is not a ring cell and p lies on the plane u = 0 or on the plane

w = 0, then ξQ (p) = 0;
  (b) with HQ (p) = Ĥ(φ(p, ξQ (p))), for each j the map R(·; HQ (p)), given by the formulas

of Section 6.3, which make sense for every 6 × 6 matrix (HQ (p) need not be a complex

~~~text
      Hadamard matrix), has exactly one zero θj (p) in the ball of radius εQ                 Q
                                                                                 U,j about Pθ,j (p),
      and it lies within εQ        Q
                           j of Pθ,j (p); the 48 lines w(θj (p)) are pairwise distinct;
~~~

(c) if six of the lines w(θj (p)) are pairwise orthogonal, then u = 0 or w = 0;
  (d) if six of the lines w(θj (p)) are pairwise orthogonal, then w = 0 and the unitary map Z

of (2.1) permutes these six lines, or u = 0 and the unitary map Up = HQ (p) Z HQ (p)∗ /6

(there ξQ (p) = 0 by (a), as no ring cell meets the plane u = 0, so HQ (p) = Ĥ(Ap) is a

complex Hadamard matrix) permutes them.
More precisely, on the cells (Q1)–(Q3) the numbers of six pairwise orthogonal lines form
one of B1 , . . . , B16 ; on (Q1) and (Q2) the lines of Bk are pairwise orthogonal only if w = 0
(Bk plain Kramers), u = 0 (transposed), u = 0 or w = 0 (crossing), or p = 0 (isolated); on
the H-cells six pairwise orthogonal lines force u = 0; on the ring cells no six of the lines are
pairwise orthogonal.
Lemma 8.3 (factorised tests). Let Q = U × W with U, W ⊂ R2 compact boxes (products of
two closed bounded intervals), and let f : Q → Rn be C 1 , with derivatives continuous up to
the boundary.
(Dw) If 0 ∈ W , f (u, 0) = 0 for u ∈ U , and every matrix in the convex hull of {∂w f (q) : q ∈ Q}

is injective, then f (u, w) ̸= 0 for (u, w) ∈ Q with w ̸= 0.
(Du) The same with the roles of u and w exchanged.
(Dp) If 0 ∈ Q, f (0) = 0, and every matrix in the convex hull of {Df (q) : q ∈ Q} is injective,

then f (p) ̸= 0 for p ∈ Q \ {0}.
  (B) If f is C 2 , 0 ∈ U , 0 ∈ W , f vanishes on Q ∩ {u = 0} and on Q ∩ {w = 0}, and every

bilinear map Υ in the convex hull of {∂u ∂w f (q) : q ∈ Q} has min|û|=|ŵ|=1 ∥Υ[û, ŵ]∥ > 0

(Euclidean norms), then f (u, w) ̸= 0 for (u, w) ∈ Q with u ̸= 0 and w ̸= 0.
Proof. The convex hulls are of compact sets, so they are compact, and an average of a
continuous map from [0, 1] or [0, 1]2 into a compact set is a limit of convex combinations of
its values, so the averages below lie in the hulls. (Dw): the segment from (u, 0) to (u, w)

~~~text
lies in Q, so f (u, w) = f (u, w) − f (u, 0) = 01 ∂w f (u, λw) dλ w =
                                                  (︁∫︁               )︁
                                                                         ̸ 0. (Du) is the same, and
~~~

(Dp) uses the segment from 0 to p. (B): the rectangle {(λu, µw) : λ, µ ∈ [0, 1]} lies in Q, and

~~~text
f (u, w) = f (u, w) − f (u, 0) − f (0, w) + f (0, 0) = Ῡ[u, w] with Ῡ = 01 01 ∂u ∂w f (λu, µw) dλ dµ,
                                                                           ∫︁ ∫︁
~~~

~~~text
so ∥f (u, w)∥ ≥ |u||w| min|û|=|ŵ|=1 ∥Ῡ[û, ŵ]∥ > 0.                                              □
~~~

Proof of Proposition 8.2. The proof is a computation per cell with Taylor models [28]:
 polynomials of degree at most 6 in p with coefficient enclosures and a remainder bound valid
 on the cell.

## PDF page 40

[Typeset page 40](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=40)

~~~text
40                                        MANVIR JASWAL
~~~

Existence and uniqueness, (a) and (b). Part (a) follows from Lemma 6.4 for F = g(p, ·)
and x0 = PξQ (p), with a fixed matrix Y close to the inverse of ΩT DHad(φ̃(pc ))Λ, where

~~~text
φ̃(p) = Ap + ΛPξQ (p) and pc is the center of Q, with b = ∥Y ∥2 supQ ∥g(p, PξQ (p))∥, and with
                                        √
κ = ∥I − Y ΩT DHad(φ̃(pc ))Λ∥2 + 2 3 ∥Y ∥2 ∥Ω∥2 ∥Λ∥2 supQ ∥φ̃(p) − φ̃(pc )∥ + ∥Λ∥2 ϵ , which
                                                            (︁                               )︁
                                                                                           √
bounds ∥I −Y Dξ g(p, ξ)∥2 for ∥ξ−PξQ (p)∥ ≤ ϵ by the bound ∥D2 Had(φ)[x, y]∥ ≤ 2 3 ∥x∥∥y∥,
valid for every φ (with H = Ĥ(φ), the entry (r, s) of D2 (HH ∗ )[x, y] is − k Hrk∑︁       Hsk (xrk −
                                                                                   ∑︁
~~~

xsk )(yrk −ysk ), so with xr , yr the rows of x, y the square of the left side is at most r<s ∥xr −

~~~text
xs ∥2 ∥yr − ys ∥2 ≤ maxr<s ∥xr − xs ∥2 r<s ∥yr − ys ∥2 ≤ 2∥x∥2 · 6∥y∥2 ); writing κ(ϵ) for this
                                         ∑︁
~~~

~~~text
κ, εQ is an ϵ with κ(ϵ) < 1 and b + κ(ϵ)ϵ ≤ ϵ, and εQ             Q       ′           ′
                                                            U ≥ ε an ϵ with κ(ϵ ) < 1; as ξQ (p)
               Q      Q
~~~

lies within ε of Pξ (p), Dξ g(p, ξQ (p)) is invertible by the Banach lemma. On the planes
u = 0 and w = 0 the matrix Ĥ(Ap) differs from a member of one of the two families by
row and column phases, so it is Hadamard, g(p, 0) = 0, and the point ξ = 0 lies in the

~~~text
uniqueness ball on every cell with supQ ∥PξQ ∥ ≤ εQ    U . This holds on the cells (Q1)–(Q4), where
          Q
supQ ∥Pξ ∥ is at most 0.0772 on the origin cubes and the narrow cells, 0.1423 on the wide
cells and 0.0604 on the H-cells, while εQ    U ≥ 0.2149; and at the data of Section 8.4 on every
chart cell of (R1), since there (R1) gives supQ ∥PξQ ∥ < εQ          ¯      Q
                                                                U − ξ ≤ εU . Part (b) follows from
~~~

Lemma 6.4 in the same way for the five line equations R(·; Ĥ(φ(p, ξ))), with an approximate
inverse Y (p) of Dθ R, affine in p with binary64 coefficients, in place of Y , a bound for the
second derivative of R in θ and bounds for the change of R and of Dθ R with the phases,
which account for ξ ranging over the enclosure of ξQ (p); these bounds hold whether or not

~~~text
Ĥ(φ(p, ξ)) is Hadamard. Here this step’s κ(εQ     j ) < 1 bounds ∥I − Y (p) Dθ R(θ; Ĥ(φ(p, ξ)))∥2
                                           Q                                          Q
for every p ∈ Q, every ξ with ∥ξ − Pξ (p)∥ ≤ εQ and every θ with ∥θ − Pθ,j              (p)∥ ≤ εQ
                                                                                                j , so
~~~

that Dθ R(θj (p); HQ (p)) is invertible by the Banach lemma. Distinctness is a lower bound
for 6 − |⟨w(θj ), w(θj ′ )⟩|.

Exclusion away from the planes, (c). The graph of the pairs not certified non-orthogonal
has no six-cliques other than the Bk . For a clique Bk let fk (p) ∈ R30 consist of the real and
imaginary parts of the fifteen overlaps of its lines, so that they are pairwise orthogonal at
p exactly when fk (p) = 0. Each clique is excluded off the planes named by Lemma 8.3 or
by a value test: on the origin cubes by (Dw) for the plain Kramers cliques, (Du) for the
transposed, (B) for the crossing and (Dp) for the isolated ones. On the narrow and wide
cells the tests are (Dw) for the plain Kramers and crossing cliques and a value test for the
others, on the H-cells (Du) for the transposed and crossing cliques and a value test for the
others, and on the ring cells, which meet neither plane, a value test for every clique. The
w-box of every narrow and wide cell and the u-box of every H-cell contain 0, and the origin
cubes are the closed orthants of [−2ho , 2ho ]4 , so the segments and rectangles of Lemma 8.3
for a point of a cell stay in that cell.

The identities on the planes. The tests need fk = 0 on the plane w = 0, on the plane
u = 0, on both, or at 0, and this is certified on each cell. On the plane w = 0, ξ = 0 and
the chart point is D H(1, eiu1 , eiu2 ) D′ with D and D′ diagonal   √ unitary. By Section 6.1 the
diagonal unitary D−1 carries its pair onto {I, F T (eiu1 , eiu2 )/ 6}, so the six maps DZ a D−1
and DZ a JD−1 , a = 0, 1, 2, with J as in (2.4) for (x, y) = (eiu1 , eiu2 ), carry each common
unbiased line v of the chart point’s pair to the six lines of a third basis of that pair
(Proposition 2.6). For a plain Kramers or crossing clique the computation checks that
the images of the enclosure of one of its lines under these six maps lie in the uniqueness
balls of its six lines, so these six lines form such a basis, and fk (u, 0) = 0. On the plane

## PDF page 41

[Typeset page 41](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=41)

~~~text
                   TRIPLETS OF MUTUALLY UNBIASED BASES IN DIMENSION SIX                                41
~~~

u = 0 the chart point is M = D H(1, eiw1 , eiw2 )T D′ with D and D′ diagonal unitary. The

~~~text
entrywise conjugate of H(1, x, y) is F T√ (x̄, ȳ), so M ∗ = D1 F T (e−iw1 , e−iw2 )D2 with D1 =√     D′∗
               ∗
and D2 = D . The unitary                ∗                               unbiased lines of {I, M/ 6}
                          √ map M / 6 carries the common
~~~

onto those of {I, M / 6}, on which the maps D1 Z D1 and√D1 Z a JD1−1 , now with

~~~text
                       ∗                                       a   −1
                                                                                                      √J
for (x, y) = (e−iw1 , e−iw2 ), act as before, so the six maps (M/ √         6) D1 Z a J b D1−1 (M ∗ / 6),
~~~

a = 0, 1, 2, b = 0, 1, carry each common unbiased line of {I, M/ 6} to the six lines of a
third basis of that pair. For a transposed or crossing clique the computation checks that the

~~~text
images of the enclosure of one of its lines under these six maps lie     √ in the uniqueness balls of
~~~

its six lines. It compares them after the unitary map D1−1 M ∗ / 6, with the images of the
six lines under that map, each vector divided by the phase of its first entry. The vectors

~~~text
compared have entries of modulus√       one, so a distance η there bounds the distance of the
~~~

line coordinates θ by π2 (1 + 5)η. So these six lines form such a basis, and fk (0, w) = 0.

~~~text
At p = 0, where Ĥ(0) = H1 , the six lines of each isolated clique are       (︁ matched,      within their
uniqueness balls, with the columns of Y2 ⊗ (diag(1, ω, ω)F3 ), Y2 = 1i −i         1
                                                                                    )︁
                                                                                       , or of its complex
                                                  √                        √
conjugate, which are third bases of {I, H1 / 6} after division by 6; so fk (0) = 0.
~~~

The clock, (d). Let six of the lines w(θj (p)) be pairwise orthogonal. No pair of them is
certified non-orthogonal, so their numbers form a six-clique, one of the Bk , with fk (p) = 0;
so the test applied to Bk on Q is not a value test, and Q is not a ring cell. By Lemma 8.3,
fk (p) = 0 gives w = 0 if this test is (Dw), u = 0 if it is (Du), u = 0 or w = 0 if it is (B), and
p = 0 if it is (Dp). If it is (Dw), or (B) at a point with w = 0, then w = 0, and the identity
on the plane w = 0 was certified for Bk on Q: the six lines are the images of one of them, v,
under the six maps DZ a J b D−1 = Z a (DJD−1 )b (D and Z are diagonal), so Z, which carries
the image under Z a (DJD−1 )b to the image under Z a+1 (DJD−1 )b , permutes them. If it is
(Du), or (B) at a point with u = 0, then u = 0, ξQ (p) = 0,√and with M = HQ (p)√the six lines

~~~text
are the images of one of them under the six maps (M/ 6)D1 Z a J b D1−1 (M ∗ / 6) = Upa V b ,
                   √                  √                     √        √
where V = (M/ 6)D1 JD1−1 (M ∗ / 6), since (M ∗ / 6)(M/ 6) = I and D1 ZD1−1 = Z; so
~~~

Up permutes them. If it is (Dp), then p = 0, Bk is isolated, and its six lines are the column
lines of K = Y2 ⊗ (diag(1, ω, ω)F3 ) or of K. As diag(1, ω, ω 2 )F3 = F3 S −1 with S as in (2.3),
ZK = K(I2 ⊗ S −1 ) and ZK = Z −1 K = K(I2 ⊗ S), so Z permutes these lines, and w = 0.

~~~text
   Linear models.     In the tests each convex hull of Lemma 8.3 is enclosed in a convex
set {Ψ0 + m Lm ∆m : ∆ ∈ Q − pc } + {E : ∥E∥F ≤ εrest }, where pc is the center of
             ∑︁
~~~

the cell and Ψ0 and Lm are binary64 matrices. The fk are real-analytic near the cell
by the implicit function theorem, since the contraction steps of (a) and (b) show that
Dξ g(p, ξQ (p)) and Dθ R(θj (p); HQ (p)) are invertible. Their derivatives are enclosed by Taylor
models built from Taylor models of the first and second derivatives of ξQ and θj ; the

~~~text
polynomial parts of these are derivatives of PξQ and Pθ,j     Q
                                                                 , and their remainders are bounded
~~~

through the equations obtained by differentiating g(p, ξQ (p)) = 0 and R(θj (p); HQ (p)) = 0
implicitly, once or twice. The matrices Ψ0 and Lm are read from the constant and linear

~~~text
Taylor coefficients of the Taylor models of the derivatives of fk∑︁            , and εrest bounds the
~~~

rest. The matrices of this convex set are injective if σmin (Ψ0 + m Lm ∆m ) > εrest for

~~~text
every ∆, which is certified     by bisecting the cell into exact dyadic ∑︁       pieces and the bound
σmin (Ψ∆ ) ≥ σmin (Ψ∆′ ) − m |∆m − ∆′m | ∥Lm ∥∑︁
                             ∑︁
                                                       2 , where Ψ∆ = Ψ0 +         m Lm ∆m . The value
~~~

test is the same bound for fk itself: ∥a0 + m lm ∆m ∥ > εrest for every ∆ shows that
fk has no zero on the cell. On the origin cubes the tests are made in union form: for
each clique a reference matrix Ψref (for (B), a reference bilinear map Υref ) and a bound
dev for the distance, in the spectral norm (for bilinear maps, in the Frobenius norm,

## PDF page 42

[Typeset page 42](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=42)

~~~text
42                                        MANVIR JASWAL
~~~

which bounds sup|û|=|ŵ|=1 ∥(Υ − Υref )[û, ŵ]∥), of every matrix of every enclosure on every
origin cube from it, with dev < σmin (Ψref ), or, for (B), dev below a lower bound for
min|û|=|ŵ|=1 ∥Υref [û, ŵ]∥ obtained in exact rational arithmetic on a grid of rational unit
vectors ((1 − t2 )/(1 + t2 ), 2t/(1 + t2 )), t = s/360, s = −360, . . . , 360 (half the circle suffices
for each of û and ŵ, since Υ[−û, ŵ] = Υ[û, −ŵ] = −Υ[û, ŵ]), with a Lipschitz allowance.
The union tests, and the comparisons of the branches at the common corner 0 below, are
made in exact rational arithmetic from the models computed on the origin cubes in Arb
ball arithmetic.

Compatibility on overlapping origin cubes. On the origin cubes the zeros of any two cubes
agree where the cubes meet. For ξ: ξQ (0) = 0 for every origin cube by (a). For the lines:
at the common corner 0 the enclosures of each line from any two cubes lie in each other’s
uniqueness balls. The intersection of two cubes is a face containing 0, so it is connected,
and on it the set where two branches agree is closed and open: open by the uniqueness in
(a) for ξ, and then, the chart points being the same, by the uniqueness in (b) for each θj . So

~~~text
ξ and the θj are single continuous functions on                   4
                                                   √ [−2ho , 2ho ] , Ĥ(0) = H1 , and the θj (0) are
~~~

48 distinct common unbiased lines of {I, H1 / 6}, hence all of them (Theorem 2.8 (b)).

Arithmetic. On every chart cell the computations are in Arb ball arithmetic, and in them
binary64 only proposes: the polynomials, the approximate inverses, the matrices Ψ0 and
Lm read from midpoints, the radii, the integer multiples of 2π, the directions of bisection
and the lower bounds of smallest singular values. The directions only choose where to
bisect; each other proposal enters the ball computation as an exact number (for a multiple
of 2π, its integer), which corrects every rounding of a midpoint and certifies each radius and
lower bound; a proposal that is not finite fails the cell or, in a coefficient of PξQ , makes the
recorded bound of sup ∥PξQ ∥ not finite, and every recorded bound is finite. The bounds are
balls of Arb or binary64 numbers; four steps also use routines of the C library or of NumPy

~~~text
(Appendix A.5).                                                                                      □
                                                                              √
Corollary√8.4. Let p = (u, w) ∈ Q for a chart cell Q, and let B/ 6 be a third basis of
{I, HQ (p)/ 6} whose √ lines   √ are among the w(θj (p)). Then HQ (p) lies in ΦI ∪ ΦH        , and the
~~~

triplet {I, HQ (p)/ 6, B/ 6} has the clock Z or the clock Up = HQ (p) Z HQ (p) /6; hence   ∗

every triplet that a unitary or antiunitary map carries onto it has a clock.
Proof. The lines of B are six pairwise orthogonal lines w(θj (p)), so by Proposition 8.2 (c)
and its last sentence, Q is not a ring cell, and u = 0 or w = 0; then ξQ (p) = 0 by (a), and
HQ (p) = H1 ◦ eiAp . Since Ap differs from F u + Gw by a matrix of row and column phases,
HQ (p) = D H(1, x, y) D′ with (x, y) = (eiu1 , eiu2 ) if w = 0, and HQ (p) = D H(1, x, y)T D′
with (x, y) = (eiw1 , eiw2 ) if u = 0, for diagonal unitary D, D′ ; so HQ (p) ∈ ΦI ∪ ΦH . By
Proposition 8.2 (d), w = 0 and Z permutes the lines of B, or u = 0 and Up permutes them.
Both maps are unitary, with cube I, and not scalar. In the first case Z fixes the standard
lines, and ZHQ (p) = DZH(1, x, y)D′ = HQ (p) D′−1 T3−1 D′ by (6.1), so Z permutes the
column lines of HQ (p): it is a clock. In the second, M = HQ (p) has Up M = M Z, so Up fixes

~~~text
every column line of M ; and M ∗ = D′∗ H(1, x, y) D    √
                                                         ∗ with ZH(1, x, y) = Z −1 H(1, x, y) =
                                                                √
H(1, x, y) T3 , so ZM ∗ = M ∗ DT3 D∗ and Up = (M/ 6)(M ∗ / 6)DT3 D∗ = DT3 D−1 , which
permutes the standard lines: Up is a clock. The last assertion is Lemma 3.1 (a).              □
~~~

## PDF page 43

[Typeset page 43](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=43)

~~~text
                 TRIPLETS OF MUTUALLY UNBIASED BASES IN DIMENSION SIX                        43
~~~

8.3. The ball around F6 . For a box Q ⊂ R4 let dQ = minq∈Q ∥q∥, and put r = 0.1999101.
For φ ∈ R36 let (ϖφ)(a,i),c = −φc,(a,−i) . Since (H1 )(h,k),(a,i) = (H1 )(a,−i),(h,k) ,

~~~text
                                    Ĥ(φ)∗ (a,i),c = Ĥ(ϖφ)(a,−i),c ,
                               (︁          )︁
~~~

so Ĥ(ϖφ) is Ĥ(φ)∗ with its rows permuted, and Ĥ(ϖφ) ∼ Ĥ(φ) when Ĥ(φ) ∈ H. The
map ϖ permutes the coordinates up to sign, so it is orthogonal, and it maps matrices of
row phases to matrices of column phases and conversely, so ϖL = L and ϖΠ = Πϖ. From
(F u)(a,i),(h,k) = h ui and (Gw)(a,i),(h,k) = a wk (with u0 = w0 = 0) one gets ϖ(F u + Gw) =
F uϖ + Gwϖ with uϖ = (−w2 , −w1 ) and wϖ = −u; so ϖAp = Apϖ for p = (u, w) and
pϖ = (uϖ , wϖ ), and ϖ exchanges the two families.
Lemma 8.5 (placement; computer-assisted). Let ψ ∈ R36 , with Ĥ(ψ) a complex Hadamard
matrix and ∥Πψ∥ ≤ 0.1999. Then for ψ ′ = ψ or ψ ′ = ϖψ there are p = (u, w) ∈ R4 and
ξ ∈ R21 such that
 (a) Ĥ(ψ ′ ) differs from Ĥ(φ(p, ξ)) by row and column phases, g(p, ξ) = 0, and ∥p∥2 +∥ξ∥2 <

r2 ;
 (b) p lies in an origin cube, in a wide cell, or in one of the 2,880 boxes of (Q5) and in a

ring cell, the cell of this box or one of its sub-cells.
Proof. Let Ξ = [A | ΠΛ] ∈ R36×25 . A computation in exact rational arithmetic, with
the entries of Λ read as rationals, shows that ΞT Ξ − t2 I is positive definite for t2 =
0.9998999999990001, and that ϖΠΛ = AK1 + ΠΛK2 with rational matrices K1 , K2 and
∥K1 ∥F ≤ 10−14 . So Ξ has rank 25 = dim L⊥ , its columns span L⊥ , and ∥Ξx∥2 ≥ t2 ∥x∥2 .

Write Πψ = Ap + ΠΛξ. Then ∥p∥2 + ∥ξ∥2 ≤ ∥Πψ∥2 /t2 ≤ 0.19992 /t2 < r2 , the last
inequality checked exactly, and ψ − Ap − Λξ = (I − Π)(ψ − Λξ) ∈ L, so Ĥ(ψ) and
Ĥ(φ(p, ξ)) differ by row and column phases. Hence Ĥ(φ(p, ξ)) is a complex Hadamard
matrix, Had(φ(p, ξ)) = 0 and g(p, ξ) = 0, which is (a) with ψ ′ = ψ. Put a = ∥u∥∞ and
b = ∥w∥∞ ; a, b, ∥u∥ and ∥w∥ are at most ∥p∥ < 0.2.

If a ≤ 0.05 and b ≤ 0.05, p lies in [−0.05, 0.05]4 , which the origin cubes tile. If a ≥ 0.05
and b ≤ 0.1, p lies in the region of (Q3), hence in a wide cell. If a > 0.1 and b > 0.1, then
a < 0.3 and b < 0.2, so p lies in the region of (Q5); the 2,880 boxes of (Q5) cover this region,
and the four sub-cells of each of the 32 divided boxes cover that box (exact checks), which
gives (b). In the remaining cases, a < 0.05 < b ≤ 0.1 or a ≤ 0.1 < b, take ψ ′ = ϖψ. Then
Ĥ(ψ ′ ) is a complex Hadamard matrix, ∥Πψ ′ ∥ = ∥ϖΠψ∥ = ∥Πψ∥ and

~~~text
                     Πψ ′ = ϖAp + ϖΠΛξ = A(pϖ + K1 ξ) + ΠΛ(K2 ξ),
~~~

so the argument above gives (a) for ψ ′ with p′ = pϖ + K1 ξ and ξ ′ = K2 ξ in place of p and ξ.
The point pϖ has ∥uϖ ∥∞ = b ∈ (0.05, 0.2), ∥uϖ ∥ = ∥w∥ < 0.46 and ∥wϖ ∥∞ = a ≤ 0.1, so
it lies in a wide cell as described in (Q3); and ∥p′ − pϖ ∥∞ ≤ ∥K1 ∥F ∥ξ∥ < 10−14 , so p′ lies
in that cell as given in the deposit, which contains the box described in (Q3) enlarged by

~~~text
9.09 · 10−13 in each coordinate (an exact check).                                           □
~~~

## PDF page 44

[Typeset page 44](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=44)

~~~text
44                                              MANVIR JASWAL
~~~

~~~text
Theorem 8.6 (computer-assisted). Let H     √ be a complex Hadamard matrix equivalent to
~~~

H1 ◦ eiψ with ∥Πψ∥ ≤ 0.1999. Then {I, H/ 6} has exactly 48 common unbiased√ lines, and if
some triplet of mutually unbiased bases contains a pair mapped onto {I, H/ 6} by a unitary
or antiunitary map, then H lies in ΦI ∪ ΦH and every such triplet has a clock.
Proof. The idea is this. On each cell of a list that covers the chart points of Lemma 8.5, the
common zeros of the line equations are nonsingular, so their number is locally constant in p,
hence constant on the cell. The certified zeros ξ˜Q of g on two meeting cells agree, and the
graph of meeting cells is connected, so the count 48 at H1 holds on every cell. The chart of
Proposition 8.2 then identifies these 48 lines, and Corollary 8.4 gives the clock.

By Lemma 3.1 (b) the statement holds for H if it holds for a matrix equivalent to H, and
H ∼ Ĥ(ψ) ∼ Ĥ(ϖψ). So by Lemma 8.5 we may assume H = Ĥ(φ(p, ξ)) with p and ξ as
there.

Completeness. The list L20 in the deposit consists of all the origin cubes, wide cells
and boxes of (Q5) with dQ ≤ r, as an exact check confirms. On each cell Q of L20 ,
with center pc and half-widths h1 , . . . , h4 , a search proposes a polynomial P̃ξQ in p − pc of
degree at most 6, with binary64 coefficients, and a tiling of [−π, π]5 by boxes, and two
programs independent of the search check them in ball arithmetic. The first certifies the first
assertion of Proposition 8.2 (a) for P̃ξQ in place of PξQ , by Lemma 6.4, with binary64 numbers

~~~text
ε̃Q < ε̃Q                                                                    Q
          U of its own choice, and gives a binary64 number s̃ ; exact rational arithmetic
confirms that the cell the two programs read is Q, that ε̃ < ε̃Q          Q                     Q
                                                                                    U , that s̃ > 0 and that
                       2
                  e      ≤ (s̃Q )2 , where ai,e is the coefficient of (p − pc )e , e ∈ {0, . . . , 6}4 , in the i-th
∑︁ (︁∑︁             )︁
   i    e |ai,e |h
component of P̃ξQ and he = m hemm , so that supQ ∥P̃ξQ ∥ ≤ s̃Q . This defines a zero ξ˜Q (p) of
                                       ∏︁
~~~

g(p, ·) and H̃Q (p) = Ĥ(φ(p, ξ˜Q (p))) for every p in every cell of L20 , and ξ˜Q is continuous on
Q, since its graph, which by the uniqueness is {(p, ξ) : p ∈ Q, g(p, ξ) = 0, ∥ξ − P̃ξQ (p)∥ ≤ ε̃Q },
is closed and bounded. The second program checks in exact arithmetic that the boxes of the
tiling tile [−π, π]5 , and certifies in ball arithmetic, for all p ∈ Q at once, that each of them,
or each box of a bisection of it, contains no zero of R(·; H̃Q (p)) or has ∂θ R nonsingular; exact
checks confirm that the boxes it tests are all the boxes of the tiling. In the two programs
binary64 only proposes: approximate inverses, used in Lemma 6.4, which holds for every
real Y , and in tests of exclusion and of nonsingularity valid for every real matrix; the three
bounds of spectral norms in the contraction constant on each cell, from NumPy’s singular
value decomposition, certified in ball arithmetic up to their sign, and each of these 3,456

~~~text
bounds is positive (Appendix A.5); and the numbers ε̃Q , ε̃Q                           Q
                                                                           U and s̃ of the first program,
~~~

certified by the exact comparisons above. Hence no common zero of the five functions
Rc (·; H̃Q (p)) is singular, for any p ∈ Q. So these zeros are isolated, hence finitely many
modulo 2πZ5 . Since R(θ; H̃Q (p)) and its derivative in θ are continuous in (θ, p), the implicit
function theorem, with continuous dependence on the parameter, continues each of them
to exactly one nearby zero for all p′ near p; and as R5 /2πZ5 is compact, every zero for p′

~~~text
near p is near a zero for p. So their number NQ (p) is locally constant, hence constant on
                                                                                            ′         ′
the connected box Q. If two cells Q, Q′ of L20 meet and s̃Q + ε̃Q + s̃Q < ε̃Q                       U , then at a
                                                   ′           ′
common point p we have ∥ξ˜Q (p) − P̃ξQ (p)∥ < ε̃Q                    ˜         ˜
                                                             U , so ξQ (p) = ξQ′ (p) and NQ = NQ′ . This
~~~

test holds, exactly and in both orders, for all 24,872 pairs of cells of L20 that meet (found by
an exact test), and the graph of these pairs is connected. On an origin cube g(0, 0) = 0 and,

~~~text
as checked, ∥P̃ξQ (0)∥ < ε̃Q              ˜
                                  U , so ξQ (0) = 0, H̃Q (0) = H1 , and NQ (0) = 48 by Theorem 2.8 (b)
~~~

## PDF page 45

[Typeset page 45](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=45)

~~~text
                 TRIPLETS OF MUTUALLY UNBIASED BASES IN DIMENSION SIX                           45
~~~

and Section 6.3, as H1 = H(1, 1, 1) has the columns of F T (1, 1) = F6 (Section 6.1). Hence
NQ = 48 on every cell of L20 .

The chart point. By Lemma 8.5 (b), p lies in an origin cube or a wide cell Qc = Ql , or in
a box Qc of (Q5) and a ring cell Ql ; both contain p, so dQc , dQl ≤ ∥p∥ < r and Qc belongs
to L20 . An exact check confirms that

~~~text
                                      s̃Q + (r2 − d2Q )1/2 < ε̃Q
                                                               U
for every cell Q of L20 , and the same inequality without tildes for the origin cubes, the
~~~

wide cells of L20 , the undivided ring cells with dQ ≤ r and the sub-cells of the divided
boxes, with the data of Proposition 8.2 computed in ball arithmetic on these cells and with
sQ the upper bound of supQ ∥PξQ ∥ certified on Q. Since ∥ξ∥ < (r2 − ∥p∥2 )1/2 , this gives
∥ξ − P̃ Qc (p)∥ < ε̃Qc and ∥ξ − P Ql (p)∥ < εQl , and as g(p, ξ) = 0, ξ = ξ˜Q (p) = ξQ (p). So

~~~text
       ξ           U              ξ             U                                  c     l
~~~

H = H̃Qc (p) = HQl (p).

The lines. As H is a complex Hadamard matrix, its common unbiased lines with I are
the zeros of R(·; H) modulo 2πZ5 (Section 6.3); there are NQc (p) = 48 of them, and the 48

~~~text
                            Proposition 8.2 (b) on Ql are all of them. If a triplet contains a
~~~

distinct lines w(θj (p)) of √
pair mapped onto {I, H/√6} by a unitary or antiunitary map, the image of its third basis
is a third basis of {I, H/ 6}, so it consists of six pairwise orthogonal lines w(θj (p)), and
Corollary 8.4, applied to H = HQl (p) and this basis, gives H ∈ ΦI ∪ ΦH and a clock of the

~~~text
triplet.                                                                                    □
~~~

Lemma 8.7. Let R′ be a record with center P ′ , frame T ′ and k = 4, and let ν = nR′ as in
Section 6.4, so that every member e(P ′ + δ) satisfies ∥(I − T ′ T ′T )δ∥ ≤ ν. Let s be one of the

~~~text
points of Lemma 8.1, ϑ = arg H(d(s)) (entrywise, in 2π                    36             113
                                                          12 Z), N ∈ Z , ρ > 0 with 710 ρ > ν,
~~~

and C ⊂ R4 a closed box. If

~~~text
                           ∥Π(P ′ − ϑ/2π − N ) + T ′ ηv ∥ ≤ 113
                                                            710 ρ − ν
~~~

at the 16 vertices ηv of C, then every member H = e(P ′ + δ) of R′ with T ′T δ ∈ C is equivalent
to H1 ◦ eiψ with ∥Πψ∥ < ρ.
Proof. The left side is convex in η, so the inequality holds on C. Let η = T ′T δ ∈ C; since δ is
horizontal, Π(P ′ + δ − ϑ/2π − N ) = Π(P ′ − ϑ/2π − N ) + T ′ η + (I − T ′ T ′T )δ, of norm at

~~~text
most 113                                         ′         ′                                  iψ ′
~~~

710 ρ < ρ/2π (as 355/113 > π). With ψ = 2π(P + δ − N ) − ϑ, H = H(d(s)) ◦ e

~~~text
and ∥Πψ ′ ∥ < ρ. By Lemma 8.1, H(d(s)) = Pσ H1 Σ−1                         iψ    −1
                                                      k , so H = Pσ (H1 ◦ e )Σk , where ψ is
ψ ′ with rows and columns permuted, and ∥Πψ∥ = ∥Πψ ′ ∥.                                        □
~~~

8.4. Cells decided through the chart. Let C be a cell of a candidate cube of a record
(Section 6.5) carrying (C1)–(C3), with anchor sA , members HA ◦ eiφ up to row and column
phases for the parameters of the cell, and certified branches θiG , i ∈ JC , with uniqueness
radii ϱi ; by Proposition 6.11 (a), every line of every third basis of a member held by C is one
of the branches. Choose k, σ as in Lemma 8.1 and put s′ = sA + arg g. By Lemma 8.1,

~~~text
                    Pσ (HA ◦ eiφ )Σk = H1 ◦ eiψ ,        ψ = φF (s′ ) + Pσ φΣk ,
~~~

where φF (s)(a,i),(h,m) = h si (with s0 = 0) and Pσ φΣk is φ with rows and columns permuted.
Write ψ = Ap + Λξ + t with t in the space L of row and column phases. Since [A | Λ]
together with a basis of L is invertible, (p, ξ, t) is an affine function of the parameters. Here
Proposition 8.2 is applied, on the chart cells of (R1), to the chart data that the interface
checker computes in ball arithmetic for each such cell (Appendix A.3). Suppose:

## PDF page 46

[Typeset page 46](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=46)

~~~text
46                                       MANVIR JASWAL
~~~

(R1) the box enclosing p over the cell is covered by closed pieces, each in a chart cell Q of

~~~text
      Proposition 8.2, and ξ¯ + supQ ∥PξQ ∥ < εQ                          ¯
                                                U for an upper bound ξ of ∥ξ∥ over the cell;
~~~

(R2) on each piece, for every i ∈ JC there is j such that every point of a box Xj′ lies within

ϱi of every point of a box that contains the branch θiG for all parameters of the cell,

where Xj′ contains the images, under the line map of Pσ−1 and the shift by the row

~~~text
      phases of t, of all points within εQ     Q
                                         j of Pθ,j (p), for p in the piece and all parameters.
                                                                   √      √
 Proposition 8.8. If (R1) and (R2) hold, every triplet {I, H/ 6, B/ 6} with H a member
~~~

held by the cell has a clock.
Proof. Let H be such a member, with chart data (p, ξ, t), and let p lie in a piece inside Q. (i)
H1 ◦eiψ is Hadamard, hence so is Ĥ(Ap+Λξ), which differs from it by row and column phases,
so g(p, ξ) = 0, and ∥ξ − PξQ (p)∥ < εQ  U by (R1), so ξ = ξQ (p) and Ĥ(Ap + Λξ) = HQ (p). (ii)
A vector x is unbiased to the columns of D1 HQ (p)D2 , for diagonal unitary D1 , D2 , if and
only if D1∗ x is unbiased to those of HQ (p), and |⟨Pσ v, Pσ x⟩| = |⟨v, x⟩|. So the images θj′ of
the lines θj (p) under the shift and Pσ−1 are lines unbiased to I and HA ◦ eiφ , and θj′ ∈ Xj′ by
Proposition 8.2 (b). By (R2) and the uniqueness radii, each branch θiG at these parameters is

~~~text
one of the θj′ . (iii) The lines of B are, in the anchor frame, six branches, hence six of the θj′ ,
                                                                                            ′
                                                                                              √
hence the images√ of six pairwise orthogonal lines w(θj (p)); these form a third basis B / −16
~~~

of {I, HQ (p)/ 6}. The unitary map that undoes the shift by the row phases of t and Pσ
of (ii) is a product

~~~text
                √       of√a permutation matrix and a diagonal unitary matrix.√    It √
                                                                                      carries the
triplet {I, H/ 6, B/ 6}, written in the anchor frame,√onto {I,                      ′
                                                                   √ HQ (p)/ 6, B / 6}. That
triplet has a clock by Corollary 8.4, and so has {I, H/ 6, B/ 6} (Lemma 3.1 (a)).              □
~~~

8.5. The criterion near F6 .
Theorem 8.9. Let R, πr , πc and R′ be as in Theorem 6.12. Suppose that the conclusion of
Lemma 6.9 holds for R′ to some level L ≤ 3 with candidate cubes each of which (i) is held
by finitely many cells on each of which an interface certificate gives the outcome excluded
or decided, or (C1)–(C3) hold together with (R1) and (R2); or (ii) is a cube C for which
Lemma 8.7 applies with ρ ≤ 0.1999. Then every triplet through a member of R has a clock.
Proof. As in Theorem 6.12, with Proposition 6.11 (c) on the cells with an outcome and
Proposition 8.8 on the cells decided through the chart; in case (ii) Lemma 8.7 with Theo-

~~~text
rem 8.6.                                                                               □
~~~

8.6. The records near F6 .
Proposition 8.10 (computer-assisted). For each of the 74 records of L+ listed in the deposit
with permutations πr , πc , the hypotheses of Theorem 8.9 hold. For each of these records,
every triplet through a member has a clock.

## PDF page 47

[Typeset page 47](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=47)

~~~text
                 TRIPLETS OF MUTUALLY UNBIASED BASES IN DIMENSION SIX                            47
~~~

~~~text
                 9. Proof of Theorem 1.2 and its consequences
~~~

Proposition 9.1 (computer-assisted). The sets K of Section 5 and S of Section 7 are disjoint
subsets of L+ , and L+ \ (K ∪ S) consists of 557 records: the 483 records of Proposition 6.13
and the 74 records of Proposition 8.10, two disjoint lists.

~~~text
Proof. Exact comparison of the deposited lists of record numbers.                                □
~~~

Proof of Theorem 1.2. Let R be the cover of Proposition 4.1 and L = L+ , a list for R by
Proposition 4.3. Apply Lemma 3.2 with M = K ∪ S, where K and S are disjoint subsets of L
by Proposition 9.1, and with E consisting of the pairs (R, R′ ) with R ∈ K and R′ ∈ N (R)∩K
(Theorem 5.1), the pairs (R, S) with R ∈ K and S ∈ S, and the pairs (S, S ′ ) with S, S ′ ∈ S
and λ(S ′ ) < λ(S) (Section 7). No edge leads from S to K, λ decreases along the edges
within S and ρ along those within K (Theorem 5.1 (b)), so (M, E) has no directed cycle.
By Proposition 9.1 every record of L \ M is one of the records of Propositions 6.13 and 8.10
(Table 1), which gives (i). For R ∈ K, every record of K in which B ∗ lies is in N (R) by
Theorem 5.1 (a), and (R, S) ∈ E for every S ∈ S; for R ∈ S, by Theorem 7.3 the triplet
has a clock or every record of M in which B ∗ lies is some S ′ ∈ S with λ(S ′ ) < λ(R). This
gives (ii). So every triplet of mutually unbiased bases of C6 has a clock (Lemma 3.2), and by
Theorem 2.4 it is permutationally unitarily equivalent to a triplet of the construction. □

~~~text
                      Table 1. How the 1,565 records of L+ are treated.
~~~

~~~text
                Records                               Statement           Number
                two-circulant records K               Theorem 5.1              978
                records near D, S                     Theorem 7.3               30
                Fourier type, closed in Section 6     Proposition 6.13         483
                Fourier type, closed in Section 8     Proposition 8.10          74
                all                                                          1,565
~~~

9.1. Pairs that lie in a triplet. Equivalence in the usual sense, ∼

~~~text
                                                                  =, is that of Section 2.4.
~~~

A 2-circulant matrix is a 2 × 2 array of circulant 3 × 3 blocks.

~~~text
Lemma 9.2. Let H = AA′ CC′ be a 2-circulant complex Hadamard matrix of order six, and
                          (︁    )︁
~~~

ak , ck , a′k , c′k the eigenvalues of A, C, A′ , C ′ on χk = (ω kl )l , k ∈ Z/3.

~~~text
 (a) |ak |2 + |ck |2 = 6 and (a′k , c′k ) = εk (−ck , ak ) with |εk | = 1; no ak and no ck vanishes.
                                                                                         ′
 (b) Multiplication on the left and on the right by matrices diag(λS m , λ′ S m ) (λ, λ′ ∈ T,
~~~

m, m′ ∈ Z/3), which commute with T3 = I2 ⊗ S, carries H to a matrix (1.3) with

x, y, x′ , y ′ ∈ T satisfying (1.4) if εk = ε0 ω nk for some n ∈ Z/3, and otherwise to F2 ⊗A0

with A0 a circulant complex Hadamard matrix of order three.
 (c) A matrix (1.3) with x, y, x′ , y ′ ∈ T is complex Hadamard if and only if (1.4) holds; and

~~~text
                                          (︁ B B )︁
~~~

a complex Hadamard matrix B1∗ −B2∗ with B1 , B2 circulant 3 × 3 matrices, the form

~~~text
                                              2  1
~~~

[29, (4.2)], is carried to such a matrix, which then satisfies (1.4), by multiplication on

the left by diag(I3 , µνI3 ) and on the right by diag(µI3 , νI3 ) for some µ, ν ∈ T.

~~~text
 (d) Every circulant complex Hadamard matrix of order three is ∼             = F3 .
            ∼           ∼                                 ′  ′
 (e) H is = F6 or = a matrix (1.3) with x, y, x , y ∈ T satisfying (1.4).
~~~

## PDF page 48

[Typeset page 48](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=48)

~~~text
48                                           MANVIR JASWAL
~~~

Proof. A circulant 3 × 3 matrix with first row (m0 , m1 , m2 ) has the eigenvector χk = (ω kl )l ,

~~~text
column k of F3 , with the eigenvalue m̂k = l ml ω kl ; for S this eigenvalue is ω k . One
                                                       ∑︁
~~~

~~~text
computes k |m̂k |2 = 3 l |ml |2 and k m̂k m̂k+1 = 3 l |ml |2 ω −l , so if the entries have
           ∑︁             ∑︁                 ∑︁                  ∑︁
~~~

~~~text
modulus one,
                                    2
                            k |m̂k | = 9
                         ∑︁                                ∑︁
                                                   and       k m̂k m̂k+1 = 0.                     (9.1)
                                                     √
Conjugation by the unitary matrix I2 ⊗ F3 / 3 turns the four blocks of H into the√diagonal
                                                                                   (︁ ak ck )︁
~~~

matrices of their eigenvalues ak , ck , a′k , c′k , so HH ∗ = 6I says that each a′k c′k is 6 times
a unitary matrix: |ak |2 + |ck |2 = 6 and (a′k , c′k ) = εk (−ck , ak ) with |εk | = 1. By (9.1) for A,

~~~text
C, C ′ and A′ , the vectors s = (ak ak+1 )k and t = (ck ck+1 )k satisfy
                       ∑︁          ∑︁        ∑︁                    ∑︁
                          k sk =    k tk =        k εk εk+1 sk =    k εk εk+1 tk = 0.
~~~

No ak vanishes: if ak = 0, then sk−1 = sk = 0, so sk+1 = 0, a second eigenvalue of A
vanishes, and the third, al , has |al |2 = 9 by (9.1), against |al |2 + |cl |2 = 6. Likewise no ck
vanishes. This proves (a).

Suppose first that εk = ε0 ω nk for some n ∈ Z/3. As C ∗ and A∗ are circulant with the

~~~text
eigenvalues ck and ak , A′ = −ε0 S n C ∗ and C ′ = ε0 S n A∗ , and multiplying           )︁ the last three
rows by the scalar multiple −ε0 S −n of a permutation matrix gives CA∗ −A            C
                                                                                (︁
                                                                                        ∗ . For µ, ν ∈ T,
~~~

multiplying this on the left by diag(I3 , µνI3 ) and on the right by diag(µI3 , νI3 ) replaces
A and C by µA and νC. So we may take the first entries of A and C to be 1, and then
A = circ(1, x̄, xy) and C = circ(1, x′ , x′ y ′ ) for some x, y, x′ , y ′ ∈ T: this is (1.3). For every
such matrix, as circulant matrices commute, the product with its adjoint has vanishing
off-diagonal blocks and both diagonal blocks equal to AA∗ + CC ∗ , a Hermitian circulant
matrix with diagonal 6 and entry (0, 1) equal to x + y + xy + x′ + y ′ + x′ y ′ . So a matrix
(1.3) is complex Hadamard exactly when (1.4) holds, and here it holds.

Otherwise the numbers εk εk+1 are not all equal (equal values would be a cube root of unity
γ̄ with εk = ε0 γ k ), so s and t are orthogonal, in the bilinear sense, to two independent vectors

~~~text
of C3 , and are linearly dependent. As no ak vanishes, s =          ̸ 0, so t is a multiple of s: with
~~~

rk = ck /ak , the number rk rk+1 = tk /sk does not depend on k. Then |r0 r1 | = |r1 r2 | = |r2 r0 |,
all |rk | are equal, all |ak | are equal by |ak |2 (1 + |rk |2 ) = 6, so |ak |2 = 3 = |ck |2 by (9.1) and
|rk | = 1. Hence rk+1 /rk is a constant cube root of unity ω n , rk = r0 ω nk and C = r0 S n A.
Multiplying the last three columns by r0 S −n turns C into A and C ′ into a circulant matrix
A′′ with the eigenvalues r0 ω −nk εk ak ; as ck = r0 ω −nk ak , these are −a′k , so A′ = −A′′ . The

~~~text
                       is complex Hadamard, so AA∗ = A′′ A′′∗ = 3I.
          (︁ A A )︁
matrix −A       ′′ A′′
~~~

~~~text
∑︁
    A circulant complex Hadamard matrix of order three with first row (m0 , m1 , m2 ) has
~~~

l ml ml−1 = 0, three numbers of modulus one with sum 0 and product 1, which are
therefore 1, ω, ω 2 in some order. The six orders give the first rows of the scalar mul-
tiples of S n circ(1, ω, ω) and of S n circ(1, ω, ω), n ∈ Z/3. If A were a multiple of one

~~~text
of these two kinds and A′′ of the other, then A′′ A would be a multiple of a power
    ′′
S n , as circ(1, ω, ω)circ(1, ω, ω) = 3I; its eigenvalues 3r0 ω −nk εk would be a constant
             ′′                               ′′                                             ′
times ω n k , and εk would be ε0 ω (n+n )k , the first case. So A′′ = (︁ λ′ S n A              )︁ for some
                                                                              ′
λ′ ∈ T and n′ , and multiplying the last three rows by −λ′ S −n gives A                    A
                                                                                       A −A = F2 ⊗ A.
                                                                                      n
Since circ(1, ω, ω) = diag(1, ω, ω)F3 diag(1, ω, ω), each of the matrices λS circ(1, ω, ω) and
~~~

λS n circ(1, ω, ω) is ∼  = F3 or ∼

~~~text
                                 = F3 , so each is ∼ = F3 , as F3 is F3 with its columns permuted
(column k of F3 is column −k of F3 ); this proves (d). So F2 ⊗ A ∼                 = F2 ⊗ F3 , which is
   T
F (1, 1) = F6 by (2.2); with (b) this proves (e).                                                        □
~~~

## PDF page 49

[Typeset page 49](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=49)

~~~text
                   TRIPLETS OF MUTUALLY UNBIASED BASES IN DIMENSION SIX                               49
                                                                            √
Proof of Corollary 1.5.√ By Lemma 3.1 (b), if H ′ ∼ H, then {I, H/ 6} has a third basis
exactly when {I, H        ′
                       √ / 6} has one. TSo for the “if” direction it suffices to findT a triplet
~~~

containing {I, H/ 6} when H is F (x, y), F (x, y) or (1.3) with (1.4). For F (x, y) we
follow [46, Corollary 6.2]: by√[14, Theorem 2] there are diagonal unitary matrices ∆ and

~~~text
∆′ such that ∆F√T (x, y)∗ ∆′ / 6 has all row sums   √     equal to 1. With 1 = √ (1, . . . , 1), the
                                                                                                   √ unit
vector v = ∆′ 1/ 6 has entries of modulus 1/ 6, and so has F T (x, y)      √
                                                                            ∗ v/ 6 = ∆−1 1/ 6; so
~~~

v is unbiased to the standard basis and to the columns of F T (x, y)/ 6, and Proposition 2.6
completes it to a third basis. As F (x, y) = F T (x, y)T ∼ F T (x, y), Lemma 3.1 (b) gives
the same for F (x, y). The matrix (1.3) is 2-circulant, and complex Hadamard √by (1.4)

~~~text
(Lemma 9.2 (c)), so by [47, Proposition 4.2], after [56, Proposition     √      5.6], it is 6 U1∗ U2
with unitary matrices U1 and U2 whose entries    √      have modulus 1/ 6. Then {I, U1 , U2 } is a
triplet, as U1∗ U2 has√    entries of modulus 1/   6, and the unitary map U1∗ carries it to a triplet
containing {I, H/ 6}.                            √
   For the “only if” direction let {I, H/ 6} lie in √        a triplet√T . By Theorem 1.2, T is
                                                 ′                        with Hr = Dr F T (xr , yr ),
permutationally unitarily equivalent to     √ T ∗ = {I,√H1 / 6, H2 / 6} √
so by Lemma 3.1 (d) the matrix H = 6 I (H/ 6) is = a matrix   ∼            6 U ∗ V for two different
                                                                     √
bases U and V of T , that is, ∼
                             ′                                 ∗
                                        = one of H1 , H2 , H1 H2 / 6 and their adjoints. Here
     ∼                         ∗ ∼
Hr = F (xr , yr ) and Hr = F (xr , yr )∗ , which is F (x̄r , ȳr ) with its rows permuted, since
          T                           T
                                                                                                      √
F T (x, y) is F T (x̄, ȳ) with its columns permuted (proof of Lemma B.5). Finally H1∗ H2 / 6
~~~

is a 2-circulant complex Hadamard matrix by Theorem 2.4 (a), and so is its adjoint, so

~~~text
Lemma 9.2 applies to both, with F6 = F T (1, 1).                                                       □
   Dephased (first row and first column all ones), the matrices (1.3) are Szöllősi’s matrices
                                                 (2)
[47, (11)], with x′ , y ′ for his u, v, denoted X6 in [36, (7.14)]: for α = x + y + xy the numbers
~~~

x, y, xy are the roots of z 3 − αz 2 + ᾱz − 1, and x′ , y ′ , x′ y ′ those of the same polynomial with

~~~text
−α for α, as in [47, (14)]; every choice of two roots of each polynomial occurs. Up to the
                                                  (2)
order of rows and columns, the matrices F6 of [36, (7.15)] are the matrices F T (x, y), the
                                                                                                     (2)
transposes of those of [48, Section 5.6.1]. So Corollary 1.5 is [36, Conjecture 8.1], with X6
~~~

read as the set of all these matrices. Szöllősi states, from a computer calculation, that each
of them is equivalent to the member of his family X(α) at the same α or to its transpose
[47, Section 2].

~~~text
Remark 9.3 (partly computer-assisted). Let Ω be a connected real-analytic  √      manifold, H : Ω →
~~~

H a real-analytic map, E the set of m ∈ Ω for which {I, H(m)/ 6} lies in a triplet, and

~~~text
E ′ the set of m for which H(m) is ∼    = one of the matrices of Corollary 1.5. Then (a) E ′ is
             ′             ′          ′
closed, E ⊆ E, and E = Ω or E lies in the zero set of a real-analytic function g : Ω → C
~~~

(equivalently of |g|2 ) that is not identically zero, so that E ′ has empty interior and Lebesgue
measure zero in any chart; (b) by Theorem 1.2, E = E ′ .

Indeed, two 6 × 6 matrices X and Y whose entries have modulus one satisfy Y = D1 XD2

~~~text
for diagonal unitary D1 , D2 if and only if X     ˜︁ = Y˜︁ , where X˜︁ ij = Xij X00 /(Xi0 X0j ), since
D˜︂                                                                              T
  1 XD2 = X and X = diag(Xi0 /X00 ) X diag(X0j ). The entries of F (x, y), of F (x, y)
                 ˜︁                           ˜︁
and of the matrices (1.3) are constants of modulus one times Laurent monomials in the
parameters, so for each of the three families the matrices X    ˜︁ of its members with parameters
~~~

in T form a constant times the image of a torus under a continuous homomorphism: a
coset of a closed subgroup of T36 , by Pontryagin duality the set of z ∈ T36 with z ns = cs ,

~~~text
s = 1, . . . , r, for some ns ∈ Z36 and cs ∈ T. A matrix (1.3) with the same X       ˜︁ as a complex
~~~

Hadamard matrix is complex Hadamard, so it satisfies (1.4) (Lemma 9.2 (c)). As P DP −1

## PDF page 50

[Typeset page 50](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=50)

~~~text
50                                        MANVIR JASWAL
~~~

is diagonal for a permutation matrix P and a diagonal matrix D, the set E ′ is the union,
over the three families and the permutation matrices P1 , P2 , of the 3 · 7202 sets on which

˜︂ 2 lies in the family’s coset, each the common zero set of the real-analytic functions
P1 H(m)P

~~~text
                   ns
         ˜︂ 2 −cs , so closed. If for one of these sets all these functions vanish identically,
~~~

m ↦→ P1 H(m)P
E ′ = Ω. Otherwise∏︁

~~~text
                       choose for each set one of them, gi , that does not; then E ′ lies in the
~~~

zero set of g = i gi , the union of the zero sets of the gi , each closed, with empty interior
by the identity theorem and of measure zero [38]. Finally, E ′ ⊆ E is the “if” direction
of Corollary 1.5, with Lemma 3.1 (b), and the “only if” direction, by Theorem 1.2, gives

~~~text
E ⊆ E′.
                                (2)
   For Karlsson’s family K6 (x1 , x2 ), displayed in [11, Section V.A], the square roots in the
entries are of 1/(1 ± sin x1 sin x2 ) − 1/4, at least 1/4 on Ω = {(x1 , x2 ) ∈ R2 : | sin x1 sin x2 | =
                                                                                                      ̸
1}, the plane without a discrete set, which is connected; so the family is real-analytic on
Ω, and complex Hadamard there ([24] for −π/2 < x1 , x2 < π/2, hence on Ω by the identity
                                     (2)
theorem). The Haagerup set of K6 (1, 1/20) has at least 90 elements, by a computation in the
~~~

deposit [21] with integer intervals, which an independent program repeats in ball arithmetic.
That of F T (x, y), and so that of its transpose F (x, y), has at most 40, since by (2.2) it lies
in {±1, ω, ω 2 } ∪ {±ω k q : k ∈ {0, 1, 2}, q ∈ {x±1 , y ±1 , (x/y)±1 }}; that of a matrix (1.3) has
at most 50, since, written out from its entries, it lies in {±1} ∪ {γ ±1 , γ ′±1 } ∪ {±(β/β ′ )±1 }
with γ ∈ {x2 y, x̄y, x̄ȳ 2 }, β ∈ {xy, x̄, ȳ} and γ ′ , β ′ in the same sets with x′ , y ′ in place of

~~~text
x, y. So K6 (1, 1/20) is ∼
            (2)
                               = none of the matrices of Corollary 1.5, and E ′ ̸= Ω. Hence, by
~~~

Theorem 1.2, a parameter drawn from a distribution with a density lies in a triplet with

~~~text
probability zero.                                                   √
   Goyeneche found triplets numerically through {I, H/ 6} for H in parts of Karlsson’s
          (2)
family K6 [24], among others [11, Section V and Table I]; McNulty and Weigert note
                                                       (2)             (2)
~~~

that their conjecture then seems to require K6 to meet X6 in ways not yet known [36,

~~~text
Section 8.1]. By Theorem 1.2, each such H whose pair lies in a triplet is ∼              = one of the
                                      (2)
matrices of Corollary 1.5. For K6 , by the above, the parameters (x1 , x2 ) ∈ Ω whose pair
~~~

lies in a triplet form a closed set of measure zero, so the two-dimensional regions of [11,
Fig. 1] consist, up to a set of measure zero, of approximate triplets.
9.2. The two-parameter family and the isolated triplet. The “in particular” sentence
of the Budapest conjecture [29, Conjecture 1] names two cases, a two-parameter family of
triplets described in [47] and an isolated triplet whose three transition matrices are ∼

~~~text
                                                                                       = F6 ; read
~~~

as in Remark 9.11, the first is property P and the second permutational unitary equivalence
to T0 . By Theorem 1.2, every triplet lies in exactly one of the two cases (Theorem 9.8); the
class of T0 , which contains the exceptional triplet of [29, Section 4] (Proposition 9.9), is an
isolated point of the space of classes (Lemma 9.10); and the triplets with property P are
parametrized up to equivalence, continuously, by Szöllősi’s complex parameter α (Lemma 9.7;
which values of α give equivalent triplets is open, Section 9.4) and include a real-analytic
disc of dimension two of pairwise inequivalent triplets (Theorem 9.8 (d)).

We write a triplet as an ordered triple (X1 , X2 , X3 ) of bases, each taken up to the order
and phases of its vectors. The set T of triplets is then a closed subset of (U (6)/M )3 , where
M is the group of products of a permutation matrix and a diagonal unitary matrix, and is
compact. Unitary maps and permutations of the three bases act on T by homeomorphisms;
for a set S of triplets, [S] denotes the set of triplets permutationally unitarily equivalent to
a member of S. With χk as in Lemma 9.2, Sχk = ω k χk , and T3 = I2 ⊗ S has the eigenvalue

## PDF page 51

[Typeset page 51](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=51)

~~~text
                   TRIPLETS OF MUTUALLY UNBIASED BASES IN DIMENSION SIX                                   51
~~~

ω k on the plane of the vectors (λχk ; µχk ). For a 2-circulant complex Hadamard matrix H
we use the eigenvalues ak , ck , a′k , c′k of its blocks on χk and the numbers εk of Lemma 9.2 (a),
by which no ak and no ck vanishes.

~~~text
Lemma 9.4. Let H √     be a 2-circulant complex Hadamard matrix of order six. Exactly one
~~~

third basis of√{I, H/ 6} consists of eigenvectors of T3 . We call it KH ; its vectors are
(χk ; ±κk χk )/ 6, k ∈ Z/3, with κk = iεk ak ck /|ak ck |.

~~~text
Proof. A basis of eigenvectors of T3 has two vectors in each eigenspace. A unit                 √ vector
~~~

v = (λχk ; µχk ) is unbiased to the standard basis exactly when |λ| = |µ| = 1/ 6; write

~~~text
µ = zλ with |z| = 1. Then H ∗ v = (ak + a′k z)λχk ; (ck + c′k z)λχk and ∥H ∗ v∥2 = 6, so v is
                                        (︁                                  )︁
                                   √
unbiased to the columns of H/ 6, that is, H ∗ v has entries of modulus one, exactly when
~~~

|ak + a′k z| = |ck + c′k z|. Since |ak |2 + |a′k |2 = |ck |2 + |c′k |2 = 6 and (a′k , c′k ) = εk (−ck , ak ),

~~~text
the difference of the squares of the two sides is 2 Re (ak a′k − ck c′k )z = −4 Re(εk ak ck z).
                                                                (︁               )︁
                                                                                                   √
As ak ck ̸= 0, it vanishes exactly for z = ±κk , and the two vectors (χk ; ±κk χk )/ 6 are
orthogonal.                                                                                               □
~~~

Lemma 9.5.
 (a) A triplet

~~~text
             √ has a clock if and only if it is permutationally unitarily equivalent to
~~~

(I, H/ 6, KH ) for a 2-circulant complex Hadamard matrix H.
 (b) If H is a 2-circulant complex Hadamard matrix, M1 , M2 ∈ M commute with√T3 and

~~~text
      H ′ = M1 HM  √
                                 ′
                     2 , then H is a 2-circulant complex Hadamard matrix and (I, H/ 6, KH )
      and (I, H ′ / 6, KH ′ ) are permutationally unitarily equivalent.
                                         √
Proof. (a) T3 is a clock of (I, H/ 6, KH ): T33 = I, T3 is not scalar, it fixes the lines
~~~

of KH , permutes the standard lines and maps column j of H to HT3 ej , a column of

~~~text
H. Permutational unitary equivalence carries clocks to clocks (the end of √            the proof of
~~~

Theorem 2.4), so every triplet permutationally unitarily equivalent to (I, H/ 6, KH ) has

~~~text
a clock. Conversely, √by Theorem   √      2.4 a triplet with a clock is permutationally
                                                                                     √     unitarily
~~~

equivalent to (I, H1 / 6, H2 / 6) with Hr = Dr F T (xr , yr ) and H =√H1∗ H2 / 6 2-circulant.

~~~text
By (2.3), ZH1 = H1 T3 , so√T3 H1∗ = H1∗ Z and the columns       √   of H1∗√
                                                                          / 6 are eigenvectors of
                            ∗                                 ∗
T3 . The unitary map H1 / 6 carries the triplet to (H1 / 6, I, H/ 6), whose first basis is
therefore KH (Lemma 9.4).                                                                  √
  (b) H ′ commutes √   with T 3 as M 1 , H and  M 2 do. The unitary map  M 1 carries√(I, H/  6, KH )
           ′  −1                                                                  ′
to (M1 , H M2 / 6, M1 KH ). Its first two bases have the lines of I and of H / 6, and M1 KH
consists of eigenvectors of T3 , as M1 commutes with T3 ; so it is KH ′ .                         □
~~~

Let V be the set of p = (x, y, x′ , y ′ ) ∈ T4 satisfying (1.4), let √

~~~text
                                                                       S(p) be the matrix (1.3),
~~~

complex Hadamard by Lemma 9.2 (c), and let Γ(p) = (I, S(p)/ 6, KS(p) ) and Z = Γ(V).
Szöllősi’s triplets [47, Proposition 4.2 and Theorem 4.3] are the triplets (I, Z1 , Z2 ) with

~~~text
                        1 F3 XF3                        1 U F3 U Y F3
                               (︃             )︃                  (︃                 )︃
                   Z1 = √           ,           Z2 = √                         ,
                          6 F3 −XF3                      6 V F3 −V Y F3
                                                            √
with X, Y, U, V diagonal unitary, such that Z1∗ Z2 = N/ 6 with N a complex Hadamard
~~~

matrix of the form [29, (4.2)]. For α ∈ C let fα (z) = z 3 − αz 2 + ᾱz − 1, and let D be the set
of α for which all roots of fα and of f−α have modulus one. For p ∈ V and α(p) = x + y + xy,
the numbers x, y, xy are the roots of fα(p) and x′ , y ′ , x′ y ′ those of f−α(p) (as recalled in
Section 9.1); so α(V) = D, the points of V over α being given by the orderings of these roots,
and D is the region of [47, Section 2]. The cube of a triplet (X1 , X2 , X3 ), the Hadamard

## PDF page 52

[Typeset page 52](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=52)

~~~text
52                                       MANVIR JASWAL
~~~

cube of∑︁[29, (3.3)], has the entries Cjkl = 63/2 (X1∗ X2 )jk (X2∗ X3 )kl (X3∗ X1 )lj , and we put
Pn = j,k,l Re(Cjkl n ). A unitary map or the rephasing of a vector does not change C,

permuting the vectors of a basis or permuting the bases cyclically permutes its entries, and
exchanging two bases replaces each entry by the conjugate of another, so Pn is invariant
under permutational unitary equivalence.
  For p ∈ V the blocks of S(p) give (a′k , c′k ) = (ck , −ak ), so εk = −1 and κk = igk /|gk |
with gk = ak ck , which does not vanish. As the gk are polynomials in x, y, x′ , y ′ and their
conjugates and V is compact, this formula defines Γ, as a triple of matrices, real-analytically
on a neighborhood of V in T4 ; in particular Γ is continuous on V.
Lemma 9.6. Let w(θ) = 2eiθ + e−2iθ and let X = w(R), the deltoid.
 (a) X = {r(ψ)eiψ : ψ ∈ R} for a continuous 2π-periodic function r with values in [1, 3].
 (b) fα has a repeated root if and only if α ∈ X .
 (c) All roots of fα have modulus one if and only if α ∈ Xˆ︁ = {ρeiψ : 0 ≤ ρ ≤ r(ψ)}, whose

interior is {ρeiψ : 0 ≤ ρ < r(ψ)}.
 (d) D = Xˆ︁ ∩ (−Xˆ︁ ) is the closure of its interior {ρeiψ : 0 ≤ ρ < min(r(ψ), r(ψ + π))}, which

is star-shaped about 0 and contains the open unit disc. For α in the interior, fα and

f−α have three simple roots of modulus one.

Part (c) is stated, without proof, in [47, Fact 2]; for (b) compare [47, Fact 1 and (15)].
Proof. (a) w(θ) = eiθ (2 + e−3iθ ), so |w(θ)|2 = 5 + 4 cos 3θ ∈ [1, 9], and as Re(2 + e−3iθ ) ≥ 1,
h(θ) = θ + Arg(2 + e−3iθ ) is a continuous argument of w. Its derivative Im(w′ /w) =
2(1 − cos 3θ)/(5 + 4 cos 3θ) is positive off (2π/3)Z, so h is an increasing homeomorphism of
R with h(θ + 2π) = h(θ) + 2π; put r(ψ) = |w(h−1 (ψ))|.

(b) For u ∈ T the roots u, u, ū2 have sum 2u + ū2 , second symmetric function u2 + 2ū
and product 1, so (z − u)2 (z − ū2 ) = f2u+ū2 , and 2u + ū2 = w(θ) for u = eiθ . Conversely,
z 3 fα (1/z̄) = −fα (z), so z ↦→ 1/z̄ permutes the roots of fα with their multiplicities. A
repeated root off T would give two repeated roots, so a repeated root u lies on T, the third
root is ū2 and α = 2u + ū2 ∈ X .

(c) Let U be the set of α for which all roots of fα have modulus one; it is the image of
T2 under (x, y) ↦→ x + y + xy, as the roots have product 1 (Section 9.1). By (a), C \ X is
the union of the disjoint connected open sets Xin = {ρ < r(ψ)} ∋ 0 and Xout = {ρ > r(ψ)},
which contains the circle |z| = 4. Off X the roots are simple, by (b), and the number of
roots of modulus one is locally constant: a simple root u ∈ T of fα1 continues to a root u(α)
for α near α1 , and 1/u(α) is a root near u, hence equal to u(α); a root off T stays off T.
This number is 3 at 0, as f0 = z 3 − 1, and less than 3 at 4, since three numbers of modulus
one do not have the sum 4. On X the roots u, u, ū2 have modulus one. So U = Xin ∪ X = Xˆ︁ ,
and its interior is Xin , as every point of X is a limit of points of Xout .

(d) By (c), D = Xˆ︁ ∩ (−Xˆ︁ ), whose interior is Xin ∩ (−Xin ), the set of ρeiψ with ρ < m(ψ) =
min(r(ψ), r(ψ + π)). It is star-shaped and contains the open unit disc, as m ≥ 1, and a
point ρeiψ of D is the limit of the points tρeiψ , t < 1, of the interior. For α in the interior,

~~~text
±α ∈ Xin , and the roots of f±α are simple by (b) and of modulus one by (c).                      □
~~~

Let Q be the set of classes of triplets under permutational unitary equivalence, with the
quotient topology, and let q : T → Q be the quotient map. Since Pn is an invariant, it defines
a continuous function P̄n on Q with Pn = P̄n ◦ q.

## PDF page 53

[Typeset page 53](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=53)

~~~text
                    TRIPLETS OF MUTUALLY UNBIASED BASES IN DIMENSION SIX                                      53
~~~

Lemma 9.7. If p, p′ ∈ V and α(p) = α(p′ ), then Γ(p) and Γ(p′ ) are permutationally unitarily
equivalent. Hence q ◦ Γ = γ ◦ α on V for a continuous map γ : D → Q, and γ(D) = q([Z]).

~~~text
Proof. Write S(p) = CA∗ −A         C
                          (︁        )︁
                                      ∗ . For a circulant matrix with first row (v0 , v1 , v2 ) of numbers
~~~

of modulus one, call (v0 /v1 , v1 /v2 , v2 /v0 ) its ratio triple; those of A and C are (x, y, xy)
and (x′ , y ′ , x′ y ′ ), and a circulant matrix with first entry 1 is determined by its ratio triple.
The points of V over α correspond to the orderings of the roots of fα and of f−α , and the
symmetric group on three letters is generated by the cyclic permutations and one reversal.
So it suffices to show that the class of Γ(p) does not change when one of the two ratio triples
is permuted cyclically or reversed.

Cyclic permutations. Let Q be a power of the shift S. Then AQ is circulant,
with the first row of A permuted cyclically, and as Q commutes with A and C,

~~~text
                                           (︁ AQ    C
diag(I, Q∗ )S(p) diag(Q, I) = C ∗ −(AQ)∗ . If λ is the first entry of AQ, multiplying
                                                          )︁
~~~

on the left by diag(λ̄I, I) and on the right by diag(I, λI) gives S(p′ ), where the ratio triple
of A is permuted cyclically and that of C is kept. In the same way, with λ now the first
entry of CQ, diag(I, λI) diag(I, Q∗ )S(p) diag(I, Q) diag(I, λ̄I) = S(p′ ) with the ratio triple
of C permuted. These multipliers lie in M and commute with T3 , so Lemma 9.5 (b) shows

~~~text
that the class of Γ(p) is kept.                        (︁ A∗ C )︁
     Reversing the first triple. S(p)∗ = C                   ∗ −A , and A
                                                                               ∗ is circulant with the first row
~~~

~~~text
(1, xy, x), whose ratio triple (xy, √          y, x) is the reverse of that √of A; so S(p)∗ = √      S(p′′ ) with
  ′′                                         ∗                                 ′′
p ∈ V. The unitary map S(p) / 6 carries Γ(p) to (S(p )/ 6, I, S(p) KS(p) / 6), whose          ∗
~~~

last basis consists of eigenvectors of T3 , since S(p) commutes with T3 ; by Lemma 9.4 it is
KS(p′′ ) , so the image is Γ(p′′ ) with its bases permuted.

Reversing both triples. Let R be the permutation matrix of l ↦→ −l and R̃ = I2 ⊗ R.

~~~text
Then conjugation by R transposes every circulant matrix, and R̃T3 R̃ = T3−1 . Hence
                 (︁ ∗ C ∗ )︁
R̃ S(p) R̃ = AC −A           = S(p′′′ ), where both ratio triples are reversed. The unitary map R̃
carries √ the complex conjugate Γ(p) to a triplet whose first two bases are those of I and
      ′′′
S(p )/ 6 and whose third consists of eigenvectors of T3 , as T3 is real; by Lemma 9.4 it
is Γ(p′′′ ). Further, with R̂ = R0 R0 , R̂ S(p) R̂ = −A                  C
                                        (︁      )︁                (︁        )︁
                                                                     C ∗ A∗    = diag(−I, I)S(p) diag(I, −I), so
~~~

the unitary matrix U0 = R 0 satisfies U0 S(p) = S(p) diag(I, −I)R̂; as U0 T3 = T3−1 U0 ,

~~~text
                                   (︁ 0 −R )︁
~~~

Lemma 9.4 shows that U0 carries Γ(p) onto Γ(p). So Γ(p′′′ ) = R̃U0−1 Γ(p), and with the
previous case, reversing only the second triple keeps the class.

Finally, α : V → D is continuous and onto, and closed, as V is compact; so it is a quotient
map, and q ◦ Γ, which is continuous and constant on its fibers, factors through a continuous

~~~text
map γ. Its image is q(Γ(V)) = q([Z]).                                                                          □
~~~

Theorem 9.8 (computer-assisted).
 (a) A triplet has a clock if and only if it is permutationally unitarily equivalent to a member

of Z or to T0 , and it is not equivalent to both. [Z] is the set of triplets permutationally

unitarily equivalent to Szöllősi’s triplets.
 (b) Every member of Z has property P, and a triplet with a clock has property P if and

~~~text
     only if it lies in [Z]. The transition matrices of Γ(p) in cyclic       √ order    are S(p), which
         ∼                    ∼      ′′  ′′                 ′′ ′′                 ∗    ∼
     is ̸= F6 , a matrix = F (x , y ) for some x , y ∈ T, and 6KS(p) = F T (x̃, ỹ) with
~~~

x̃ = g1 |g0 |/(|g1 |g0 ) and ỹ = g2 |g0 |/(|g2 |g0 ), where gk = ak ck for S(p).

~~~text
 (c) [T0 ], the set of triplets whose three transition matrices are ∼       = F6 , is compact, and it is
~~~

open in the set of triplets with a clock.

## PDF page 54

[Typeset page 54](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=54)

~~~text
54                                            MANVIR JASWAL
~~~

(d) [Z] is compact and does not meet [T0 ]. It contains a real-analytic disc of dimension

two whose members are pairwise not permutationally unitarily equivalent, and every

member of [Z] is a limit in T of members of [Z] not permutationally unitarily equivalent

to it.
By Theorem 1.2 every triplet has a clock, so every triplet lies in exactly one of [Z] and [T0 ],
and the triplets with property P are those of [Z].

~~~text
Proof. (b). Let K = KS(p) , so that κk = igk /|gk | (the paragraph before Lemma 9.6).
                                                √
Ordering the rows of K ∗ as (+, k), then (−, k), 6K ∗ = F3 XF3 with X = diag(κk ),
                                                         (︁       )︁
                                                                           F3 −XF3
~~~

which is F T (x̃, ỹ) diag(I3 , κ0 I3 ) by (2.2). Let T3 K = KΛ√with Λ diagonal; then K ∗ T3 = ΛK ∗ ,
and as S(p) commutes with T3 , the basis L = K ∗ S(p)/ 6 satisfies LT3 = ΛL. A row vector

~~~text
r with rS = ω k r, for the shift S, is a multiple of row k of F3 , and L is unbiased to I,
   √
so 6L = U F3 U1 F3 with U, U1 , V, V1 diagonal unitary. The two column blocks of L
             (︁           )︁
                V F3 V1 F3
~~~

are orthogonal,

~~~text
      √              so U U1 + V V1 = 0, that is, U1 = U Y and V1 = −V Y with Y = U U1 ;
and 6L = diag(U, V )F T (y1 /y0 , y2 /y0 ) diag(I3 , y0 I3 ) √      for Y = diag(y
                                                                               √ ∗k ). The transition
                                                           ∗            ∗
matrices of Γ(p) in cyclic order are S(p), S(p) K = 6L and 6K . So the second is
∼
= F T (y1 /y0 , y2 /y0 )∗ ∼
                          = F (y1 /y0 , y2 /y0 ) (proof of Proposition 2.9 (d)), the third is ∼  = F T (x̃, ỹ),
~~~

and S(p) ̸∼= F6 by Proposition 2.9 (c). As S(p) is a complex Hadamard matrix of the form
[29, (4.2)], Γ(p) has property P.

(a). By√ Lemma 9.5 (a) a triplet with a clock is permutationally unitarily equivalent
to (I, H/ 6, KH ) with H 2-circulant. By Lemma 9.2 (b), multiplication on both sides by
matrices diag(D, D′ ) with D and D′ scalar multiples of powers of the shift S, which commute
with T3 , carries H to S(p) for some p ∈ V if the εk are ε0 ω nk , and otherwise to F2 ⊗ A
with A a circulant complex Hadamard matrix of order three. In the first case the triplet is
equivalent to Γ(p) by Lemma 9.5 (b). In the second, a′k√= ck = ak = −c′k , so εk = −ak /ak ,

~~~text
κk = −i, and KF2 ⊗A consists of the columns of (Y2 ⊗F3 )/ 6 with Y2 = 1i −i
                                                                                   (︁ 1 )︁
                                                                                           . The transition
                            √                  √                          √             √
matrices of (I, (F2 ⊗ A)/ 6, (Y2 ⊗ F3 )/ 6) are F2 ⊗ A, (F2 Y2 / 2) ⊗ (A∗√F3 / 3) and Y2∗ ⊗ √              F3∗ .
Every complex Hadamard matrix of order two is ∼              = F2 , and A, A∗ F3 / 3 = F3 diag(ak )/ 3
~~~

and F3 = F3 are = F3 (A by Lemma 9.2 (d)); so all three are ∼

~~~text
       ∗                ∼                                                         = F2 ⊗ F3 ∼    = F6 . By
~~~

Proposition 2.9 (c) such a triplet does not have property P, so by Proposition 2.9 (d) it is
permutationally unitarily equivalent to T0 . Conversely the members of Z have the clock T3
(Lemma 9.5 (a)), and T0 has a clock by Theorem 2.8 (b): its third basis is invariant under Z,
which fixes the standard lines and permutes the columns of F6 = F T (1, 1) by (2.3), or under
T3 , which permutes the standard lines and fixes the column lines of F6 , and that matrix is a
clock of T0 . No triplet is equivalent to both, by (b), Proposition 2.9 (c) and the invariance of
property P (Proposition 2.9 (d)). For the same reasons a triplet with a clock, which lies in
[Z] or in [T0 ], has property P exactly when it lies in [Z]; this is the second assertion of (b).

For the last sentence of (a): the unitary map K ∗ carries Γ(p) to (K ∗ , L, I). As F3 =
F3 R with R the permutation matrix of l ↦→ −l, the matrices K ∗ (I2 ⊗ R) and L(I2 ⊗ R),

~~~text
which have the same √      column lines as K ∗ and L, are Szöllősi’s Z1 and Z2 , with Z1∗ Z2 =
(I2 ⊗ R)S(p)(I2 ⊗ R)/ 6 of the form [29, (4.2)], since conjugation by R keeps circulant                   √
matrices circulant. Conversely, if (I, Z1 , Z2 ) is one       of Szöllősi’s triplets with   Z ∗ Z = N/ 6,
                                                            √                                 1  2
the columns of Z1∗ are the vectors (χk ; ±ξk χk )/ 6 with           √ X = diag(ξk ), eigenvectors of T3
~~~

since χk = χ−k . So Z1∗ carries the triplet to (KN , I, N/ 6) (Lemma 9.4), and multiplying
N on both sides by diagonal matrices that are scalar on each block, as in Lemma 9.2 (c),
gives a matrix S(p); so the triplet lies in [Z] by Lemma 9.5 (b).

## PDF page 55

[Typeset page 55](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=55)

~~~text
                 TRIPLETS OF MUTUALLY UNBIASED BASES IN DIMENSION SIX                          55
~~~

(c). By Proposition 2.9 (a), (c) and (d), [T0 ] is the set of triplets whose three transition
matrices are ∼= F6 . It is the orbit of T0 under the compact group U (6) × S3 , hence compact.
By (a), the set of triplets with a clock is the disjoint union of [T0 ] and [Z], and [Z] is closed
by (d); so [T0 ] is open in it.

(d). By the paragraph before Lemma 9.6, Γ is real-analytic on a neighborhood of V in T4 .
So [Z], the image of the compact set U (6) × S3 × V under (W, π, p) ↦→ W π(Γ(p)), with π
permuting the three bases, is compact; by (a) it does not meet [T0 ].

By Lemma 9.7, Φ = (P2 , P3 ) ◦ Γ = φ ◦ α on V with φ = (P̄2 , P̄3 ) ◦ γ, continuous on
D. Over int D the roots of fα and f−α are simple and of modulus one (Lemma 9.6 (d)),
hence locally real-analytic functions of α; so through every point of V over int D there is a
real-analytic local section s of α with values in V, and φ = Φ ◦ s is real-analytic on int D. Let
α0 = 5/16 + 3i/16. As |α0 | < 1, α0 ∈ int D (Lemma 9.6 (d)), and the orderings of the three
simple roots of fα0 and of f−α0 give 36 points of V over α0 . A computation in the deposit
[21], in Arb’s ball arithmetic, encloses these roots in disjoint balls, each containing exactly
one root (Arb’s root isolation), and at each of the 36 points encloses, by forward-mode
automatic differentiation, the Jacobian matrix J of (P2 ◦ Γ, P3 ◦ Γ, Re ℓ, Im ℓ), where ℓ(p) is
the left side of (1.4), with respect to the arguments of x̄, xy, x′ and x′ y ′ . In all 36 cases
det J lies in [0.59, 0.76] or [−0.76, −0.59]. We use one of these points, p0 . So dℓ has rank
two at p0 and, near p0 , V is a real-analytic surface with tangent plane ker dℓ, on which
dΦ has rank two; as dΦ = dφ ◦ dα there, dφ(α0 ) has rank two. By the inverse function
theorem φ maps a disc ∆ ∋ α0 diffeomorphically onto an open set, and we take ∆ inside the
domain of a local section s with s(α0 ) = p0 . Then Φ = φ ◦ α is injective on the disc s(∆)
in V, on which it has rank two, and as P2 and P3 are invariants, the members of Γ(s(∆)),
a real-analytic disc of dimension two, are pairwise not equivalent. As int D is connected
(star-shaped, Lemma 9.6 (d)) and the real-analytic function det dφ does not vanish at α0 ,
the identity theorem shows that φ is constant on no nonempty open subset of int D. Let
p ∈ V and let N be a neighborhood of p in V. The point α(p) is a limit of points of int D
(Lemma 9.6 (d)), and by Rouché’s theorem there is a neighborhood N ′ of α(p) such that
for every α′ ∈ N ′ ∩ int D the roots of fα′ and f−α′ can be ordered to give a point of N
over α′ . As φ is not constant on the nonempty open set N ′ ∩ int D, it takes there a value
φ(α′ ) ̸= φ(α(p)), and the point p′ ∈ N over α′ has Φ(p′ ) ̸= Φ(p), so Γ(p′ ) is not equivalent
to Γ(p). Since Γ is continuous and the maps of permutational unitary equivalence are
homeomorphisms of T, every member of [Z] is a limit of members of [Z] not equivalent to it.

For the last sentence, Theorem 1.2 and Theorem 2.4 give every triplet a clock; then (a)

~~~text
and (b) give it.                                                                                □
~~~

(︁ 1 )︁ 9.9 (computer-assisted). Let H0 = F2 ⊗ 2F3 and

~~~text
Proposition                                                           K0 = Y2 ⊗ (D0 F3 ) with
Y2 = 1i −i   and D0 = diag(1, ω, ω), the coordinates of C ⊗ C3 ordered by (s, t) ↦→ 3s + t.
                           √       √
The triplet Texc =√(I, H0 / 6, K0 / 6) is T3 , and its complex conjugate is T0 . Every triplet
~~~

(1.2) with H1∗ H2 / 6 =∼ F2 ⊗ circ(ω, 1, 1), as is the exceptional triplet of [29, Section 4], is
permutationally unitarily equivalent to T0 .

~~~text
Proof. By (2.2), F6 = F2 ⊗ F3 = H0 , and F3 = F3 R, so H0 has the column lines of F6 . K0
                                     ∗                  ∗
has entries of modulus one and  √ K0 K0 = 6I, and F6 K0 = (F2 Y2 ) ⊗ (F3 D0 F23 ), where the
~~~

entries

~~~text
√       of F2 Y2 have modulus 2 and those√of F3 D0 F3 are 1 + 2ω and 2 + ω , of modulus
~~~

3. So Texc is a triplet containing

~~~text
                                   √ {I, F6 / 6}, √  one of the Tb . Its transition matrices in
~~~

cyclic order are F2 ⊗ F3 , (F2 Y2 / 2) ⊗ (F3∗ D0 F3 / 3) and Y2∗ ⊗ (F3 D0 ). Each is the tensor
product of a complex Hadamard

~~~text
                         √         matrix of order two, which is ∼= F2 , and one of order three
        ∼         ∗
that is = F3 (F3 D0 F3 / 3 is circulant; Lemma 9.2 (d)), so each is =     ∼ F2 ⊗ F3 ∼= F6 . By
~~~

## PDF page 56

[Typeset page 56](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=56)

~~~text
56                                       MANVIR JASWAL
~~~

Proposition 2.9 (a), Texc is T0 or T3 . A computation in the deposit [21], in exact arithmetic in
Q(ζ12 , 121/4 ) with the deposit’s 16 third bases Bb , finds that Bb∗ K0 has exactly one nonzero
entry in each row and each column for b = 3 and for no other b, and Bb∗ K0 for b = 0 only.
So Texc = T3 and Texc = T0 .

The matrix A = circ(ω, 1, 1) is a circulant complex Hadamard matrix, as 1 + ω + ω 2 = 0,

~~~text
so F2 ⊗ A ∼  =√F6 (Lemma 9.2 (d)). By the proof of Lemma 9.5          √ (a), a triplet (1.2)
                                                                                           √ with
         ∗          ∼                                               ∗
N = H1 H2 / 6 = F2 ⊗ A is carried by the unitary map H1 / 6 to (KN , I, N/ 6). By
~~~

Proposition 2.9 (c), N falls in the second case of the proof of Theorem

~~~text
                                                                    √        9.8 (a), so this triplet
~~~

is permutationally unitarily equivalent to T0 . Equality H1∗ H2 / 6 = F2 ⊗ A cannot hold: by
(2.2) the two diagonal blocks of H1∗ H2 have equal row sums, as diag(1, xr , yr ) has first entry
1, and those of F2 ⊗ A are ±(2 + ω) ̸= 0. So here [29, (4.4)] is read up to the phases of the
vectors of the two bases; for example, Texc has the lines of the triplet (1.2) with H1 = F6

~~~text
and H2 = diag(D0 , iD0 )F6 .                                                                       □
                        √        √                 √
   The matrices F2 / 2, F3 / 3 and D0 F3 /√ 3 are the matrices F2 , Hx and Hy√of [34,
~~~

(12), (16) and (17)], √ and the columns of Y2 / 2 are the vectors |0y ⟩ = (|0⟩ + i|1⟩)/ 2 and
|1y ⟩ = (|0⟩ − i|1⟩)/ 2 of [34, (11) and (42)]. So, in the coordinates of Proposition 9.9, Texc
is, basis for basis, the first of the two triplets of [34, Theorem 3], so it is permutationally
unitarily equivalent to the exceptional triplet of [29, Section 4]. A computation in the deposit
[21], in exact arithmetic in Q(ζ12 , 121/4 ), finds that the second, with this |0y ⟩, has the sets of
lines of the triplet T2 of Proposition 2.9; so it has property P (Section 2.4), is permutationally
unitarily equivalent to one of Szöllősi’s triplets [47, Theorem 4.3] (Theorem 9.8 (a)), and is
not permutationally unitarily equivalent to the first, even by an antiunitary map.

The isolated triplet [5, (30)] of Cárdenes Wuttig and Tindall is equivalent to the exceptional
triplet of [29, Section 4], as they state [5, p. 1]: in the coordinates of Proposition 9.9, it
is, up to the order of the vectors in each basis, the complex conjugate T0 of Texc , which
that proposition shows to be permutationally unitarily equivalent to the exceptional triplet.
Each triplet of their family [5, (31)] is permutationally unitarily equivalent to a triplet of
the construction (1.2), since their symmetry [5, (32)] is a clock (Theorem 1.3).
Lemma 9.10 (computer-assisted). Every triplet close enough to T0 in T is permutationally
unitarily equivalent to T0 . Hence, without Theorem 1.2, [T0 ] is open and closed in T, and
q(T0 ) is an isolated point of Q.
Proof. By Proposition 9.9 and Proposition 2.9 (a), Texc = T3 is permutationally unitarily
equivalent to T0 , so it suffices to prove the first assertion at Texc . Write 6 × 6 matrices with
entries√of modulus

~~~text
             √        one as H = (eiθjk ) and K = (eiϕjk ), with (θ, ϕ) ∈ (R/2πZ)72 . Then
~~~

(I, H/ 6, K/ 6) is a triplet exactly when the 96 real equations

~~~text
Re(HH ∗ )jk = Im(HH ∗ )jk = Re(KK ∗ )jk = Im(KK ∗ )jk = 0            (j < k),      |(H ∗ K)kl |2 = 6
~~~

hold. The torus T18 acts on the solutions by (D1 , D2 , D3 ) · (H, K) = (D1 HD2−1 , D1 KD3−1 ),
with the Dr diagonal unitary; the stabilizer of every point is the circle of the triples of equal
scalars, so the orbits are compact submanifolds of dimension 17, and their tangent spaces lie
in the kernel of the Jacobian matrix J of the equations.

Let ζ = e2πi/24 . The derivatives of (HH ∗ )jk and (KK ∗ )jk for the ordered pairs j ̸= k,
and of |(H ∗ K)kl |2 , with respect to θ and ϕ form a 96 × 72 matrix JC whose rows span over
C the same space as those of J, since the rows for (j, k) and (k, j) are complex conjugates;
so JC and J have the same rank.√At (H0 , K0 ) the entries of H0 , K0 and H0∗ K0 lie in Z[ζ]
(see the proof of Proposition 9.9; 6 = (ζ 3 + ζ −3 )(ζ 2 + ζ −2 )), and hence so do those of JC .

## PDF page 57

[Typeset page 57](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=57)

~~~text
                  TRIPLETS OF MUTUALLY UNBIASED BASES IN DIMENSION SIX                           57
~~~

A computation in the deposit [21] builds H0 and K0 exactly in Q(ζ) and finds that JC has
rank 55 over Q(ζ). So J has rank 55, and its kernel, of dimension 17, is the tangent space of
the orbit: the linearized equations at Texc have only the solutions tangent to the orbit. The
triplet has defect zero in the sense of [48, Definition 3.2], [49] adapted to triplets, and the
argument below is that of [48, Lemma 3.3] for an isolated matrix.

Choose 55 of the equations whose differentials at (H0 , K0 ) are independent. By the
implicit function theorem their common zeros near (H0 , K0 ) form a submanifold M of
dimension 17, which contains every nearby solution and a neighborhood of (H0 , K0 ) in its
orbit; this neighborhood is open in M. So there is a neighborhood N of (H0 , K0 ) in which
every solution lies in the orbit of (H0 , K0 ).

Let (X1 , X2 , X3 ) be a triplet close to Texc . As U (6) → U (6)/M

~~~text
                                                                     √ has local√sections, the bases
are the columns of unitary matrices U1 ,√    U2 , U3 √
                                                     close to I, H0 / √6 and K0 / 6, and the
                                                                                          √ unitary
~~~

map U1 carries the triplet to (I, H/ 6, K/ 6) with H = 6U1 U2 and K = 6U1−1 U3

~~~text
        −1                                                                 −1
~~~

close to H0 and K0 ; their entries have modulus one, as their columns are unbiased to the

~~~text
                                                                                     −1         −1
standard basis. For a triplet close enough,√(H, K)
                           −1
                                                       √∈ N , so (H, K) = (D1 H0 D2 , D1 K0 D3 ),
~~~

and the unitary map D1 carries (I, H/ 6, K/ 6) onto Texc .

So [T0 ] contains a neighborhood of Texc , and hence, applying the homeomorphisms of
permutational unitary equivalence, a neighborhood of each of its members: it is open. It is

~~~text
compact by Theorem 9.8 (c), hence closed, and q −1 (q(T0 )) = [T0 ] is open.                      □
~~~

Remark 9.11. We read the “in particular” sentence of [29, Conjecture 1] with “belongs to”
as “is ∼

= a member of”, and X(α), as [29, Section 4] describes it after [47], as the complex
Hadamard matrices ∼   = one of the form [29, (4.2)], not as Szöllősi’s parametrized matrices [47,
(11)]. The first case of the “in particular” sentence, triplets whose three transition matrices
lie, one each, in X(α), F (x, y) and F T (x, y), is then property P, and the triplets described in
[47] are those of [Z] (Theorem 9.8 (a)); the triplets of the isolated case are

~~~text
                                                                             √ those∗of√the class
~~~

√ T0 . With

~~~text
of            the bases written as the rows of matrices Xj , the matrices 6X1 X2 , 6X2 X3∗ ,
         ∗
   6X3 X1 of [29, Conjecture 1] are the transition matrices in cyclic order or their complex
                                                                      ∼
conjugates, which changes neither property P nor the property    √ = F∗6 (Proposition 2.9 (d));
~~~

with the bases as the columns of matrices Xj , the matrices 6Xj Xk are not the transition
matrices, and we do not treat that reading.

~~~text
9.3. The second conjecture of Matolcsi, Matszangosz,               Varga and Weiner. For a 6×6
                                                                         γ
matrix M with nonzero entries and γ ∈ Z6 let gM (γ) = k j Mjkj and GM (γ) = |gM (γ)|2 ,
                                                              ∑︁ ∏︁
~~~

~~~text
as in [29, (4.7)]; let γ1 = (1, 1, 1, −1, −1, −1) and γ2 = 3γ1 , and let S6 act on Z6 by permuting
                                                                                           √
the coordinates. In this subsection a transition matrix of a triplet is a matrix 6 U ∗ V ,
~~~

for two different bases U and V of the triplet, or its entrywise conjugate. This covers the

~~~text
transition matrices in cyclic order of Section 2.4 and, with either √      convention for the inner
~~~

product, the matrix that [29, (2.1)] assigns to U and V : it is 6 U ∗ V for the inner product
of [29], antilinear in its first argument [29, (3.2) and p. 8], and its entrywise conjugate for
the

~~~text
√ other.     With the vectors √ of the bases as the rows of matrices Yj instead, the products
~~~

6Yj∗ Yk are the matrices 6 Uj Uk∗ or their entrywise conjugates; these need not be complex
Hadamard and can have zero entries, so g need not be defined for them.

On [29, p. 15], Matolcsi, Matszangosz, Varga and Weiner turn to properties of the

~~~text
Hadamard cubes [29, Section 3] of the triplets of their construction,√      (1.2)√here. They
                                                                                          √ conjec-
~~~

ture that for every triplet (X1 , X2 , X3 ) the three matrices H = 6X1∗ X2 , 6X2∗ X3 , 6X3∗ X1
satisfy GH (πγ1 ) = 0 and GH (πγ2 ) GH ∗ (πγ2 ) = 0 for all π ∈ S6 [29, Conjecture 2], and, with

## PDF page 58

[Typeset page 58](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=58)

~~~text
58                                          MANVIR JASWAL
~~~

~~~text
             ∑︁
G
˜︁ H (γ) =
              π∈S6 GH (πγ), they state the identity
                             ∑︂(︂                                    )︂
                                    G
                                    ˜︁ H (γ1 ) + G
                                                 ˜︁ H (γ2 ) G
                                                            ˜︁ H ∗ (γ2 ) = 0,
                             H
summed over the same three matrices [29, (4.8) and (4.9)]. As GH ≥ 0, this identity
~~~

says that GH (πγ1 ) = 0 for all H and π and that, for each H, GH (πγ2 ) = 0 for all π or
GH ∗ (πγ2 ) = 0 for all π; the conjecture asks for the latter only for each π separately, which
is weaker. For a single complex Hadamard matrix H of order six, gH (πγ1 ) = 0 for all
π whenever H is not equivalent in the usual sense to Tao’s matrix S6 [42, Theorem 1.1],
as Matolcsi, Ruzsa and Weiner had conjectured [30, Conjecture 2.3]; see also [5, Proposi-
tion S.8] for a different proof. Maxwell and Brierley [33, Theorem 4.1] had proved it for
the matrices of Karlsson’s three-parameter family [25]. For complex Hadamard matrices
M of order six whose four 3 × 3 blocks are circulant, the equations gM (γ) = gM ∗ (γ) = 0
for γ = γ1 and γ = γ2 , which for those of them in Proposition 9.12 (b) are the case
π = 1 there, were posted with a proof in the public repository mio-qwq/math on Octo-
ber 8, 2026 [37, direct-circulant-character.md], and a triplet in which one transition
matrix H satisfies gH (γ2 ) = 0 ̸= gH ∗ (γ2 ), as in Remark 9.13, on October 9, 2026 [37,
fourier-character-asymmetry.md]. The statement of Proposition 9.12 (b) was posted
with a proof in the public repository dbccpage/theory_of_finite_quantum_mechanics

~~~text
on October 18, 2026 [8, SZOLLOSI_2CIRCULANT_PROOF.md].     √
~~~

Since the pair formed by the standard basis √ and   S6 / 6 lies in no triplet [3, Section 4.1],
no transition matrix of a triplet is ∼= S6 : if 6 U ∗ V or its entrywise conjugate were ∼   = S6 ,
Lemma 3.1 (c) and (b), applied√ to the triplet or to its complex conjugate, would carry it to
a triplet containing {I, S6 / 6}. Hence [42, Theorem 1.1], whose matrix T is S6 with rows
and columns 3 and 5 (numbered from 0) exchanged [42, Section 4], or [5, Proposition S.8],
gives the condition on γ1 in [29, Conjecture 2] for every triplet of mutually unbiased bases
of C6 , without Theorem 1.2; [3, Section 4.1] and [42, Theorem 1.1] are computer-assisted.
Proposition 9.12.
 (a) For all x, y ∈ T and π ∈ S6 , gF T (x,y) (πγ1 ) = gF (x,y) (πγ1 ) = gF (x,y) (πγ2 ) = 0, and

gF T (x,y) (πγ2 ) is 0 or one of 3(1 − x±6 ), 3(1 − y ±6 ), 3(1 − x±6 y ∓6 ).

~~~text
 (b) For every matrix M = BA∗ −A    B
                              (︁           )︁
                                      ∗ with A, B circulant with entries in T (the form [29,
     (4.2)], which includes (1.3)) and all π, gM (πγ1 ) = gM (πγ2 ) = gM T (πγ1 ) = gM T (πγ2 ) =
     0.
 (c) Every transition matrix H of a triplet with a clock satisfies GH (πγ1 ) = GH ∗ (πγ1 ) = 0
~~~

for all π, and GH (πγ2 ) = 0 for all π or GH ∗ (πγ2 ) = 0 for all π.
So [29, Conjecture 2] and the identity [29, (4.9)] hold for every triplet with a clock, for every
order of its bases and with either convention in [29, (2.1)], and so, by Theorem 1.2, for every

~~~text
triplet of mutually unbiased bases of C6 .
                  ∑︁
Proof. Since j γj = 0, multiplying a column of M by a nonzero number does not change
~~~

gM (γ), multiplying a row multiplies it by a nonzero number, permuting the columns does not
change it, and permuting the rows replaces γ by a permutation of it; and gM = gM . So the
condition that gM (πγ) = 0 for all π does not change under ∼

~~~text
                                                           = or under entrywise conjugation,
and neither does the same condition for M T , as (P1 D1 M D2 P2 )T = P2T D2 M T D1 P1T and
  T
M = M T . As gM ∗ = gM T , we have GH ∗ = |gH T |2 . So the conditions in (c) are conditions
~~~

on gH and gH T ; they do not change when H is replaced by H ∗ , by its entrywise conjugate or

## PDF page 59

[Typeset page 59](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=59)

~~~text
                   TRIPLETS OF MUTUALLY UNBIASED BASES IN DIMENSION SIX                                  59
~~~

by a matrix ∼  = H. Let m ∈ {1, 3} and γ = π(mγ1 ); index rows and columns as (a, b) ↦→ 3a+b,
a ∈ {0, 1}, b ∈ Z/3.

~~~text
   (a) By (1.1), F T (x, y)(a,b),(c,k) = (−1)ac ebc ω −bk with e = (1, x, y). Let nb = γ(0,b) +
                    ∑︁            ∑︁
γ(1,b) and N = b bnb ; as b γ(1,b) is odd, the product over the rows for column (c, k)
is (−1)c (xn1 y n2 )c ω −kN , and gF T (x,y) (γ) = (1 − xn1 y n2 ) k ω −kN . Either n = 0, or n is a
                                                                  ∑︁
~~~

permutation of (2m, −2m, 0) and N is one of ±2m, ±4m. For m = 1 this gives 0; for m = 3 it
gives 0 or 3(1−xn1 y n2 ) with xn1 y n2 ∈ {x±6 , y ±6 , x±6 y ∓6 }. For F (x, y) = F T (x, y)T , the sum

~~~text
gF (x,y) (γ) runs over the rows of F T (x, y), with the exponents γ on its columns. The product
                                        ′
along row (a, b) is (−1)as ebs ω −bN with s = k γ(1,k) , which is odd, and N ′ = c,k kγ(c,k) ,
                                                    ∑︁                                      ∑︁
~~~

so the terms of the rows (0, b) and (1, b) cancel.

(b) With A = circ(α) and B = circ(β), where circ(w)jk = wk−j , the entries of M are

~~~text
                −1             −1
                      and −αj−k
                                                                                                   ∑︁
αk−j , βk−j , βj−k                 in the four blocks. Write uj = γ(0,j) and vj = γ(1,j) . As j vj
                                                           u     −v
                                                                  j                     u    −v
is odd, gM (γ) = k Pk − k Qk with Pk = j αk−j                        βj−kj and Qk = j βk−j j
                                                                                             αj−kj . If u is
                    ∑︁         ∑︁                     ∏︁                          ∏︁
~~~

constant, Pk = Qk . Otherwise, for some ε = ±1, uj = εm except up = −εm and vj = −εm

~~~text
except vq = εm, and with c = (α0 α1 α2 β0 β1 β2 )εm , k Pk = c i (αi βq−p−i )−2εm = k Qk
                                                                   ∑︁         ∑︁                     ∑︁
~~~

(put i = k − p, respectively i = q − k). Finally M T has the same form, with α−i and βi−1 in
place of αi and βi .

~~~text
   (c) By Theorem   √ 2.4 (b), √ a triplet with a clock        is permutationally unitarily equivalent to
a  triplet {I, H   /   6, H  /  6}   with    H   =  D   F  T (x , y ), so by Lemma 3.1 (d) each matrix
√ ∗              1         2                  r       r         r r                                      √
  6 U V for two different bases U and V of the first triplet is ∼             = one of H1 , H2 , H1∗ H2 /√ 6
~~~

and their adjoints. By the first paragraph it suffices to prove (c) for H1 , H2 and H1∗ H2 / 6.

~~~text
As Hr ∼ = F T (xr , yr )√and HrT ∼  = F (xr , yr ), (a) gives (c) for Hr , with the second alternative.
                ∗
The matrix H1 H2 / 6 is a 2-circulant complex Hadamard matrix by Theorem 2.4 (a), hence
~~~

by Lemma 9.2 ∼   = F6 = F T (1, 1) or ∼   = a matrix (1.3). In both cases g of the matrix and of its

~~~text
transpose√  vanishes    at all πγ 1  and   πγ2 , by (a) with x = y = 1 and by (b); this gives (c) for
   ∗
H1 H2 / 6.                                                                                       √ ∗
~~~

√ Let∗ (X1 ,√X2 , X∗

~~~text
                     3 ) be a triplet with a clock, in any order. By (c), applied to                6X1 X2 ,
~~~

6X2 X3 , 6X3 X1 or to their entrywise conjugates, each of these matrices H satisfies

~~~text
GH (πγ1 ) = 0 for all π, and G     ˜︁ H (γ2 ) = 0 or G ˜︁ H ∗ (γ2 ) = 0; this gives [29, Conjecture 2] and
the identity [29, (4.9)]. By Theorem 1.2 and Theorem 2.4, every triplet has a clock.                      □
~~~

Remark 9.13. The condition on γ2 in [29, Conjecture 2] cannot be strengthened to GH (πγ2 ) =
0 for all three matrices H and all π, nor to GH ∗ (πγ2 ) = 0 for all of them. Let x, y ∈ T with
(x6 , y 6 ) ̸= (1, 1). By the

~~~text
                            √ “if” direction of Corollary 1.5, which holds without Theorem √ 1.2,
the pair {I,     F T (x, y)/ 6} lies in a triplet (X , X , X ) with X = I and X = F T (x, y)/ 6,
               √                                    1   2   3        1         2
~~~

and H = 6X1∗ X2 = F T (x, y). By Proposition 9.12 (a), GH ∗ (πγ2 ) = |gF (x,y) (πγ2 )|2 = 0
for all π, while the vectors γ = πγ2 with n = (−6, 6, 0) and n = (−6, 0, 6) in its proof give
gH (γ) = 3(1 − x6 ) and gH (γ) = 3(1 − y 6 ), which are not both 0. With the first two bases
exchanged, H = F T (x, y)∗ , and the roles of H and H ∗ are exchanged.
9.4. Two questions. We end with two questions. First, Theorem 1.2 rests on computation,
and its reformulation (Theorem 2.4) asks for a reason: is there a proof without computation
that every triplet of mutually unbiased bases of C6 has a clock? The rigidity proved here
(Proposition 6.2) is local, near the Fourier family. Second, which values of Szöllősi’s parameter
α give permutationally unitarily equivalent triplets? An answer would show whether the
triplets of the first case, up to equivalence, form a two-parameter family in a stronger sense
than that of Lemma 9.7.

## PDF page 60

[Typeset page 60](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=60)

~~~text
60                                     MANVIR JASWAL
~~~

~~~text
                              Appendix A. Computations
~~~

A.1. Hypotheses. The proof assumes that the computers and the software that ran its
programs worked as specified, and that the deposit [21] documents those runs: the processors
and operating systems of the servers, the compilers, CPython 3.12, NumPy and the systems
of exact and ball arithmetic (Python’s integers and fractions, python-flint 0.8.0 with Arb
and FLINT, PARI/GP, and SageMath with Singular) did what they are documented to do;
binary64 arithmetic, where the proof uses it, rounded to nearest, ties to even; and each run
ran the program that the deposit’s README names for it, with the arguments that the
README gives, and other processes acted on it only as the README states. We assume
these in the full form that the README states, clause by clause, which is the form the
proofs use: a clause on exact arithmetic and CPython, (F) on Arb, FLINT and the compiled
programs, (H1) on binary64 arithmetic, (H-np) on NumPy, and (Runs) and (St) on the runs
and their files. Three further hypotheses are about the values that the runs computed:
(K): At the leaves and branches that the deposit’s README lists for (K), the binary64

~~~text
        upper bound that the interface checker (Appendix A.3) computes for the largest
        ratio, over the rows of the inclusion in its Krawczyk test (Lemma 6.3), of the left
        side to the right side is at most 1 − 2−51 .
~~~

(HT ): In the cases that the deposit’s README lists for HT , no binary64 entry of the matrix

~~~text
        T of a record or of a sub-root equals −235 : the Stage C checker (Appendix A.3)
        scales these entries to 64-bit integers, which sends −235 to −263 , the one value at
        which its test for overflow is not exact.
~~~

(O): In the computations in which (H1) states that binary64 arithmetic rounds to nearest,

~~~text
        no binary64 operation overflows, except as (H1) states; and no arithmetic on 64-bit
        integers to which (H-np) applies overflows.
~~~

A statement marked computer-assisted assumes these hypotheses, and so does every conse-
quence of one. The interface checker accepts a branch only when, in ball arithmetic, every
row of its inclusion holds, so the ratio in (K) is below 1 before it is rounded up to binary64;
(K) asks in addition for the margin 2−51 , because one bound in the left side can fall short by
a factor 1 + 2−52 at a rounding tie. The files of the sub-roots in (HT ) are not in the deposit;
the output of a scan of them (stagec-checker/post/c4209/ht4209.out) finds every entry
below 0.34 in modulus.
A.2. Independent checks. An independent check is a program, written without the code
of the run, that proves the same finite statement again from the stored inputs and outputs.
For the refinements and Stage A of Proposition 4.1, the exclusions of Proposition 4.3,
Theorem 5.1, the Stage C checker and the interface checker (Appendix A.3), it also takes
as untrusted input the output of the code that proposes (a copy of the run’s code or, for
Stage A, a program built on it), which may run in the checker’s own process, and proves it
again. Every computer-assisted statement has an independent check except Proposition 8.2,
the tests of Lemma 8.7 on 31 records, and the computation after the proof of Proposition 9.9
on the second triplet of [34, Theorem 3]; in Proposition 8.10 the covers and coverage of two
records are checked only by the exact programs written with the runs. Of these exceptions,
Proposition 8.2, the tests of Lemma 8.7 and the covers and coverage of the two records of
Proposition 8.10 enter the proof of Theorem 1.2; the computation on the second triplet
does not. The README of the deposit gives, for each computer-assisted statement, the
arithmetic that its proof uses and its independent checks.

## PDF page 61

[Typeset page 61](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=61)

~~~text
                 TRIPLETS OF MUTUALLY UNBIASED BASES IN DIMENSION SIX                           61
~~~

A.3. The runs for the criteria. Theorems 6.12, 7.2 and 8.9 are realized as follows. On
the relabeled record R′ , the sub-root driver runs Stage C with the schedule of Section 4.3
and then, as in Section 6.4, on the cubes of the grid of half-width h1 = 2−8 and their dyadic
subdivisions down to level L ≤ 3, each with its sub-root. If it leaves nothing unresolved, it
proposes either that the whole record has no six-clique, or a list of candidate cubes, each
with a sub-root, every other cube being excluded by Stage C. The Stage C checker proves
in ball and exact arithmetic that no member of the record has a third basis, or that the
conclusion of Lemma 6.9 holds for the list, and the Root checker certifies the record and
every sub-root. A relabeled record keeps the constants ω, r and rH of its record; for record
5020 of Proposition 6.13 and seven records of Proposition 8.10, relabeled in another way, a
program checks by exact comparison of binary64 values that the result is a record R′ as in
Theorem 6.12.

On a candidate cube Q(c∗ , h∗ ) the interface program proposes and the interface checker
decides, in one line of output for the cube; this line of output, which the proof uses, is the
cube’s accepted line. The checker reads the cube and its sub-root, takes the branches and the
data of each cell from the program, and tests them in ball arithmetic against the conditions
of Section 6.5; before its first test, the checker confirms that the constant 2−51 of its chart
computations is exact. A cell (x, e, ρ) has box x + e + [−ρ, ρ]4 (exact sum), where x is the
center of its sub-root cube, e the offset and ρ the half-width, all binary64. The first cell has
x = c∗ , e = 0 and ρ a little above h∗ , and a cell that is not a leaf is split into 16 children of
half-width a little above ρ/2; that the first box contains the cube and that the children cover
their parent’s box are tested in exact rational arithmetic. A leaf either has its box outside
the ball ∥η∥ ≤ rH of Section 6.4 (an exact test), so that it holds no member, or is excluded,
decided, routed (Proposition 7.1) or decided through the chart (Proposition 8.8); the leaves
of the last four kinds together hold the cube in the sense of Section 6.5. A cube near F6
may instead be accepted as a whole, with no cells, by Lemma 8.7 with ρ = 1999/10000 in
the lemma. The counts in Sections 6, 7 and 8 are those of the accepted lines.
A.4. Software and deposit. The runs used Python 3.12, NumPy 2.5.2, python-flint 0.8.0
[53] with FLINT 3.3.1 [51], PARI/GP 2.17.3 [52], SageMath 10.9 [54] with Singular 4.4.1 [9],
and giac 1.9 [44]. The deposit [21] holds the programs of the runs and their logs, inputs and
outputs. Its README gives each run’s program and arguments and cites the files taken
unchanged from [20]; for the files that runs read but the deposit does not hold (chiefly the
sub-root files of the Root checker and the stored chart files of the interface runs), it says
how these files are made again. It also gives the counts, run tables and case listings that
this paper summarizes.
A.5. Particular runs. Proposition 8.2. Four steps use routines of the C library or of
NumPy: a bound of ∥A∥2 formed with the C library’s power function, valid whatever that
function returns (if it is not finite, another bound is used); the constant 2−51 of the dyadic
sub-boxes, formed with that function; the bounds of matrix norms from NumPy’s singular
value decomposition, certified in ball arithmetic up to their sign; and NumPy’s test for a
zero matrix in the bisections of the injectivity and value tests. Each computation on a chart
cell was repeated by processes that printed this constant, exactly 2−51 , and checked at every
call that each of these norm bounds is positive and that each test for a zero matrix is decided
exactly. The repetitions reproduced the recorded outputs, which are what the proof uses, so
those outputs rest only on the hypotheses of Appendix A.1.

## PDF page 62

[Typeset page 62](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=62)

~~~text
62                                               MANVIR JASWAL
~~~

Theorem 8.6. A repetition of the first program of the proof found each of the 3,456 bounds
of spectral norms from NumPy’s singular value decomposition positive and reproduced the
recorded output.

~~~text
                                  Appendix B. The Fourier fiber
~~~

This appendix

~~~text
             √ proves Theorem 2.8. Appendix B.1 turns the common unbiased lines of
     T
{I, F (x, y)/ 6} into the real solutions of a polynomial system in three angles; Appendix B.2
~~~

shows that, at the points of part (a), every third basis is a Kramers basis or meets each
orbit of Z in at most one line; Appendix B.3 reduces the parameters, by symmetries, to
a fundamental domain; Appendix B.5 shows in ball arithmetic that the system has at
most 16 real solutions there and that no third basis is of the second kind, using the fold
lemma of Appendix B.4 near two vertices of the domain, where pairs of solutions merge;
and Appendix B.6 assembles the proof, with an exact computation at the twelve points of
part (b).
  Throughout, x = eiα and y = eiβ with α, β ∈ R, d = (1, x, y), E = diag(d) as in (2.2), and

~~~text
                           e = (e0 , e1 , e2 ) = (d0 d1 , d1 d2 , d2 d0 ) = (x̄, xȳ, y),
                                            (︁                                                  )︁
                   η = (η0 , η1 , η2 ) = cos(2β − α), cos(α + β), cos(2α − β) ,
~~~

so that ηj = Re(ej+2 ej+1 ), indices

~~~text
                                   √        taken modulo 3. Let V (x, y) be the set of common
                             T
            √ of {I, F (x, y)/ 6}. A line unbiased to the standard basis has a representative
~~~

unbiased lines
v = (a; b)/ 6 with a, b ∈ T3 , and its ratio vector ν = (bj /aj )j ∈ T3 depends only on the line.
Powers of Z are written Z q , q ∈ Z/3.

The F6 -type points, those excluded in Theorem 2.8 (a), are the (x, y) with (x2 , y 2 ) ∈
{(1, 1), (ω, ω 2 ), (ω 2 , ω)}. They are the points at which e0 , e1 , e2 are equal up to sign, since
e20 = e21 = e22 means x̄2 = x2 ȳ 2 = y 2 , that is, y 2 = x̄2 and x6 = 1. In the coordinates (α, β)
they form the lattice

~~~text
                                       Λ = Z(π, 0) + Z(− π3 , π3 ),
~~~

which contains πZ2 with index 3.

~~~text
B.1. The reduction. For u ∈ C3 let gk be column k of F3 . Then
                           ∑︂                                                               ∑︂
           |⟨gk , u⟩|2 =          ω (j−l)k uj ul = ∥u∥2 + 2 Re(ω k Ru ),         Ru =            uj uj+1 ,   (B.1)
                            j,l                                                             j
~~~

so |⟨gk , u⟩|2 = 6 for k = 0, 1, 2 if and only if ∥u∥2 = 6 and Ru = 0: the sum over k gives

~~~text
∥u∥2 = 6, and then Re Ru = Re(ωRu ) = 0 forces Ru = 0. This is [18, Lemma 2.1].
                                √
Lemma B.1. Let v = (a; b)/ 6 with a, b ∈ T3 , a0 = 1, ratio vector ν, and put tj = aj aj+1 ,
~~~

so that t ∈ T3 , t0 t1 t2 = 1 and a = (1, t0 , t0 t1 ); conversely every pair (ν, t) ∈ T3 × T3 with
t0 t1 t2 = 1 comes from exactly one such v. Put

~~~text
                     pj = (1 + νj )(1 + νj+1 ),              qj = (1 − νj )(1 − νj+1 ),
                   m = (p1 e2 q2 − p2 e1 q1 , p2 e0 q0 − p0 e2 q2 , p0 e1 q1 − p1 e0 q0 ).
                                                                     ∑︁                              ∑︁
 (a) The line of v lies in V (x, y) if and only if (R0) j Re νj = 0, (R1) j tj pj = 0 and
           ∑︁
     (R2) j tj ej qj = 0.
~~~

(b) If the line of v lies in V (x, y), no entry of ν is 1 or −1.
 (c) Let (x, y) not be an F6 -type point, and let ν ∈ T3 satisfy (R0). Then m =  ̸ 0, and

the lines of V (x, y) with ratio vector ν are three lines forming one orbit of Z if

|m0 | = |m1 | = |m2 |, and there are none otherwise.

## PDF page 63

[Typeset page 63](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=63)

~~~text
                  TRIPLETS OF MUTUALLY UNBIASED BASES IN DIMENSION SIX                               63
~~~

~~~text
 (d) With νj = Cj + iSj , |mj |2 = 32Nj , where
                                     2     (︁                         )︁
                               Nj = Sj+2 1 − Cj Cj+1 − ηj Sj Sj+1 .
~~~

Hence, if (x, y) is not an F6 -type point, |V (x, y)| is three times the number of real

solutions (C, S) ∈ R6 of the system

~~~text
       Σ(η) :       Cj2 + Sj2 = 1 (j ∈ Z/3),        C0 + C1 + C2 = 0,          N0 = N1 = N2 .
~~~

Proof. (a) With the columns ck = (gk ; gk ) and c′k = (Egk ; −Egk ) of F T (x, y), ⟨ck , (a; b)⟩ =
⟨gk , u+ ⟩ and ⟨c′k , (a; b)⟩ = ⟨gk , u− ⟩ for u+ = a + b and u− = E(a − b) (as in [18, Section

~~~text
                                                                                            √       2.1]
and [35, Section 2.2]), and the √                                                  T
                                          line is unbiased to the columns of F (x, y)/ 6 if and
                                                                               −
only if all these have modulus 6. Now u+              j = aj (1 + νj ) and uj = dj aj (1 − νj ), so
∥u± ∥2 = 6 ± 2 j Re νj , Ru+ = j tj pj and Ru− = j dj dj+1 tj qj = j tj ej qj , and (B.1)
                  ∑︁                     ∑︁                   ∑︁                 ∑︁
~~~

gives the claim. This is [18, Lemma 2.2]: in the order of√coordinates of the proof of the
counts after Proposition 2.10, its vector u = (1, c1 , . . . , c5 )/ 6, with cj ∈ T (not the columns
above), is v with a = (1, c4 , c2 ) and b = (c3 , c1 , c5 ), and (R0)–(R2) are its (15), (12) and
(14).

~~~text
   (b) If νk = −1, then pk = pk−1            = 0, and (R1) leaves tk+1 pk+1 = 0, so νk+1 = −1 or
νk+2 = −1; two entries −1 give j Re νj ≤ −1, against (R0). If νk = 1, the same argument
                                       ∑︁
~~~

~~~text
with q and (R2) gives j Re νj ≥ 1.
                             ∑︁
~~~

(c) First, p and e ◦ q = (ej qj )j are linearly independent. By (R0) at most one entry of ν
is −1 and at most one is 1. If no entry is ±1, write νj = eiψj and τj = tan(ψj /2) ∈ R \ {0};
then (1 − νj )/(1 + νj ) = −iτj , so p has no zero entry and qj /pj = τj τj+1 is real, and e ◦ q = µp
would make every ej = µpj /qj a real multiple of µ, which is excluded. If νk = −1, then
pk = pk−1 = 0 ̸= pk+1 , and e ◦ q ∈ Cp would need qk = qk−1 = 0, that is νk+1 = νk−1 = 1,
against (R0); the case νk = 1 is the same with p and q exchanged. So the solutions t ∈ C3 of

~~~text
(R1) and (R2) form the line Cm, and m =         ̸ 0. A solution with t ∈ T3 and t0 t1 t2 = 1 is t = λm
                                           3
with |λ||mj | = 1 for each j and λ m0 m1 m2 = 1: there is none unless |m0 | = |m1 | = |m2 |,
~~~

and then there are exactly the three cube roots λ of 1/(m0 m1 m2 ). Replacing λ by ωλ
multiplies t by ω, hence a and b = ν ◦ a by (1, ω, ω 2 ), (︁which is the action of Z.

~~~text
   (d) Since |1±νj |2 = 2±2Cj , |p1 q2 |2 +|p2 q1 |2 = 16S22 (1+C1 )(1−C0 )+(1+C0 )(1−C1 ) =
                                                                                                    )︁
~~~

32S22 (1 − C0 C1 ), and p1 q2 p2 q1 = [(1 + ν1 )(1 − ν1 )] [(1 − ν0 )(1 + ν0 )] [(1 + ν2 )(1 − ν2 )]2 =
(−2iS1 )(−2iS0 )(2iS2 )2 = 16S0 S1 S22 . So |m0 |2 = |p1 q2 |2 + |p2 q1 |2 − 2 Re(e2 e1 ) 16S0 S1 S22 =
32N0 , and the other two follow by shifting∑︁the indices. The real points of the circle equations
correspond bijectively to ν ∈ T3 , (R0) is j Cj = 0, and by (c) each solution of Σ(η) carries

~~~text
exactly three lines and each line of V (x, y) comes from one.                                          □
~~~

B.2. Kramers bases and the other third bases. Let X(a; b) = (b; a), which is the map
V 3 of [18, (39)] in their order of coordinates. The maps Z, J and X map the lines of the
standard basis to lines of the standard basis, and the column lines of F T (x, y) to column
lines: for Z and J this is the proof of Proposition 2.6, and Xck = ck , Xc′k = −c′k . Modulo
scalars they generate a group of twelve maps of lines, Z q J s X r , with Z 3 = 1, J 2 = −1,
X 2 = 1, JZ = Z −1 J, ZX = XZ and XJ = −JX; the twelve are distinct, since Z q X r is a
scalar only for q = r = 0 and J is antiunitary.

## PDF page 64

[Typeset page 64](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=64)

~~~text
64                                             MANVIR JASWAL
                                √
Lemma B.2. Let v = (a; b)/ 6 represent a line of V (x, y) with ratio vector ν. Then Zv,
~~~

Jv and Xv represent lines of V (x, y) with ratio vectors ν, −ν and ν, and Xv ⊥ v. The
Kramers basis K(v) = {Z q v, Z q Jv : q ∈ Z/3} satisfies K(u) = K(v) for every u ∈ K(v), so

~~~text
the Kramers bases partition V (x, y).
                                                              √
Proof. The first claim is the remark above. Jv = (E b̄; −Eā)/ 6 has ratio vector (−aj /bj )j =
−ν, and Xv has ratio vector ν. ⟨v, Xv⟩ = 13 j Re(aj bj ) = 13 j Re νj = 0 by Lemma B.1 (a);
                                             ∑︁               ∑︁
~~~

this is part of [18, Corollary 4.7]. For u = Z q v we have Ju = Z −q Jv, and for u = Z q Jv we

~~~text
have Ju = −Z −q v; so K(u) = K(v).                                                            □
~~~

For the next lemma write the entries of a line of V (x, y) in half-angle form, aj =

~~~text
                                                                             ψ     ψ
~~~

ζj e−iψj /2 and bj = ζj eiψj /2 with ζj ∈ T and νj = eiψj , and put Pj = cos 2j cos j+1

~~~text
                                                                                     2 , Qj =
     ψj     ψj+1
~~~

sin 2 sin 2 and ζ̃j = ζj ζj+1 . A direct computation gives tj pj = 4Pj ζ̃j and tj qj = 4Qj ζ̃j ,

~~~text
so (R0)–(R2) read
                     ∑︁                        ∑︁                     ∑︁
                        j cos ψj = 0,            j Pj ζ̃j = 0,         j Qj ej ζ̃j = 0,       (B.2)
~~~

and by Lemma B.1 (b) no Pj or Qj vanishes.
Lemma B.3. Let (x, y) not be an F6 -type point, and let v, w represent lines of V (x, y) with
w ⊥ Z q1 v and w ⊥ Z q2 v for some q1 ̸= q2 . Then the line of w lies in K(v).

~~~text
Proof. Expand w = q βq Z q v + q βq′ Z q Jv in the orthonormal basis K(v) (Proposition 2.6),
                      ∑︁             ∑︁
~~~

~~~text
put β̂(j) = q βq ω qj and define β̂ ′ likewise. In the slice of the coordinates (0, j), (1, j) the
             ∑︁
                                                        √                             √
vectors Z q v and Z q Jv are ω qj times vj = (aj , bj )/ 6 and (Jv)j = dj (bj , −aj )/ 6, which
are orthogonal of squared norm 13 . So wj = β̂(j)vj + β̂ ′ (j)(Jv)j , and since every coordinate
                       √
of w has modulus 1/ 6,
                  |β̂(j)|2 + |β̂ ′ (j)|2 = 1                Re β̂(j) β̂ ′ (j) dj ζj2 = 0,
                                                                 (︁                )︁
                                                    and
~~~

the second because 6(|w(0,j) |2 − |w(1,j) |2 ) = 4 Re(β̂(j)β̂ ′ (j) dj aj bj ) and aj bj = ζj2 . The
hypothesis gives βq1 = βq2 = 0, so β̂(j) = βω qj with q the third index and β = βq , and
|β̂ ′ (j)| = ρ′ = (1 − |β|2 )1/2 for every j.

If β = 0, then wj is a multiple of (Jv)j for each j, so w has the ratio vector of Jv,
and by Lemma B.1 (c) its line is in the Z-orbit of the line of Jv. If |β| = 1, then β̂ ′ = 0,
so β ′ = 0 and w = βZ q v. Otherwise 0 < |β| < 1, and the second identity gives β̂ ′ (j) =
−iεj ρ′ (β/|β|)ω qj dj ζj2 with εj ∈ {±1}. Substituting, with τ = ρ′ /|β| and ϕ = arctan τ ∈

~~~text
(0, π/2),
                                                                                            √
           w(0,j) = c ω qj ζj e−i(ψj /2+εj ϕ) , w(1,j) = c ω qj ζj ei(ψj /2+εj ϕ) , |c| = 1/ 6.
So w has half-angles ψj′ /2 = ψj /2 + εj ϕ and ζ̃ ′ = ω q ζ̃, and (B.2) holds for v and for w. If
                                                                              ∑︁
Re ζ̃ and Im ζ̃ are linearly independent over R, the real solutions z of j zj ζ̃j = 0 form a
line, so P ′ = κP ; as no entry vanishes, cos2 (ψj′ /2) = κ cos2 (ψj /2) for each j (for instance
     ψ′
cos2 20 = P0′ P2′ /P1′ ), and j cos2 (ψj /2) = 32 for both lines by (R0), so κ = 1. If they are
                             ∑︁
~~~

dependent, then ζ̃ ∈ λR3 for some λ; if also e ◦ ζ̃ ∈ λ′ R3 , every ej is a real multiple of λ′ /λ,

~~~text
which is excluded, so the real solutions of j zj ej ζ̃j = 0 form a line, Q′ = κ′ Q, and as
                                                 ∑︁
~~~

before sin2 (ψj′ /2) = sin2 (ψj /2). In both cases ψj /2 + εj ϕ ≡ ±ψj /2 (mod π). The sign + is

~~~text
impossible
∑︁
            since 0 < ϕ < π/2, so ψj ≡ −εj ϕ (mod π) and cos ψj = ± cos ϕ for each j. Then
  j cos ψj is cos ϕ times an odd integer, which is not 0, against (R0).                          □
~~~

## PDF page 65

[Typeset page 65](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=65)

~~~text
                  TRIPLETS OF MUTUALLY UNBIASED BASES IN DIMENSION SIX                                 65
                                                                                                   √
Proposition B.4. Let (x, y) not be an F6 -type point. Every third basis of {I, F T (x, y)/ 6}
~~~

is a Kramers basis or meets every orbit of Z on lines in at most one line. The Kramers
bases are exactly the third bases invariant under Z.
Proof. If a third basis K contains Z q1 v and Z q2 v with q1 = ̸ q2 , every other line of K is
orthogonal to both, so lies in K(v) by Lemma B.3; hence K ⊂ K(v), and both have six
lines. A Z-invariant third basis contains the orbit of each of its lines, which consists of three

~~~text
lines by Proposition 2.6, and Kramers bases are Z-invariant.                                   □
~~~

B.3. Symmetries. Let W be the group of affine maps of R2 generated by the translations

~~~text
by (π, 0), (0, π) and ( 2π    2π
                         3 , − 3 ) and the linear maps (α, β) ↦→ (β, α), (α, β) ↦→ (−α, β − α)
~~~

and (α, β) ↦→ (−α, −β). The translations generate Λ, and the linear maps generate a group
of order 12 that preserves Λ and the quadratic form α2 − αβ + β 2 .
Lemma B.5. For every γ ∈ W and every (α, β) there is a unitary or antiunitary map W
that carries the lines of the standard basis onto themselves and the column lines of F T (x, y)
onto those of F T (x′ , y ′ ), where (x′ , y ′ ) corresponds to γ(α, β), and with W ZW −1 a scalar
multiple of Z or of Z −1 . So W carries V (x, y) onto V (x′ , y ′ ), third bases to third bases,
orbits of Z to orbits of Z and Z-invariant third bases to Z-invariant ones. Every point of
R2 is mapped by some γ ∈ W into the triangle

~~~text
                          Ω = {(α, β) : α ≤ 0, α + β ≥ 0, β − α ≤ π3 }
~~~

with vertices (0, 0), (0, π3 ) and (− π6 , π6 ), and Ω ∩ Λ = {(0, 0)}.
  Compare [2, Section 2], where equivalences of complex Hadamard matrices divide the
parameter square of the Fourier family into 144 triangles of equal area.
Proof. It suffices to treat the generators. Write F T (d) for (2.2) with E = diag(d) for
any d ∈ T3 . Replacing x by −x exchanges the rows (0, 1) and (1, 1), and similarly
for y; this permutation commutes with Z. For a permutation σ of Z/3, which is
affine, j ↦→ uj + c, the permutation matrix Pσ satisfies Pσ F3 = F3 Mσ with Mσ mono-

~~~text
mial, so diag(Pσ , Pσ )F T (d) = F T (dσ ) diag(Mσ , Mσ ) with dσ the permuted vector, and
                              ′
Pσ diag(1, ω, ω 2 )Pσ−1 = ω c diag(1, ω, ω 2 )±1 ; with F T (λd) = F T (d) diag(I, λI) this gives the
~~~

first two linear maps, which permute (1 : x : y). Since diag(1, ω, ω 2 )F3 = F3 S with S as

~~~text
in (2.3), F T (ωx, ω 2 y) = F T (x, y) diag(I, S), which gives the translation by ( 2π      2π
                                                                                       3 , − 3 ) with
~~~

W = I. Coordinatewise conjugation carries F T (x, y) to F T (x̄, ȳ) with the columns k and
−k of each block exchanged, and√Z to Z −1 .

In the coordinates (α − β/2, 3β/2) the form becomes Euclidean, and Λ becomes a

~~~text
hexagonal lattice whose six shortest vectors are, in the coordinates (α, β), ±(− π3 , π3 ), ±( π3 , 2π
                                                                                                     3 ),
    2π π
~~~

±( 3 , 3 ); the twelve linear maps form the symmetry group of the Voronoi cell of 0, a regular
hexagon. Every point is a translate by Λ of a point of this hexagon, and the twelve maps
permute transitively the twelve triangles formed by the center, a vertex and the midpoint

~~~text
of an adjacent edge. Ω is one of them: (0, π3 ) is equidistant from 0, (− π3 , π3 ) and ( π3 , 2π    3 ),
~~~

and (− π6 , π6 ) is the midpoint of the segment from 0 to (− π3 , π3 ). The closed Voronoi cell of 0

~~~text
contains no other point of Λ.                                                                         □
~~~

B.4. The fold lemma. Near each of the vertices (0, 0) and (0, π3 ) of Ω two pairs of real
solutions of Σ(η) merge, one pair the image of the other under S ↦→ −S (at (0, π3 ) this is
Remark B.8). The following lemma counts the solutions of each pair.

## PDF page 66

[Typeset page 66](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=66)

~~~text
66                                      MANVIR JASWAL
~~~

Lemma B.6. Let K = [−R, R]2 and let G : K → R2 be a C 2 map with G(−χ) = G(χ).
Let H1 , H2 be real symmetric 2 × 2 matrices, κ = 12 min|w|=1 σmin ([H1 w, H2 w]), and L ≥
supξ∈K ∥D2 G(ξ) − (H1 , H2 )∥F , where ∥ · ∥F is the Frobenius norm of the eight entries of a
pair, which bounds the norm of the bilinear map R2 × R2 → R2 it defines. If L < κ, any
two zeros χ1 , χ2 of G in K satisfy χ2 = ±χ1 ; so G has at most two zeros in K.
Proof. Let Q(χ) = 12 (χT H1 χ, χT H2 χ) and ϵ = G − G(0) − Q. Then ϵ is even, so Dϵ(0) = 0,

~~~text
and D2 ϵ = D2 G − (H1 , H2 ); hence |Dϵ(ξ)v| = | 01 D2 ϵ(τ ξ)[ξ, v] dτ | ≤ L|ξ||v| for ξ ∈ K.
                                                       ∫︁
~~~

Let G(χ1 ) = G(χ2 ) = 0, u = χ1 − χ2 , w = χ1 + χ2 and m = max(|χ1 |, |χ2 |). The
segments [χ2 , χ1 ] and [−χ2 , χ1 ] lie in K and in the ball of radius m, and ϵ(χ2 ) = ϵ(−χ2 ), so
|ϵ(χ1 ) − ϵ(χ2 )| ≤ Lm min(|u|, |w|). On the other hand Q(χ1 ) − Q(χ2 ) = 12 (uT H1 w, uT H2 w),

~~~text
whose norm is at least κ|u||w|, and Q(χ1 ) − Q(χ2 ) = ϵ(χ2 ) − ϵ(χ1 ). If u =    ̸ 0 and w = ̸ 0,
~~~

this gives κ max(|u|, |w|) ≤ Lm, while |u| + |w| ≥ max(|u + w|, |w − u|) = 2m gives

~~~text
max(|u|, |w|) ≥ m; so κm ≤ Lm, and m = 0, a contradiction.                                      □
~~~

B.5. The computation. For ψ ∈ R3 put C = cos ψ, S = sin ψ entrywise and F(ψ; α, β) =
(C0 + C1 + C2 , N0 − N1 , N1 − N2 ), with Nj as in Lemma B.1 (d). The real solutions of Σ(η)
are the points (cos ψ, sin ψ) for the zeros ψ ∈ (R/2πZ)3 of F(·; α, β), and ψ is the vector of
ratio angles of the lines it carries. By Lemma B.1 (b) and (d) no sin ψj of a zero vanishes, so
each zero has a sign vector (sign sin ψj )j ∈ {±1}3 ; the map ψ ↦→ −ψ maps zeros to zeros
and the sign vector to its negative.
Proposition B.7 (computer-assisted). Let (α, β) ∈ Ω \ {(0, 0)}. Then:

~~~text
 (a) Σ(η) has at most 16 real solutions;
                    √
 (b) {I, F T (x, y)/ 6} has no third basis that meets every orbit of Z on lines in at most one
~~~

line.

Both parts cover Ω \ {(0, 0)} by small parameter squares and certify, on each square and
for all its parameters at once, the zeros of F for (a), and the common unbiased lines and the
pairs of them that may be orthogonal for (b). Near the vertices (0, 0) and (0, π3 ), where pairs
of zeros merge, other arguments take over: the fold lemma for (a), and for (b) a derivative
bound near (0, 0) and a separation of the merging lines from the others near (0, π3 ).

Enclosures are formed in Arb ball arithmetic at 64 bits. Box and square endpoints are
binary64 numbers, bisection tiles a box exactly, and a box [l, h] is enclosed by a ball formed
in binary64 with the enlargement 10−15 max(1, |l|, |h|), which contains it enlarged at each
end by 6.6 · 10−16 max(1, |l|, |h|), more than the rounding gaps between adjacent squares
and at region edges (at most 2.3 · 10−16 ). The tests against Ω and the excluded discs are
exact, and the fold argument’s containment tests are in ball arithmetic. The comparisons
made in binary64 (that a piece lies in a cube of Lemma 6.3, that two such cubes are disjoint,
that a box touches a face ψj = ±π), and the radii and centers that the fold argument forms
in binary64, carry margins larger than their rounding, which the deposit’s README gives
with their checks [21]; Arb bounds compared in binary64 are rounded in the safe direction
(L up, κ down). The group table of Appendix B.2 and the sign vector s, found numerically,
equal the exact ones. Every other floating-point number is used only as a proposal.
Proof of (a). Three computations cover Ω \ {(0, 0)}.
(K1) Ω minus the closed discs of radius 0.03 about (0, 0) and 0.003 about (0, π3 ) is covered

by parameter squares of side 0.005, quartered where needed. On each square P , boxes

of [−π, π]3 are bisected, and a box is discarded when some component of F excludes

## PDF page 67

[Typeset page 67](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=67)

~~~text
                  TRIPLETS OF MUTUALLY UNBIASED BASES IN DIMENSION SIX                             67
~~~

0 on the box times P ; no remaining box touches a face ψj = ±π, so every zero has

exactly one representative, interior to [−π, π]3 . The remaining boxes form clusters. For

each, Lemma 6.3 with the parameter in P gives exactly one zero of F(·; α, β) in a cube

about a numerical zero for every (α, β) ∈ P , a finer exclusion puts every zero of the

cluster in that cube, and the cubes are pairwise disjoint. Every square has exactly 16

clusters, hence at most 16 zeros for each parameter in it.
(K2) On the square of half-side 3 · 10−3 about (0, π3 ) the same procedure gives 12 clusters

with exactly one zero each, and every other remaining box lies in one of the two cubes

±ψD + [−0.12, 0.12]3 , ψD = (− π2 , − π2 , π2 ), each with at most two zeros by the fold

argument below, with κ ≥ 0.8980 and L ≤ 0.7607.
(K3) On the square of half-side 0.03 about (0, 0): 12 clusters with one zero each, and the

cubes ±ψ0 + [−0.1, 0.1]3 , ψ0 = ( π2 , π2 , π2 ), with at most two zeros each, with κ ≥ 0.5987

and L ≤ 0.4434.
A zero counted twice in (K2) or (K3) only raises the bound, so there are at most 16 zeros.

The fold argument. Let ψ ∗ ∈ {± π2 }3 , s = (sign sin ψj∗ )j and ρ < π2 . For ψ = ψ ∗ + δ in the
cube ψ ∗ +[−ρ, ρ]3 , Cj = −sj sin δj and Sj = sj cos δj = sj (1−Cj2 )1/2 , and the first component
of F vanishes if and only if sin δ2 = −s2 (s0 sin δ0 + s1 sin δ1 ). Since |δj | ≤ ρ < π2 determines
δj from sin δj , the map ψ ↦→ (sin δ0 , sin δ1 ) is injective on the zeros in the cube, and maps
them to zeros in [− sin ρ, sin ρ]2 of the map G(c0 , c1 ) = (N0 − N1 , N1 − N2 ) evaluated at
C = (−s0 c0 , −s1 c1 , s0 c0 + s1 c1 ), Sj2 = 1 − Cj2 and Sj Sj+1 = sj sj+1 ((1 − Cj2 )(1 − Cj+1

~~~text
                                                                                             2 ))1/2 .
~~~

This G is even, since C ↦→ −C changes no term. Lemma B.6 is applied with (H1 , H2 ) the

~~~text
Hessian of G at 0 for the center of the square:
                              (︄          )︄            (︄          )︄
                                 0     − 29              − 92   0
                       H1 =                 ,   H2 =                     at (0, π3 ),
                                − 92   − 29               0     9
                                                                2
                                    0 −3                     −3 0
                               (︃          )︃           (︃          )︃
                        H1 =              ,      H2 =                    at (0, 0),
                                    −3 −3                     0 3
~~~

enclosed in balls of radius at most 3·10−12 ; κ is bounded below on arcs covering the half-circle
through σmin ≥ | det |/∥ · ∥F , and L bounds ∥D2 G − (H1 , H2 )∥F , by second-order automatic
differentiation, over sub-boxes of [− sin ρ, sin ρ]2 times the square, so for every parameter in

~~~text
it. The cube about −ψ ∗ is the image of the cube about ψ ∗ under ψ ↦→ −ψ.                      □
Remark B.8. Let h = (h1 , h2 ) = (α, β − π3 ), so that D is the parameter point h = 0, and let
              √
K0 = K(v0 )/ 6, v0 = (1, 1, −eiπ/6 ; i, i, ieiπ/6 ), the Kramers basis of D whose lines have ratio
~~~

vectors ±i(1, 1, −1). By (K2) the 12 zeros of F outside the two cubes ±ψD + [−0.12, 0.12]3 ,
whose sign vectors are not ±(−1, −1, 1), continue uniquely near D; they carry 36 lines in six
Kramers bases, which tend to the six Kramers bases of D other than K0 . Near the zero
C = 0, S = ±(1, 1, −1), in the chart c = (sin δ0 , sin δ1 ) of the fold argument with ψ ∗ = ±ψD ,

~~~text
the even map G satisfies
                          √
             G(c; h) = 3 2 3 (h2 , −h1 ) + 21 (cT H1 c, cT H2 c) + O(|h|2 + |h||c|2 + |c|4 )
~~~

with H1 , H2 as above at (0, π3 ). The quadratic part maps the unit circle onto an ellipse
containing 0 in its interior, around which it turns once while the angle runs over a half-circle;
so 12 (cT H1 c, cT H2 c) = y has exactly two real solutions ±c, both nondegenerate, for every
y≠ 0. Rescaling c = |h|1/2 ĉ and the implicit function theorem give, for h = ̸ 0 small, two

~~~text
                                               1/2
~~~

zeros ±c+ (h) near 0, with |c+ | of order |h| , and by Lemma B.6, with the constants of
(K2), the cube contains no others. Write ν(c) = C + iS for the ratio vector of the zero with

## PDF page 68

[Typeset page 68](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=68)

~~~text
68                                        MANVIR JASWAL
~~~

chart coordinate c. The lines of the zeros ±c+ , with those of their images under ψ ↦→ −ψ,
form two Kramers bases K ′ and K ′′ = XK ′ , with ratio vectors ±ν(c+ ) and ±ν(c+ ); each
has one line near each line of K0 , and the two lines near a line of K0 are at distance of
order |h|1/2 . So |V (x, y)| = 48 for h =

~~~text
                                        ̸ 0 small, and as h → 0 along any path the lines with a
~~~

common limit are these six pairs; two lines of one Kramers basis, being orthogonal, never
have a common limit. Going once around D exchanges K ′ and K ′′ .
Proof of (b). By (a) and Lemma B.1 (d), |V (x, y)| ≤ 48 on Ω \ {(0, 0)}. Four computations
cover this set:
(T1) Ω minus the closed discs of radius 0.02 about (0, 0) and (0, π3 ), by squares of side 0.002,

quartered where needed, each passing the box test below;
(T2) Ω ∩ ([−0.025, 0] × [0, 0.025]) minus the closed disc of radius 10−5 about (0, 0), by squares

passing the box test;
(T3) the square [−10−5 , 10−5 ]2 minus (0, 0);
(T4) Ω ∩ ([−0.025, 0] × [1.0222, 1.0472]), by the squares of side 0.002 that meet Ω.
The parts of Ω in the two discs of (T1) lie in the windows of (T2) and (T4), since α ≤
0 ≤ −α ≤ β ≤ π3 + α ≤ π3 < 1.0472 on Ω and π3 − 0.02 > 1.0222; so the four sets cover
Ω \ {(0, 0)}.

The box test on a square P uses the lines w(θ) and the functions R(θ; H) of Section 6.3
for the matrix H obtained from F T (x, y) by the column permutation k ↦→ −k in each
half (same column lines; the six residuals sum to 0, so any five have the same zeros).
(1) For four numerically found lines, Lemma 6.3 with the parameter in P gives for every
(α, β) ∈ P exactly one zero θs in a box Xs , s = 1, . . . , 4. (2) The 48 lines g w(θs ), for
g in the group of Appendix B.2, are pairwise distinct for every parameter in P (so they
are all of V (x, y)): a pair {g w(θs ), g ′ w(θs )} with g −1 g ′ ∈ {Z ±1 , Z q J, X} is orthogonal by
Proposition 2.6 and Lemma B.2, and for every other pair the group law reduces the overlap
to some |⟨w(θs ), g w(θs′ )⟩| whose enclosure, divided by 6, has upper bound below 1. (3) The
graph on the 48 labels, with an edge where the pair is {u, gu} with g ∈ {Z ±1 , Z q J, X} or
where the enclosure of the overlap contains 0, contains the orthogonality graph of V (x, y)
for every parameter in P . (4) An exhaustive search finds no six-clique of this graph whose
six labels lie in six distinct orbits of Z.

The square (T3). The 48 lines at (0, 0) pass Lemma 6.3 on the whole square, each on
its own box, and they are pairwise distinct for every parameter in the square: every pair
of them has an overlap enclosure, divided by 6, with upper bound below 1. So at every
(α, β) ∈ Ω \ {(0, 0)} in the square they are all of V (x, y), and the graph of step (3) of the
box test on them contains the orthogonality graph of V (x, y); this graph has exactly six

~~~text
six-cliques with labels in six distinct orbits of Z. Each of them is, at (0, 0), the third basis
                                                               √
U K(v) for a Kramers basis K(v), where U =        √ F T (1, 1)/ 6 is a unitary map exchanging the
~~~

standard basis and the columns of F T (1, 1)/ 6 (F T (1, 1) = F2 ⊗ F3 is symmetric), so maps
third bases to third bases. This identification, and the labels, are certified: every image
of a line enclosure under the maps used lies in the uniqueness box, of radius 2 · 10−3 , of
the line it is identified with. For each of the six cliques, the vector f ∈ C15 of the inner
products, each divided by 6, of the 15 pairs of its six lines normalized to first coordinate 1,
vanishes at (0, 0), and its real 30 × 2 derivative in (α, β), enclosed over the square through
∂θ = −(∂θ R)−1 ∂(α,β) R, lies within Frobenius distance 0.097 of a binary64 matrix whose

~~~text
smallest singular value is at least 0.4939, both bounds formed in ball arithmetic;            so every
matrix in the enclosure is injective, and f (α, β) = Ā (α, β)T with Ā = 01 Df (τ α, τ β) dτ in
                                                                                   ∫︁
~~~

## PDF page 69

[Typeset page 69](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=69)

~~~text
                  TRIPLETS OF MUTUALLY UNBIASED BASES IN DIMENSION SIX                             69
~~~

the convex enclosure gives f (α, β) ̸= 0 for (α, β) ̸= (0, 0). So none of the six cliques is a
basis at another point of the square, and as the graph contains the orthogonality graph, no
third basis there meets six distinct orbits of Z.

The squares (T4), near the degenerate vertex (0, π3 ), where the box test needs boxes much
smaller than their distance to the vertex. Call a zero of F and its lines special if its sign
vector is ±(−1, −1, 1), and regular otherwise. On each square P : (1) the exclusion of (K1)
leaves 12 clusters of regular zeros and some clusters of special ones; (2) for each regular
cluster Lemma 6.3 gives one zero in a cube and a finer exclusion puts every zero of the cluster
in it, the cubes being disjoint: so there are exactly 12 regular zeros, hence by Lemma B.1 (c)
exactly 36 regular lines, for every parameter in P , and the 36 lines g w, for g in the group of
Appendix B.2, with w one of three lines certified by Lemma 6.3, have certified regular sign
vectors and are pairwise distinct for every parameter in P , as in step (2) of the box test; so
they are these; (3) every remaining box of the special clusters is turned into enclosures of
the lines whose ratio angles lie in it, by Lemma B.1 (c) with a = (1, λm0 , λ2 m0 m1 ); Test
A: each such enclosure has an overlap enclosure excluding 0 with each of the 36 regular
lines (lower bound 0.19); Test B: no six-clique of the graph of step (3) of the box test on
the regular lines has its labels in six distinct orbits of Z. Since there are at most 48 lines,
at most 12 are special, in at most four orbits of Z. A third basis containing a special line
consists, by Test A, of special lines, and cannot meet six distinct orbits. One without special
lines is excluded by Test B.

So no square of (T1)–(T4) has a third basis meeting six distinct orbits of Z, and a third

~~~text
basis meeting every orbit at most once meets six distinct orbits.                             □
~~~

B.6. Proof of Theorem 2.8.

~~~text
Proof. (a) Let (x, y) not be an F6 -type point, so that (α, β) ∈       / Λ, and choose γ ∈ W with
~~~

γ(α, β) ∈ Ω by Lemma B.5. As W preserves Λ, γ(α, β) ∈ Ω \ {(0, 0)}. The map W of
Lemma B.5 carries V (x, y) onto the set of common unbiased lines at γ(α, β), which has
at most 48 lines by Lemma B.1 (d) and Proposition B.7 (a). It carries a third basis K to
a third basis, and if K met every orbit of Z at most once, so would its image, against
Proposition B.7 (b). So K contains two lines of one orbit of Z and is a Kramers basis by
Proposition B.4; by Proposition 2.6, Z is a clock of the triplet.

~~~text
   (b) The twelve points are the points of Λ modulo 2πZ2 , all mapped  √     to (0, 0) √
                                                                                       by translations
~~~

in W, so by Lemma B.5 each pair is carried to {I, F T (1, 1)/ 6} = {I, F6 / 6}. At (1, 1),
e = (1, 1, 1) and η = (1, 1, 1). The proof of Lemma B.1 (c) used that (x, y) is not an F6 -type
point only where ν has no entry ±1 and e ◦ q = µp; at (1, 1) this means τ0 τ1 = τ1 τ2 = τ2 τ0 ,
so ν0 = ν1 = ν2 , and by (R0) ν = ±i(1, 1, 1). For these two ratio vectors p = q = (2, 2, 2),
and (R1), (R2) both say t0 + t1 + t2 = 0: three numbers of modulus one with sum 0 and
product 1, that is, the six permutations of (1, ω, ω 2 ); these are 12 lines, and the corresponding
solutions of Σ(1, 1, 1) have N = 0. For every other ν satisfying (R0), Lemma B.1 (c) holds
as stated, and |mj |2 = 32Nj as in (d). The system Σ(1, 1, 1) is solved exactly: its ideal in
Q[C0 , C1 , C2 , S0 , S1 , S2 ] is zero-dimensional of degree 80, with 38 distinct complex solutions,
of which exactly 14 are real (Singular through Sage, over Q; the real count is confirmed by a
Sturm sequence, in Sage and in PARI/GP, of the characteristic polynomial of multiplication
by 10C0 − 18C1 + 19S0 + 18S1 − 15S2 on the quotient by the radical, which is squarefree of

~~~text
degree 38). Besides C = 0, S = ±(1, 1, 1), they are the cyclic shifts of
                                                          √                √
    C = ε(s, −s, 0), S = ε′ (−t, −t, 1),            s = (2 3 − 3)1/2 , t = 3 − 1, ε, ε′ ∈ {±1},
~~~

## PDF page 70

[Typeset page 70](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=70)

~~~text
70                                         MANVIR JASWAL
                                        √
at each of which N0 = N1 = N2 = 4 3 − 6 > 0. So |V (1, 1)| = 3 · 12 + 12 = 48. All 48 lines
~~~

are explicit vectors over Q(ζ12 , 121/4 ), a field of degree 8, and in exact arithmetic over it
each is unbiased to both bases, they are pairwise distinct, and an exhaustive search of the
orthogonality graph finds exactly 16 six-cliques: ten are invariant under Z, eight of them
Kramers bases, and the other six are invariant under T3 . Since T3 = I2 ⊗ S, for the shift
S, multiplies the columns ck and c′k of F T (1, 1) by ω −k , it fixes every column line. At the

~~~text
other eleven points the same holds for the images of Z and T3 under W .                   √
   (c) By Lemma       3.1 (a)  it suffices to  treat  triplets containing  {I, F T (x, y)/ 6} or
             √
{I, F (x, y)/ 6}, and since F (x, y) = F T (x, y)T ∼ F T (x, y), Lemma 3.1√(b) and (a) reduce
~~~

the second kind to the first. So let K be a third basis of {I, F T (x, y)/ 6}. If (x, y) is not
an F6 -type point, the triplet

~~~text
                         √      has the clock Z by (a). Otherwise the map W of (b) carries the
triplet to {I, F (1, 1)/ 6, K ′ } with K ′ invariant under Z or under T3 . Both are non-scalar
                 T
~~~

with cube I; Z fixes every line of the standard basis and permutes the column lines of
F T (1, 1) by (2.3), and T3 , a permutation matrix, permutes the lines of the standard basis
and fixes every column line of F T (1, 1). So whichever of them maps K ′ to itself is a clock,

~~~text
and Lemma 3.1 (a) carries it back.                                                            □
~~~

~~~text
                         Appendix C. Statements from [19]
~~~

We restate, in our notation, the statements of [19] that our proofs use, each with its place
in [19] and the places where we use it. A real 6 × 6 matrix is a vector of R36 , in row-major
order and with the Euclidean norm, and a matrix acting as a linear map, real or complex
(on Rk , R30 , R36 or C6 ), has the operator norm. Horizontal matrices and the projection Π
onto them are those of Section 3.3, and equivalence is that of Section 3. For a real 6 × 6

~~~text
matrix P let F (P ) ∈ C15 ∼  = R30 be the vector with the entries
                                       5
                                   1 ∑︂
                     Fjk (P ) =           e(Pjl − Pkl )         (0 ≤ k < j ≤ 5)
                                  2πi l=0
~~~

[19, (2.1)], so that F (P ) = 0 exactly when the rows of e(P ) are orthogonal, that is, when
e(P ) ∈ H.
(U1) Root certificates and records [19, Section 2.4 and Appendix A.4]. A Root certificate

consists of P ∈ R36 , a matrix T ∈ R36×k with 0 ≤ k ≤ 10, and nonnegative numbers

n0 , ι, C, ω, χ, κ, φ; put nP (t) = n0 + ιt + Ct2 . It is certified if ∥T T T − I∥ ≤ ω,

∥(I − Π)T ∥ ≤ χ and ∥F (P )∥ ≤ φ, which is [19, (A.1)], and if every horizontal δ with

F (P + δ) = 0 satisfies, with η = T T δ,

~~~text
            ∥(I − T T T )δ∥ ≤ nP (∥δ∥),       ∥δ∥2 ≤ (1 + ω)∥η∥2 + ∥(I − T T T )δ∥2 ,
~~~

which are [19, (A.2) and (A.3)], and, for every horizontal v,

~~~text
             ∥(I − T T T )(δ − v)∥ ≤ ι + C(∥δ∥ + ∥v∥) ∥δ − v∥ + κ∥F (P + v)∥,
                                      (︁                   )︁
~~~

which is [19, (A.4)]. A record (P, r) is a certified Root certificate with a radius r ≥ 0.

Its solution set S(P, r) is the set of the matrices e(P + δ) with δ horizontal, ∥δ∥ ≤ r

and F (P + δ) = 0, the members of the record. Used in Sections 4.1 and 6.4.
(U2) Sufficient conditions for certification [19, Lemma C.23]. Let P, T, n0 , ι, C, ω, χ, κ, φ be

as in (U1) and satisfy [19, (A.1)]. Let LP be the derivative of F at P , (LP x)jk =

~~~text
                                                     36×30 satisfy ∥M ∥ ≤ κ, κφ ≤ n and
        l e(Pjl − Pkl )(xjl − xkl ), and let M ∈ R
     ∑︁
                                                                                           0
     ∥Π − T T T − M LP Π∥ ≤ ι. Suppose that C ≥ πb for a number b with j>k wjk (y)∥xj −
                                                                            ∑︁
~~~

xk ∥2 ≤ b∥x∥2 for every horizontal x, with rows xj , and every unit vector y ∈ R36 ,

## PDF page 71

[Typeset page 71](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=71)

~~~text
                 TRIPLETS OF MUTUALLY UNBIASED BASES IN DIMENSION SIX                          71
~~~

where wjk (y) is the norm of the two coordinates of M T y that belong to the pair (j, k)

[19, Lemma C.21]. Then [19, (A.2)–(A.4)] hold, so the Root certificate is certified.

Used in the proof of Proposition 4.1.
(U3) Symmetries [19, Lemma C.24]. Let g ∈ G, acting on R36 as in Section 3.3 and on each

column of a matrix in R36×k . Then g is an orthogonal map of R36 that commutes

with Π and maps Z6×6 onto itself. For every real Y , ∥F (gY )∥ = ∥F (Y )∥, and e(gY )

is obtained from e(Y ) by permutations of rows and columns, possibly transposition

and possibly complex conjugation. If e(Y ) is a complex Hadamard matrix, so is e(gY ),

and the two are equivalent. If (P, T, n0 , ι, C, ω, χ, κ, φ) is a certified Root certificate,

so is (gP, gT, n0 , ι, C, ω, χ, κ, φ), and for r ≥ 0, e(gP + δ ′ ) ∈ S(gP, r) if and only if

e(P + g −1 δ ′ ) ∈ S(P, r), and these two matrices are equivalent. Used in the proofs of

Proposition 4.1 and Theorem 6.12.
(U4) The frame [19, Lemma C.32]. For the frame T and the constant ω of a certified Root

certificate (the setting of [19, Appendix C.9]), ∥T ∥ ≤ (1 + ω)1/2 , ∥I − T T T ∥ ≤ 1 + ω,

and ∥x∥2 ≤ (1 + ω)∥T T x∥2 + ∥(I − T T T )x∥2 for every x ∈ R36 . Used in Lemma 6.7.
(U5) Members of a record [19, Lemma C.36 (i), (ii)]. Let (P, r) be a record whose Root

certificate satisfies [19, (A.1) and (A.2)], and put rH = (1+ω)1/2 r and n = n0 +ιr+Cr2 ,

~~~text
     which Section 6.4 writes nR when k = 4. Every horizontal δ with ∥δ∥ ≤ r and
                                                                       T
     F (P +√   δ) = 0 satisfies√ ∥η∥ ≤1/2rH and ∥ν∥ ≤ n for η = T δ and ν = δ − T η, and
~~~

∥e(P )/ 6∥ ≤ (1 + 2π 2 φ/6) . Used in Section 6.4 and Lemma 6.8.
(U6) Refinement [19, Lemma 3.9], in the terms of [19, Sections 2.6 and 3.6]. Consider a

process of a refinement to radius τ ′ that starts with some stored children, each of

radius at least τ ′ , and some blockers, and suppose that the solution set of each of these

blockers is contained, up to equivalence, in the union of the solution sets of these stored

children. If the process completes each of its parents, then, up to equivalence, the

solution set of each of its parents and of each of its blockers is contained in the union of

the solution sets of the children stored at its end. [19] assumes here its Assumption (A)

and Condition (B), but its proof, from [19, Lemmas A.2, C.24 and C.33–C.35], uses

them and the properties [19, (P6)] of the refinement program only for what that

program computed and did; we apply it to processes whose computations and Root

certificates independent programs have confirmed. Used in (U7) and in the proof of

Proposition 4.1.
(U7) The cover [19, Section 4.3], from the proof of [19, Theorem 1.1], as far as the mid

records. We follow that proof, but use no property of the programs that wrote the

files of [20]: three checks by independent programs confirm each step from these files,

under the hypotheses of Appendix A.1.

~~~text
         First, the seed cover. A program visits all 160,389,488 lists of bins for x [19,
~~~

Section 2.3] and, for the 37 shared bins of those that pass the filters on x, all lists for

y. It rejects a bin pair only when integer arithmetic or Arb decides that a filter of [19,

Appendix A.2] fails, and it found each of the 151,742,926 surviving pairs among the

bin pairs of the subseeds listed in [20] or within the bound of [19, Lemma 3.7] of a

center listed there with the same selected position, not listed as unresolved. By [19,

Lemmas C.5–C.9 and 3.7], every complex Hadamard matrix of order six is therefore

equivalent to one arranged with the selected position of such a center or subseed and

whose seed coordinates lie in its seed or subseed ball.

~~~text
         Second, the balls. For each of these 1,079,091 seed and subseed balls, an independent
~~~

program confirmed in Arb its frames and a complete tree of cells, each leaf excluded

## PDF page 72

[Typeset page 72](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=72)

~~~text
72                                          MANVIR JASWAL
~~~

by a test of [19, Appendix A.3] or covered, as in [19, Appendix A.5], by one of the

46,040 records of the atlas of [19], transported by a map of (U3), at a radius at most

the record’s; programs built on the code of Stage A only propose all this. The Root

certificates of these records, and of all the records of the refinement below, passed the

check of the proof of Proposition 4.1 [19, Section 5]. By [19, Lemmas C.11–C.20, C.24–

C.30 and A.1], every complex Hadamard matrix of order six is therefore equivalent to

a member of one of these records.

~~~text
        Third, the refinement. The atlas is refined, in two passes, to the 1,406 mid records
~~~

[19, Section 4.2]. The processes of these passes completed all their parents other

than the 3,685 atlas records of [19, (F4)], whose solution sets are contained in those

of parents completed in the earlier pass, and each started with stored children and

blockers as (U6) requires [19, (F3) and (F5)]. An independent program confirmed these

facts from the stored records and the command lines, and the program of the proof of

Proposition 4.1 confirmed every step of these processes from the logs of reruns with the

same stores [19, Section 5]; the program reads the grid half-sizes from the logs, where

they lie between 6 and 15, and the two conditions it needs (that they are nonnegative,

and that the number of boxes fits in its 64-bit integers) hold for these values. So, by

(U6), applied in their order, every complex Hadamard matrix of order six is equivalent

to a member of one of the mid records. Used in the proof of Proposition 4.1.
(U8) Stage C [19, Section 2.7 and Appendix A.7]. The tests of Stage C on bins, vector balls

and edges are (SC1)–(SC5) of Section 6.4. Lemma 6.8 proves what our proofs use of

them, for the members of a record (case (i)) and for those of a cube with a sub-root

(case (ii)). For a record, [19] proves the same in Appendix A.7 and Lemmas C.36 (iii),

(iv) and C.37–C.44. Used in Sections 4.3 and 6.4.

~~~text
                                           Declarations
~~~

Use of AI. This paper and its results were produced by an AI research system that the
author designed, built and directs, running on Anthropic’s Claude Opus 5.5 in Claude Code
and OpenAI’s GPT-6 Astra in Codex. The author chooses the problems and prioritizes
the work. Separate AI agents checked each result, and a second program confirmed the
computations the proofs use, with any exceptions listed in the public deposit. The system
also searched the literature and checked the citations against reliable sources. The author
read the paper, reran the computations from the deposit and takes full responsibility for all
of the paper’s contents.
Data availability. The programs and data used in this paper, with instructions for
rerunning them, are deposited at Zenodo [21].

~~~text
                                             References
~~~

1. Somshubhro Bandyopadhyay, P. Oscar Boykin, Vwani Roychowdhury, and Farrokh Vatan, A new proof

for the existence of mutually unbiased bases, Algorithmica 34 (2002), no. 4, 512–528, doi:10.1007/s00453-

002-0980-7.
 2. Ingemar Bengtsson, Wojciech Bruzda, Åsa Ericsson, Jan-Åke Larsson, Wojciech Tadej, and Karol

Życzkowski, Mutually unbiased bases and Hadamard matrices of order six, J. Math. Phys. 48 (2007),

no. 5, 052106, doi:10.1063/1.2716990, cited by the numbering of arXiv:quant-ph/0610161v3.
 3. Stephen Brierley and Stefan Weigert, Constructing mutually unbiased bases in dimension six, Phys. Rev. A

79 (2009), no. 5, 052316, doi:10.1103/PhysRevA.79.052316, cited by the numbering of arXiv:0901.4051v2.
 4. Mateo Cárdenes Wuttig and Joseph Tindall, A complete classification of complex Hadamard matrices of

order six, Preprint, arXiv:2608.18053v2, August 28, 2026.

## PDF page 73

[Typeset page 73](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=73)

~~~text
                   TRIPLETS OF MUTUALLY UNBIASED BASES IN DIMENSION SIX                                  73
~~~

~~~text
 5.         , Using topology to reveal all mutually unbiased bases in dimension six, Preprint, arXiv:2611.
~~~

06917v1, November 4, 2026.
 6. Gavin Crooks, Certified exclusion for the dimension-6 MUB problem, 2026, gecrooks/mub6 on GitHub,

Results 3 and 4, revision c00dbc17 (August 3, 2026), https://github.com/gecrooks/mub6.
 7. Sarah Day, Jean-Philippe Lessard, and Konstantin Mischaikow, Validated continuation for equilibria of

PDEs, SIAM J. Numer. Anal. 45 (2007), no. 4, 1398–1424, doi:10.1137/050645968.
 8. dbccpage, Theory of Finite Quantum Mechanics, 2026, Repository on GitHub, commit eb88d089

(October 18, 2026), https : / / github . com / dbccpage / theory_of_finite_quantum_mechanics / tree /

eb88d0892bd5501c7065a1dab39eede2b657f1ca/code/python/src/mub/conj2_symbolic_verification.
 9. Wolfram Decker, Gert-Martin Greuel, Gerhard Pfister, and Hans Schönemann, Singular 4-4-1 — A

computer algebra system for polynomial computations, https://www.singular.uni-kl.de, 2025.
10. Thomas Durt, Berthold-Georg Englert, Ingemar Bengtsson, and Karol Życzkowski, On mutually unbiased

bases, Int. J. Quantum Inf. 8 (2010), no. 4, 535–640, doi:10.1142/S0219749910006502, cited by the

numbering of arXiv:1004.3348v2.
11. D. Goyeneche, Mutually unbiased triplets from non-affine families of complex Hadamard matrices in

dimension 6, J. Phys. A 46 (2013), no. 10, 105301, doi:10.1088/1751-8113/46/10/105301, cited by the

numbering of arXiv:1209.4126v2.
12. Markus Grassl, On SIC-POVMs and MUBs in dimension 6, Proceedings of the ERATO Conference

on Quantum Information Science (EQIS 2004) (Jozef Gruska, ed.), 2004, cited by the numbering of

arXiv:quant-ph/0406175v1.
13. Uffe Haagerup, Orthogonal maximal abelian ∗-subalgebras of the n × n matrices and cyclic n-roots,

Operator Algebras and Quantum Field Theory (Rome, 1996) (Sergio Doplicher, Roberto Longo, John E.

Roberts, and László Zsidó, eds.), International Press, Cambridge, MA, 1997, pp. 296–322.
14. Martin Idel and Michael M. Wolf, Sinkhorn normal form for unitary matrices, Linear Algebra Appl. 471

(2015), 76–84, doi:10.1016/j.laa.2014.12.031, cited by the numbering of arXiv:1408.5728v3.
15. IEEE, IEEE standard for floating-point arithmetic, IEEE Std 754-2019, 2019, doi:10.1109/IEEESTD.

2019.8766229.
16. I. D. Ivanović, Geometrical description of quantal state determination, J. Phys. A 14 (1981), no. 12,

3241–3245, doi:10.1088/0305-4470/14/12/019.
17. Philippe Jaming, Máté Matolcsi, and Péter Móra, The problem of mutually unbiased bases in dimension

6, Cryptogr. Commun. 2 (2010), no. 2, 211–220, doi:10.1007/s12095-010-0023-1, cited by the numbering

of arXiv:1201.0640v1.
18. Philippe Jaming, Máté Matolcsi, Péter Móra, Ferenc Szöllősi, and Mihály Weiner, A generalized Pauli

problem and an infinite family of MUB-triplets in dimension 6, J. Phys. A 42 (2009), no. 24, 245305,

doi:10.1088/1751-8113/42/24/245305, cited by the numbering of arXiv:0902.0882v2.
19. Manvir Jaswal, An independent certified computation excluding four mutually unbiased bases in dimension

six, 2026, Preprint, version 2, dated October 20, 2026 (on Zenodo October 21, 2026), doi:10.5281/zenodo.

23533384.

~~~text
20.         , Programs and data for “An independent certified computation excluding four mutually unbiased
~~~

bases in dimension six”, 2026, Version 2, Zenodo, doi:10.5281/zenodo.23533383.

~~~text
21.         , Programs and data for “Triplets of mutually unbiased bases in dimension six”, 2026, Zenodo,
~~~

doi:10.5281/zenodo.23991124.
22. Fredrik Johansson, Arb: efficient arbitrary-precision midpoint-radius interval arithmetic, IEEE Trans.

Comput. 66 (2017), no. 8, 1281–1292, doi:10.1109/TC.2017.2690633.
23. Arthur B. Kahn, Topological sorting of large networks, Comm. ACM 5 (1962), no. 11, 558–562, doi:10.

1145/368996.369025.
24. Bengt R. Karlsson, Two-parameter complex Hadamard matrices for N = 6, J. Math. Phys. 50 (2009),

no. 8, 082104, doi:10.1063/1.3198230, arXiv:0908.2555.

~~~text
25.         , Three-parameter complex Hadamard matrices of order 6, Linear Algebra Appl. 434 (2011), no. 1,
~~~

247–258, doi:10.1016/j.laa.2010.08.020, cited by the numbering of arXiv:1003.4177v1.
26. Andreas Klappenecker and Martin Rötteler, Constructions of mutually unbiased bases, Finite Fields

and Applications, Lecture Notes in Comput. Sci., vol. 2948, Springer, Berlin, 2004, pp. 137–144,

doi:10.1007/978-3-540-24633-6_10, cited by the numbering of arXiv:quant-ph/0309120v1.
27. Rudolf Krawczyk, Newton-Algorithmen zur Bestimmung von Nullstellen mit Fehlerschranken, Computing

4 (1969), no. 3, 187–201, doi:10.1007/BF02234767.

## PDF page 74

[Typeset page 74](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=74)

~~~text
74                                            MANVIR JASWAL
~~~

28. Kyoko Makino and Martin Berz, Taylor models and other validated functional inclusion methods, Int. J.

Pure Appl. Math. 4 (2003), no. 4, 379–456.
29. Máté Matolcsi, Ákos K. Matszangosz, Dániel Varga, and Mihály Weiner, Triplets of mutually unbiased

bases, J. Algebraic Combin. 63 (2026), no. 2, Paper No. 26, doi:10.1007/s10801-026-01506-x, cited by

the numbering of arXiv:2503.14752v2.
30. Máté Matolcsi, Imre Z. Ruzsa, and Mihály Weiner, Systems of mutually unbiased Hadamard matrices

containing real and complex matrices, Australas. J. Combin. 55 (2013), 35–47, cited by the numbering of

arXiv:1201.0631v1.
31. Máté Matolcsi and Mihály Weiner, An improvement on the Delsarte-type LP-bound with application to

MUBs, Open Syst. Inf. Dyn. 22 (2015), no. 1, 1550001, doi:10.1142/S1230161215500018, cited by the

numbering of arXiv:1409.7194v1.
32. Ákos K. Matszangosz and Ferenc Szöllősi, A characterization of complex Hadamard matrices appearing

in families of MUB triplets, Des. Codes Cryptogr. 92 (2024), no. 12, 4313–4333, doi:10.1007/s10623-024-

01503-w, cited by the numbering of arXiv:2405.09991v1.
33. Andrew S. Maxwell and Stephen Brierley, On properties of Karlsson Hadamards and sets of mutually

unbiased bases in dimension six, Linear Algebra Appl. 466 (2015), 296–306, doi:10.1016/j.laa.2014.10.017,

cited by the numbering of arXiv:1402.4070v2.
34. Daniel McNulty and Stefan Weigert, All mutually unbiased product bases in dimension 6, J. Phys. A

45 (2012), no. 13, 135307, doi:10.1088/1751-8113/45/13/135307, cited by the numbering of arXiv:1111.

3632v2.

~~~text
35.         , On the impossibility to extend triples of mutually unbiased product bases in dimension six, Int. J.
~~~

Quantum Inf. 10 (2012), no. 5, 1250056, doi:10.1142/S0219749912500566, cited by the numbering of

arXiv:1203.6887v2.

~~~text
36.         , Mutually unbiased bases in composite dimensions—a review, Quantum 10 (2026), 2051, doi:10.
~~~

22331/q-2026-04-01-2051, cited by the numbering of arXiv:2410.23997v2.
37. mio-qwq, MUB triplets: complete companion compatibility, 2026, Folder 004-mub-triplets of the

repository mio-qwq/math on GitHub, commit fec5d8f4 (October 9, 2026), https://github.com/mio-qwq/

math/tree/fec5d8f4603959c424695cdc86d09f03f062eeb3/004-mub-triplets.
38. Boris S. Mityagin, The zero set of a real analytic function, Mat. Zametki 107 (2020), no. 3, 473–475, doi:10.

4213/mzm12620; English translation in Math. Notes 107 (2020), 529–530, doi:10.1134/S0001434620030189;

arXiv:1512.07276.
39. Ramon E. Moore, Interval analysis, Prentice-Hall, Englewood Cliffs, NJ, 1966.

~~~text
40.         , A test for existence of solutions to nonlinear systems, SIAM J. Numer. Anal. 14 (1977), no. 4,
~~~

611–615, doi:10.1137/0714040.
41. OpenAI, C++ source, numerical records and verification programs for “The maximum number of

mutually unbiased bases in dimension six”, 2026, In openai/math on GitHub, restored on Oc-

tober 26, 2026, commit 7ef5c0cc (October 26, 2026), https://github.com/openai/math/tree/

7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/The-maximum-number-of-mutually-unbiased-

bases-in-dimension-six-September-24-2026/verification.

~~~text
42.         , Exact Fourier certificates for complex Hadamard matrices of order six, 2026, OpenAI Math
~~~

Release preprint, dated September 24, 2026, in openai/math on GitHub, commit adc7f124 (October 6,

2026), https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/

Exact-Fourier-certificates-for-complex-Hadamard-matrices-of-order-six-September-24-2026.

~~~text
43.         , The maximum number of mutually unbiased bases in dimension six, 2026, OpenAI Math Release
~~~

preprint, dated September 24, 2026, in openai/math on GitHub, commit adc7f124 (October 6, 2026),

https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-

maximum-number-of-mutually-unbiased-bases-in-dimension-six-September-24-2026.
44. Bernard Parisse and Renée De Graeve, Giac/Xcas, 2024, Version 1.9.0, https://www-fourier.univ-

grenoble-alpes.fr/~parisse/giac.html.
45. Siegfried M. Rump, Verification methods: rigorous results using floating-point arithmetic, Acta Numer.

19 (2010), 287–449, doi:10.1017/S096249291000005X.
46. Hao-Yu Sun, Mutually unbiased bases: common states, completion, and extension obstructions, 2026,

Preprint, arXiv:2610.12180v1.
47. Ferenc Szöllősi, A two-parameter family of complex Hadamard matrices of order 6 induced by hypocycloids,

Proc. Amer. Math. Soc. 138 (2010), no. 3, 921–928, doi:10.1090/S0002-9939-09-10102-8, cited by the

numbering of arXiv:0811.3930v2.

## PDF page 75

[Typeset page 75](https://zenodo.org/records/23991331/files/jaswal-mub6-triplets.pdf#page=75)

~~~text
                   TRIPLETS OF MUTUALLY UNBIASED BASES IN DIMENSION SIX                                   75
~~~

48. Wojciech Tadej and Karol Życzkowski, A concise guide to complex Hadamard matrices, Open Syst. Inf.

Dyn. 13 (2006), no. 2, 133–177, doi:10.1007/s11080-006-8220-2, cited by the numbering of arXiv:quant-

ph/0512154v2.

~~~text
49.          , Defect of a unitary matrix, Linear Algebra Appl. 429 (2008), no. 2–3, 447–481, doi:10.1016/j.
~~~

laa.2008.02.036, cited by the numbering of arXiv:math/0702510v2.
50. Terence Tao, Fuglede’s conjecture is false in 5 and higher dimensions, Math. Res. Lett. 11 (2004), no. 2,

251–258, doi:10.4310/MRL.2004.v11.n2.a8.
51. The FLINT team, FLINT: Fast Library for Number Theory, 2025, Versions 3.3.0 and 3.3.1, https://

flintlib.org.
52. The PARI Group, PARI/GP, Version 2.17.3, Univ. Bordeaux, https://pari.math.u-bordeaux.fr/.
53. The python-flint developers, python-flint: Python bindings for FLINT and Arb, Version 0.8.0, https://

github.com/flintlib/python-flint.
54. The Sage Developers, SageMath, the Sage Mathematics Software System, 2026, Version 10.9, https://

www.sagemath.org, doi:10.5281/zenodo.8042260.
55. William K. Wootters and Brian D. Fields, Optimal state-determination by mutually unbiased measure-

ments, Ann. Physics 191 (1989), no. 2, 363–381, doi:10.1016/0003-4916(89)90322-9.
56. Gerhard Zauner, Orthogonale Lateinische Quadrate und Anordnungen, verallgemeinerte Hadamard-

Matrizen und Unabhängigkeit in der Quanten-Wahrscheinlichkeitstheorie, 1991, Diplomarbeit, Universität

Wien.

~~~text
57.          , Quantendesigns: Grundzüge einer nichtkommutativen Designtheorie, Ph.D. thesis, Universität
~~~

Wien, 1999.

~~~text
58.          , Quantum designs: foundations of a noncommutative design theory, Int. J. Quantum Inf. 9 (2011),
~~~

no. 1, 445–507, doi:10.1142/S0219749911006776.

Toronto, Canada

Email address: manvirjaswal@icloud.com

URL: https://manvirjaswal.github.io
