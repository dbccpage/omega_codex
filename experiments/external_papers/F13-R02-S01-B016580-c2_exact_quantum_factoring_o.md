---
id: LIB-016580
index: 016580
title: Exact Quantum Factoring Over a Fixed Finite Gate Set
domain: quantum_computation
subdomain: quantum_algorithms
key_concepts:
- quantum_factoring
- finite_gate_sets
- exact_circuits
- shor_alternative
summary: Gives polynomial-time uniform quantum circuit family outputting prime factorization
  of every integer N >= 2 with probability one over a fixed finite gate set.
source_pdf: Exact-quantum-factoring-over-a-fixed-finite-gate-set-September-25-2026.pdf
relative_pdf_path: omega_engine_library/coda_library/downloads/openai_math/family_279_finite_quantum_factoring/Exact-quantum-factoring-over-a-fixed-finite-gate-set-September-25-2026.pdf
content_fingerprint: ea4c7ef6410ed1b6acbc589697457cac
sha256: 35e89279253b6c8ae5ae7c941283b4b9de517243564f87e9b323ffeae4a85699
thin: false
slug: exact_quantum_factoring_finite_gates
omega_relevance:
  tower_layer: Finite QM / Solvers
  mechanism_binding: EXT-OAI-279 finite gate factoring
  authority_effect: None
---

# Exact Quantum Factoring Over a Fixed Finite Gate Set

**Source File:** `Exact-quantum-factoring-over-a-fixed-finite-gate-set-September-25-2026.pdf`  
**Repository Location:** `omega_engine_library/coda_library/downloads/openai_math/family_279_finite_quantum_factoring/Exact-quantum-factoring-over-a-fixed-finite-gate-set-September-25-2026.pdf`  
**SHA-256:** `35e89279253b6c8ae5ae7c941283b4b9de517243564f87e9b323ffeae4a85699`  
**AuthorityEffect:** `None`

---

<!-- Page 1 -->
Exact quantum factoring
over a fixed finite gate set
OpenAI
September 25, 2026
Abstract
We give a polynomial-time uniform quantum circuit family that outputs the complete prime
factorization of every integer N ≥2 with probability one. A fixed finite set of bounded-arity
gates suffices, and both the gate count and the number of qubits have polynomial worst-case
bounds in the input length.
1
Introduction
The integer factorization problem asks, on input a binary integer N ≥2, for the nondecreasing list
of primes whose product is N, including multiplicities. We consider quantum circuits on qubits
with classical basis inputs. A circuit family is polynomial-time uniform if a deterministic classical
algorithm generates the circuit for inputs of each bit length in time polynomial in that length.
Theorem 1.1. There is a polynomial-time uniform family of polynomial-size quantum circuits
that outputs the complete prime factorization of every input integer N ≥2 with probability one.
The number of gates and qubits is bounded by a fixed polynomial in the bit length of N. One fixed
finite gate set suffices: NOT, CNOT, Toffoli, Hadamard, diag(1, i), their inverses, and their singly
controlled versions.
1.1
Factoring and exact quantum computation
Shor’s quantum algorithms established polynomial-time factorization and discrete logarithms with
bounded error [17]. Their order-based factoring reduction builds on Miller’s work [10, 17]: suitable
multiplicative orders produce nontrivial square roots of unity and hence gcd splits. The splitting
argument used here is proved directly in Section 4. Verifying a proposed factorization makes
repetition reliable, but a procedure that retries until success need not have a polynomial worst-case
running time. Approximating an arbitrary-angle rotation to increasingly high precision likewise
does not by itself yield probability-one correctness over a fixed finite gate set.
Exact transforms and algorithms have been developed in several quantum models. Mosca
and Zalka [11] construct exact Fourier transforms using computed rotations and obtain exact
discrete-logarithm algorithms for known group orders. Their discussion also reports Mosca’s
exact factoring algorithm in a generalized model permitting gate parameters obtained during the
computation [11, Section 5.2]; see also [8, Section 1]. Imran’s exact order-finding algorithm takes
a supplied multiple of the unknown order [8, Section 3]. A suitable multiple of polynomial bit
length is additional information, which the factoring problem does not provide initially. These are
material model and input distinctions. Nishimura and Ozawa [12] study exact computation by
1

<!-- Page 2 -->
finitely generated uniform circuit families; their results also explain why approximate universality
cannot replace an explicit gate analysis in an exact algorithm. Theorem 1.1 uses the single finite
gate set stated there and receives only the integer to be factored.
Recent quantum factoring algorithms also address resource costs. Regev’s multidimensional
construction [16] initially used a number-theoretic hypothesis; Pilatte [14] proves unconditional
correctness for modified algorithms. Their success guarantees retain a nonzero failure probability.
The present construction addresses certainty and worst-case polynomial bounds in a specified exact
gate model. Its large polynomial parameters are not intended as practical resource improvements.
It makes no claim of a classical deterministic or randomized polynomial-time factoring algorithm.
The final step belongs to the amplitude-amplification method originating in quantum search [6,
4]. Exact probability engineering already appears in Brassard and Høyer’s exact algorithm for
Simon’s problem [3], and Mosca and Zalka explicitly use success probability 1/4 followed by one
ordinary amplification step [11, Section 2.1]. General exact amplification may employ phases
depending on the success probability [7, 4]. Here the preceding construction makes that probability
exactly 1/4 using dyadic arithmetic and the fixed gates, so the established pair of sign reflections
suffices.
1.2
Proof strategy and the ancestry of its ingredients
The proof has two main ingredients beyond the order-based reduction to factoring. First, it
constructs an order trial whose mass on the true order is a prescribed dyadic rational, meaning a
rational with a power-of-two denominator. For a unit a modulo m, its order is the least positive
integer r with ar ≡1 (mod m). Our trial returns no candidate or a positive multiple of r, and
its probability of returning r is an explicit arithmetic function of r. A phase register realizes a
piecewise-linear interpolant of the complex exponential. Its use of controlled modular shifts is
related to the phase-kickback construction of Cleve, Ekert, Macchiavello, and Mosca [5, Section 7],
but the register here is a four-phase step state rather than a Fourier eigenstate. Testing its return
produces the stated interpolated matrix with its actual, unnormalized probability.
Lev’s four-phase approximation to the order-sampling transform [9, Sections 3–4] provides
a related approach to avoiding fine phase rotations. The interpolation and exact corrections
below supply a different selected-branch transform and a specific success law. The residue-class
probabilities admit dyadic majorants whose sums can be evaluated by a bounded number of
polynomial pieces and exact power sums. Mosca and Zalka use power sums to approximate a
transform’s success probability to arbitrary precision, then use a rotation with a computed angle
to obtain an exact transform [11, Sections 4.1–4.2]. Here the finite polynomial pieces give exact
dyadic sums. Two small correction branches then make the required true-order mass exact; neither
the true order nor its factorization is needed to run the trial.
Second, a factoring run also generates the prime factorizations of p −1 for its prime factors
p > 2, recursively. This auxiliary occurrence tree has polynomial size. Its recursive shape is related
to Pratt’s succinct primality certificates [15], although its role here is different: prime labels are
checked by the deterministic primality test proved in Appendix A, and the auxiliary factorizations
determine orders and transition probabilities. The appendix adapts the polynomial-congruence
method of Agrawal, Kayal, and Saxena [1], with its constants and auxiliary-prime choice established
directly.
Once the run has completed and its data have been verified, those data determine the exact
probabilities needed to test earlier outputs. Ordinary transitions are mixed with uniform guesses
of their outputs, and filters are computed from the completed data. Each transition has the same
2

<!-- Page 3 -->
exact retained mass. The crucial argument identifies these deferred tests with a hypothetical
sequence of tests using the true data: passing that sequence itself forces the run to generate the
data. Both descriptions mark the same recorded runs. Thus the analysis introduces neither advice
nor conditioning on eventual completion.
This separates an arithmetic task—making a useful event have a computable exact mass—from
a verification task—recovering the information needed to evaluate that mass on completed runs.
Quantum rejection sampling [13] is a related use of selective retention and amplification, with
different state-conversion inputs and parameterized rotations. Our one-transition completion
argument is stated independently in Lemma 5.1; efficient application also requires verification of
the auxiliary data and the all-good generation property. A second dyadic correction makes the full
preparation’s success probability exactly 1/4.
Section 2 specifies exact sampling and coherent classical control. Section 3 constructs the
prescribed-probability order trial. Section 4 builds the factoring process and its auxiliary data.
Section 5 equalizes the transition masses, identifies the deferred and analytical events, and proves
Theorem 1.1 by exact amplification.
2
Exact circuits and classical records
We first fix the computational conventions needed for exact probabilities. All logarithms in bit
bounds are to base two. For an input integer N ≥2, put
n = max{128, ⌊log2 N⌋+ 1},
B = 2n.
(1)
Thus N < B. The cutoff at 128 is a constant and has no effect on polynomial-time uniformity.
Unless indicated otherwise, a polynomial bound is in n.
Our fixed gate set contains NOT, CNOT, Toffoli, the Hadamard gate H, and the phase gate
S, where
H =
1
√
2
(
1
1
1
−1
)
,
S =
(
1
0
0
i
)
.
We also allow their inverses and singly controlled versions. This is still a fixed finite set of bounded-
arity gates. Gates with more controls will be implemented by computing the conjunction of the
controls into a scratch bit, applying a singly controlled gate, and uncomputing the conjunction. In
particular, signs conditioned on a polynomial-size Boolean test are exact: compute the test, apply
S2 to its result, and uncompute.
A dyadic rational is a number A/2T with A ∈Z and an integer T ≥0. Its representation has
polynomial bit length if T and the bit length of |A| are polynomially bounded. Integers, rational
numbers, and Gaussian rationals are always represented exactly. Euclidean division, gcd, and
modular powering with polynomial-length binary exponents take polynomial bit time. We use
the reversible simulation and cleanup method of Bennett [2], compiled into the Boolean gates of
Toffoli [18, Section 5]. Concretely, unroll a deterministic computation with a polynomial clock
bound into a uniformly generated Boolean circuit. Compute each intermediate AND into fresh
scratch with a Toffoli gate, and use NOT and CNOT for complements, exclusive-or operations,
and copies. Retain the intermediate values, copy the answer, and reverse the gates to clear scratch.
This gives polynomial time and space overhead. Exact arithmetic networks over this basis are also
developed by Vedral, Barenco, and Ekert [19].
Lemma 2.1 (Exact dyadic sampling). Let a classical basis label specify a dyadic q ∈[0, 1] by a
polynomial-time computation with polynomially bounded bit lengths. A circuit over the stated gates
3

<!-- Page 4 -->
can append a flag that equals 1 with probability exactly q, in polynomial time, without altering the
label.
Proof. Choose a common polynomial bound T on the denominator exponent, and compute A such
that q = A/2T . Apply T Hadamards to fresh zero bits to obtain a uniform label u ∈{0, . . . , 2T −1}.
Reversibly compute the flag [u < A]. Keep u and all required work bits. Exactly A labels set the
flag. Padding to the common T handles a denominator depending on the input label.
When a procedure is said to retain an event with probability q, it appends such a flag and
requires that flag for its eventual success. It does not discard and renormalize the other branches.
An ancillary projection likewise denotes a tested event whose actual squared norm contributes to
the success probability.
Lemma 2.2 (Retained classical records). Consider a procedure with polynomially bounded time
and workspace that uses the stated gates, computational-basis measurements, and polynomial-time
classical control.
Suppose subsequent quantum operations are controlled by the measurement
outcomes as classical data. It has a polynomial-size uniform unitary implementation with the same
distribution on its classical outputs and success flag, while retaining polynomially many history
and work qubits. The inverse implementation uses the same fixed gate set.
Proof. In place of a basis measurement, copy its outcome by CNOT gates into fresh history bits.
Retain this copy and thereafter use it only as a classical control. The branches indexed by different
recorded histories remain orthogonal. Induction over the procedure shows that their squared
norms and subsequent outcome distributions equal those in the measured procedure. Quantum
work not measured in the original procedure remains quantum work; in particular, no label is
copied before an intended interference computation.
Run the reversible classical controller for a fixed polynomial number of ticks, keeping its
history and using a halted flag after termination. There is no need to list its possible histories.
If a bounded-arity instruction selects registers by addresses, enumerate all tuples of addresses
in the polynomial workspace. For each tuple, compute whether the controller selects it, apply
the corresponding singly controlled primitive, and uncompute this test. The number of tuples
is polynomial because the arity is fixed. A polynomial bound on ticks, workspace, and stored
records therefore gives a polynomial circuit whose description can be generated in polynomial
time. Reverse the gate list and invert each primitive to obtain the inverse.
We will also use the following consequence when analyzing an adaptive procedure. Fix a
retained classical history h. Its current classical inputs are fixed basis labels, while old quantum
work may be in an arbitrary state ρh. If the next trial uses fresh zero registers and leaves that old
work alone, it acts as Iold ⊗Uh. Its outcome probabilities are those of Uh alone, independently of
ρh. This observation permits conditional probability calculations along recorded histories even
though the full implementation is unitary.
Finally, exact deterministic primality is needed to verify prime-factor lists. Lemma A.1 in
Appendix A gives an elementary polynomial-time test for all 2 ≤m < B. For the main construction,
its only required interface is an exact yes-or-no decision with a polynomial bit-time bound.
3
An order trial with prescribed success probability
For a unit a modulo m, write ordm(a) for its multiplicative order. We construct a trial whose
probability of returning the true order is an explicit dyadic function of that order. This additional
4

<!-- Page 5 -->
control of the probability will allow us to make the final factoring algorithm exact. As usual, let
φ(d) =
⏐⏐{0 ≤j < d : gcd(j, d) = 1}
⏐⏐,
φ(1) = 1.
Proposition 3.1. Let 2 ≤m < B and let a be a unit modulo m, of order r. There is a uniform
quantum trial of worst-case cost polynomial in n that returns either no candidate or an integer d
satisfying 1 ≤d < B and r | d. Moreover,
Pr(d = r) = φ(r)λ(r),
λ(d) = 2−⌈log2 d⌉−10.
The trial uses only the fixed finite gate set specified above and does not require r or any factorization
as input.
The construction has two parts. First we replace the Fourier phases in order sampling by a
piecewise linear phase function. The resulting probabilities admit exact dyadic arithmetic. We
then add two small classical sampling branches to make the mass at each reduced fraction of
denominator r exactly λ(r). The proof of Proposition 3.1 is completed at the end of this section.
3.1
A phase function implemented by a circuit
Set
Q = B16 = 2b,
b = 16n.
Let g : R →C be the continuous, 1-periodic function obtained by linear interpolation of exp(−2πiz)
at the quarter-integers. Explicitly, for q ∈Z and 0 ≤t ≤1,
g
((q + t)/4
) = (1 −t)(−i)q + t(−i)q+1.
(2)
In particular, g(z + 1/2) = −g(z).
The controlled-shift mechanism is a form of phase kickback [5, Section 7]. Here the auxiliary
state is not a shift eigenstate: its overlap with a shifted copy will give g. The success test in the
next lemma is therefore part of the matrix’s probability, rather than an instruction to apply an
ideal Fourier transform.
Lemma 3.2. There is a circuit of size polynomial in b on a b-qubit data register and ancillary
registers initially in the all-zero state, with a designated ancillary success outcome, such that its
unnormalized matrix on that outcome is
Ak,x = Q−1/2g(kx/Q),
0 ≤x, k < Q.
The circuit uses only the fixed finite gate set.
Proof. Prepare a b-qubit phase register in the state
|χ⟩= Q−1/2
Q−1
∑
y=0
i⌊4y/Q⌋|y⟩.
This requires Hadamards on its bits, followed by a Z = S2 phase on the most significant bit and
an S phase on the next bit. For D ∈Z, let TD denote the forward shift |y⟩|→|y + D mod Q⟩on
this register. We first verify that
⟨χ|TD|χ⟩= g(D/Q).
(3)
5

<!-- Page 6 -->
Write D = qQ/4 + s modulo Q, where 0 ≤q < 4 and 0 ≤s < Q/4. Among the Q positions, a
fraction 1 −4s/Q crosses exactly q quarter-bins, and the remaining fraction 4s/Q crosses q + 1.
The corresponding products of the initial phase with the conjugate final phase are i−q and i−q−1,
respectively. Their average is precisely (2) at D/Q. The sign is fixed by the use of a forward shift:
a shift by Q/4 has overlap −i.
Number input and output bits from the units bit: x = ∑b−1
i=0 2ixi and k = ∑b−1
j=0 2jkj. For
j = 0, . . . , b −1, perform the following operations in order: apply a Hadamard to the physical bit
that initially carried xb−1−j, regard its new value as kj, and, for every i < b −1 −j, apply the shift
T2i+jxikj
to the phase register. Both controls are available: kj is the bit just produced, whereas xi has not
yet been overwritten. The logical output bits are thus in the reverse physical order from the input
bits; a wire reversal, or ordinary SWAP gates, puts them in the conventional order.
For fixed input x and output k, each data bit has exactly its specified value before and after
its single Hadamard. The product of the Hadamard matrix elements is Q−1/2(−1)h, and the total
phase-register shift is D, where
h =
∑
i+j=b−1
xikj,
D =
∑
i+j<b−1
2i+jxikj.
All omitted terms in the product xk are accounted for by
xk ≡D + (Q/2)h
(mod Q).
Using (3) and g(z +1/2) = −g(z) gives the claimed matrix entry after projecting the phase register
back onto |χ⟩:
Q−1/2(−1)h⟨χ|TD|χ⟩= Q−1/2g(xk/Q).
To perform that test, undo the preparation of |χ⟩and designate the all-zero phase-register outcome
as success. Its actual probability is retained; there is no instruction to enforce that outcome.
There are O(b2) controlled shifts. Each is a reversible modular binary addition on b bits, with
its scratch bits uncomputed afterwards, and therefore has polynomial cost in the stated finite gate
set. All other operations also have polynomial cost.
3.2
Recovering fraction labels and their probabilities
For every reduced fraction j/d with 0 ≤j < d < B, define
k(d, j) =
⌊jQ
d + 1
2
⌋
,
η = k(d, j) −jQ
d .
(4)
Thus |η| ≤1/2, and 0 ≤k(d, j) < Q. We call (d, j) the label of this bin.
Lemma 3.3. Given 0 ≤k < Q, one can determine in polynomial bit time whether k = k(d, j) for
a reduced fraction 0 ≤j < d < B, and recover (d, j) when it exists. Such a label is unique.
Proof. Compute the finite simple continued fraction of k/Q, and let p/v be its last convergent
with denominator less than B. If all convergents have denominator less than B, use the terminal
one. We have
⏐⏐⏐⏐
k
Q −p
v
⏐⏐⏐⏐≤
1
vB .
(5)
6

<!-- Page 7 -->
Indeed, suppose p/v is not terminal. Let (p′, v′) be the preceding numerator–denominator pair,
using the formal pair (1, 0) when p/v is the first convergent. The remaining continued-fraction tail
θ gives
k
Q = pθ + p′
vθ + v′ ,
|pv′ −p′v| = 1.
The next denominator is vc + v′ ≥B, where c is the integer part of θ. Consequently the error is
1/[v(vθ + v′)] ≤1/[v(vc + v′)] ≤1/(vB). The determinant identity follows inductively from the
convergent recurrence, which replaces each numerator–denominator pair by c times the latest pair
plus the preceding pair. If the convergent is terminal, its error is zero.
Suppose k has a label (d, j). If j/d ̸= p/v, integrality of the cross-product gives
⏐⏐⏐⏐
j
d −p
v
⏐⏐⏐⏐≥1
dv ≥
1
(B −1)v >
1
vB + 1
2Q.
For the strict inequality, note that 2Q > vB(B −1) because v < B and Q = B16.
This
contradicts (5) and |k/Q−j/d| ≤1/(2Q). Thus j/d = p/v. It remains only to check 0 ≤p < v < B
and the exact rule (4); these checks accept precisely the valid labels. They also prove uniqueness.
When k = 0, the terminal convergent is 0/1, so the case d = 1 is included. The Euclidean algorithm
and all these checks use integers with O(n) bits and take polynomial bit time.
We now apply Lemma 3.2 to the state
Q−1/2
Q−1
∑
x=0
|x⟩|ax mod m⟩.
Reversible modular powering prepares this state in polynomial time; its temporary work is
uncomputed, leaving no additional information about x. This is the order-sampling setup of
the quantum factoring algorithm [17], with the transform of Lemma 3.2 in place of the Fourier
transform.
For any reduced label (d, j) and 0 ≤t < d, define the arithmetic quantity
P(d, j, t) =
⏐⏐⏐⏐⏐⏐⏐⏐⏐
1
Q
∑
0≤x<Q
x≡t
(mod d)
g
(k(d, j)x/Q
)
⏐⏐⏐⏐⏐⏐⏐⏐⏐
2
.
(6)
When d = r = ordm(a), it has the following direct probabilistic meaning:
Pr
(phase-register success and k = k(r, j)
) =
r−1
∑
t=0
P(r, j, t).
(7)
To see this, the unnormalized second-register vector for a fixed output k is
1
Q
Q−1
∑
x=0
g(kx/Q)|ax mod m⟩.
The labels ax mod m coincide exactly on residue classes modulo r; the distinct classes give
orthogonal basis states. Taking its squared norm proves (7), including the actual probability of
the phase-register test.
The definition (6) will also be used for candidate values d ̸= r; for those values no physical-
probability interpretation is asserted. The next step is to compute and correct the masses in (7)
using arithmetic on candidate labels, without knowing the true order.
7

<!-- Page 8 -->
3.3
A dyadic majorant with an exact sum
The quantum experiment gives the probabilities in (7), but their dependence on the bin is
inconvenient. We will supplement the experiment with classical random choices so that, at the
true order d = r, every reduced numerator contributes exactly λ(d). The next lemma supplies
the arithmetic needed to do this without knowing r. The construction has three steps: sum each
progression exactly, approximate its mass by a piecewise polynomial, and round that polynomial
upward so that its total is computable without enumerating residues. Mosca and Zalka use
power sums to approximate a success probability to arbitrary precision [11, Section 4.1]. Here the
polynomial pieces have bounded degree, so their dyadic envelope can be summed exactly.
Lemma 3.4. For every 1 ≤d < B and 0 ≤j < d with gcd(j, d) = 1, there are nonnegative dyadic
numbers U(d, j, u), 0 ≤u < d, such that
0 ≤U(d, j, jt mod d) −P(d, j, t) ≤128
Q
(0 ≤t < d),
(8)
1
128d ≤S(d, j) := 1
2
d−1
∑
u=0
U(d, j, u) ≤2.
(9)
Given their integer arguments, P(d, j, t), U(d, j, u), and S(d, j) are exactly computable in time
polynomial in n, and are dyadic numbers of polynomial bit length. In particular, computing S(d, j)
does not require enumerating its d summands.
Proof. Fix d, j, and abbreviate k = k(d, j) and η = k−jQ/d. For x ≡t (mod d), put u = jt mod d,
represented in {0, . . . , d −1}. Periodicity gives the exact identity
g(kx/Q) = g(u/d + ηx/Q).
As x traverses the progression, this last argument moves a distance at most 1/2. Thus it meets
only a bounded number of the quarter-integer breakpoints of g. Split the progression at those
breakpoints by rational comparisons and integer division. On each resulting part, the real and
imaginary coordinates are affine in the progression index, so their sums are obtained from the
number of terms and the sum of consecutive integers. This computes P(d, j, t) with a bounded
number of arithmetic operations on O(n)-bit integers and rationals. Its dyadic nature is also
immediate from the original sum: each g(kx/Q) has real and imaginary denominators dividing Q,
so the squared modulus after division by Q has denominator dividing Q4.
Although each P(d, j, t) is efficiently computable, direct summation over t requires d evaluations,
which need not be polynomial in n. To construct a majorant with an efficiently computable total,
first define, for real 0 ≤u < d,
I(u) = 1
d
∫1
0
g(u/d + ηv) dv,
J(u) = |I(u)|2.
(10)
We first record two uniform estimates:
|P(d, j, t) −J(jt mod d)| ≤32
Q ,
1
8d ≤|I(u)| ≤1
d.
(11)
For the first estimate, let h = d/Q < 1 and f(v) = g(u/d + ηv). The function g has magnitude at
most one and Lipschitz constant 4
√
2, so f has Lipschitz constant less than four. The progression
points x/Q are the left endpoints of intervals of length h. Together these intervals start within h
8

<!-- Page 9 -->
of zero and end between 1 and 1 + h. Their total length is at most 1 + h. The error of the left
rectangle rule is at most 2h(1 + h), and the two endpoint discrepancies contribute at most 2h.
Consequently, writing
At = 1
Q
∑
0≤x<Q
x≡t (mod d)
g(kx/Q),
we have |At −I(u)| ≤6/Q ≤8/Q. Since |At| ≤1/d + 1/Q and |I(u)| ≤1/d, this implies the first
inequality in (11).
For the lower bound, replace g in (10) by e−2πiz. The resulting integral has magnitude
1
d
⏐⏐⏐⏐
sin(πη)
πη
⏐⏐⏐⏐≥2
πd,
where the quotient is interpreted as one at η = 0. The inequality follows from concavity of sine on
[0, π/2]. Linear interpolation on intervals of length 1/4 changes the exponential by at most
1
8
(1
4
)2
sup
z
⏐⏐⏐⏐⏐
d2
dz2 e−2πiz
⏐⏐⏐⏐⏐= π2
32.
This interpolation bound follows by Taylor expansion at the interpolated point and linear averaging
of the two endpoint remainders; it applies equally to complex-valued functions. Therefore
|I(u)| ≥1
d
(
2
π −π2
32
)
> 1
8d.
For completeness, π < 2
√
3, obtained from tan(π/6) > π/6, bounds the parenthesis below by
1/
√
3 −3/8 > 1/8. The upper bound follows from |g| ≤1.
It remains to construct a dyadic majorant whose sum is accessible. Let G be the continuous
primitive of g satisfying G(0) = 0. Its real and imaginary parts are quadratic polynomials with
rational coefficients on each quarter interval. When η ̸= 0,
I(u) = G(u/d + η) −G(u/d)
dη
.
(12)
The two arguments range in [−1/2, 3/2], so only a bounded number of pieces occur.
Their
boundaries in u arise when either argument is a quarter-integer. On each piece, I is a complex
polynomial in u of degree at most two; hence J is a rational polynomial of degree at most four. If
η = 0, the identity I(u) = g(u/d)/d gives the same conclusion. All boundaries and coefficients
have O(n) bits and can be computed with a bounded number of rational operations. In particular,
η = (kd −jQ)/d, so every nonzero η has |η| ≥1/d; the division in (12) has no hidden precision
cost.
On each piece write J(u) = ∑4
q=0 aquq, allowing zero coefficients, and set D = QB8. Replace
aq by ̃aq = ⌈Daq⌉/D. Denote the resulting piecewise polynomial by ̃J, assigning boundary points
consistently to one adjacent piece, and define
U(d, j, u) = ̃J(u) + 64
Q
(u = 0, . . . , d −1).
(13)
Because u ≥0, rounding each coefficient upward increases the value even when that coefficient is
negative. Moreover,
0 ≤̃J(u) −J(u) ≤1 + u + u2 + u3 + u4
QB8
≤1
Q.
9

<!-- Page 10 -->
Together with (11), this yields 32/Q ≤U(d, j, jt mod d) −P(d, j, t) ≤97/Q, proving (8). It also
gives
1
128d ≤1
2
d−1
∑
u=0
U(d, j, u) ≤1
2d + 65d
2Q ≤2,
where the last inequality uses d < B and Q = B16.
Finally, intersect the bounded collection of rational piece intervals with the integers 0, . . . , d−1,
using floors and ceilings and assigning each boundary integer only once. Sum each polynomial by
the integer power sums through degree four. These sums are computed, for example, recursively
from
Mq+1 =
q
∑
ℓ=0
(
q + 1
ℓ
) M−1
∑
u=0
uℓ
(0 ≤q ≤4).
Here the zeroth power sum is the count M, with u0 = 1 also at zero. These sums have O(n) bits
for M ≤B, and there are only a bounded number of pieces. This computes S(d, j) in polynomial
time without enumerating the residues. Since D is a power of two, both U and S are dyadic with
O(n)-bit representations. All operations used to compute them are rational arithmetic, integer
division, and rounding.
3.4
Three modes with a prescribed mass
Lemma 3.4 lets us add the discrepancy between P and U by uniform random choices. A further,
smaller correction will make the mass per reduced numerator exactly λ(d).
Completion of the proof of Proposition 3.1. For each reduced label, the natural scaling coefficient
λ(d)/S(d, j) need not be dyadic. We round it downward and reserve the remaining mass for the
third mode. Define
c(d, j) = 2−10n
⌊
210n λ(d)
S(d, j)
⌋
,
ρ(d, j) = λ(d) −c(d, j)S(d, j).
(14)
By (9) and λ(d) ≤1/(1024d),
0 ≤c(d, j) ≤1
8,
0 ≤ρ(d, j) ≤2 · 2−10n.
(15)
Both numbers are exactly computable dyadics of polynomial bit length.
Choose one of the following three modes with probabilities 1/2, 1/4, 1/4, respectively. In every
mode, reject unless
1 ≤d < B,
0 ≤j < d,
gcd(j, d) = 1,
ad ≡1
(mod m).
Check the label conditions before evaluating any formula involving it. An invalid label or a failed
retention test produces no candidate.
1. Run the quantum experiment. Require its phase-register success, recover the reduced label
(d, j) from the observed k, and retain the candidate d with probability c(d, j).
2. Choose independent uniform n-bit labels d, j, t. Require also t < d, and retain d with
probability
2B3(U(d, j, jt mod d) −P(d, j, t)
)c(d, j).
(16)
10

<!-- Page 11 -->
3. Choose independent uniform n-bit labels d, j, and retain d with probability
4B2ρ(d, j).
(17)
All retention probabilities are dyadic and belong to [0, 1]. Nonnegativity follows from (8) and (15);
the last two probabilities are at most
2B3 128
Q ≤256B−13 ≤1,
4B2 · 2 · 2−10n = 8B−8 ≤1.
Each retention test can therefore be implemented exactly by comparing fresh fair bits with an
integer numerator. The number of bits and all arithmetic and quantum costs are polynomial in n.
To compute the mass of the correct order, fix d = r and a reduced numerator j. By (7), Mode
1 contributes
c(d, j)
2
d−1
∑
t=0
P(d, j, t).
Each triple in Mode 2 has probability B−3 conditional on choosing that mode. Thus Mode 2
contributes
c(d, j)
2
d−1
∑
t=0
(U(d, j, jt mod d) −P(d, j, t)
).
Multiplication by j permutes the residues modulo d, so these two contributions sum to c(d, j)S(d, j).
Mode 3 contributes ρ(d, j), making the total exactly λ(d). The bin labels are distinct by Lemma 3.3,
and there are φ(r) reduced numerators. Hence
Pr(the returned candidate is r) = φ(r)λ(r).
This includes r = 1, whose sole reduced label is j = 0.
Every returned candidate satisfies ad ≡1 (mod m), so it is a multiple of the true order r. At
false labels no identity between the artificial quantity P(d, j, t) and a quantum probability was
used. This proves all claims of Proposition 3.1.
4
Factoring with verifiable auxiliary data
We next organize the order trial into a factoring process. Its successful output contains enough
auxiliary information to compute, retrospectively, the exact probabilities of all its useful transitions.
This information is produced by the process itself; it is not supplied as advice. Throughout this
section, n and B = 2n retain their values for the original input N, even when we work on a smaller
integer. We use K repetitions within each randomized transition, at most L transition slots, and
W bits per transition output, where
K = n5,
L = n10,
W = n(K + 1).
(18)
For M ≥2, define D(M) to be the following rooted occurrence tree. The root records M and
its distinct prime factors in increasing order, together with their positive exponents. For each
distinct odd prime p in that factorization, it has one child containing D(p −1); the children are
ordered by p. Equal labels under different parents are separate occurrences. There is no child for
p = 2. Every descent decreases the label, so this defines unique finite data. We write D = D(N).
For example, the root of D(21) has children D(2) and D(6), associated with its prime factors 3
11

<!-- Page 12 -->
and 7. The second child has its own D(2) child, associated with the prime factor 3 of 6; the two
occurrences of D(2) remain separate.
The recursive p −1 structure recalls Pratt’s succinct primality certificates [15]. Here there
are no primitive-root witness fields: prime labels are checked by Lemma A.1, and the auxiliary
factorizations instead determine exact orders and transition probabilities retrospectively. The order-
to-gcd splitting mechanism follows the Miller–Shor reduction [10, 17]; its required unconditional
counting argument is included in the proof below.
Proposition 4.1 (A process with verifiable transition probabilities). There is a uniformly
polynomial-time process, using the order trial of Proposition 3.1, with the following properties.
1. It either aborts or generates D. A deterministic polynomial-time verifier accepts exactly these
complete data. The process’s classical controller makes at most L transitions, and completed
runs are padded to exactly L by constant-output dummy transitions. Each transition output
has a fixed W-bit encoding.
2. Given D and the recorded classical input of a transition, one can compute a good-output
predicate, one canonical good encoding, and the exact probability s that an ordinary execution
of that transition has a good output. The probability s is dyadic, has polynomial bit length,
and obeys
s ≥1 −2−2n.
For a dummy transition, its constant output is good and canonical, and s = 1.
3. Every evolution whose transition outputs are all good completes the tasks and generates D
without aborting or reaching a resource cap. This assertion also holds when good outputs are
supplied directly. The work is polynomially bounded on arbitrary output sequences as well,
with malformed outputs causing an abort.
Only the transition output is included in its W-bit encoding. Internal order-trial registers and
recorded computational history are separate workspace and may be retained.
The W-bit output is the string consumed by the controller. The completed tree supplies the
arithmetic information for later tests, while the separate history and quantum work registers are
retained for the inverse circuit. These are three different records; the output width does not bound
the whole workspace.
Proof. We construct the process and verify these properties in turn. Each transition uses fresh
work registers and fresh randomness. Its classical output is copied to a history register before the
controller uses it; earlier quantum work is retained as inactive workspace. Consequently, conditional
on any recorded classical prefix, the next transition has exactly the distribution specified by its
recorded classical inputs, even if earlier work registers remain entangled.
The information contained in D.
Suppose that a subfactor m is being split while factoring a
node M. From D we can factor m by division from the prime list for M. Moreover, D supplies
the factorization of p −1 for every odd prime p | m. Thus it supplies the factorization of
φ(m) =
∏
pe∥m
(p −1)pe−1.
(19)
Here the formula follows by counting units modulo a prime power and using the Chinese remainder
bijection; the latter follows from Bézout’s identity. The contribution from p = 2 needs no child.
12

<!-- Page 13 -->
Given this factorization and a unit a modulo m, its order is computable exactly. Start with
exponent v = φ(m). For each prime q in its known factorization, repeatedly replace v by v/q while
q | v and av/q ≡1 (mod m). The order divides φ(m) by the coset proof of Lagrange’s theorem.
Throughout the procedure it divides v, and at termination no excess prime factor can remain.
Hence the final v is the order, and the remaining prime exponents give its factorization. There
are polynomially many modular powerings. The same procedure applies to each prime-power
component of m. These are retrospective computations: they are used to evaluate recorded
transitions once the data have been generated.
We shall use the elementary bound
φ(d)
d
≥
1
n + 1
(1 ≤d < B).
(20)
Indeed, if p1 < · · · < pk are the distinct prime divisors of d, then k ≤n and pi ≥i + 1, so the
product formula gives φ(d)/d ≥∏k
i=1 i/(i + 1) = 1/(k + 1). The empty product covers d = 1.
The controller and its two transitions.
To factor a node, apply the deterministic primality
test in Lemma A.1 to each current factor. A prime is recorded; an even composite can be split
by 2; and a composite perfect power can be split by finding an integral root. Root searches for
exponents at most n take polynomial time. Consequently the remaining case is an odd m having
at least two distinct prime divisors. We use the following two kinds of transition for this case.
A list output consists of K fields of bm = ⌈log2 m⌉bits, followed by zero padding to width W; an
order output consists of one n-bit integer followed by zero padding to width W. A dummy output
is the all-zero W-bit string. The controller rejects malformed padding, and every good-output
predicate below requires a valid encoding.
First, a list transition generates K independent uniform bm-bit integers. Entries outside [0, m)
and nonunits are ignored. A list is good if some usable entry a has unequal values of
ν2
(ordpe(a)
),
pe ∥m,
where ν2 denotes the exponent of 2 in a positive integer. We now compute its good probability
without enumerating residues.
The nonzero elements of a prime field form a cyclic group. For completeness, let T be the
least common multiple of their orders. Lagrange’s theorem gives T | p −1, while the root bound
for XT −1 gives p −1 ≤T. The exponent of a finite abelian group is attained: for each prime
power dividing that exponent, take a suitable power of an element whose order contains that prime
power, then multiply these elements of pairwise coprime orders. Thus there is an element of order
T = p −1.
Write p −1 = h2ℓ, with h odd.
In this cyclic group the counts at levels 0, 1, . . . , ℓare
h, h, 2h, . . . , 2ℓ−1h. Reduction of units modulo pe to units modulo p has an odd kernel of size pe−1.
The order of an element and the order of its reduction therefore have the same 2-adic level, and
each residue has pe−1 lifts. The corresponding counts modulo pe are
pe−1h,
pe−1h,
2pe−1h,
. . . ,
2ℓ−1pe−1h.
(21)
No level has more than half the units.
Let ci(t) be these counts for the prime-power components of m, extended by zero outside their
ranges. The Chinese remainder bijection makes the levels independent for a uniform unit. Since
there are at least two components, the probability that all levels agree is at most 1/2: for the
13

<!-- Page 14 -->
first two level laws q1, q2, ∑
t q1(t)q2(t) ≤maxt q1(t) ≤1/2. The number of favorable residues is
therefore exactly
F = φ(m) −
∑
t
∏
i
ci(t) ≥φ(m)
2
.
There are at most n components and n + 1 levels, so this formula is polynomial-time computable
from D. By (20) and 2bm ≤2m, the list’s exact good probability is
s = 1 −
(
1 −F
2bm
)K
,
F
2bm ≥
1
4(n + 1).
(22)
A canonical good list has first entry equal to the Chinese remainder residue that is 1 on the
component corresponding to the smallest prime and −1 on all others, followed by zeros. Its first
entry has levels 0 and 1.
Second, for every usable entry a, an order transition runs K independent order trials. It
outputs the smallest returned candidate, or 0 if there was none. If r = ordm(a), goodness means
that this output is r, which is also the canonical good output. By Proposition 3.1, every nonempty
candidate is a positive multiple of r, and the probability of the candidate r in one trial is φ(r)λ(r),
where λ(r) = 2−⌈log2 r⌉−10. Consequently
s = 1 −
(1 −φ(r)λ(r)
)K,
φ(r)λ(r) ≥
1
2048(n + 1).
(23)
The last bound follows from (20) and 2⌈log2 r⌉≤2r, also when r = 1.
Equations (22) and (23) give exactly computable dyadics. Their denominator exponents are
at most nK and (n + 10)K, respectively. For either transition, the lower bound on the one-trial
success parameter x gives
Kx ≥
n5
2048(n + 1) ≥
n4
4096 ≥2n
(n ≥128).
Thus (1 −x)K ≤e−2n < 2−2n, proving the required uniform bound on s. The good predicates,
probabilities, and canonical outputs are all computable from D and the classical inputs m or
(m, a).
Why good transitions produce a split.
For every positive even order output r′, try gcd(ar′/2−
1, m) and accept it only if it is a proper nontrivial divisor. If no entry produces a split, abort. If
the list and its order transitions are good, choose an entry with unequal local levels and let r be
its true order. By the Chinese remainder bijection,
r = lcm
pe∥m ordpe(a).
The largest local 2-adic level is positive. The local orders at smaller levels divide r/2, whereas at
a largest-level component ar/2 has order two. The only square roots of 1 modulo an odd prime
power are 1 and −1: in (x −1)(x + 1) ≡0 (mod pe) the entire odd prime power divides one factor.
Hence ar/2 equals 1 on the smaller-level components and −1 on the largest-level components. The
gcd is a proper nontrivial divisor. This proves that all-good outputs prevent an abort at every
split, regardless of how those outputs were obtained.
After completely factoring a node, the controller creates its specified children and factors them
in a fixed order. Once all these tasks have finished, it fills unused transition slots with dummy
transitions.
14

<!-- Page 15 -->
Size bounds and verification.
The binary splitting tree for one node M has at most log2 M
leaves: all leaf labels are at least two and their product is M. A partial run has at most log2 M
split attempts as well, including a possible final failed attempt. At each auxiliary-tree descent,
∑
p|M
p>2
log2(p −1) ≤
∑
p|M
log2 p ≤log2 M.
Thus the total logarithmic size at any depth is at most log2 N < n. In two successive descents
M →p−1 →q −1, the intermediate label is even and q > 2 divides it, so q −1 < (p−1)/2 < M/2.
There are therefore fewer than 2n+2 levels. Since every node label is at least two, each contributes
at least one to the logarithmic size; the tree has at most (2n + 2)n node occurrences. Summing
the split-attempt bound over the same levels gives at most (2n + 2)n split tasks. Each uses at
most K + 1 transitions, whence
#{list and order transitions} ≤(2n + 2)n(K + 1) ≤6n7 < n10 = L.
All deterministic work and all K trials within an order transition also have polynomial bounds.
These bounds hold even for bad output sequences. Only genuine gcd splits are accepted,
prime leaves are verified, and children are created only from the resulting actual prime factors.
An abort only shortens the work. Fixed polynomial caps on work and storage can therefore be
imposed without excluding any all-good evolution. Each node’s prime list has at most n entries of
polynomial bit length, so the occurrence bound also bounds the storage for the complete data.
A list has at most nK unpadded bits, and an order value, including zero, has n bits. Thus the
specified encodings fit within W bits and give each canonical output a unique string. The controller
depends only on these classical outputs, and internal quantum work can be retained without being
treated as part of an output.
Finally, the complete data are polynomially verifiable. Require the root label to be N. Before
arithmetic, reject node labels outside [2, B), proposed prime labels outside [2, M] at a node M,
exponents outside [1, n], and lists or trees exceeding the preceding polynomial size caps. At a
node M, require strictly increasing prime labels, check primality using Lemma A.1, and check the
factorization’s product. Then require exactly the ordered children p −1 for the distinct odd primes
in that list and apply the same checks recursively. Reject missing or extra children and malformed
or oversized records; a partial product may be rejected as soon as it exceeds M. These guards
make the verification polynomial even on arbitrary invalid records, and no true data violate them.
Unique prime factorization implies that an accepted tree is exactly D(N); only the operational
split history may vary. The all-good splitting argument ensures that every all-good evolution
supplies this complete tree. This proves the proposition.
5
From verified runs to certain output
The process in Proposition 4.1 has two useful properties: every transition has a high probability
of a good output, and a completed run supplies the data needed to calculate that probability
exactly. We now use these data only after they have been generated. The aim is a preparation
whose success probability is known before it runs. There are two normalization stages. First, every
transition will have the same retained mass z, so L slots have known success probability zL. A
second correction, applied to the complete preparation, will make that probability exactly 1/4.
15

<!-- Page 16 -->
5.1
Equalizing one transition
We first equalize a transition’s passing probability by rounding its retention downward and filling
the remaining mass with a rare uniform guess. The distinguished output used to retain a guess
need not be known when the guess is made.
Lemma 5.1 (Dyadic completion). Let W be a nonnegative integer. Consider an ordinary transition
with output in {0, 1}W , a designated set of good outputs of dyadic probability 0 < s ≤1, and a
specified good output y0. Let δ, z be dyadic rationals with 0 < δ < 1 and 0 < z ≤A := (1 −δ)s,
and suppose δ = 2−t for a positive integer t. With probability 1 −δ run the ordinary transition,
and otherwise guess a uniform W-bit output. For E = W + t + 2, define
C = 2−E
⌊
2E z
A
⌋
,
R = z −CA.
(24)
In the ordinary branch require a good output and retain with probability C. In the guessing branch
require the particular output y0 and retain with probability R2W /δ. These are valid dyadic retention
probabilities, and the total probability of passing is exactly z. These arithmetic computations have
polynomial bit complexity whenever the input dyadics have polynomial-size representations and the
values of the integers W, t are polynomially bounded.
Proof. Since z/A ≤1, we have 0 ≤C ≤1. Downward rounding gives
0 ≤R < A2−E ≤2−E,
0 ≤R2W /δ ≤1
4.
The two passing masses are AC and
δ 2−W (R2W /δ) = R,
whose sum is z. Although z/A need not be dyadic, computing its scaled floor is an exact integer
division. Every probability that is actually sampled is dyadic. The products, subtraction, and
denominator exponents have polynomial size.
5.2
Filters computed after completion
Use the process, output width, and slot bound of Proposition 4.1:
K = n5,
L = n10,
W = n(K + 1).
Every completed execution has exactly L slots, with constant-output dummy transitions after its
real work. Their good probability is 1. Set
δ = 2−2n,
z = 1 −2−n,
E = W + 2n + 2.
(25)
At each slot run the ordinary transition with probability 1 −δ, and otherwise guess its W-bit
output uniformly. Record the branch and the output. Subsequent deterministic computation uses
that output in the usual way. Malformed encodings may abort, and a proposed divisor is always
checked before a split is made. In an ordinary order transition the internal trial registers are
retained separately; the guessed string encodes only the transition’s classical output.
The actual algorithm does not yet test whether these outputs are good. It first attempts to
complete all the factorizations defining D(N). If it aborts or its generated data fail the complete
verification in Proposition 4.1, it sets its success flag to zero. Otherwise, for every recorded slot it
16

<!-- Page 17 -->
reconstructs the transition inputs and computes, from the verified data, the good-output predicate,
its probability s, and the canonical output y0. It then applies the two filters of Lemma 5.1, using
fresh independent dyadic coins. Success requires every filter to pass.
The filters are well-defined: writing ε = 2−n, the transition bound gives
(1 −δ)s ≥(1 −ε2)2 ≥1 −ε = z.
(26)
Indeed the difference on the right is ε −2ε2 + ε4 > 0 for the present range. The same bound holds
in dummy slots. Exact dyadic sampling is provided by Lemma 2.1.
Proposition 5.2 (Known probability from deferred filters). The implemented preparation just
described has success probability exactly
p∗= (1 −2−n)n10.
(27)
Every successful branch outputs the correct prime factorization of N. The preparation has polyno-
mial worst-case time and workspace, and p∗> 1/2 is an initially known dyadic with polynomial bit
length.
Proof. Fix the true mathematical data D(N) for the purpose of analysis only. Allocate fresh filter
coins in advance, with a common polynomial bound on their lengths. Consider the event obtained
by testing each slot immediately against these true data, using the same coins that the actual
algorithm will use after completion. Declare this analytical event false on a run that aborts before
all L slots are recorded. These hypothetical tests only mark an event on the same recorded runs;
their outcomes do not alter the controller’s evolution.
Condition on a recorded controller prefix of fewer than L slots together with the coins used
by its previous filters, all of which have passed. No later filter coins are exposed. Every output
in this prefix is good; choosing canonical good outputs whenever another transition is requested
gives an all-good evolution. Proposition 4.1 therefore ensures that the controller reaches the next
real or dummy slot.
Its transition inputs are fixed. Its new ordinary transition uses fresh registers, so its good-output
probability is s, even if unobserved old quantum work is entangled; this is the consequence of
Lemma 2.2 explained in Section 2. The branch choice, uniform guess, and next filter coins are also
fresh. Lemma 5.1 therefore gives conditional passing probability exactly z for this prefix. This
statement holds separately for every passing prefix and for every dummy slot. Induction over the
L slots gives probability zL for the analytical event.
We must identify this event with the one the algorithm implements. Every analytical passing
transition has a good output. Proposition 4.1 then guarantees completion of the full true data,
without abort or truncation by a cap. Such a run passes the actual data verification, and its
deferred thresholds and canonical outputs agree with those in the analytical event. Conversely, if
an implemented run passes, its verified complete prime factorizations are precisely the true data,
by unique factorization. Every deferred test is consequently the corresponding true-data test on
the same output and the same coins. The two events coincide on each recorded run. In particular,
the conditional calculation above never conditions on eventual completion, and the implementation
never uses data it has not generated.
The retained records also justify the probability calculation in a unitary implementation. Every
result used for later classical control has an immutable orthogonal history copy. Distinct histories
cannot interfere during the preparation; internal interference within a quantum trial is preserved
because its pre-interference labels are not copied. All filtering computations are classical controls
and fresh-coin comparisons. Thus Lemma 2.2 preserves the event probability just established.
17

<!-- Page 18 -->
One recorded controller run h and one fresh filter-coin tape ξ.
Both descriptions below use exactly these outputs, branch labels, and coins.
⇓
Implemented event A(h, ξ).
The run completes, verification accepts its
generated data D′, and every deferred filter
using D′, the recorded outputs, and ξ passes.
⇓
Analytical event T (h, ξ).
All L slots are recorded and pass their tests
against the true data D(N) using the same
outputs and ξ. These data are fixed only for
the proof.
T ⇒A: every output is good, so the controller completes and generates D(N); the deferred tests
coincide.
A ⇒T : verification gives D′ = D(N), so the same outputs and coins pass the same tests.
Figure 1: Two descriptions of one acceptance event. The probability calculation conditions on
passing prefixes. The implementation evaluates its filters after generating and verifying the required
data; the analytical tests leave the controller evolution unchanged.
The underlying process has polynomial caps on every branch. The s values have O(nK)
denominator bits, and the rounded filters have polynomial bit length. There are L of them, so
evaluating all deferred tests and retaining their histories still has polynomial cost. The dyadic
p∗has at most nL denominator bits and can be computed exactly by integer powering. Finally,
Bernoulli’s inequality yields
p∗≥1 −n102−n > 1
2.
At n = 128 the subtracted term is 2−58, and x102−x decreases for real x ≥128, since its logarithmic
derivative is 10/x −loge 2 < 0.
Figure 1 isolates the two implications that identify the implemented event with the event used
in the probability calculation. Both are predicates on one recorded run and the same fresh coins.
There is no exception for early completion. A run that finishes after t real transitions still
undergoes the same construction for its L−t dummy slots, each with s = 1 and one fixed canonical
string. For example, N = 2 can have only dummy slots. A prime root greater than 2 must first
generate its required p −1 descendants.
5.3
A known quarter of success and one amplification step
The target probability 1/4 is the one-step exact-amplification case of the standard reflection
formula [4, Section 2], used explicitly for exact transforms by Mosca and Zalka [11, Section 2.1].
The task here is to reach that probability with the fixed gates.
The remaining rounding is
independent of the factoring process. Encode the root factorization by n entries of n bits each:
positive primes in nondecreasing order with multiplicity, followed by zeros. Put J = n2. Because
N < 2n, there are fewer than n prime factors with multiplicity, and each prime is below 2n. Exactly
one J-bit string is valid. Lemma A.1, the ordering check, and the product check recognize it in
polynomial time. The product of an arbitrary guessed list has at most n2 bits, so this verification
is also polynomial on invalid guesses.
18

<!-- Page 19 -->
Lemma 5.3 (Quarter-success preparation). There is a polynomial-size uniform unitary preparation
VN whose flag is 1 with probability exactly 1/4 and whose flagged output is always the fixed encoding
of the prime factorization of N.
Proof. With probability 1/2, run Proposition 5.2 and retain its success with the further probability
c∗= 2−(J+2)
⌊
2J+2
2p∗
⌋
.
With probability 1/2, guess a uniform J-bit string, require it to be the valid root factor list, and
retain with probability
2J+1e,
e = 1
4 −p∗c∗
2 .
Since 1/2 < p∗≤1, we have 0 ≤c∗≤1. Rounding gives
0 ≤e < p∗2−(J+3),
0 ≤2J+1e ≤1
4.
Thus both retentions are valid polynomial-bit dyadics. The first branch contributes p∗c∗/2, and
the unique valid guess contributes
1
2 2−J 2J+1e = e.
Their sum is exactly 1/4. Place the same fixed-encoding root factor list in the output register on
either successful branch. All work and flags are retained when applying Lemma 2.2, which gives
the unitary VN.
Proof of Theorem 1.1. Let ψ = VN|0⟩, let Π project onto flag 1, and put g∗= Πψ. By Lemma 5.3,
∥g∗∥2 = 1/4. First apply the sign flip I −2Π, and then the reflection 2|ψ⟩⟨ψ| −I. Since
⟨ψ, ψ −2g∗⟩= 1 −2∥g∗∥2 = 1
2,
the resulting state is
(2|ψ⟩⟨ψ| −I)(ψ −2g∗) = 2g∗.
(28)
It has norm one and lies entirely in the successful subspace. Every basis outcome in that subspace
has the correct factor list, so measuring the output gives the factorization with certainty.
Both reflections are exact over our finite gates. The success sign is a bit test. For fixed classical
input N, the other reflection is
VN(2|0⟩⟨0| −I)V −1
N ,
where the middle test concerns all initially zero workspace, and the read-only input is held fixed. Its
sign convention may differ by an irrelevant global minus sign from a sign flip on zero. Multi-control
signs use the reversible gates and S2 described in Section 2. A circuit for inputs of a fixed bit
length performs these same operations controlled by the unchanged input bits, so its description
remains polynomial-time uniform. Inverting VN includes all of its work and history registers; none
needs to be erased separately.
Each use of VN or its inverse has polynomial size and workspace. Equation (28) is a single
amplification step at the exactly known probability 1/4, the corresponding special case of amplitude
amplification [4, Section 2]. No arbitrary-angle rotation or unbounded repetition is involved. This
proves the asserted worst-case bound and exact output.
19

<!-- Page 20 -->
A
An elementary polynomial-time primality test
The factorization procedure needs an exact test for its prime leaves and for the prime factors
appearing in its certificates. We give the required test here, including its correctness proof. It
is a convenient variant of the polynomial-congruence method of Agrawal, Kayal, and Saxena [1,
Section 4]; the auxiliary prime and constants used below are proved directly.
Lemma A.1. There is a uniform deterministic algorithm which, given integers n ≥128 and
2 ≤m < 2n, decides whether m is prime using a number of bit operations polynomial in n.
Proof. We first describe the algorithm.
1. Reject m if it is a perfect power be with integers b, e ≥2.
2. Find a prime s ≤n8 such that
gcd(s, m) = 1,
ords(m) > n2.
(29)
3. If m ≤8s, decide primality by trial division and stop. Otherwise reject if any integer from 2
through 8s divides m.
4. Accept if and only if all the congruences
(X + a)m ≡Xm + a
(mod m, Xs −1),
1 ≤a ≤8s,
(30)
hold.
We prove that the search in the second step succeeds, that the algorithm is correct, and that its
running time is polynomial.
Existence of s.
Let R = 2⌊n8/2⌋and let PR be the product of the primes at most R. The
central binomial coefficient C =
( R
R/2
) satisfies C ≥2R/(R + 1). For every prime ℓ, the factorial
valuation formula gives
vℓ(C) =
∑
j≥1
(⌊R
ℓj
⌋
−2
⌊R/2
ℓj
⌋)
≤⌊logℓR⌋.
Each summand is zero or one, and it vanishes when ℓj > R. Consequently, if π(R) denotes the
number of primes at most R, then
log2 C ≤π(R) log2 R ≤(log2 PR) log2 R.
Thus
log2 PR ≥R −log2(R + 1)
log2 R
> n6.
(31)
For the last inequality, 8 log2 n + 1 < n for n ≥128; the difference is positive at 128 and increasing
thereafter. Since R ≥n8 −1 and R + 1 ≤2n8, the displayed quotient is larger than (n8 −1 −n)/n,
which is larger than n6. On the other hand,
log2
⎛
⎝m
n2
∏
j=1
(mj −1)
⎞
⎠< n
(
1 + n2(n2 + 1)
2
)
< n6.
It follows from (31) that some prime s ≤R divides neither m nor any mj −1 with 1 ≤j ≤n2.
This is precisely (29).
20

<!-- Page 21 -->
Correctness.
Primes pass the perfect-power and trial-division checks. If m is prime, the binomial
theorem in characteristic m gives (X + a)m = Xm + am = Xm + a, so they also pass (30).
Suppose, conversely, that a composite m is accepted. It is not a perfect power, and every
prime p dividing it satisfies p > 8s. Choose one such p. In an algebraic extension of Fp, choose
a root w of 1 + X + · · · + Xs−1. Its value at 1 is s ̸= 0 in Fp, so w ̸= 1. Since s is prime, w has
multiplicative order exactly s.
For any product f of the tested linear factors X + a, reduction of (30) modulo p gives
f(X)m ≡f(Xm) (mod Xs −1). Frobenius gives the same identity with exponent p. These
identities compose: substitution X |→Xb preserves the ideal (Xs −1), so identities for exponents
b, c imply the identity for bc. Hence, for all nonnegative integers u, v,
f(w)k = f(wk),
k = mupv.
(32)
Let H be the subgroup of (Z/sZ)× generated by the residues of m and p, and put h = |H|.
By (29),
n2 < h ≤s −1.
The nonnegative powers mupv already range over H, because inverses in a finite group are
nonnegative powers. We now obtain incompatible lower and upper bounds on the number of
values f(w). These bounds adapt the root-counting arguments in [1, Lemmas 4.7–4.8 and their
footnotes], which credit the lower-bound argument to Lenstra and independently Macaj, and the
upper-bound formulation to Kalai, Sahai, and Sudan.
For the lower bound, take all products of h −1 distinct factors from X + 1, . . . , X + 8s.
The factors are pairwise distinct over Fp because p > 8s, so different subsets give different
monic polynomials. If two such polynomials f1, f2 had the same value at w, then (32) would
give f1(wk) = f2(wk) for every k mod s ∈H. This would give h distinct roots of the nonzero
polynomial f1 −f2, whose degree is at most h −1. Thus all these values are distinct, and their
number is at least
(
8s
h −1
)
≥
( 8s
h −1
)h−1
≥8h−1.
(33)
Here
(M
t
) ≥(M/t)t follows by comparing each factor (M −i)/(t −i) with M/t. No division by
f(w) has been used. Indeed f(w) = 0 is itself impossible, since (32) would give h roots of the
nonzero polynomial f, of degree h −1.
For the upper bound, put q = ⌊
√
h⌋. The (q + 1)2 > h pairs 0 ≤u, v ≤q give two distinct
pairs for which the corresponding integers k1 = mupv and k2 = mu′pv′ agree modulo s. They are
different as integers: since m is composite and not a perfect power, it has a prime divisor p′ ̸= p.
Equality of k1 and k2 would force u = u′ by taking p′-adic valuations, and then v = v′. Now
wk1 = wk2, so (32) makes every value counted in (33) a root of the nonzero polynomial T k1 −T k2.
Its degree is at most
max(k1, k2) ≤m2q < 22nq ≤22n
√
h < 22h.
But (33) is at least 8h−1 = 23h−3 > 22h, since h > n2 ≥1282. This contradiction proves correctness.
Running time.
Every exponent in a representation m = be with b ≥2 satisfies e < n, so binary
search for integer roots with exponents 2, . . . , n implements the first step in polynomial time. The
search for s uses trial division to recognize primes up to n8, followed by gcd and successive modular
powers to test (29). These operations are polynomial in n and do not use the primality test under
construction. The trial divisions involving m are also bounded by a polynomial in n. Finally,
21

<!-- Page 22 -->
elements of (Z/mZ)[X]/(Xs −1) are represented by s coefficients of at most n bits. Schoolbook
cyclic multiplication and repeated squaring test each of the 8s congruences using polynomially
many bit operations, since s ≤n8 and the exponent m has at most n bits. The prime factor p,
the extension field, and the exponents in the root count are used only in the correctness proof and
need not be computed. All loops have uniform polynomial bounds, completing the proof.
22

<!-- Page 23 -->
References
[1] M. Agrawal, N. Kayal, and N. Saxena, PRIMES is in P, Ann. of Math. (2) 160 (2004), no. 2,
781–793. doi:10.4007/annals.2004.160.781.
[2] C. H. Bennett, Logical reversibility of computation, IBM J. Res. Develop. 17 (1973), no. 6,
525–532. doi:10.1147/rd.176.0525.
[3] G. Brassard and P. Høyer, An exact quantum polynomial-time algorithm for Simon’s problem,
Proceedings of the Fifth Israeli Symposium on Theory of Computing and Systems, IEEE
Computer Society, 1997, 12–23. arXiv:quant-ph/9704027v1.
[4] G. Brassard, P. Høyer, M. Mosca, and A. Tapp, Quantum amplitude amplification and
estimation, Contemp. Math. 305 (2002), 53–74. doi:10.1090/conm/305/05215. Preprint:
arXiv:quant-ph/0005055v1.
[5] R. Cleve, A. Ekert, C. Macchiavello, and M. Mosca, Quantum algorithms revisited, Proc. R. Soc.
Lond. A 454 (1998), no. 1969, 339–354. doi:10.1098/rspa.1998.0164. Preprint: arXiv:quant-
ph/9708016v1.
[6] L. K. Grover, A fast quantum mechanical algorithm for database search, Proceedings of the
28th Annual ACM Symposium on Theory of Computing (STOC 1996), ACM, 1996, 212–219.
arXiv:quant-ph/9605043v3.
[7] P. Høyer, Arbitrary phases in quantum amplitude amplification, Phys. Rev. A 62 (2000),
052304. doi:10.1103/PhysRevA.62.052304. Preprint: arXiv:quant-ph/0006031v1.
[8] M. Imran, An exact quantum order finding algorithm and its applications, arXiv:2205.04240v4,
2022.
[9] F. M. Lev, An integral version of Shor’s factoring algorithm, 2001. arXiv:quant-ph/0109103v1.
[10] G. L. Miller, Riemann’s hypothesis and tests for primality, J. Comput. System Sci. 13 (1976),
no. 3, 300–317. doi:10.1016/S0022-0000(76)80043-8.
[11] M. Mosca and C. Zalka, Exact quantum Fourier transforms and discrete logarithm algorithms,
Int. J. Quantum Inf. 2 (2004), no. 1, 91–100. Preprint: arXiv:quant-ph/0301093v1.
[12] H. Nishimura and M. Ozawa, Perfect computational equivalence between quantum Turing
machines and finitely generated uniform quantum circuit families, Quantum Inf. Process. 8
(2009), no. 1, 13–24. doi:10.1007/s11128-008-0091-8. Preprint: arXiv:quant-ph/0511117v3.
[13] M. Ozols, M. Roetteler, and J. Roland, Quantum rejection sampling, Proceedings of the 3rd
Innovations in Theoretical Computer Science Conference (ITCS 2012), ACM, 2012, 290–308.
doi:10.1145/2090236.2090261. Preprint: arXiv:1103.2774v4.
[14] C. Pilatte, Unconditional correctness of recent quantum algorithms for factoring and computing
discrete logarithms, Forum Math. Pi 14 (2026), e5. doi:10.1017/fmp.2025.10023. Preprint:
arXiv:2404.16450v3.
[15] V. R. Pratt, Every prime has a succinct certificate, SIAM J. Comput. 4 (1975), no. 3, 214–220.
doi:10.1137/0204018.
23

<!-- Page 24 -->
[16] O. Regev, An efficient quantum factoring algorithm, 2023, revised 2024. arXiv:2308.06572v3.
[17] P. W. Shor,
Polynomial-time algorithms for prime factorization and discrete loga-
rithms on a quantum computer,
SIAM J. Comput. 26 (1997),
no. 5,
1484–1509.
doi:10.1137/S0097539795293172. Preprint: arXiv:quant-ph/9508027v2.
[18] T. Toffoli, Reversible computing, in Automata, Languages and Programming (J. de Bakker and
J. van Leeuwen, eds.), Lecture Notes in Computer Science, vol. 85, Springer, Berlin–Heidelberg,
1980, pp. 632–644. doi:10.1007/3-540-10003-2_104.
[19] V. Vedral, A. Barenco, and A. Ekert, Quantum networks for elementary arithmetic operations,
Phys. Rev. A 54 (1996), no. 1, 147–153. doi:10.1103/PhysRevA.54.147. Preprint: arXiv:quant-
ph/9511018v1.
24
