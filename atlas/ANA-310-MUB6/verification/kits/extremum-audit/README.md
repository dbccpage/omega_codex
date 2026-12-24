# Extremum and symmetry tests for dimension-six MUB certificates

**Circle result.** Replacing a verified set of intervals on the four equal-sign quaternionic circles gives a complete eight-chart cover with **40,888 leaves** and upper bound **0.12489999170553**. The archived 40,922-leaf maximum is **0.12499406263806**. Both bounds are on the cubic certificate used in the obstruction. An exact extremum of a physical observable has yet to be identified. [Verified replacement addresses and bounds](circle/results.json)

## Does the worst case lie at the Cayley seam?

The largest archived upper is on the East chart for \((l,s)=(1,-1)\), on \([323/512,1293/2048]\). At its midpoint \(2585/4096\), the verifier gives the following upper values while holding the midpoint and its proposed multiplier fixed.

| Fraction of original width | Upper |
| --- | ---: |
| 1 | 0.12499406263806 |
| 1/2 | 0.05827186825970 |
| 1/4 | 0.02815415587017 |
| 1/16 | 0.00686199900239 |
| 1/256 | 0.00042550726399 |
| Point | 0.00000000084058 |

All 16 point tests at \(t=\pm1\) passed. Geometrically identical East and West seams agreed. The largest seam upper was \(9831/12500000000000=0.00000000078648\). Every component admitted an interior point with a larger point upper. For singleton tests the probe admits equality in the interval guards and uses exactly zero Cayley chord. The positive-width results were also checked against the pristine producer.

The scalar depends on the chosen kernel rows, residuals, the right inverse, perturbations over the interval and upward rounding. Its final output lies on a fixed rational grid and varies within a chart. A continuous rational function finite on the whole interval cannot equal that nonconstant grid-valued output. The three printed figures describe specific procedures. The 0.047585 result uses the five-interval collar \(|t|\le 1/200000\); the narrower 0.04895 cross-check uses unsharpened constants; the full-circle run uses its own perturbation estimate. A different analytic invariant could still admit a univariate sign proof. For \(f=P/Q\) with \(Q>0\), the polynomial certifying \(f<1/8\) is \(Q-8P\). An endpoint value alone leaves the interior sign open.

**How the smaller cover was checked.** Of the original intervals, 40,788 stay in place. Splitting 22 gives 44 checked children. Joining 112 adjacent intervals in disjoint pairs gives 56 checked replacements. Another 72 proposed joins failed and were discarded. The verifier checked exact adjacency from −1 to +1 on all eight charts. The new strict gap is \(10000829447/10^{14}\). The 209 positive-width comparisons matched an independently compiled copy of the original arithmetic. The stored result also binds the retained archived rows by SHA-256.

From this folder, given a checkout of [the reviewed Omega revision](https://github.com/dbccpage/omega_codex/tree/c4ab577e0b439645a0b7fcb53dab04fa0c7441f6) with the data and Rust sources present, run:

~~~sh
python -B circle/replay.py /path/to/omega_codex /path/to/empty-build-dir --verify
~~~

## Which symmetry actually acts?

For Erlwein’s listed 216 unitary and 216 antiunitary projective symmetries of the isolated triple \(T_0\), the isolated equality projector has **three unitary and three antiunitary stabilizers**. Reduction at the split prime 241 distinguishes 72 images. Every action that fixes the residue was tested in characteristic zero over \(\mathbb Q(\zeta_{24},\sqrt5)\) using \(U\rho^\sigma=\rho U\). On this group the orbit has exactly \(432/6=72\) elements. The orbit supplies 72 equality rays. Exhaustion of all minimizing rays uses the separate equality-locus argument.

At the algebraic family tip the three *published tip generators* act on both the 24 ray labels and the 18 reference labels. Closing these permutations gives a group of order **24** and a point stabilizer of order **1**. This measures the generated permutation group. A larger automorphism group would need its own construction.

There is a concrete failure of the proposed shared action in the supplied coordinates. Let \(D=I_2\otimes\mathrm{diag}(1,\omega,\omega^2)\), with \(\omega=e^{2\pi i/3}\). It permutes the reference rays at \(T_0\). At the family boundary \(\alpha=1\), the first flat Hadamard column has top coordinates \((1,-i,1)\) up to normalization. The ratio of its second to first coordinate after applying \(D\) is \(-i\omega=e^{i\pi/6}\). Ratios in the Hadamard basis there are fourth roots, and those in the third basis are cube roots. The image is flat and cannot lie in the standard basis. Thus this member of the isolated group does not preserve that boundary triple. The four historical cardinalities alone neither give maps between the equality loci nor exclude other minimizing rays. Also, subgroups of orders 2 and 3 cannot be consecutive subgroups in an inclusion chain.

~~~sh
python -B isolated_stabilizer.py
python -B tip_orbit.py ../one-equator-three-axes/kits/family-maximum.zip
python -B boundary_clock.py ../one-equator-three-axes/kits/boundary.zip
~~~

The first command reuses Erlwein’s pinned exact group and witness modules in the neighboring isolated-wall kit and needs its Python dependencies. The two archive checks use only the standard library and authenticate the relevant source or generator bytes.

## What the modular rank engine proves about actual triples

Fix the first basis to the identity, dephase the first rows of the other two, and dephase the first column of the second basis. This leaves 55 independent phase coordinates before imposing orthogonality and unbiasedness. At \(T_0\), index rows and columns by \((b,x),(h,y)\in\mathbb Z_2\times\mathbb Z_3\). With \(\zeta=\exp(2\pi i/12)\), use exponents \(6bh+4xy\) and \(6bh+4xy+3b+4x^2\) for the other two unnormalized bases.

The checker verifies the 60 ordered orthogonality equations and the 36 cross-modulus equations in \(\mathbb Z[\zeta_{12}]\). For phase derivatives it uses the Laurent identity \(\overline z=z^{-1}\) on the unit torus. The same 55 Jacobian rows have determinant **118 mod 241** and **768 mod 1201**. Either nonzero residue proves the corresponding minor is nonzero in characteristic zero. The analytic inverse function theorem applied after gauge fixing gives local isolation at this triple. The script uses the existing modular row engine and independently recomputes the selected determinant. [Triple-equation computation](triple_jacobian.py)

~~~sh
python -B triple_jacobian.py
~~~

This minor counts no other components. The published 1104/1176, 734/735 and 1470/1470 ranks belong to the equality equations at one fixed triple. Even complete complex Hilbert data can miss real topology. For instance \(x^2+y^2=1\) and \(x^2-y^2=1\) are isomorphic over \(\mathbb C\) and their real loci have one and two connected components. Passing to phase, permutation and unitary equivalence also requires control of the quotient. Connectivity of a graph of possible edges implies connectivity of the physical space only after checking actual pieces, their overlaps and exhaustion. Continuity of \(m\) implies that its image on a connected component is an interval. Representative values alone do not specify its endpoints.

## How much of the Gram check fits in one inequality?

We reconstructed the positive complement \(S=W^\top QW\) from Erlwein’s public matrix and witness. A positive diagonal congruence gives a matrix \(A\) on which the smallest diagonal is at least \(4{,}470{,}346{,}765/2^{32}\). The sum of squares of **all** off-diagonal entries is at most \(1{,}958{,}008/2^{64}\), counting both halves. The diagonal lower bound therefore exceeds the Frobenius norm of the off-diagonal part. This proves positive definiteness in one comparison after reading the matrix. The kernel and change-of-basis checks in the original global proof still supply their respective premises.

A second calculation encloses all 370 exact LDLᵀ pivots strictly above zero. We also expanded the first 32 pivots over the number field and checked their enclosures against the full calculation. On the original unscaled matrix, an independent relative-error calculation isolates row 23 as the unique minimum, approximately 0.99999860748980305, with row 20 next. The replay takes the original archive as its only external input. [Proof, source hashes and commands](gram/README.md) · [Recorded bounds](gram/results.json) · [Erlwein’s reader archive](https://zenodo.org/records/24805044)

## Which margins can be compared?

The 370-row Gram quantity is the fraction of a diagonal left after subtracting absolute off-diagonal entries. A row ratio near one expresses strong diagonal dominance. Its distance to the chosen reporting threshold 0.99999 is a different quantity from the slack below the circle certificate’s 1/8 ceiling. The family-minimum downward shift and a quadrant-cover margin belong to their own inequalities. These numbers supply no common distance to dimension-six unbiasedness.

For a positive definiteness test, \(LDL^\top\) and strict diagonal dominance can each be sufficient. A successful factorization alone does not reproduce the authenticated minimum row or its bracket. The matrix with rows \((1,2),(2,5)\) has positive LDL pivots 1 and 1 and negative first Gershgorin margin. The existing Rust near-cancellation branch compares algebraic norms exactly when integer root enclosures do not decide a sign. The Pell-unit control tests this case. [Exact sign implementation](https://github.com/dbccpage/omega_codex/blob/c4ab577e0b439645a0b7fcb53dab04fa0c7441f6/code/rust/math/mub/isolated_wall.rs#L107-L173)

**MUB-04.** The tolerance implication applies to an individually certified floor. Section 2 of the monograph and the claim ledger now name the additional exhaustion term needed to apply the numerical family floor to every complex MUB triple. [Monograph](../../paper.md) · [Claim ledger](../../paper_claim_ledger.md)
