# A physical trace obstruction for the 192 exceptional isolated pairs

Mathematical proof, 30 November 2026. The source catalog gives 384 disjoint centered boxes, each containing a unique unbiased ray for the fixed quartet in quaternionic dimension six. Its exact overlap screen retains 816 unordered pairs that could be orthogonal. On 192 of these pairs, restricting the linear unbiasedness constraints leaves 11 complex coordinates. For each of these 192 pairs the check below excludes **any** further common unbiased ray perpendicular to both. The third ray need not belong to the catalog. Together with the separate 624-pair check this treats every possible pair among the 384. The existence of a triple containing at most one cataloged isolated ray is a broader question. [Full trace receipt](trace-cubic-receipt.json) · [Integer verifier](verify_trace_cubic.py)

## The physical constraint

In the complex model of a quaternionic ray write \(x=(a,\bar b)\in\mathbb C^{12}\), \(Jx=(-b,\bar a)\). A unit quaternionic vector has \(\|x\|=\|Jx\|=1\), and these two columns are complex orthogonal. Its decomposable bivector \(P=x\wedge Jx\) has Euclidean norm one and physical trace

\[
\tau(P)=\sum_{r=0}^5 P_{r,6+r}=\sum_r(|a_r|^2+|b_r|^2)=1.
\]

All 70 quadratic Grassmann–Plücker identities hold after restricting the vector to the 8-dimensional complex complement of two known quaternionic rays. The unbiasedness constraints are linear in \(P\): the contraction with the measured ray's two columns equals its quaternionic measurement probability, and six equal outcomes give their common value determined by the trace. The same setup and the integer perturbation bounds are used in `../quaternionic/verify_pluecker.py`.

## Verified coordinates

Let \(W'\) be an exact basis for the pair complement near a rational 12-by-8 approximation \(W\). Let \(V'\) be a basis for the nullspace of 17 independent restricted linear unbiasedness equations near a rational 28-by-11 approximation \(V\). Each true candidate has \(P=(\bigwedge^2 W')V'z\). Discarding three additional unbiasedness equations can only enlarge the test space. An approximate right inverse of each constraint matrix, multiplied out in exact fixed-point arithmetic, proves that the selected rows remain independent and bounds the basis corrections \(e_W,e_V\). The input 384-ray root enclosures give the initial pair matrix perturbation.

The checker verifies both corrections below 0.1 in operator norm and both proposal Gram defects below 0.01. The least singular value of each corrected basis therefore exceeds 0.89. The least singular value of the exterior-square map is at least the square of the least singular value on vectors. Consequently \(\|z\|<0.89^{-3}<2\). This bound holds for every normalized putative third ray, regardless of where on the unit sphere it lies.

Let \(T\) be the rational row obtained by restricting the six-term physical trace through the proposed \(W,V\). With \(w,v\) upper bounds for their two operator norms, the error in \(T\) is bounded by

\[
3\{e_W(2w+e_W)(v+e_V)+w^2 e_V\}+100/S,\qquad S=10^{14}.
\]

Here \(\|\tau\|=\sqrt6<3\). The exterior-square difference bound follows by expanding the two tensor factors. Truncating the 28 trace coefficients and then their product with \(V\) costs less than \(100/S\) in total. The numerical row \(T\) used in this calculation consists of exact Gaussian rationals. The checker verifies that twice this error is less than 1/2. The physical identity now forces \(|Tz|^3>1/8\).

## Cubic polynomial check

Let \(Q\) contain the ordinary quadratic coefficients of twice the 70 Plücker polynomials in the 11 coordinates, evaluated on the approximate \(V\). The exact corrected coefficients \(Q'\) vanish on the quadratic monomials of every candidate: \(Q'm_2(z)=0\). With factor-two diagonal conventions handled in `verify_trace_cubic.py`, the interval code bounds \(\|Q-Q'\|\le d_Q\). For degree 2 and 3, the vector \(m_d\) of unweighted symmetric monomials satisfies \(\|m_d(z)\|\le\|z\|^d\) by the multinomial theorem.

For each pair, a floating-point least-squares calculation proposes Gaussian rational linear multipliers \(L_{ir}\). For acceptance the checker multiplies the coefficient matrices with integer arithmetic, collecting the coefficients of every degree-three monomial in

\[
(Tz)^3-\sum_{i,r}L_{ir}z_i\,(Qm_2(z))_r.
\]

If their Euclidean norm is at most \(e\), then any candidate satisfies \(|Tz|^3\le(e+\|L\|_F d_Q)\|z\|^3\). For the archived reference witnesses the integer checker verifies that \(8(e+\|L\|_F d_Q)\le 0.00149517928632\) across all 192 cases. With newly proposed witnesses the replay requires the exact strict inequality below 1/8 in every row. This contradicts the independently verified strict lower bound of \(1/8\). Neither exact membership in the homogeneous ideal nor the absence of every complex projective solution is needed. In three diagnostic controls the complex cubic quotient had dimension 14 and the quartic quotient had dimension 18. [Diagnostic controls](pluecker-selected-diagnostic.json)

## Replay

Run `python -B verify_trace_cubic.py` in this directory with NumPy installed and the sibling `quaternionic` directory and the bundled ray catalog in their source locations. NumPy proposes bases, generalized inverses and multipliers. Every accepted bound on a true candidate uses fixed-point Gaussian integers and explicitly rounded error bounds. The receipt lists all input hashes and every pair's verified constants. The earlier catalog's root boxes, its Krawczyk replay and the separate generic-pair checker are required upstream inputs.
