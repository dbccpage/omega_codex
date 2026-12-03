# Generic orthogonal pairs on the eight circles have no unbiased orthogonal extension

Consider the fixed quaternionic quartet in dimension six. The [prior circle proof](CIRCLE_FAMILY_PROOF.md) classifies the circle pairs by their labels. There are eight products of circles: for each ℓ=0,1 and s,t=±1, take x from (m=0,ℓ,s) and y from (m=1,ℓ,t). Every choice of phases u,v on such a product gives an orthogonal pair. The [mixed certificate](MIXED_PROOF.md) bounds every circle–known-box overlap above zero.

**Theorem.** On each of the eight two-parameter products, the set of phase pairs that admit an arbitrary third unbiased orthogonal ray is contained in a proper algebraic subset of the phase torus. In particular it has area zero and no interior. Its dimension is at most one. The certificate also gives specific unextendible pairs on every component. It leaves open whether any exceptional phase pair actually admits a third.

## The two linear reductions

Write the quaternionic column as a+bj with complex six-vectors a,b. Its complex representation has two columns (a,conj b) and (−b,conj a). A third vector orthogonal to the chosen two quaternionic rays lies, in this representation, in the kernel W of four complex orthogonality equations in twelve coordinates. Its complex image is a two-plane in W. A unit representative gives a nonzero decomposable bivector in Λ²W. For the two complex bra rows of each quaternionic measurement outcome, evaluate their exterior product on that bivector. On a physical vector this yields the quaternionic squared overlap, by the determinant of its two-by-two complex representation.

Use the six coordinate bras at unit norm and the 18 chirp bras at norm √6. Sum the six coordinate forms to get the trace. Each coordinate form times six, and each chirp form itself, must equal this trace. Retaining any five differences per basis is sufficient for the exclusion. In a chosen kernel basis of dimension eight this gives a 20-by-28 matrix. At the specialization u=v=1 it has rank 20 for all eight label choices. A possible bivector therefore belongs to a linear space with eight parameters Y. Decomposability imposes the 70 ordinary four-index Plücker quadrics on Λ²W. Their restrictions at this point span all 36 quadratic monomials in Y. In particular Yᵢ²=0 for each i, excluding every nonzero bivector over the complex numbers.

## Why one specialization proves an almost-everywhere result

All complex conjugates in the formulas for phases are replaced by their inverses on the unit torus. Before solving the two linear systems, their coefficients and underlying forms are Laurent polynomials in u,v over Q(ζ₂₄). On any chart selected by nonzero pivot minors the kernel bases are rational functions. The checker verifies the two full row ranks and the full quadratic rank by exhibiting nonzero minors after specialization to u=v=1 and reduction modulo 241 with ζ₂₄ sent to 2, a primitive 24th root. Conjugation is performed on the cyclotomic expressions *before* reduction, using ζ₂₄⁻¹. Each pivot and the full-rank quadratic minor thus has a numerator that is nonzero in the original field at u=v=1. On the simultaneous nonvanishing locus of their numerators and denominators, the same contradiction holds. The omitted locus is the zero set of a nonzero Laurent polynomial. A nonzero Laurent polynomial restricted to the unit two-torus has a zero set of area zero, for example by applying the one-variable root count twice. Its real algebraic dimension is at most one.

## Checks

    python -B verify_circle_pluecker.py
    python -B verify_circle_trace.py --all24

The [generic checker](verify_circle_pluecker.py) and [rank receipt](circle-pair-receipt.json) include 32 exact finite-field specializations. Twenty-eight exclude a third ray by spanning all quadratics. The other four illustrate another case. At equal signs s=t and v=iu the second circle endpoint equals the coordinatewise left product ix. At u=1 the complex cubic span has rank 350 out of 364 and contains the trace cubed modulo the test prime. Such membership after finite-field reduction alone does not imply membership in characteristic zero.

The [physical trace checker](verify_circle_trace.py) addresses this special case directly. For ℓ=0,1 and s=t=±1, the two endpoint bras are enclosed using ζ₂₄=(√6+√2+i(√6−√2))/4 and outward integer arithmetic. The certificate constructs a rational approximation to trace³ as a linear combination of the Plücker quadrics times linear forms. Using the checked kernels of four orthogonality constraints and sixteen independent measurement equations, it encloses all coefficient, basis and multiplier errors on a normalized physical ray with ||Y||<2. The physical trace is one; its computed approximation must have cube of absolute value greater than 1/8. The enclosure gives a contradictory strict upper bound below 1/8. [Trace method](../cross-checks/verify_trace_cubic.py) · [Four u=1 cases](circle-trace-receipt.json)

The physical check passes for all 24 choices u=ζ₂₄ʲ at v=iu on each of the four equal-sign components. The 96 strict upper bounds are all at most 0.00001443412296 against the physical lower threshold 0.125. This is a finite phase grid on the special curve. [96-case trace receipt](circle-trace-24-receipt.json)

The phase relation v=iu with *opposite* signs instead gives the parity-flipped pair Dx after a right unit rephasing. The conclusions here do not require identifying different phases as quartet symmetries.
