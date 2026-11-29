# When the period does not divide the Fourier register

AuthorityEffect None

## Statement

The order of 2 modulo 21 is 6. A binary register has \(Q=2^n\) slots, so the package's earlier period formula, which takes \(Q=r m\), cannot be instantiated with \(r=6\) at any width. In a 512-slot register the six residues still have an exact Fourier spectrum. Its support depends on which residue the modular readout returned.

| Observed \(2^x\bmod21\) | First exponent \(s\) | Number of exponents | Frequencies with exactly zero amplitude |
| --- | --- | ---: | --- |
| 1 or 2 | 0 or 1, respectively | 86 | 128 and 384 |
| 4, 8, 16 or 11 | 2, 3, 4 or 5, respectively | 85 | None |

The input is the equal-amplitude sum of the basis states at the compatible exponents. The result concerns exact algebraic zeros. Sampling probabilities, precision, continued-fraction decoding and the cost of preparing this state remain obligations for an order-finding algorithm. [Package QFT](../../from_u0_to_computation/lean4/FromU0ToComputation/CyclotomicQFT.lean) · [Local Lean derivation](../../lean/ComputationReview/FourierWindows.lean)

## Holds On (Terms)

Use the package's involutive commutative ring with a designated root \(\omega\), its cancellation condition for \(1-\omega^d\) when \(0<d<Q\), and a nontrivial scalar ring with \(1\ne0\). A window of length \(L\) has positions \(s+tr<Q\) for \(0\le t<L\). The formal input adds one basis vector for each position. A positive stride ensures distinct positions. The Fourier matrix uses positive exponents and no normalization. At a harmonic, deciding whether the coefficient is nonzero also requires \(L\cdot1\ne0\) in the ring. The concrete example uses integer coefficients modulo \(X^{256}+1\). The package credits Google DeepMind's formal quantum computation project for inspiration. This window calculation extends the Omega Codex generator's Fourier semantics. [Earlier circuit review and attribution](qft_encoding.md)

For positive width the concrete scalar has $2^{n-1}$ integer coefficients. Multiplication wraps powers of $X$ using $X^{2^{n-1}}=-1$. The proof checks associativity by expanding both products of three polynomials into the same signed sum. For an off-harmonic exponent, repeated squaring constructs a multiplier that takes $1-\omega^d$ to 2. If the former annihilates a polynomial, doubling each integer coefficient therefore yields zero, and every coefficient vanishes. This is where the concrete implementation earns the cancellation law used below. The circuit separately proves bounded bit flips and reversal. For every nontrivial instance at width at least two, removing the final swaps changes matrix entry $(1,1)$. [Concrete scalar construction](../../from_u0_to_computation/lean4/FromU0ToComputation/CyclotomicQFT.lean)

## Discharges / Extends

1. Expand the finite sum of basis vectors by columns of the actual matrix. At frequency \(k\) the amplitude is
   \[
   \omega^{ks}\sum_{t=0}^{L-1}(\omega^{kr})^t.
   \]
   Multiplication by the leading phase preserves zeros because its conjugate is its inverse.
2. When \(Q\nmid kr\), multiplying the geometric sum by \(1-\omega^{kr}\) gives \(1-\omega^{krL}\). Reduce \(kr\) modulo \(Q\) to apply the package's cancellation condition. In a nontrivial ring it also gives \(\omega^e=1\) exactly when \(Q\mid e\). Thus an off-harmonic amplitude is zero exactly when \(Q\mid krL\). At a harmonic the coefficient is \(L\omega^{ks}\).
3. For \(Q=512,r=6\), the 512 exponents decompose into two progressions of length 86 and four of length 85. The Lean proof identifies each progression with the actual modular-function fiber. It then classifies **all** 512 frequencies in each case using the zero criterion. The Rust control generates the orbit by repeated modular doubling and evaluates all 3,072 amplitudes as integer coefficient vectors. It uses the divisibility prediction only for comparison. [Rust exact checks](../../rust/src/fourier_windows.rs) · [Formal and executable receipt](factor_and_fourier_evidence.json)

## Counterexamples / Excluded Scope

**Algebraic Parseval does not supply a physical probability measure.** Take the five residues with identity conjugation, \(Q=2\), and root \(-1=4\). For the only off-harmonic exponent, \(1-\omega=2\) is invertible. All the package's scalar laws hold. The nonzero vector \((1,2)\) has squared sum \(1+4=0\) modulo 5. Its Fourier image is \((3,4)\), also of squared sum zero. Scaling by two satisfies the algebraic Parseval identity exactly. Turning this squared sum into a normalized probability for every nonzero state needs further terms. In the concrete integer cyclotomic construction, a complex embedding, normalization, preparation and detector rule must be accounted for separately. [Physical realization card](cmp-026.md)

For \(Q=512\) and length 85 every bin is supported. This fact alone gives no probability of recovering the period from one observation. The classical Cogentic paper uses a different experiment on unit square roots and a different cost measure. Its success calculation conditions on a public transcript and keeps the selected roots hidden until the last step. [Classical comparison](google_factorization_intake.md#what-the-hidden-square-root-contributes)

## Lean / Rust / Receipt Pointers

The eleven local Fourier theorems include a closed, axiom-free order check for 2 modulo 21. The geometric zero criterion uses Lean's `propext`; the remaining dependency sets are listed by declaration in the receipt. The Rust tests also compare 27,687 frequency entries across 1,119 windows over the field of 97 elements and enumerate all 25 two-coordinate vectors over the five residues. The general window statement is from Lean. The Rust checks are finite. [Verifier](../../code/claims/factor_and_fourier.py) · [Receipt](factor_and_fourier_evidence.json)
