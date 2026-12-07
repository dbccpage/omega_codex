# Which additive shifts still need cancellation?

**Statement** At modulus one both ends of the additive-shift sum fit inside the proposed budget. For each fixed $0<\delta<1/2$, the one-sided estimate on the remaining band is equivalent to excluding $\Re\rho>1-\delta$ at every height.

**Holds On (Terms)** Use the normalized Gaussian $G(v)=e^{-v^2/4}/\sqrt{4\pi}$, $c_n=(\Lambda(n)-1)/\sqrt n$, and all sufficiently large integer windows $[N,N+1]$. Write $X=e^N$. All sums use the genuine weights, including $\Lambda(1)=0$.

**Discharges / Extends** Proves the short-shift estimate, sums the infinite Gaussian tail, and gives upper and lower bounds for the absolute cost of a representative interior block. The spectral comparison uses the already derived window theorem.

**Counterexamples / Excluded Scope** A fixed cutoff in logarithmic coordinates does not truncate a Gaussian. A bound on a count of exceptional zeros permits a single exceptional zero. The paper obtains the one-sided middle-band saving by applying the checked critical-line theorem and subtracting the two tails. A direct estimate using the middle-band correlations remains open here. [Modulus-one corollary](../../../../atlas/papers/000_anomalon_cosmos/ANA-001-SN/paper.md#7-a-signed-prime-sum-at-modulus-one)

**Lean / Rust / Receipt Pointers** Prose proofs. [Unit-window theorem and diagonal estimate](../grh-fugu-attempt1/unit_window_prime_pairs.md) · [Gaussian explicit formula and unconditional estimates](https://github.com/dbccpage/omega_codex/blob/06d04c2762af051a187644fa99ace1aa56a2ceae/atlas/papers/000_anomalon_cosmos/ANA-001-SN/docs/signed_sum_audit.md#L36-L75)

## Two ends of the sum

Put $b_m(u)=c_m G(u-\log m)$, $A_N=\int_N^{N+1}\sum_m b_m(u)^2\,du$ and
$$
 T_N(h)=2\int_N^{N+1}\sum_{m\ge1}b_m(u)b_{m+h}(u)\,du,\qquad T_N=\sum_{h\ge1}T_N(h).
$$
The Gaussian gives absolute convergence on each window. Cauchy–Schwarz in $m$ yields $|T_N(h)|\le2A_N$ for every $h$. The merged bound $A_N\ll(1+N)^2$ therefore gives
$$
 \sum_{1\le h\le H_N}|T_N(h)|\ll e^{(1-2\delta)N},\qquad
 H_N=\left\lfloor e^{(1-2\delta)N}/(1+N)^2\right\rfloor .
$$
This spends only a constant multiple of the budget, which suffices for a big-O target. In fact Chebyshev's bound $\psi(x)\ll x$ gives $A_N\ll1+N$: in the bin $j\le\log n<j+1$, use $\Lambda(n)^2\le(j+1)\Lambda(n)$ and $\sum\Lambda(n)/n\ll1$, then sum the Gaussian bin weights. We retain the earlier $H_N$ for comparison.

At the far end put $L_N=\exp(N+20\sqrt N)$. If $h>L_N$ then $n=m+h>L_N$. Writing $B(u)=\sum_{n\ge1}|b_n(u)|$ and $B_>(u)=\sum_{n>L_N}|b_n(u)|$, positivity gives
$$
 \sum_{h>L_N}|T_N(h)|\le 2\int_N^{N+1}B(u)B_>(u)\,du\ll e^{-2N}.
$$
Here is a bound for the entire infinite tail. In the bin $j\le\log n-u<j+1$, there are at most $e^{u+j+1}$ integers. Using $|\Lambda(n)-1|\le1+\log n$, its mass is bounded by a constant times
$$
 e^{u/2}(2+u+|j|)\exp\!\left(j/2-(\max\{|j|-1,0\})^2/4\right).
$$
Summing all bins gives $B(u)\ll(1+N)e^{u/2}$. For $n>L_N$ only $j\ge20\sqrt N-2$ occur. The exponential in the bin bound is at most $C e^{-j^2/8}$. Keep half of that Gaussian for summation to get $B_>(u)\ll(1+N)e^{u/2}\exp(-(20\sqrt N-2)^2/16)$. The asserted product bound follows uniformly on the window.

countermodel: Take $m$ and $h$ both near $L_N$, with $h>L_N$. Then $\log(1+h/m)$ is near $\log 2$, even as $N$ grows.

obstructs: The difference of the two log arguments alone cannot give the claimed Gaussian saving. The far-tail proof uses the location of $\log(m+h)$ relative to the window. There are infinitely many shifts above $L_N$.

## Size and sign in the middle

On $X\le m\le2X$ and $\sqrt X<h\le X$, the integrated product of the two Gaussians is bounded above and below by positive absolute constants. In this block the sum of the absolute values of the individual weighted products has order $X$. For the upper bound use $\sum_{X\le n\le3X}|\Lambda(n)-1|\ll X$ by Chebyshev and $\sqrt{m(m+h)}\ge X$. For the lower bound restrict to multiples of 6 for both $m$ and $h$. Then both $m$ and $m+h$ have at least two prime factors, and the two centered numerators both equal $-1$. There are $\gg X^2$ such pairs and each absolute product costs $\gg 1/X$. This calculation concerns absolute values **before** summing over $m$.

On the subrectangle $X\le m\le5X/4$, $3X/2\le n\le7X/4$, the four terms in $(\Lambda(m)-1)(\Lambda(n)-1)$ each have unsigned aggregate of order $X$ after weighting, by the prime number theorem in fixed-ratio intervals. The linear and constant terms therefore matter at leading order. A saving for a single subrectangle would be interesting, but the signed total can also use cancellation across its boundaries.

The estimate for the middle band is
$$
 \sum_{H_N<h\le L_N}T_N(h)\le C_\delta e^{(1-2\delta)N}\qquad(N\ge N_\delta).
$$
Both excluded ends are absolutely bounded on that scale, so this assertion and the full one-sided target imply each other with adjusted constants. The earlier window theorem gives equivalence with $\Re\rho\le1-\delta$ for every nontrivial zeta zero. A selected interval of shifts has no established correspondence to a selected interval of zero heights.

## What the spectral calculation actually gives

The classical Gaussian Vinogradov–Korobov estimate gives
$$
 T_N\ll\exp\!\left(N-\frac{cN}{(\log N)^{2/3}(\log\log N)^{1/3}}\right)
$$
as a one-sided upper bound for large $N$. The nonnegative diagonal is subtracted, so a polynomial error need not be added. In the zero sum count each distinct zero once with its multiplicity. At $|\Im\rho|>\sqrt N$ one may reserve half the Gaussian for summation and get $O(1)$ on $[N,N+1]$. At the split $\sqrt{2N}$ the same calculation gives $O(e^{-N/2})$. Below the split the zero-free region gives a lower bound for the **minimum** of $1-\Re\rho$ over the zeros there. It supplies a shrinking width and no assertion that this minimum attains that width.

A uniform window estimate excludes every pole in its open half-plane by absolute convergence of the Laplace integral. A single spectral term gives no lower bound for the full signed sum on a prescribed window. A density estimate of the form $N(\sigma,T)\ll T^{2(1-\sigma)+\varepsilon}$ by itself permits a zero to the right of $1-\delta$. Its contribution has exponent set by its own real part. The proposed deduction of a fixed-width strip by applying the exponent $1-2\delta$ to all exceptional zeros consequently fails. No fixed saving for the signed middle band follows from these estimates.
