# The prime-pair estimate left by Attempt 1

**Statement** At modulus one the least exponent for the unit-interval root mean square of the genuine Gaussian discrepancy equals $\sup_\rho\Re\rho-1/2$. For each fixed $0<\alpha<1/2$, a one-sided bound on a specified signed off-diagonal sum is equivalent to the exclusion of every zero with $\Re\rho>1/2+\alpha$.

**Holds On (Terms)** Use $G(v)=e^{-v^2/4}/\sqrt{4\pi}$, $\Lambda(1)=0$, and the same Gaussian, centering, nontrivial zeta zeros and multiplicities as in the merged modulus-one proof. Every estimate is uniform over all sufficiently large integers $N$. Constants may depend on the fixed exponent.

**Discharges / Extends** Gives the exact strength of averaging over one unit of log cutoff. Removes the continuous main term at a uniform, explicit cost and separates the diagonal contribution.

**Counterexamples / Excluded Scope** Cancellation of a reflected pair at its midpoint says nothing about this integral. The checked critical-line theorem and the identity below give a uniform upper bound for the full signed off-diagonal. A direct proof from prime pairs remains open here. [Modulus-one corollary](../../../../atlas/papers/000_anomalon_cosmos/ANA-001-SN/paper.md#7-a-signed-prime-sum-at-modulus-one)

**Lean / Rust / Receipt Pointers** The derivation is in prose. The finite Python receipt in this checkpoint tests the earlier transcripts. [Merged analytic inputs, lines 36–75](https://github.com/dbccpage/omega_codex/blob/06d04c2762af051a187644fa99ace1aa56a2ceae/atlas/papers/000_anomalon_cosmos/ANA-001-SN/docs/signed_sum_audit.md#L36-L75)

## A uniform mean square excludes each forbidden pole

Set
$$
D(u)=\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}G(u-\log n)
-\int_1^\infty x^{-1/2}G(u-\log x)\,dx,\qquad
M_N=\left(\int_N^{N+1}|D(u)|^2\,du\right)^{1/2}.
$$
Write $\Theta=\sup_\rho\Re\rho$. The merged pointwise estimate gives $M_N=O(e^{(\Theta-1/2)N})$. Conversely, suppose $M_N=O(e^{\alpha N})$. For real $\sigma>\alpha$, Cauchy–Schwarz gives
$$
\int_N^{N+1}e^{-\sigma u}|D(u)|\,du
\le e^{|\sigma|}e^{-\sigma N}M_N .
$$
Summing the geometric majorant gives absolute, locally uniform convergence of the positive half of the Laplace transform on $\Re z>\alpha$. The negative half is entire by the Gaussian left tail. On $\Re z>1/2$ (and $\Re z>\alpha$) the transform equals
$$
 e^{z^2}\left[-\frac{\zeta'}{\zeta}(1/2+z)-\frac1{z-1/2}\right].
$$
Its continuation has residue $-m_\rho e^{(\rho-1/2)^2}\ne0$ at each distinct $z=\rho-1/2$. Thus $\Theta\le\alpha+1/2$. Together the two directions give
$$
 \min\{\alpha\in\mathbb R:M_N=O(e^{\alpha N})\}=\Theta-\tfrac12.
$$
A bound uniform on every unit interval therefore controls individual zeros. One fixed $0<\alpha<1/2$ gives a fixed-width zero-free strip. Bounded $M_N$, or the estimate for every $\alpha>0$, gives RH by reflection.

## Center the coefficients before squaring

Put $f_u(x)=x^{-1/2}G(u-\log x)$ and $c_n=(\Lambda(n)-1)/\sqrt n$. For $u\ge1$,
$$
 D(u)=S(u)+R(u),\qquad S(u)=\sum_{n\ge1}c_nG(u-\log n),\qquad
 |R(u)|\le\int_1^\infty |f_u'(x)|\,dx
 \le\frac{2e^{1/4}}{\sqrt{4\pi}}e^{-u/2}.
$$
Indeed $R(u)=\sum_{n\ge1}f_u(n)-\int_1^\infty f_u(x)\,dx$. Compare $f_u(n)$ with the integral on $[n,n+1]$ and sum the variations. The function increases up to $x=e^{u-1}$ and decreases thereafter, so its total variation is at most twice its maximum. The reverse triangle inequality now bounds the difference of the two window norms by $O(e^{-N/2})$.

For $a=\log m$, $b=\log n$, completing the square gives the exact weight
$$
 K_N(m,n)=\int_N^{N+1}G(u-a)G(u-b)\,du
 =\frac{e^{-(a-b)^2/8}}{4\pi}
 \int_N^{N+1}e^{-(u-(a+b)/2)^2/2}\,du .
$$
The Gaussian ensures absolute convergence on each compact window, so
$$
 \int_N^{N+1}|S(u)|^2\,du=A_N+T_N,\qquad
 A_N=\sum_n c_n^2 K_N(n,n),\qquad
 T_N=2\sum_{m<n}c_mc_n K_N(m,n).
$$
The diagonal satisfies $0\le A_N\ll(1+N)^2$. To see this, split at integer log bins $j\le\log n<j+1$. On each bin, $\sum 1/n=O(1)$ and $(\Lambda(n)-1)^2\le(j+2)^2$. The squared Gaussian on the bin and the unit window is bounded by a constant times $\exp[-(\max\{|j-N|-1,0\})^2/2]$. Sum over $j\ge0$.

Consequently, for fixed $0<\alpha<1/2$, the equivalent estimate has the **one-sided** form
$$
 T_N\le C_\alpha e^{2\alpha N}\qquad(N\ge N_\alpha).
$$
Necessity follows from $T_N\le A_N+T_N$ and the norm comparison. Sufficiency follows since the polynomial diagonal fits inside $O(e^{2\alpha N})$. At $\alpha=0$ retain the full $A_N+T_N$ in the boundedness target. The kernel is positive, but $c_mc_n$ has both signs. Taking absolute values of those products discards precisely the cancellation to be estimated.

countermodel: The isolated pair $P(z)=1/(z-a)+1/(z+a)$ with real $a\ne0$ has $P(0)=0$ and $P'(0)=-2/a^2$. Its squared modulus at any regular real shift $\delta\ne0$ is positive.

obstructs: A point evaluation that cancels two principal parts cannot rule out all estimates of positive quadratic quantities. The window implication above identifies an estimate of exactly the requisite strength. An independent derivation using the genuine prime weights alone would give a second route.
