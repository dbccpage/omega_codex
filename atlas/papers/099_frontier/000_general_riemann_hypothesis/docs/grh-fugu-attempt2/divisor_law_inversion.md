# Inverting the divisor law at modulus one

**Statement** The Gaussian-centered prime sum solves an exact dilation equation with an explicitly computable, rapidly decreasing right-hand side. Its Möbius inverse is absolutely localizable to $|\log d-u|\le20\sqrt u$ up to $O(e^{-2u})$. The checked critical-line theorem bounds the central signed sum uniformly, since the complete inverse is $D+\gamma_E G$ and the omitted tail tends to zero. [Modulus-one corollary](../../../../atlas/papers/000_anomalon_cosmos/ANA-001-SN/paper.md#7-a-signed-prime-sum-at-modulus-one)

**Holds On (Terms)** Use real log cutoffs, $\Lambda(1)=0$, the ordinary Möbius function, the zeta functional equation and the normalized Gaussian $G(v)=e^{-v^2/4}/\sqrt{4\pi}$. $\gamma_E$ denotes Euler's constant. Write $w_u(x)=x^{-1/2}G(u-\log x)$ for $x\ge1$. The uniform bound on the central signed sum additionally uses the checked zeta critical-line theorem (`riemannHypothesis`, `riemannZeta_eq_zero_re`; `propext`, `Classical.choice`, `Quot.sound`). [Checked theorem and terms](../grh-replay.md)

**Discharges / Extends** Gives the discrete and continuous dilation factors, the endpoint-correct partial summation formula, and the order of vanishing of the forcing at a multiple zero. The Gaussian bound below supplies the tail justification missing from the submitted inversion argument.

**Counterexamples / Excluded Scope** Small forcing does not control its inverse where the multiplier vanishes. A bound for sharp Mertens sums is sufficient input. Its endpoint does not follow by holomorphy alone.

**Lean / Rust / Receipt Pointers** Prose derivation extending the [modulus-one transform](https://github.com/dbccpage/omega_codex/blob/06d04c2762af051a187644fa99ace1aa56a2ceae/atlas/papers/000_anomalon_cosmos/ANA-001-SN/docs/signed_sum_audit.md#L36-L56) and the [unit-window norm](../grh-fugu-attempt1/unit_window_prime_pairs.md), using the [Rust kernel receipt](../grh-rust-replay.json) for the uniform central-band bound. The nine Lean declarations in this checkpoint concern the listed algebraic identities.

## Exact forcing

Write $D(u)=\sum_n\Lambda(n)w_u(n)-\int_1^\infty w_u(x)\,dx$, $Y=D+\gamma_E G$ and $(Kf)(u)=\sum_{k\ge1}k^{-1/2}f(u-\log k)$. For $H_j=\sum_{k\le j}1/k$,
$$
 KY(u)=R(u)=\sum_{n\ge1}(\log n+\gamma_E)w_u(n)
            -\int_1^\infty H_{\lfloor x\rfloor}w_u(x)\,dx.
$$
Indeed $k^{-1/2}w_{u-\log k}(m)=w_u(km)$, and $\sum_{m\mid n}\Lambda(m)=\log n$. Changing variables $x=ky$ gives $k^{-1}\int_k^\infty w_u(x)\,dx$ for the continuous term. All interchanges at fixed $u$ converge absolutely by Gaussian decay in the log argument.

An elementary estimate gives $|R(u)|+|R'(u)|\ll(1+u)e^{-u/2}$ for $u\ge1$. Use $H_{\lfloor x\rfloor}=\log x+\gamma_E+O(1/x)$ and compare the sum of $f(x)=(\log x+\gamma_E)w_u(x)$ with its integral by $\int_1^\infty|f'(x)|\,dx$. With $t=\log x$, the integrand is bounded by $e^{-t/2}G(u-t)$ times $1+(1+t)(1+|u-t|)$. Translation by $u$ yields the estimate. Differentiating in $u$ introduces only further polynomial factors in $u-t$. The harmonic error costs $O(e^{-u/2})$. On the negative axis, the defining formula and $G(v-\log x)\le e^{-v^2/4}G(\log x)$ for $v\le0$ give Gaussian decay (with a polynomial for the derivative).

The finer expansion $H_{\lfloor x\rfloor}=\log x+\gamma_E+(1/2-\{x\})/x+O(x^{-2})$ improves the harmonic error alone to $O(e^{-3u/2})$. The sawtooth has a bounded periodic primitive vanishing at $1$. Integrate by parts against $w_u(x)/x$ and bound its total variation by twice its maximum, which is $O(e^{-3u/2})$. The $x^{-2}$ remainder costs the same order by Gaussian integration.

## What disappears at a zero

Write $s=1/2+z$ and use the bilateral transform with kernel $e^{-zu}$. Initially $\Re z>1/2$. The multiplier is $\zeta(s)$ and
$$
 \widehat R(z)=e^{z^2}\left[-\zeta'(s)-\frac{\zeta(s)}{s-1}+\gamma_E\zeta(s)\right].
$$
At $s=1$ the first two terms cancel the double pole but leave $-\gamma_E/(s-1)$. The third removes the simple pole. The right side thus extends to an entire function. If $\zeta(s)=(s-\rho)^m g(s)$ and $g(\rho)\ne0$, the bracket has leading term $-m g(\rho)(s-\rho)^{m-1}$. Division by $\zeta(s)$ recovers a **simple** pole of $\widehat Y$ with residue $-m e^{(\rho-1/2)^2}$ for every $m\ge1$. At a simple zero the derivative cancels in the quotient. There is no inverse derivative in this residue.

The entire formula also gives a stronger absolute tail estimate for this particular $R$. Invert on $\Re z=1$ and move to $\Re z=-j$ for any integer $j\ge2$. On this line the zeta functional equation, $|\Gamma(x+iy)|\le\Gamma(x)$ for $x>0$, and absolute convergence of $\zeta(1-s)$ give
$$
 |\zeta(s)|+|\zeta'(s)|\le\exp\{O(j\log(j+2))+O(|\Im z|)\}.
$$
For the derivative apply Cauchy's estimate on disks of radius $1/4$ with the same bounds. The constants are absolute. For each fixed $j$, standard vertical-strip growth and $e^{-(\Im z)^2}$ justify the shift. Inversion, also after multiplication by $z$ for the derivative, now gives $\exp[-jv+j^2+O(j\log(j+2))]$ for $v\ge1$. Taking $j$ nearest $v/2$ at large $v$, and using the direct bound for $v\le0$, yields globally
$$
 |R(v)|+|R'(v)|\ll e^{-v^2/8}.
$$

## Absolute localization and signed inversion

Möbius inversion gives
$$
 Y(u)=\sum_{d\ge1}\frac{\mu(d)}{\sqrt d}R(u-\log d).
$$
To justify inversion, insert $R=KY$, group by $n=dk$, and use $\sum_{d\mid n}\mu(d)=\mathbf1_{n=1}$. The double sum is bounded by $\sum_n\tau(n)n^{-1/2}|Y(u-\log n)|$, finite at fixed $u$ by the negative Gaussian tail. For the inverse itself, a log bin $j\le\log d-u<j+1$ has absolute mass
$$
 \ll e^{u/2+j/2}\exp[-(\max\{|j|-1,0\})^2/8].
$$
For large $|j|$ the last two $j$-dependent factors are bounded by $C e^{-j^2/16}$. For $|\log d-u|>20\sqrt u$, reserving half of this for summation proves a total $O(e^{-2u})$. This uses the strengthened forcing estimate on the positive axis. With only the elementary bound, a cutoff $d\le e^{u-u^{1/2+\varepsilon}}$ for $0<\varepsilon<1/2$ saves a sublinear amount in the exponent. A fixed lower tail threshold $d>e^{u+1}$ still includes fixed-width log bins of order $e^u$ integers.

On $|\log d-u|\le1$ the individual absolute-value sum has order $e^{u/2}$. For the lower bound, $R$ is real analytic by Gaussian convolution and is nonzero somewhere since its transform is not identically zero. Some subinterval of $[-1,1]$ thus has $|R|\ge c>0$. The square-free density $\sum_{d\le x}|\mu(d)|=6x/\pi^2+O(\sqrt x)$ gives $\gg e^u$ contributing integers there, each of weight $\asymp e^{-u/2}$. The upper bound follows from boundedness on that compact interval. This absolute cost leaves a factor $e^{\delta u}$ above the desired pointwise scale. Whether different subranges cancel is an arithmetic question.

## Summation by parts and the independent prime-side test

Set $M_{1/2}(X)=\sum_{d\le X}\mu(d)/\sqrt d$. The atom $d=1$ is included. Finite partial summation starting at $1^-$ and passage to infinity give
$$
 Y(u)=\int_0^\infty M_{1/2}(e^s)R'(u-s)\,ds .
$$
For example, keeping only the atom at $d=1$ gives $\int_0^\infty R'(u-s)\,ds=R(u)$. Subtracting an extra $R(u)$ would lose this atom. The kernel has bounded $L^1$ mass. Its support extends to $s>u$, which must be included in estimates.

The classical Mertens bound from Vinogradov–Korobov and partial summation give $|M_{1/2}(e^s)|\ll e^{s/2-cs^{3/5}/(\log s)^{1/5}}$ for large $s$. On $[u/2,3u/2]$ take the saving at $u/2$ and integrate $e^{(s-u)/2}|R'(u-s)|$; outside this interval Gaussian decay absorbs the trivial $O(e^{s/2})$ bound. The resulting $|Y(u)|\ll e^{u/2-c'u^{3/5}/(\log u)^{1/5}}$ is weaker than direct use of the zero-free region in the Gaussian zero sum.

A fixed sharp bound $M_{1/2}(X)=O(X^{1/2-\delta})$ would suffice and would continue $1/\zeta(s)$ to $\Re s>1-\delta$ by partial summation. The converse with the same endpoint exponent needs more than the absence of poles. The task only needs cancellation after convolution with this specific $R$, uniformly in the unit-window norm. By absolute localization and the negligible term $\gamma_E G$, it suffices, and is necessary, to prove
$$
 \int_N^{N+1}\left|
 \sum_{|\log d-u|\le20\sqrt u}\frac{\mu(d)}{\sqrt d}R(u-\log d)
 \right|^2du\ \ll_\delta e^{(1-2\delta)N}
$$
for one fixed $0<\delta<1/2$ and every sufficiently large $N$.

countermodel: At a zero of multiplicity $m$ the forcing transform vanishes to order $m-1$, whereas the divisor multiplier vanishes to order $m$.

obstructs: Entire continuation or rapid decay of the forcing alone cannot carry that estimate through inversion. This is a local calculation for any such zero, without assuming an off-line zero exists.
