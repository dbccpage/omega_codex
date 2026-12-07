# What a signed prime sum detects

**Statement** For the Gaussian-centered von Mangoldt sum $D$ at modulus one, its least exponential growth rate as $u\to+\infty$ equals $\sup_\rho\Re\rho-1/2$, where $\rho$ ranges over the nontrivial zeros of $\zeta$. The checked Alpöge–Sernau theorem sets this exponent to zero and the endpoint estimate gives boundedness on $[0,\infty)$.

**Holds On (Terms)** Use the genuine von Mangoldt weights at every prime power, the Gaussian and continuous centering below, and the classical continuation, functional equation and zero counting estimates for the Riemann zeta function. To evaluate the exponent we use the checked zeta critical-line theorem. All growth estimates here use an unbounded range of real cutoffs. [Checked theorem and terms](../../../../../experiments/riemann_hypo/docs/grh-replay.md)

**Discharges / Extends** The sharp dyadic transform in the submitted paper detects every strip zero. Gaussian smoothing gives an absolutely convergent sum over the zeros and identifies the endpoint growth rate. It also makes estimates from shrinking classical zero-free regions stronger than direct transfer of the sharp prime number theorem error.

**Counterexamples / Excluded Scope** A direct derivation from the prime weights without the external critical-line theorem remains open in this project. The finite divisor probes, preserved determinants and translation-invariant pairings discussed below can each hold while their proposed conclusion fails.

**Lean / Rust / Receipt Pointers** These are proofs in prose. The finite rival and the quotient-height construction have their own source receipts. The receipt for the ANA-001 archive covers the staged arithmetic suite. [Finite rival](../../../../../experiments/riemann_hypo/docs/grh-projection/paragraph_compression/GRH6_RESIDUAL.md) · [Quotient height](../../../../../experiments/riemann_hypo/docs/grh-projection/quotient-height.md) · [Suite scope](../paper_claim_ledger.md)

## 1. The sharp dyadic sum and its surviving tail

Write $\psi(x)=\sum_{n\le x}\Lambda(n)$, $E(x)=\psi(x)-x$, $M(x)=\sum_{n\le x}\mu(n)$, and $B(x)=\psi(2x)-2\psi(x)=E(2x)-2E(x)$. For real $x\ge1$ put
$$
K(y)=\log(\lfloor2y\rfloor!)-2\log(\lfloor y\rfloor!)-\lfloor 2y\rfloor\log 2.
$$
Möbius inversion of $\log n=\sum_{d\mid n}\Lambda(d)$ gives $\psi(y)=\sum_{d\le y}\mu(d)\log(\lfloor y/d\rfloor!)$. Since $\sum_{d\le2x}\mu(d)\lfloor2x/d\rfloor=1$ and $\log(0!)=0$,
$$
 B(x)=\log 2+\sum_{d\le2x}\mu(d)K(x/d).
$$
For $d\le\sqrt{x}$, the total absolute cost is $O(\sqrt{x}\log(2x))$. Indeed $\lfloor2y\rfloor$ equals $2\lfloor y\rfloor$ or $2\lfloor y\rfloor+1$, and Stirling's bounds for the central binomial coefficient give $K(y)=O(\log(2y))$ for $y\ge1$. For $0<\delta<1/2$ a bound $B(x)=O(x^{1-\delta})$ is therefore equivalent to the same bound for the combined signed tail $d>\sqrt{x}$. Cancellation can occur across its subranges.

On $x<d\le2x$, the kernel is exactly $-\log 2$. The contribution is $-(\log 2)(M(2x)-M(x))$. Replacing the signed weights by absolute values on this block costs order $x$. For integer $x$ the non-square-free count is at most $x\sum_{k\ge2}k^{-2}+\sqrt{2x}$ by the union bound over prime squares. Thus $\sum_{x<d\le2x}|\mu(d)|\ge(2-\pi^2/6)x-\sqrt{2x}$. An independently proved bound $|M(2x)-M(x)|\ll x^{1-\delta}$ would already exclude zeros in $\Re s>1-\delta$: sum the increments at $x/2,x/4,\ldots$ to get $M(x)\ll x^{1-\delta}$, then continue $1/\zeta(s)$ by partial summation. Estimating the entire tail leaves open the possibility of a different proof.

For $\Re s>1$, integrate the jumps and substitute $y=2x$ to obtain
$$
 \int_1^\infty B(x)x^{-s-1}\,dx
 =\frac{2^s-2}{s}\left(-\frac{\zeta'}{\zeta}(s)\right).
$$
Here $\psi(y)=0$ for $1\le y<2$. The multiplier has no zero in $0<\Re s<1$. At a zero $\rho$ of multiplicity $m_\rho$, the residue of the inverse Mellin integrand is $-m_\rho x^\rho(2^\rho-2)/\rho$. The pole is simple for every $m_\rho\ge1$. A power bound for $B$ would make the transform holomorphic in the corresponding open half-plane. This argument needs no assertion that one oscillatory residue dominates the others at each $x$. For the sharp cutoff, Perron inversion at a jump gives the midpoint value. A contour proof of the pointwise bound must control the crossed residues, truncation, and the return to the specified endpoint convention. The factor $1/s$ alone gives no integrable majorant for the whole vertical line.

## 2. Gaussian smoothing gives the exact exponent

Use $G(v)=(4\pi)^{-1/2}\exp(-v^2/4)$ and
$$
 D(u)=\sum_{n\ge2}\Lambda(n)n^{-1/2}G(u-\log n)
      -\int_1^\infty x^{-1/2}G(u-\log x)\,dx.
$$
For $\Re z>1/2$, absolute convergence allows Fubini. The bilateral transform of $G$ is $e^{z^2}$, so
$$
 \int_{\mathbb R}e^{-zu}D(u)\,du
 =F(z)=e^{z^2}\left(-\frac{\zeta'}{\zeta}(1/2+z)-\frac1{z-1/2}\right).
$$
Centering cancels the pole at $z=1/2$. For $w_\rho=\rho-1/2$, the residue is $-m_\rho e^{w_\rho^2}\ne0$. At the other end of the $u$-axis, $D(-v)\sim-2G(v)/v$ as $v\to+\infty$. Indeed the continuous term divided by $G(v)$ is $\int_0^\infty e^{-(v-1)t/2-t^2/4}\,dt\sim2/v$ by rescaling and dominated convergence. The prime term divided by $G(v)$ is $O(2^{-v/2})$ by extracting the factor $n^{-v/2}$ in the convergent Gaussian sum.

Invert the transform on $\Re z=1$ and move to $\Re z=-1$. The zeta functional equation gives $\zeta'/\zeta(-1/2+it)=O(\log(2+|t|))$ there. Use heights $T\to\infty$ at distance $\gg1/\log T$ from every nearby zero ordinate. Such heights in successive unit intervals follow from the local zero count $O(\log T)$. The classical partial-fraction estimate for $\zeta'/\zeta$ then costs $O(\log^2 T)$ on the horizontal segments, which the factor $e^{-T^2}$ absorbs. No trivial zero is crossed. The zero count also gives $\sum_\rho m_\rho e^{-(\Im\rho)^2/2}<\infty$, with distinct zeros indexed once. Consequently, uniformly for $u\ge0$,
$$
 D(u)=-\sum_\rho m_\rho\exp(w_\rho^2+uw_\rho)+O(e^{-u}).
$$
For the classical inputs see E. C. Titchmarsh, *The Theory of the Riemann Zeta-function*, 2nd ed., revised by D. R. Heath-Brown, chapters III and IX.

Let $\Theta=\sup_\rho\Re\rho$. The displayed sum gives $D(u)=O(e^{(\Theta-1/2)u})$, including the endpoint even if the supremum is unattained. Conversely, suppose $D(u)=O(e^{\alpha u})$ for $\alpha<\Theta-1/2$. Its bilateral transform would be holomorphic throughout $\Re z>\alpha$ by the Gaussian left tail. There exists a zero with $\Re w_\rho>\alpha$, and uniqueness of meromorphic continuation gives a contradiction to its nonzero residue. Thus
$$
 \min\{\alpha\in\mathbb R:D(u)=O(e^{\alpha u})\text{ as }u\to+\infty\}
 =\Theta-\tfrac12.
$$
By reflection of the zeros, each of the following is equivalent to RH: $D(u)=O(1)$, and $D(u)=O_\varepsilon(e^{\varepsilon u})$ for every $\varepsilon>0$. We can now use the forward implication with the checked theorem.

### Consequences on every window

Alpöge’s theorem, in the compact proof checked in the replay, gives $w_\rho=i\gamma$ for every nontrivial zero. The sum in §2 is therefore bounded in absolute value by $\sum_\rho m_\rho e^{-\gamma^2}$, independently of $u$. Including the uniform contour remainder gives $D(u)=O(1)$ on $[0,\infty)$. [Rust kernel receipt](../../../../../experiments/riemann_hypo/docs/grh-rust-replay.json)

For the discretely centered sum $S(u)=\sum_{n\ge1}(\Lambda(n)-1)n^{-1/2}G(u-\log n)$, the sum–integral comparison gives $S(u)-D(u)=O(e^{-u/2})$ for $u\ge1$, and both $S$ and $D$ are bounded on $[0,1]$. If $A_N$ is the nonnegative diagonal and $T_N=\sum_{h\ge1}T_N(h)$ the full signed off-diagonal in $\int_N^{N+1} S(u)^2\,du$, then for **every** integer window $N\ge0$,
$$
0\le A_N+T_N=O(1),\qquad T_N=-A_N+O(1).
$$
The prime number theorem gives $A_N/N\to 1/\sqrt{8\pi}$ for this unit window and this normalization of $G$. Consequently $T_N/N\to-1/\sqrt{8\pi}$ on the checked critical-line input. The signed off-diagonal cancels the linear diagonal to within a bounded remainder.

Fugu's short-shift refinement uses $|T_N(h)|\le2A_N$. For fixed $0<\delta<1/2$ and $B_N=e^{(1-2\delta)N}$, taking $H_N=\lfloor B_N/(4A_N)\rfloor$ bounds the absolute short-shift sum by $B_N/2$. The far tail $h>L_N=e^{N+20\sqrt N}$ costs $O(e^{-2N})$. Subtracting these two ranges from the full signed sum gives $\sum_{H_N<h\le L_N}T_N(h)\le B_N/2-A_N+O(1)$ for all sufficiently large $N$. [Window identity](../../../../../experiments/riemann_hypo/docs/grh-fugu-attempt1/unit_window_prime_pairs.md) · [Diagonal asymptotic and shift bounds](../../../../../experiments/riemann_hypo/docs/grh-fugu-attempt2/signed_shift_ranges.md)

The divisor-law inversion writes $Y(u)=D(u)+\gamma_E G(u)$ as a sum of $\mu(d)R(u-\log d)/\sqrt d$, with $R$ the forcing function defined in the linked derivation. The entire contribution from $|\log d-u|>20\sqrt u$ is $O(e^{-2u})$ in absolute value for all sufficiently large $u$, and the central sum is bounded on every compact prefix $0\le u\le u_0$. Thus the central signed sum equals $Y(u)+O(e^{-2u})=O(1)$ pointwise for every $u\ge0$, and its squared integral is $O(1)$ on every integer window $N\ge0$. [Divisor identity and tail estimate](../../../../../experiments/riemann_hypo/docs/grh-fugu-attempt2/divisor_law_inversion.md)

### Estimates from classical shrinking zero-free regions

Integration by parts against $d(\psi(e^t)-e^t)$ gives the signed identity
$$
 D(u)=G(u)-\frac12\int_0^\infty
 (u-t-1)e^{-t/2}G(u-t)E(e^t)\,dt .
$$
The term $G(u)$ comes from $E(1)=-1$. Direct insertion of the Vinogradov–Korobov prime number theorem error yields $|D(u)|\ll \exp(u/2-c u^{3/5}/(\log u)^{1/5})$ for large $u$ and some $c>0$. On $u/2\le t\le 3u/2$ bound the saving at $u/2$ and integrate the remaining polynomial times the tilted Gaussian. Off this interval the Gaussian absorbs the trivial $E(e^t)=O(e^t)$ envelope.

The Gaussian zero sum exploits more of the smoothing. Split at $|\Im\rho|=\sqrt u$. Above that height, $e^{-(\Im\rho)^2}\le e^{-u/2}e^{-(\Im\rho)^2/2}$ cancels the worst growth $e^{u/2}$ and the tail is $O(1)$. Below that height the classical de la Vallée Poussin zero-free region gives $|D(u)|\ll\exp(u/2-cu/\log u)$. The Vinogradov–Korobov region improves this, for large $u$, to
$$
 |D(u)|\ll\exp\!\left(\frac u2-
 \frac{c' u}{(\log u)^{2/3}(\log\log u)^{1/3}}\right).
$$
Constants can be reduced to include bounded heights. The right-hand side still grows faster than $e^{\alpha u}$ for every fixed $\alpha<1/2$. This difference between the sharp PNT transfer and the Gaussian estimate matters when assessing a proposed saving.

### A failed prime-side decomposition

In the proposed Vaughan decomposition, the small–small correction must be $-(\Lambda_{\le U}*\mu_{\le U}*\mathbf1)(n)$, where $*$ denotes Dirichlet convolution and $\mathbf1(n)=1$. The identity follows by splitting $\mu$ and $\Lambda$ at $U$ in $\log=\mathbf1*\Lambda$ and $\mu*\mathbf1$ equal to the convolution unit:
$$
 \Lambda=\Lambda_{\le U}+\mu_{\le U}*\log
 -\Lambda_{\le U}*\mu_{\le U}*\mathbf1
 +\mu_{>U}*\Lambda_{>U}*\mathbf1 .
$$
countermodel: For any $U\ge2$ and prime $p>U$, at $n=2p$ the term $\mu_{\le U}*\log$ equals $\log 2$. The correct small–small term subtracts $\log 2$ via $2\mid 2p$. Using $md=n$ in place of $md\mid n$ makes the subtraction zero. The other two terms vanish.

obstructs: The shortened decomposition assigns $\log2$ to $2p$ although $\Lambda(2p)=0$. Estimates based on that decomposition cannot be transferred to the genuine $D$.

The two proposed errors $e^{u/4}\sqrt U+e^{u/2}/\sqrt U$ balance at $U=e^{u/4}$ and give order $e^{3u/8}$. A bound of that order for the *whole* centered sum, uniform at all large $u$, would already exclude $\Re\rho>7/8$. The balancing calculation supplies no estimate for the corrected sums.

## 3. What a conserved report sees

The $S(n)$ index counts licensed construction stages. A proposed successor must specify an unresolved obstruction, its repair, what the repair preserves and its cost. A dyadic presentation, a Postnikov stage and a zero ordinate each have their own indexing terms. [Reading guide](../education/reading_guide.md)

At the prime 5 the rational columns $(t,1)$ and $(-1,0)$ preserve the full Gram determinant 1, while the quotient Schur complement equals $1/(t^2+1)$. Starting with $t_0=2$, the recurrence $t_{j+1}=t_j+(t_j^2+1)$ makes $5^{j+1}\mid t_j^2+1$. The intrinsic quotient height is unbounded on these lifts even with the full ratio fixed. The construction tests rational lifts. An application to automorphic data needs its own terms. [Quotient-height construction](../../../../../experiments/riemann_hypo/docs/grh-projection/quotient-height.md)

For every finite collection of divisor-law probes choose $H$ beyond all probes. The rival prime-power weight equals $\log p$ for $p\le H$ and $2^{-p}\log p$ for $p>H$. All tested divisors agree, while the rival's prime-only sum is bounded and its discrepancy from $x-1$ is $-x+O_H(1)$. In the deposited $H=2$ example at $x=8$, the exact upper bound on the discrepancy is strict, $331/128-7=-565/128$. The genuine weight satisfies the divisor law at every integer. [Source and finite receipt](../../../../../experiments/riemann_hypo/docs/grh-projection/paragraph_compression/GRH6_RESIDUAL.md)

For a reflected pair $\rho=1/2+a+it$, $J\rho=1-\bar\rho$, the two scale factors form $e^{itu}\operatorname{diag}(e^{au},e^{-au})$. The determinant erases $a$ for every $u$. After removing the common phase, the trace is $2\cosh(au)$ and detects $|a|$ for $u\ne0$. Detecting a displacement and forcing it to vanish are different deductions.

A single evolution derived from the arithmetic, preserving an energy and carrying each zero as an eigenmode of finite energy $E_\rho>0$, would give $(e^{2au}-1)E_\rho=0$. At $u=1$ this forces $a=0$. Forward contractivity also suffices if both reflected modes have positive norm. Bare dilation on $L^2(\mathbb R,dt)$ supplies a unitary group, but the mode $e^{-(a+it_0)t}$ has infinite squared norm on the full real axis even when $a=0$. Gaussian residues establish visibility of the zeros in a meromorphic function. Constructing finite positive-energy states for a common arithmetic evolution is open.

### Positivity of the prime term can be decided

Let $\widetilde g(t)=\overline{g(-t)}$. The proposed prime-only inequality $\sum_{n\ge2}\Lambda(n)n^{-1/2}(g*\widetilde g)(\log n)\ge0$ fails for a smooth real test function. Choose a nonzero nonnegative bump $\phi$ supported in $(-r,r)$ with $2r<\min(\log2,\log(3/2))$. Put $L=\log2$, $g(t)=\phi(t)-\phi(t-L)$ and $k=\phi*\widetilde\phi$.

countermodel: Its autocorrelation is $2k(t)-k(t-L)-k(t+L)$. At $t=L$ the value is $-\|\phi\|_2^2$. Every sample $t=\log n$ for integer $n\ge3$ misses all three supports. The entire prime term is $-(\log2)\|\phi\|_2^2/\sqrt2<0$.

obstructs: Nonnegative von Mangoldt coefficients alone cannot supply positivity of the arithmetic quadratic form.

For a primitive Dirichlet character, the completed Weil form includes the archimedean and, where applicable, pole terms. With $W_g(s)=\int g(t)e^{(s-1/2)t}\,dt$, its zero side is $\sum_\rho m_\rho W_g(\rho)\overline{W_g(J\rho)}$. Translation preserves this form because the two scale factors cancel. Weil's positivity criterion for all admissible tests is equivalent to placement of all the strip zeros on the critical line. There the sum becomes $\sum_\rho m_\rho|W_g(\rho)|^2$ and bounds each individual evaluation. An independent arithmetic proof of positivity, or a construction of a positive norm controlling every evaluation, would supply new input. Taking an absolute square of a Dirichlet polynomial creates all pairs of indices and gives no projection onto individual zeros. Li's criterion at modulus one likewise requires the sign of *every* coefficient of the completed zeta function.

For a character induced by a primitive $\chi^*$ the extra factors have the form $1-\chi^*(p)p^{-s}$ at omitted primes with $\chi^*(p)\ne0$. Their zeros have real part zero. For primitive characters the functional equation relates $\chi^*$ at $s$ to $\bar\chi^*$ at $1-s$, and complex conjugation returns the reflected zero $1-\bar\rho$ to the original character. Modulus one uses $\zeta$, including its pole at 1. The exponent calculation in §2 is for this modulus alone.

**Independent proof question.** Can the genuine weights yield a direct estimate for $D$ without the critical-line theorem? The two localized sums describe possible routes to a second proof. The checked theorem already gives the uniform bounds above.

**Provenance.** The original submission records the author’s sharp-cutoff derivation, the external consultation on Weil positivity and the finite numerical runs. This appendix incorporates the subsequent modulus-one Gaussian and Vaughan reviews. The analytic arguments above apply for unbounded cutoffs and have been reviewed in prose. [Submitted account at its original revision](https://github.com/dbccpage/omega_codex/blob/9c7c65cc35779f69d19d5afb276ac120a265c2ba/atlas/papers/000_anomalon_cosmos/ANA-001_sn/paper.md)
