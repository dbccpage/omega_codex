# Dirichlet GRH, Attempt 1 checkpoint

**Statement** Attempt 1A gives a coefficient criterion for each primitive Dirichlet character. Attempt 1B gives the exact cancellation of an isolated reflected pair at its midpoint. For the modulus-one Gaussian, a uniform unit-window mean-square bound would exclude each zero beyond the corresponding vertical line. [Mean-square proof and signed prime-pair target](unit_window_prime_pairs.md)

**Holds On (Terms)** Attempt 1A uses the Euler product on $\Re s>1$, the classical primitive completion and functional equation, and the Taylor series about $z=0$ with real $x>1$. Attempt 1B uses finite character orthogonality and the two indicated principal parts. The Gaussian window result uses the zeta transform and left-tail estimate from [the merged signed-sum audit](https://github.com/dbccpage/omega_codex/blob/06d04c2762af051a187644fa99ace1aa56a2ceae/atlas/papers/000_anomalon_cosmos/ANA-001-SN/docs/signed_sum_audit.md#L36-L75).

**Discharges / Extends** The transfer retains zero multiplicities. The review corrects the complex Li coefficient convention, gives the imprimitive Gaussian estimate at every cutoff, and isolates a signed off-diagonal inequality at modulus one.

**Counterexamples / Excluded Scope** A midpoint value of zero can coexist with a nonzero first derivative and a positive squared modulus at a shifted point. Attempt 1 supplies neither a fixed-power cancellation estimate nor a positive conserved arithmetic energy representing all zeros.

**Lean / Rust / Receipt Pointers** The general identities are reviewed in prose. The [Python verifier](check_attempt_1_and_gaussian_D.py) records exact rational examples, transcript hashes, and finite numerical comparisons. [Reviewed receipt](receipts/reviewed_verification_receipt.json) · [Original submitted receipt](receipts/checkpoint_verification_receipt.json)

## Attempt 1A. What the prime transfer detects

For $s_x(z)=[x+(x-1)z]/(1-z)$ let $B_{n,\chi}(x)$ be the Taylor coefficients of $s_x'(z)(\xi'_{\chi^*}/\xi_{\chi^*})(s_x(z))$. The open unit disk maps onto $\Re s>1/2$. A zero of multiplicity $m$ gives a simple pole of residue $+m$ at $z=(\rho-x)/(\rho+x-1)$. Cauchy–Hadamard and reflection within the same character therefore give
$$
 \mathrm{GRH}(\chi^*)\quad\Longleftrightarrow\quad
 \limsup_{n\to\infty}|B_{n,\chi}(x)|^{1/n}\le1.
$$
The Laguerre generating function gives the prime formula for each fixed $n$ by absolute convergence near $z=0$. A direct prime-side derivation of the uniform growth bound as $n\to\infty$ remains open here; at modulus one it follows from the checked critical-line theorem. [Attempt 1A, equations (1)–(8)](attempt_1a_fugu_ultra_v2.md) · [Modulus-one corollary](../../../../atlas/papers/000_anomalon_cosmos/ANA-001-SN/paper.md#7-a-signed-prime-sum-at-modulus-one)

The derivative convention in §4 requires the negative power of $w_\rho=1-1/\rho$ in the symmetrically summed Li formula. For an individual zero factor, $s_1(z)-\rho=(1-\rho)(1-z/w_\rho)/(1-z)$. Its logarithmic derivative has coefficient $1-w_\rho^{-k}$ at degree $k-1$. Reflection $\rho\mapsto1-\bar\rho$ sends $w_\rho$ to $1/\bar w_\rho$, so using the positive power conjugates the symmetrically summed value and preserves its real part.

countermodel: At $k=1$ for the odd complex character $\chi_5(2)=i$, the two numerical derivative evaluations agree and the distance to the conjugate is about $0.176672$. The checker separately verifies the negative-power convention on one model pole.

obstructs: Equating the two complex Li conventions can reverse the imaginary part. The replay does not sum the full multiset of character zeros.

## Attempt 1B. What one evaluation forgets

Finite character orthogonality gives $\sum_\chi|\sum_n a_n\chi(n)|^2=\varphi(q)\sum_{r\in(\mathbb Z/q)^\times}|\sum_{n\equiv r\bmod q}a_n|^2$. This is a positive family identity. For a reflected pair of common multiplicity $m$, its own contribution to $L'/L$ in coordinates centered at the midpoint is $P(z)=m[(z-a)^{-1}+(z+a)^{-1}]$. If another zero occurs at the midpoint, the full logarithmic derivative has a pole there. Other regular terms can also contribute to a squared modulus.

countermodel: For $m=1$, $a=1/5$ and $\delta=1/4$, the exact values are $P(0)=0$, $P'(0)=-50$ and $P(\delta)=200/9$. In particular $|P(\delta)|^2>0$.

obstructs: The midpoint calculation cannot imply the universal blindness claimed in Corollary 3. The shifted value describes the isolated pair. For a Hermitian hyperbolic plane the eigenvalue partner preserving the cross pairing is $1/\bar\lambda$. The transcript's reciprocal formula holds for real $\lambda$. Its central-moment discussion also switches between normalized and unnormalized character sums. Neither assertion supplies a bound on the window energy. [Attempt 1B, theorems 1–2 and corollary 3](attempt_1b_fugu_max.md)

## Gaussian transfer for an induced character

Set $G(v)=e^{-v^2/4}/\sqrt{4\pi}$ and $D_\chi(u)=\sum_{n\ge2}\Lambda(n)\chi(n)n^{-1/2}G(u-\log n)-\mathbf1_{\chi\ {\rm principal}}\int_1^\infty x^{-1/2}G(u-\log x)\,dx$. The principal integral is $\tfrac12 e^{u/2+1/4}\operatorname{erfc}(-(u+1)/2)$ by completing the square.

For $\chi$ modulo $q$ induced by $\chi^*$ of conductor $f$, the main terms agree. Exactly the prime powers over $p\mid q$, $p\nmid f$ are removed. Thus
$$
 D_\chi(u)-D_{\chi^*}(u)
 =-\sum_{\substack{p\mid q\\p\nmid f}}\log p
 \sum_{k\ge1}\chi^*(p)^k p^{-k/2}G(u-k\log p).
$$
Multiplying by $e^{u/2}$ replaces $p^{-k/2}G(u-k\log p)$ by $e^{1/4}G(u-k\log p-1)$. In absolute value the sum in $k$ is bounded by the periodization of that Gaussian on the lattice $(\log p)\mathbb Z$, a continuous bounded periodic function by uniform convergence on one period. There are finitely many omitted primes. This proves $D_\chi-D_{\chi^*}=O_q(e^{-u/2})$ for every $u\ge0$. The matched-cutoff comparison for $\chi_{10}$ and $\chi_5$ checks the finite identity at three inputs.

## Reproduce the checkpoint

Use Python 3 and mpmath 1.3.0. Run from the repository root.

~~~sh
python -O -B experiments/riemann_hypo/docs/grh-fugu-attempt1/check_attempt_1_and_gaussian_D.py
~~~

The [reviewed receipt](receipts/reviewed_verification_receipt.json) gives working precision, transcript hashes and measured discrepancies. The source compares four Laguerre coefficients at $x=3$, two truncated non-even Weil sums, the normalized zeta endpoints, and the sign of the centered Laplace transform at $z=0.55$. The $\chi_5$ root search samples the critical line and certifies no completeness or truncation error. Thirty decimal places describe the working precision. Each displayed discrepancy is an observed difference between the specified finite evaluations. No finite run decides the asymptotic targets.

The two model transcripts and their [Attempt 1A](receipts/attempt_1a_fugu_ultra_v2_receipt.json) and [Attempt 1B](receipts/attempt_1b_fugu_max_receipt.json) run records are preserved as submitted. The checker verifies the deposited output bytes with LF line endings against their sizes and SHA-256 digests. The input prompts referenced by the run records were not deposited in this checkpoint. The [original verifier](https://github.com/dbccpage/omega_codex/blob/663bc3315292d1def58a76612b1153f1b6660989/experiments/riemann_hypo/docs/grh-fugu-attempt1/check_attempt_1_and_gaussian_D.py) produced the submitted receipt.
