You are executing **Attempt 2A (Failure-Driven Second Route)** to attack **full Dirichlet GRH** (every Dirichlet character \(\chi \bmod q\), including modulus \(1\), complex characters \(\chi \neq \bar\chi\), principal characters \(\chi_0\), and imprimitive characters) using **genuinely unused prime arithmetic** that Attempt 1, PR #1078 (`ANA-001`), and the Codex Gaussian round discarded.

## 0. What Is Already Proved & Already Ruled Out (DO NOT REPEAT)

1. **Already Proved (Take as Supplied Base):**
   - **Attempt 1A (Laguerre-Möbius transfer germ):** Verified (with one complex-character conjugation fix: the series/derivative Li coefficients equal \(\sum_\rho [1 - (1-1/\rho)^{-n}] = \overline{\sum_\rho [1 - (1-1/\rho)^n]}\) for \(\chi^* \neq \bar\chi^*\), while \(\Re\lambda_n(\chi^*)\) is unchanged).
   - **Shared Gaussian Prime Discrepancy Observable \(D_\chi(u)\):** For \(G(v) = e^{-v^2/4}/\sqrt{4\pi}\) and any Dirichlet character \(\chi \bmod q\) (principal indicator \(\delta_{\chi=\chi_0} \in \{0,1\}\)), define
     \[
     D_\chi(u) := \sum_{n\ge 2}\frac{\chi(n)\Lambda(n)}{\sqrt{n}}\,G(u-\log n) - \delta_{\chi=\chi_0}\int_1^\infty \frac{G(u-\log x)}{\sqrt{x}}\,dx.
     \]
     For \(\Re z > \tfrac12\),
     \[
     \int_{\mathbb R} e^{-zu} D_\chi(u)\,du = e^{z^2}\left[-\frac{L'}{L}\!\left(\tfrac12+z, \chi\right) - \frac{\delta_{\chi=\chi_0}}{z - \tfrac12}\right].
     \]
     Every nontrivial zero \(\rho\) of multiplicity \(m_\rho\) produces a nonzero residue \(-m_\rho e^{(\rho-1/2)^2} \neq 0\) at \(z = \rho - \tfrac12\). For modulus \(1\), shifting the contour gives \(D(u) = -\sum_\rho m_\rho e^{(\rho-1/2)^2 + u(\rho-1/2)} + O(e^{-u})\) for \(u \ge 0\), and the exact endpoint equivalence
     \[
     \inf\{\alpha \in \mathbb R : D(u) = O(e^{\alpha u})\text{ as }u \to +\infty\} = \Theta - \tfrac12,
     \qquad \text{so } \mathrm{RH} \iff D(u) = O(1).
     \]
     Moreover, an unordered off-line pair \((\rho, 1-\bar\rho)\) with \(\rho = \tfrac12 + a + it\) contributes \(-2m_\rho e^{a^2 - t^2} e^{itu}\cosh(a(u + 2it))\), which grows like \(e^{|a|u}\) — distinguishing \(|a|>0\) from \(a=0\) without needing to distinguish \(a\) from \(-a\).
2. **Already Ruled Out (STRICTLY SKIP — ZERO RE-DERIVATIONS):**
   - Weil explicit-formula positivity (4.2), Poisson kernel \(P_r(\theta)-1\) sign failure (5.2), Riesz bound \(|G(J\rho)|^2 \le C Q_\chi(g)\) (6.2), and single-point \(L'/L(\frac12+it)\) cancellation \(1/(-a)+1/a=0\).
   - Naive nonnegativity of \(D(u)\) (already refuted because \(-\zeta'/\zeta(s) - 1/(s-1) \to -\gamma_E < 0\) as \(s \downarrow 1\)).
   - Broken Vaughan decomposition with \(md=n\) instead of \(md \mid n\), circular Chebyshev \(\psi(x)-x = O_\varepsilon(x^{1/2+\varepsilon})\), Mertens tail \(M(2x)-M(x)\) triangle inequality, and de la Vallée Poussin / Vinogradov–Korobov zero-free region insertions (which give only \(o(u)\) savings in the exponent, never a fixed \(\alpha < \frac12\)).
   - Alpöge–Sernau stepped-rank theta-lift proof (`grh-compact`).

---

## 1. Your Exact Target for Attempt 2A

Attack **BOTH**:
- The concrete prime inequality **\(|D_\chi(u)| \ll e^{\alpha u}\) for ANY fixed \(\alpha < \tfrac12\)** (ideally \(\alpha = 0\), full Dirichlet GRH), AND
- The t-shirt conservation target \((2\Re\rho - 1)\mathcal E_{\chi,\rho} = 0, \mathcal E_{\chi,\rho} > 0\),

using **THREE genuinely unused arithmetic structures** on \(D_\chi(u)\):

### Part I — Complete Dirichlet Theory of \(D_\chi(u)\) + Exact Weighted Plancherel \(L^2\) Energy + Unconditional Family Large-Sieve Conservation
1. **Dirichlet Extension (All Three Character Cases):** Prove completely for every \(\chi \bmod q\) (complex \(\chi \neq \bar\chi\), principal \(\chi_0\) including \(q=1\), and imprimitive \(\chi\) induced by primitive \(\chi^* \bmod f\)) that:
   - \(D_\chi(u) - D_{\chi^*}(u) = -\sum_{p\mid q,\, p\nmid f}\sum_{k\ge 1}\frac{\chi^*(p)^k\log p}{p^{k/2}} G(u - k\log p) = O_q(e^{-u/2})\) for \(u \ge 0\) (explicitly tracking the \(\Re s = 0\) Euler-factor zeros!),
   - \(\inf\{\alpha \in \mathbb R : D_\chi(u) = O(e^{\alpha u})\text{ as }u \to +\infty\} = \Theta_{\chi^*} - \tfrac12\), and \(\mathrm{GRH}(\chi) \iff D_\chi(u) = O(1)\).
2. **Exact Plancherel \(L^2\) Energy Functional \(\mathcal E_\chi(\sigma)\):** Study
   \[
   \mathcal E_\chi(\sigma) := \int_{-\infty}^{\infty} e^{-2\sigma u} |D_\chi(u)|^2\,du.
   \]
   Derive its exact Plancherel identity for \(\sigma > \Theta_{\chi^*} - \tfrac12\), prove \(\inf\{\sigma \in \mathbb R : \mathcal E_\chi(\sigma) < \infty\} = \Theta_{\chi^*} - \tfrac12\), and derive the exact leading asymptotic blowup as \(\sigma \downarrow a\) when a maximal-real-part zero \(\rho = \tfrac12 + a + i\gamma\) exists (carefully handling both simple and multiple zeros, and multiple zeros on the same vertical line \(\Re\rho = \tfrac12 + a\)).
3. **Unconditional Family Large-Sieve Energy Conservation:** Using the **multiplicative Large Sieve** + character orthogonality on \(D_\chi(u)\), prove the sharp unconditional upper bound for
   \[
   \sum_{q \le Q}\ \sideset{}{^*}\sum_{\chi \bmod q} |D_\chi(u)|^2
   \]
   (and for the integrated energy \(\int_0^U \sum_{q\le Q}\sum_\chi^* |D_\chi(u)|^2\,du\)), showing explicitly that primes + character orthogonality DO supply an **unconditional GRH-on-average energy bound** (\(|D_\chi(u)| \ll \sqrt{u}\) in mean square over primitive \(\chi\) with \(q \le e^{u/2}\))!

### Part II — Attacking a Single Fixed Character \(\chi\) (Especially Modulus \(1\)): Can Genuine Bilinear Decomposition or Family Amplification Break \(\alpha = \tfrac12\)?
Now bring TWO genuinely unused prime-arithmetic attacks to try to push a **single fixed character** strictly below \(\alpha = \tfrac12\):

1. **Attack A — EXACT Corrected Vaughan / Heath-Brown Identity on Gaussian-Smoothed \(D(u)\):**
   Write down the **100% exact** Vaughan identity (with exact divisor convolution \(\sum_{md \mid n}\), verifying it explicitly on \(n = 2p\) for \(p > U\) so it NEVER commits Codex's \(md=n\) error!) applied to \(D(u)\).
   - Compute the **exact cancellation** between the Type-I sum and the continuous main term \(\int_1^\infty G(u-\log x) x^{-1/2}\,dx\) using Poisson summation / Mellin inversion on \(G\).
   - Test whether the **Gaussian rapid decay of \(G(u - \log(mk))\)** allows an unconditional fixed power saving \(|D(u)| \ll e^{\alpha u}\) with \(\alpha < \tfrac12\) — **OR**, if it fails, derive the **exact symbolic failed line** in both the Type-I Möbius sum and the Type-II bilinear sum \(\sum_{m > U,\, k > V} \Lambda(m)\bigl(\sum_{d\mid k,\, d\le V}\mu(d)\bigr)\frac{G(u - \log(mk))}{\sqrt{mk}}\), quantifying the exact exponent of \(e^u\) that survives!
2. **Attack B — Family-to-Individual Amplification on \(D_\chi(u)\):**
   Attempt to isolate ONE fixed primitive character \(\chi_1 \bmod q_1\) from the unconditional family large-sieve bound by inserting a Dirichlet polynomial amplifier \(A(\chi) = \sum_{\ell \le L} c_\ell \chi(\ell)\) into \(\sum_{q \le Q}\sum_{\chi}^* |A(\chi) D_\chi(u)|^2\).
   - Test whether ANY choice of amplifier coefficients \((c_\ell)\) and length \(L\) can push \(|D_{\chi_1}(u)|\) below \(e^{u/2}\) as \(u \to \infty\) for fixed \(q_1\) — **OR** prove the **exact algebraic scaling invariance / barrier** showing why the \(N = e^u \mapsto e^u L\) support inflation cancels the amplification gain \(L\)!

---

## 2. Required Output Format & Strict Claim Hygiene

- If EITHER Attack A or Attack B succeeds in proving a fixed power saving \(\alpha < \tfrac12\) (or full GRH \(\alpha = 0\)) without circularity: lead with **the shirt equation / theorem, a one-paragraph explanation, the complete self-contained proof, and a circularity audit**.
- Otherwise:
  1. Lead with your **strongest completely proved unconditional theorem(s)** about genuine arithmetic for \(D_\chi(u)\) (covering Part I: Dirichlet extension including imprimitive \(O_q(e^{-u/2})\), exact Plancherel \(L^2\) energy blowup, and exact Large-Sieve average-GRH conservation), explicitly naming which of the two hard arrows each piece supplies.
  2. For **BOTH** Attack A (exact Vaughan/Heath-Brown on \(D(u)\)) and Attack B (amplification on \(D_\chi(u)\)), display the **exact symbolic failed line**, verify every identity on concrete edge cases (including \(n = 2p\), \(p > U\) for Vaughan), and explain precisely why the off-line mode \(e^{|a|u}\) still survives!
  3. Answer cleanly: **After both Attempt 1 and Attempt 2A, what exact arithmetic obstruction remains between average-GRH conservation and single-character GRH?**

Maintain zero hype verbs, zero circularity, and complete rigor on all signs, contours, convergence domains, complex characters, principal poles, and imprimitive factors.
