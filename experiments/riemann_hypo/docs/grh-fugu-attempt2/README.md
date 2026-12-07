# Dirichlet GRH, Attempt 2 Derivation and Obstruction Ledger

**AuthorityEffect:** None.

**Statement** Two genuinely distinct Attempt 2 routes on the shared Gaussian prime discrepancy $D_\chi(u)$ — (2A) Dirichlet Plancherel $L^2$ energy, Multiplicative Large Sieve family conservation, exact corrected Vaughan–Poisson decomposition, and family-to-individual amplification; and (2B) character-group multiplicative positivity ($\chi^0, \chi^1, \chi^2$), automorphic Maass–Selberg $L^2(\Gamma_0(q)\backslash\mathbb{H})$ conservation, and twisted Beurling–Nyman $L^2(0,1]$ projection — establish unconditional observability, average-GRH family conservation, and exact structural barriers, without yielding a non-circular proof of full Dirichlet GRH or any fixed power saving $|D_\chi(u)| \ll e^{\alpha u}$ ($\alpha < \tfrac{1}{2}$) for a single character.

**Holds On (Terms)** Classical Dirichlet $L$-function analytic continuation and functional equations ($\xi_{\chi^*}(s) = \varepsilon_{\chi^*}\xi_{\bar\chi^*}(1-s)$), standard zero-counting and vertical logarithmic-derivative bounds for Gaussian contour shifts, elementary Chebyshev bounds, Poisson summation, the multiplicative large sieve, Plancherel's theorem, Maass–Selberg relations on $\Gamma_0(q)\backslash\mathbb{H}$, and exact integer/rational arithmetic. Builds directly on [PR #1078](../../../atlas/papers/000_anomalon_cosmos/ANA-001_sn/paper.md) (`06d04c2762`) and [Attempt 1 / unit-window prime-pair target](../grh-fugu-attempt1/unit_window_prime_pairs.md) (`14e937960e`).

**Discharges / Extends** Extends the Gaussian growth-abscissa theorem to all Dirichlet characters (complex, principal $q \ge 1$, and imprimitive via $O_q(e^{-u/2})$ transfer), derives the exact Plancherel boundary blowup and positive modal energy $\mathscr{E}_{\chi,\rho}$, proves unconditional average-GRH conservation $\ll \sqrt{u+1}$ across $q \le e^{u/2}$, isolates exact failed lines for corrected Vaughan–Poisson and large-sieve amplification (including no coefficient-norm collapse for $R < N$), closes the $t \neq 0$ gap in character-group positivity via a Jacobi theta convolution lower bound, corrects two technical slips in the Attempt 2B transcript (Maass–Selberg residue rescaling and Beurling–Nyman $H^2$ membership), and formalizes 9 algebraic cores in Core Lean `v4.33.0`.

**Counterexamples / Excluded Scope**
- `countermodel:` paired signed energy $(2\Re\rho - 1)\mathscr{E}_{\chi,\rho} + (2\Re(1-\bar\rho) - 1)\mathscr{E}_{\chi,1-\bar\rho} = 0$ vanishes identically for every $a = \Re\rho - \tfrac{1}{2} \neq 0$; `obstructs:` deducing GRH from any globally summed signed conservation law over functional-equation pairs.
- `countermodel:` standard large-sieve amplification $(Q^2 + NR)/K = Q^2/K + N(R/K) \ge N$ for $0 < K \le R$, together with unique prime products $b_{\ell p} = c_\ell a_p$ for $R < N \le p \le CN$; `obstructs:` pushing a single fixed character below $N^{1/2} = e^{u/2}$ via generic support-and-$\ell^2$-norm amplification.
- `countermodel:` for $t \neq 0$, $C_{P,d,t}(u) = \frac{1}{2\pi}\int_0^{2\pi} P(\theta)\,\vartheta_{d,t}(\theta + t(u+1))\,d\theta \ge c_0 m_{d,t} > 0$ uniformly in $u$; `obstructs:` excluding any fixed strip width $\beta < 1$ via finite nonnegative character-group trigonometric kernels $\mathcal{K}_{\chi,t,Q}(u) \ge 0$.
- `countermodel:` Maass–Selberg poles $s_0 = \rho/2$ have $\Im(s_0(1 - s_0)) = \frac{\gamma}{2}(1 - \beta) \neq 0$ even on the critical line $\beta = \tfrac{1}{2}$, and Beurling–Nyman off-line vectors $v_\rho(x) = x^{\bar\rho - 1}\mathbf{1}_{(0,1]} \in \mathcal{N}_\chi^\perp$ are decaying eigenvectors of the contraction semigroup $S(u)^*$ while their growing partners $1 - \bar\rho$ lie outside $L^2(0,1]$; `obstructs:` turning unconditional $L^2$ self-adjointness or contractivity into GRH without an independent completeness/correlation proof.

**Lean / Python / Receipt Pointers**
- Core Lean `v4.33.0` (`import Init`, 0 `sorry`, 0 custom axioms): [GRHAttempt2AlgebraicCore.lean](GRHAttempt2AlgebraicCore.lean)
- Reproducible verifier (`Fraction` + 25-digit `mpmath`, SHA-256 prompt/output custody): [check_attempt_2.py](check_attempt_2.py)
- Verification receipt: [receipts/attempt_2_verification_receipt.json](receipts/attempt_2_verification_receipt.json)
- Verbatim transcripts, prompts, and API receipts: [attempt_2a_fugu_ultra_v2.md](attempt_2a_fugu_ultra_v2.md) ([prompt](prompts/prompt_2a_fugu_ultra_v2.md), [receipt](receipts/attempt_2a_fugu_ultra_v2_receipt.json)) · [attempt_2b_fugu_max.md](attempt_2b_fugu_max.md) ([prompt](prompts/prompt_2b_fugu_max.md), [receipt](receipts/attempt_2b_fugu_max_receipt.json))

---

## 1. Strongest Unconditional Theorems (Attempt 2A & 2B)

For $G(v) = e^{-v^2/4}/\sqrt{4\pi}$ and any Dirichlet character $\chi \bmod q$ induced by primitive $\chi^* \bmod f$, set
$$D_\chi(u) := \sum_{n\ge 2}\frac{\chi(n)\Lambda(n)}{\sqrt{n}}\,G(u-\log n) - \delta_{\chi=\chi_0}\int_1^\infty \frac{G(u-\log x)}{\sqrt{x}}\,dx, \qquad a_\chi := \sup_{\rho}\Re\rho - \tfrac{1}{2}.$$

1. **Full Dirichlet Growth-Abscissa and Weighted Plancherel Energy (Attempt 2A, Eqs. 1–3, 7, 12–16):**
   - Imprimitive-to-primitive transfer: $D_\chi(u) - D_{\chi^*}(u) = O_q(e^{-u/2})$ on $u \ge 0$, encoding the omitted Euler-factor zeros on $\Re s = 0$.
   - Exact abscissa and weighted energy $\mathcal{E}_\chi(\sigma) := \int_{\mathbb{R}} e^{-2\sigma u} |D_\chi(u)|^2\,du$:
     $$\inf\{\alpha : D_\chi(u) = O(e^{\alpha u})\} = \inf\{\sigma : \mathcal{E}_\chi(\sigma) < \infty\} = a_\chi, \qquad \mathrm{GRH}(\chi) \iff D_\chi(u) = O_\chi(1).$$
   - When $a_\chi$ is attained, dominated convergence on the absolutely summable Gaussian residue expansion yields
     $$\lim_{\varepsilon\downarrow 0} 2\varepsilon\,\mathcal{E}_\chi(a_\chi + \varepsilon) = \sum_{\Re\rho = 1/2 + a_\chi} \mathscr{E}_{\chi,\rho}, \qquad \mathscr{E}_{\chi,\rho} := m_\rho^2 e^{2((\Re\rho-1/2)^2 - (\Im\rho)^2)} > 0.$$
   - *Arrow supplied:* Analytic zero-detection and strictly positive modal energy (Arrow 2 on the analytic side); does not prove $(2\Re\rho - 1)\mathscr{E}_{\chi,\rho} = 0$.

2. **Unconditional Family Large-Sieve Conservation (Attempt 2A, Eqs. 4, 17–22):**
   - For all $u \ge 0$ and $Q \ge 2$, dyadic Chebyshev bounds, the multiplicative large sieve, and Minkowski's inequality give
     $$\sum_{q \le Q}\ \sideset{}{^*}\sum_{\chi \bmod q} |D_\chi(u)|^2 \ll (Q^2 + e^u)(1 + u), \qquad \int_0^U \sum_{q\le Q}\ \sideset{}{^*}\sum_{\chi \bmod q} |D_\chi(u)|^2\,du \ll Q^2(U^2 + U) + U e^U.$$
   - At $Q \asymp e^{u/2}$, the root-mean-square over $\mathfrak{N}(Q) \asymp Q^2$ primitive characters is $O(\sqrt{u+1})$ (average-GRH scale).
   - *Arrow supplied:* Unconditional arithmetic positivity and family-level conservation from primes and character orthogonality; leaves individual fixed-character cancellation open (matching the modulus-one signed prime-pair target in [unit_window_prime_pairs.md](../grh-fugu-attempt1/unit_window_prime_pairs.md)).

3. **Exact Vaughan–Poisson Decomposition & Amplification Scaling Barrier (Attempt 2A, Eqs. 23–52):**
   - With exact divisor convolution $\mu_{\le V} * \Lambda_{\le U} * \mathbf{1}$ (verified on $n = 1..600$ and $n = 2p = 202$), for $N = e^u$ and $U, V, UV \le N^{1-\varepsilon}$,
     $$D(u) = e^{1/4} N^{1/2} B_{U,V}(u) - T_{II}(u; U, V) + O_{\varepsilon,H}(N^{-H}), \qquad B_{U,V}(u) := (u + 1 - L_U)A_V - C_V - 1.$$
   - Under standard multiplicative large-sieve amplification $A(\chi) = \sum_{\ell \le R} c_\ell \chi(\ell)$ with $K \le R$ effective terms, $(Q^2 + NR)/K = Q^2/K + N(R/K) \ge N$, and for $R < N$ unique prime products $b_{\ell p} = c_\ell a_p$ ($p \in [N, CN]$) enforce $\sum_r |b_r|^2 \gg u \sum_{\ell \le R} |c_\ell|^2$ (no hidden coefficient-norm collapse).

4. **Character-Group Multiplicative Positivity & $t \neq 0$ Jacobi Theta Closure (Attempt 2B Mechanism 1 + Review Repair):**
   - For $P(\theta) = |Q(e^{i\theta})|^2 = \sum_{l=-K}^K c_l e^{il\theta} \ge 0$ with $c_0 > 0$, $Q(0) = 0$, and $\chi$ of order $d$, $\mathcal{K}_{\chi,t,Q}(u) := \sum_{n\ge 2}\frac{\Lambda(n)}{\sqrt{n}}|Q(\chi(n)n^{-it})|^2 G(u-\log n) \ge 0$ expands exactly as $\sum_l c_l D_{\psi_l, tl}(u) + \sum_{l \in d\mathbb{Z}} c_l I_{tl}(u)$.
   - *Review repair for $t \neq 0$:* Attempt 2B Theorem 1.2 proved leading principal-pole dominance only at $t = 0$. For every $t \neq 0$, completing the square in $I_{tl}(u)$ yields leading coefficient $C_{P,d,t}(u) := \sum_{m \in \mathbb{Z}} c_{dm} e^{-t^2 d^2 m^2 - idm t(u+1)} = \frac{1}{2\pi}\int_0^{2\pi} P(\theta)\,\vartheta_{d,t}(\theta + t(u+1))\,d\theta \ge c_0 m_{d,t} > 0$ uniformly in $u$ (where $\vartheta_{d,t}(\phi) > 0$ by Poisson summation), so $\mathcal{K}_{\chi,t,Q}(u) = e^{u/2+1/4} C_{P,d,t}(u) + o(e^{u/2}) > 0$ unconditionally for all large $u$, dominating every strip zero with $\beta < 1$.

5. **Automorphic Maass–Selberg & Twisted Beurling–Nyman Obstructions (Attempt 2B Mechanisms 2A–2B + Review Repairs):**
   - *Maass–Selberg (repaired):* Scattering poles $s_0 = \rho/2$ carry formal Laplacian eigenvalue $\lambda_\rho = \frac{\rho}{2}(1 - \frac{\rho}{2})$ with $\Im\lambda_\rho = \frac{\gamma}{2}(1 - \beta) \neq 0$ even on $\beta = \tfrac{1}{2}$, and the truncated **residue** satisfies $\|\operatorname{Res}_{s=\rho/2} E^T(\cdot, s)\|_{L^2}^2 \sim \frac{|r_\rho|^2}{1-\beta} T^{1-\beta} \to +\infty$ (correcting the transcript's unrescaled notation $E^T(\cdot, \rho/2)$).
   - *Twisted Beurling–Nyman (repaired):* Replacing the transcript's false statement "$1/L \in H^2(\Re s > \tfrac{1}{2})$" (false even under GRH), for nonprincipal $\chi$ and $h_\chi(x) = \sum_{1 \le n \le 1/x}\chi(n) \in L^2(0,1]$ (or classical $g_\theta(x) = \{\theta/x\} - \theta\{1/x\}$ for $\chi_0$), every zero $\rho$ with $\Re\rho > \tfrac{1}{2}$ produces a genuine nonzero vector $v_\rho(x) = x^{\bar\rho - 1}\mathbf{1}_{(0,1]}(x) \in \mathcal{N}_\chi^\perp$ with $\|v_\rho\|^2 = (2\Re\rho - 1)^{-1}$, giving the exact unconditional inequality
     $$2\Re\rho - 1 \le |\rho|^2 d_\chi^2 \qquad (\Re\rho > \tfrac{1}{2}).$$
     Here $v_\rho$ is a **decaying** eigenvector ($S(u)^* v_\rho = e^{-u(\bar\rho - 1/2)} v_\rho$, modulus $< 1$) of the adjoint contraction semigroup on $L^2(0,1]$, while its growing partner $1 - \bar\rho$ drops out of $L^2(0,1]$.

---

## 2. Exact Failed Lines (Stopping Condition Met)

Across Attempts 1 and 2 (four orthogonal genuine arithmetic routes: Laguerre-Möbius/non-even Weil, corrected Vaughan–Poisson, amplified large sieve, and character-group positivity / Maass–Selberg / twisted Beurling–Nyman), the same fixed-character gap remains:

1. **Vaughan–Poisson joint cancellation:** $T_{II}(u; U, V) \stackrel{?}{=} e^{1/4} N^{1/2} B_{U,V}(u) + O(N^{1/2 - \delta})$ for fixed $\delta > 0$.
2. **Large-sieve amplification scaling barrier:** $(Q^2 + NR)/K \ge N$ (no power saving below $N^{1/2} = e^{u/2}$).
3. **Character-group positivity principal-pole barrier:** $\Re s_{\text{principal}} = \tfrac{1}{2} > \beta - \tfrac{1}{2}$ for every $\beta < 1$ (with $C_{P,d,t}(u) \ge c_0 m_{d,t} > 0$ for all $t \neq 0$).
4. **Twisted Beurling–Nyman completeness:** $d_\chi = \inf_{P_K} \|\mathbf{1}_{(0,1]} - \sum_{k=1}^K a_k h_\chi(k\cdot)\|_{L^2(0,1]} \stackrel{?}{=} 0$.

No new arithmetic input beyond these routes is available here; per the stopping rule, this concludes the investigation.

---

## 3. Claim Hygiene & Reproduction

1. **What this derivation supports:** All unconditional theorems in Section 1, exact $\mathbb{Z}$-module Vaughan verification ($n = 1..600$), 9 Core Lean `v4.33.0` algebraic theorems (`0` `sorry`, `0` custom axioms), SHA-256 prompt/transcript custody, and finite 25-digit numerical checks (`Eq. (33)` diff `9.01e-24`, `Eq. (12)` Plancherel diff `5.93e-8`, Jacobi theta diff `0.0`).
2. **What it does not support:** Any proof of RH or Dirichlet GRH, any unconditional fixed power saving $|D_\chi(u)| \ll e^{\alpha u}$ ($\alpha < \tfrac{1}{2}$) for a single character, or any impossibility claim against future correlated arithmetic methods outside the tested classes.
3. **Narrowest defensible claim:** The primes conserve average-GRH $L^2$ energy across primitive families $q \le e^{u/2}$, but neither exact Vaughan–Poisson separation, generic large-sieve amplification, finite character-group trigonometric positivity, Maass–Selberg $L^2$ norms, nor contraction semigroups on $L^2(0,1]$ isolate an individual off-line zero into a forbidden growing positive norm.
4. **Next test needed:** Any future attempt must supply genuine single-character off-diagonal prime-pair cancellation beating $N = e^u$ in squared norm (equivalently the signed unit-window target $T_N \le C_\alpha e^{2\alpha N}$ in [unit_window_prime_pairs.md](../grh-fugu-attempt1/unit_window_prime_pairs.md) or Vaughan correlation Eq. 40).

Reproduce from the repository root:

```sh
python -O -B experiments/riemann_hypo/docs/grh-fugu-attempt2/check_attempt_2.py
elan run leanprover/lean4:v4.33.0 lean experiments/riemann_hypo/docs/grh-fugu-attempt2/GRHAttempt2AlgebraicCore.lean
```
