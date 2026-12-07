# GRH Fugu Ultra v2.0 + Fugu Max Attempt 1 Checkpoint

**AuthorityEffect:** None.

This checkpoint records Attempt 1 of an independent Dirichlet GRH investigation targeting the conservation equation

$$(2\Re\rho - 1)\,\mathcal{E}_{\chi,\rho} = 0, \qquad \mathcal{E}_{\chi,\rho} > 0$$

and the shared Gaussian-smoothed prime discrepancy observable $D_\chi(u)$ recorded alongside PR `#1078` (`06d04c2762`, `atlas/papers/000_anomalon_cosmos/ANA-001_sn/paper.md`). **GRH is not proved here.** Every file below is verified by executable exact-rational (`fractions.Fraction`) and high-precision (`mpmath`) checks, with raw model transcripts and sanitized API telemetry receipts preserved for review before Attempt 2 results are evaluated.

## Five-Field Claim Summary

- **Source:** Live Attempt 1 runs on `fugu-ultra-v2.0` (`xhigh`, `resp-b2afd7a7d4b6`) and `fugu-max` (`high`, `resp-0fa0ddcbf632`), cross-checked against `experiments/riemann_hypo/docs/CURRENT_STATUS.md`, `experiments/riemann_hypo/docs/grh-projection/README.md`, and `06d04c2762` (`ANA-001_sn/paper.md`).
- **Statement:** Attempt 1A establishes an unconditional Laguerre-Möbius prime transfer equivalence ($\mathrm{GRH}(\chi^*) \iff \limsup_{n\to\infty}|B_{n,\chi}(x)|^{1/n} \le 1$) and verifies the characterwise non-even Weil explicit formula on both $\zeta(s)$ and complex $\chi_5$, while failing to supply a positive conserved norm; Attempt 1B verifies character-orthogonality PSD positivity and 0th-order paired cancellation of $L'/L$ at $s_0 = \tfrac12 + it$; and the shared Gaussian observable $D_\chi(u)$ satisfies exact imprimitive-to-primitive transfer $D_\chi(u) - D_{\chi^*}(u) = O_q(e^{-u/2})$ on $u \ge 0$.
- **Holds On (Terms):** Classical analytic properties of primitive and imprimitive Dirichlet $L$-functions (Euler product on $\Re s > 1$, meromorphic continuation, functional equation $\xi_{\chi^*}(s) = \varepsilon_{\chi^*}\xi_{\bar\chi^*}(1-s)$), exact rational arithmetic (`fractions.Fraction`), and 30-digit `mpmath` evaluation on finite test cases ($\zeta$, complex $\chi_5$, imprimitive $\chi_{10}$).
- **Discharges / Extends:** Establishes executable checks for Attempt 1A Eq. (1) and Eq. (14), catches a concrete complex-character Li conjugation defect in Attempt 1A §4, refutes the broad no-go overclaim in Attempt 1B Corollary 3, and extends the Gaussian discrepancy check to complex and imprimitive characters.
- **Counterexamples / Excluded Scope:**
  - `countermodel:` complex character $\chi_5$ ($\chi_5(2) = i$) at $k = 1$, where $[z^0]\frac{d}{dz}\log\xi_{\chi_5}(1/(1-z))$ matches $\sum_\rho [1 - (1-1/\rho)^{-1}]$ to $2.1 \times 10^{-37}$ and differs from $\sum_\rho [1 - (1-1/\rho)^1]$ by `0.176672` in the imaginary part; `obstructs:` equating the series/derivative Li definition with $\sum_\rho [1 - (1-1/\rho)^n]$ for non-real $\chi^* \neq \bar\chi^*$ (real parts still agree).
  - `countermodel:` exact rational evaluation at $a = 1/5, \delta = 1/4$ where $\frac{1}{-a} + \frac{1}{a} = 0$ (0th order), while $-\frac{1}{(-a)^2} - \frac{1}{a^2} = -50 \neq 0$ (1st derivative) and $\frac{1}{\delta - a} + \frac{1}{\delta + a} = \frac{200}{9} \neq 0$ (shifted evaluation); `obstructs:` Attempt 1B Corollary 3's claim that 0th-order cancellation at $s_0 = \tfrac12 + it$ renders every PSD family functional blind to off-line pairs.
  - `countermodel:` Laplace transform of $D(u)$ at $z = 0.55$ equals `-0.7685926636 < 0`; `obstructs:` declaring $D(u)$ everywhere nonnegative.

## Summary of Attempt 1 Runs & Audit Findings

| Artifact | Model / Config | Telemetry | Verified Findings | Caught Defects / Remaining Gaps |
| --- | --- | --- | --- | --- |
| [attempt_1a_fugu_ultra_v2.md](attempt_1a_fugu_ultra_v2.md) | `fugu-ultra-v2.0` (`xhigh`, SSE) | `888.8s`, `23,949` out (`18,406` reasoning), `39,823` orch-in / `69,852` orch-out | Eq. (1) Laguerre-prime transfer germ verified on complex $\chi_5$ (`x=3`, `diff <= 8.2e-6`); Eq. (14) non-even Weil formula verified to `3.15e-16` ($\zeta$) and `1.09e-18` ($\chi_5$). | §4 Li zero sum has conjugate imaginary sign for complex $\chi^* \neq \bar\chi^*$ (`diff = 0.176672` at $k=1$ on $\chi_5$). Fails at Eq. (11)/(16): no prime-derived positive conservation law. |
| [attempt_1b_fugu_max.md](attempt_1b_fugu_max.md) | `fugu-max` (`high`, SSE) | `145.9s`, `24,392` out (`21,435` reasoning), `0` orch | Theorem 1 character-orthogonality PSD identity and Eq. (4) 0th-order point cancellation $1/(-a) + 1/a = 0$ at $s_0 = \tfrac12 + it$. | Corollary 3 overclaims a no-go theorem for all PSD family functionals; refuted by 1st derivative (`-50`) and shifted evaluation (`200/9`). |
| [check_attempt_1_and_gaussian_D.py](check_attempt_1_and_gaussian_D.py) | Local Python 3 (`Fraction` + `mpmath`) | Fail-closed (`python -O -B`) | Verifies all Attempt 1A/1B checks plus Codex Gaussian $D_\chi(u)$ principal main term (`diff < 1e-20`), imprimitive $\chi_{10}$ vs primitive $\chi_5$ (`O(e^{-u/2})`, `formula_err < 1e-8`), and negative Laplace value at $z=0.55$. | Finite-sample checks confirm identities and counterexamples; they do not establish an asymptotic growth bound on $D_\chi(u)$. |

## Files in This Checkpoint

- [attempt_1a_fugu_ultra_v2.md](attempt_1a_fugu_ultra_v2.md) — verbatim Attempt 1A transcript (`fugu-ultra-v2.0`, `xhigh`).
- [attempt_1b_fugu_max.md](attempt_1b_fugu_max.md) — verbatim Attempt 1B transcript (`fugu-max`, `high`).
- [check_attempt_1_and_gaussian_D.py](check_attempt_1_and_gaussian_D.py) — standalone reproducible verifier (`fractions.Fraction` + `mpmath`, fail-closed under `-O`).
- [receipts/attempt_1a_fugu_ultra_v2_receipt.json](receipts/attempt_1a_fugu_ultra_v2_receipt.json) — sanitized Sakana API receipt for Attempt 1A.
- [receipts/attempt_1b_fugu_max_receipt.json](receipts/attempt_1b_fugu_max_receipt.json) — sanitized Sakana API receipt for Attempt 1B.
- [receipts/checkpoint_verification_receipt.json](receipts/checkpoint_verification_receipt.json) — deterministic output of `python -O -B check_attempt_1_and_gaussian_D.py`.

## Claim Hygiene Summary

1. **What this checkpoint supports:** Exact algebraic and 30-digit analytic verification of Attempt 1A Eq. (1) and Eq. (14), identification of the complex-character Li conjugation bug in Attempt 1A §4, exact rational refutation of Attempt 1B Corollary 3's broad no-go overclaim, and verification of the Gaussian discrepancy $D_\chi(u)$ principal closed form and imprimitive $O_q(e^{-u/2})$ transfer on tested characters.
2. **What it does not support:** Any proof of RH or Dirichlet GRH, any unconditional fixed power saving $|D_\chi(u)| \ll e^{\alpha u}$ with $\alpha < \tfrac12$, or any claim that `experiments/riemann_hypo/lean4/grh-compact/src` was altered (it remains frozen and untouched).
3. **Narrowest defensible claim:** Attempt 1 confirms observability of every strip zero in both the Laguerre-Möbius transfer germ and the Gaussian discrepancy $D_\chi(u)$ (including complex, principal, and imprimitive cases) while leaving the positive conservation / growth-bound arrow open and isolating two concrete defects in the Attempt 1 transcripts.
4. **Next test needed:** Audit Attempt 2A (Plancherel $L^2$ energy, Multiplicative Large Sieve, amplification, and corrected Vaughan $md \mid n$ on $D_\chi(u)$) and Attempt 2B (character-group multiplicative positivity, Maass–Selberg $L^2$, and twisted Beurling–Nyman on $L^2(0,1]$) against exact rational and analytic falsifiers.

## Reproduce

From the repository root:

```sh
python -O -B experiments/riemann_hypo/docs/grh-fugu-attempt1/check_attempt_1_and_gaussian_D.py
```
