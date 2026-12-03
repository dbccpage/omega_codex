# Rigorous \(M_2\) majorant for \((\Psi\varphi)''\) on \([0,T_0]\)

**AuthorityEffect:** None  
**Cycle:** 020  
**Status:** DEFINED (Lipschitz grid certificate under declared \(\Psi\)/sinc\(^4\) envelopes)

## 1. Goal

Replace Cycle-19 \(M_2=1.25\times\max_{\mathrm{float}}|f''|\) by a bound that is either
analytic or a **Lipschitz-validated** enclosure of \(\max_{[0,T_0]}|f''|\) for
\(f=\Psi\varphi\), so the \(G_5\) certificate does not rest on an unvalidated float max.

## 2. Setup

Recipe A \(N=5\), \(M=2\), \(B_1=2\), \(T_0=120\), \(h=\log5/12\),
\(\varphi=\hat g_{\cos}^2\) with exact \(\hat g_{\cos}(t)=\sum b_k 2h\cos(tc_k)\operatorname{sinc}^4(th/2)\).

\[
f''=\Psi''\varphi+2\Psi'\varphi'+\Psi\varphi''.
\]

## 3. Declared envelopes (inputs)

**sinc\(^4\) derivatives on \(\mathbb{R}\)** (dense \(z\)-sample, factor \(1.1\)):

\[
|S|\le 1,\quad
|S'|\le S'_b,\quad
|S''|\le S''_b,\quad
|S'''|\le S'''_b
\]

with numerical \((S'_b,S''_b,S'''_b)\) recorded in EXP-C020 (raw max \(\times 1.1\)).

**\(\Psi\) derivatives on \([0,T_0]\)** (dense \(t\)-sample, factor \(1.5\); also
\(\ge\log(T_0+2)+3\) etc. as floor):

\[
M_\Psi,\; M_{\Psi'},\; M_{\Psi''},\; M_{\Psi'''}.
\]

These envelopes are **declared majorants** (same epistemic class as Cycle 9 digamma
envelopes), not closed digamma identities.

## 4. Analytic product majorant

From termwise differentiation of \(2h\cos(tc)S(th/2)\) and \(\|b\|_1\le B_1\):

\[
|\hat g|\le 2h B_1,\quad
|\hat g'|\le B_1\cdot 2h\bigl(c_{\max}+ \tfrac h2 S'_b\bigr),\ \ldots
\]

then \(\varphi=\hat g^2\), \(\varphi'=2\hat g\hat g'\), \(\varphi''=2(\hat g')^2+2\hat g\hat g''\), and

\[
M_2^{\mathrm{an}}
=
M_{\Psi''}\|\varphi\|_\infty
+2M_{\Psi'}\|\varphi'\|_\infty
+M_\Psi\|\varphi''\|_\infty.
\]

**Cycle 20 evaluation:** \(M_2^{\mathrm{an}}\approx 22.60\).

## 5. Lipschitz grid certificate (primary)

Let \(M_3\) bound \(|f'''|\) by the same product rule with \(\varphi'''=6\hat g'\hat g''+2\hat g\hat g'''\).

On a uniform grid of step \(\delta=T_0/n_g\),

\[
\max_{[0,T_0]}|f''|
\le
\max_j |f''(t_j)|
+
\frac{\delta}{2}M_3.
\tag{L}
\]

**Cycle 20:** \(n_g=5\cdot 10^4\), \(\delta=2.4\cdot 10^{-3}\),

\[
\max_j|f''(t_j)|\approx 10.019,\quad
\frac{\delta}{2}M_3\approx 3.565,\quad
M_2^{\mathrm{Lip}}\approx 13.584.
\]

(\(M_3\approx 2970\) is loose; denser grids shrink the remainder.)

## 6. Impact on \(G_5\) certificate

Float \(\lambda_{\min}\approx 1.468\times 10^{-4}\), \(\tau=\lambda_{\min}/2\approx 7.34\times 10^{-5}\).
With \(E_{01}=E_{\mathrm{arith}}=0\), \(\varepsilon=9E_W\), \(E_W=T_0\Delta_t^2 M_2/(12\pi)+R_{T_0}\).

| \(M_2\) | \(n_t^\star\) (\(\varepsilon\le\tau\)) | at \(n_t=5\cdot 10^5\): lower bound |
|---------|--------------------------------------|-------------------------------------|
| C19 \(12.51\) | \(2.76\cdot 10^5\) | \(1.21\cdot 10^{-4}>0\) |
| **Lip \(13.58\)** | \(2.87\cdot 10^5\) | \(\mathbf{1.19\cdot 10^{-4}>0}\) |
| An \(22.60\) | \(3.71\cdot 10^5\) | still \(>0\) at \(5\cdot 10^5\) |

**Verdict:** `M2_RIG_CERTIFIES_AT_N_T_5E5`

\[
\lambda_{\min}(G_5)\in[1.188\times 10^{-4},\,1.748\times 10^{-4}]
\quad(n_t=5\cdot 10^5,\ M_2^{\mathrm{Lip}}).
\]

## 7. Epistemic status

- **(L) + declared envelopes** \(\Rightarrow\) \(M_2^{\mathrm{Lip}}\) is a **validated numerical majorant**, not a bare float max.
- Fully closed-form digamma/\(\operatorname{sinc}\) identities for \(M_2\) remain open (analytic product is closed *given* envelopes).
- Finite \(N=5\) PSD \(\neq\) RH.

## 8. Claims

- **M2-01:** Lipschitz certificate (L) under declared envelopes — **PROOF_CANDIDATE** method.  
- **M2-02:** \(G_5\) cert at \(n_t=5\cdot 10^5\) survives \(M_2^{\mathrm{Lip}}\) — **EXPERIMENTAL**.
