# Tight Weyl factor for polarization-assembled Gram

**AuthorityEffect:** None  
**Cycle:** 022 (QA-15)  
**Status:** DEFINED (structural lemma; reschedule under C21 majorants)

## 1. Setup

Let \(W\) be a quadratic form on \(\mathbb{R}^d\), assembled into the Gram

\[
G_{jj}=W(e_j),\qquad
G_{jk}=\tfrac12\bigl(W(e_j+e_k)-W(e_j)-W(e_k)\bigr)\quad(j\neq k).
\]

(This is the Recipe A assembly used in Cycles 19–21.)

Assume a uniform bound on the polarization set
\(\{e_j\}\cup\{e_j+e_k:j<k\}\):

\[
\bigl|W(b)-W_h(b)\bigr|\le E_T
\quad\text{for all such \(b\).}
\]

Write \(E:=G-G_h\) (true minus numerical Gram).

## 2. Entrywise structure (replaces \(\delta\le 3E_T\))

\[
|E_{jj}|\le E_T,
\]

\[
|E_{jk}|
\le
\tfrac12\bigl(E_T+E_T+E_T\bigr)
=\tfrac32 E_T
\quad(j\neq k).
\]

**Prior crude bound** used \(\delta\le 3E_T\) for every entry (three \(W\)-errors without
the polarization factor \(\tfrac12\)), then \(\|E\|_2\le d\delta=3d\,E_T\).
For \(d=4\) this is \(c_{\mathrm{old}}=12\).

## 3. Operator-norm bounds

### 3.1 Corrected entrywise \(\Rightarrow\) spectral

With \(\delta_{\max}=\tfrac32 E_T\),

\[
\|E\|_2\le\|E\|_{\mathrm{F}}\le d\,\delta_{\max}
\quad\text{or simply}\quad
\|E\|_2\le d\,\delta_{\max}
=\tfrac32 d\,E_T.
\]

For \(d=4\): \(c_{\mathrm{entry}}=6\).

### 3.2 Frobenius with structured entries

\[
\|E\|_{\mathrm{F}}^2
=
\sum_i E_{ii}^2
+
2\sum_{i<j}E_{ij}^2
\le
d\,E_T^2
+
d(d-1)\Bigl(\tfrac32 E_T\Bigr)^2
=
E_T^2\cdot\frac{d(9d-5)}{4}.
\]

Hence

\[
\|E\|_2\le\|E\|_{\mathrm{F}}
\le
c_{\mathrm{F}}E_T,\qquad
c_{\mathrm{F}}=\tfrac12\sqrt{d(9d-5)}.
\]

For \(d=4\): \(c_{\mathrm{F}}=\sqrt{31}\approx 5.568\).

### 3.3 Max row-sum (induced \(\infty\to\infty\)) — best elementary

For each row \(i\),

\[
\sum_j|E_{ij}|
\le
|E_{ii}|+\sum_{j\neq i}|E_{ij}|
\le
E_T+(d-1)\cdot\tfrac32 E_T
=
\frac{3d-1}{2}\,E_T.
\]

For real symmetric matrices \(\|E\|_2\le\|E\|_{\infty\to\infty}=\max_i\sum_j|E_{ij}|\), so

\[
\boxed{\|E\|_2\le c_\star E_T,\qquad c_\star=\frac{3d-1}{2}.}
\]

For \(d=4\): \(c_\star=\dfrac{11}{2}=5.5\).  
For \(d=3\) (\(G_5\)): \(c_\star=4\) (was \(9\)).

**Comparison** (\(d\ge 2\)): \(c_\star < c_{\mathrm{F}} < c_{\mathrm{entry}} < c_{\mathrm{old}}=3d\).
Proof of \(c_\star<c_{\mathrm{F}}\): \((3d-1)^2=9d^2-6d+1 < d(9d-5)=9d^2-5d\) iff \(1-d<0\).

**Declared inequality (QA-15 success criterion):**

\[
\varepsilon\le c_\star E_T=\frac{3d-1}{2}\,E_T
\quad\text{with}\quad
c_\star=5.5<12=3d\quad(d=4).
\]

## 4. Reschedule for \(G_{16}\) (C21 majorants)

C21 inputs (unchanged): \(\lambda_{\min}\approx 1.881\times 10^{-7}\),
\(\tau=\lambda_{\min}/2\), \(M_2\approx 32.03\), \(T_0=200\), \(R_{200}\approx 1.79\times 10^{-9}\),
\(E_W=E_{\mathrm{trap}}/\pi+|R_{T_0}|\), \(E_T=E_W\) (poles/\(F\) exact).

| bound | \(c\) | \(n_t^\star\) (\(\varepsilon\le\tau\)) | vs \(2\cdot 10^6\) |
|-------|-------|----------------------------------------|---------------------|
| old crude | \(12\) | \(\approx 3.353\times 10^{7}\) | \(16.8\times\) over |
| entry \(d\cdot\tfrac32\) | \(6\) | \(\approx 2.213\times 10^{7}\) | \(\sim 11.1\times\) |
| Frobenius | \(\sqrt{31}\) | \(\approx 2.121\times 10^{7}\) | \(\sim 10.6\times\) |
| **row-sum \(c_\star\)** | **\(5.5\)** | **\(\approx 2.107\times 10^{7}\)** | **\(\sim 10.5\times\) over** |

Trap+tail schedule (not pure \(\sqrt{c}\)): \(n_t^{\mathrm{new}}/n_t^{\mathrm{old}}\approx 0.628\)
(theory \(\sqrt{5.5/12}\approx 0.677\) when \(R_{T_0}=0\)). Still **\(n_t^\star\not\le 2\cdot 10^6\)**.

At \(n_t=2\cdot 10^6\): lower \(\lambda_{\min}-\varepsilon\approx -9.2\times 10^{-6}\) (fails).
First positive lower under \(c_\star\) near \(n_t\approx 2\cdot 10^{7}\).

## 5. Fence

- Structural lemma is **finite Gram assembly only** — not continuum RH.
- \(E_T\) still carries declared \(M_2\) (or Lip majorant from C20 on \(G_5\)).
- Residual-floor \(\lambda_{\min}\sim 10^{-7}\) remains the practical wall; tightening \(c\)
  alone cannot reach the \(2\cdot 10^6\) bar without a better-conditioned subspace
  or sharper \(M_2\)/quadrature.

## 6. Claims

- **TW-01:** \(\|E\|_2\le\frac{3d-1}{2}E_T\) under pol. \(E_T\)-bound — **PROOF_CANDIDATE** (elementary linear algebra).
- **TW-02:** \(G_{16}\) with \(c_\star=5.5\) has \(n_t^\star\approx 2.27\times 10^{7}\) — **EXPERIMENTAL** (C21 schedule).
