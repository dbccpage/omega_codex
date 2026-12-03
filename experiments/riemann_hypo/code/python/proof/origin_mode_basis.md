# Origin-mode Recipe A basis (QA-20)

**AuthorityEffect:** None  
**Cycle:** 030  
**Status:** DEFINED + EXPERIMENTAL cert (`ORIGIN_MODE_G5_REPLAY_OK_CONDITIONAL`)

**Fence:** Finite \(G_5\) cert ≠ RH. Model repair for density class only.

---

## 1. Problem (Cycle 29)

Legacy margin centers \(c_k=(k+2)h\) satisfy \(c_k\ge 2h\), hence
\(\psi_k(0)=B_3(c_k/h)=0\) and \(\operatorname{span}\subset\{g(0)=0\}=\mathcal{G}_N^{0}\).
Full \(\mathcal{G}_N\) density is impossible for that basis.

## 2. Repair

Keep margin centers; **prepend** an origin generator

\[
\psi_\star(x)=B_3(x/h),\qquad
\widehat{\psi_\star}(s)=h\Bigl(\operatorname{sinhc}\tfrac{(s-1/2)h}{2}\Bigr)^4.
\]

(Contrast margin \(c\ge 2h\): \(\widehat{\psi_c}(s)=2h\cosh((s-1/2)c)(\operatorname{sinhc}(\cdots))^4\).)

Centers list: \([0,\,c_0^{\mathrm{mrg}},\ldots,c_M^{\mathrm{mrg}}]\), \(\dim=M+2\).

**Code:** `EvenCubicBSplineBasis(..., mode="origin")`; lobe-aware `F_exact` / `hat_psi`.

**Check:** \(\psi_\star(0)=B_3(0)=\tfrac23\neq 0\). Float \(\hat g(0)\) matches trap integral to \(10^{-10}\).

## 3. SL-02 restatement

With origin mode, generators are no longer confined to \(\mathcal{G}_N^{0}\).  
**SL-02a-full** becomes PROOF_CANDIDATE again under classical cubic-spline density
(now including a mesh that resolves a neighborhood of \(0\)), subject to the same
de Boor/Schumaker citations as Cycle 29 Theorem A.

(Legacy `mode="margin"` remains available; density claim stays restricted to \(\mathcal{G}_N^{0}\).)

## 4. \(G_5\) numerical margin (conditional majorants) (origin, \(M=2\Rightarrow\dim=4\))

Stack: exact poles+\(F\), Simpson \(W_\infty\), \(M_4=1.25\max|f^{(4)}|\),
\(c_\star=\frac{3d-1}{2}=5.5\).

| setup | \(\lambda_{\min}\) | \(n_t=5\cdot 10^5\) cert? |
|-------|-------------------|---------------------------|
| margin \(\dim=3\), \(T_0=120\) | \(\approx 1.47\times 10^{-4}\) | **yes** (lower \(\approx 1.44\times 10^{-4}\)) |
| origin \(\dim=4\), \(T_0=120\) | \(\approx 2.70\times 10^{-6}\) | **no** (\(c_\star R_{120}>\tau\)) |
| origin \(\dim=4\), \(T_0=200\) | \(\approx 2.70\times 10^{-6}\) | **yes** (lower \(\approx 2.60\times 10^{-6}\)) |

\[
n_t^\star(T_0=200)\approx 2.80\times 10^{4}.
\]

**Verdict:** `ORIGIN_MODE_G5_REPLAY_OK_CONDITIONAL` (with \(T_0=200\); float PSD already at \(T_0=120\)).

Origin mode **lowers** residual-floor \(\lambda_{\min}\) by \(\sim 50\times\) vs margin (extra
soft direction) but remains certifiable under Simpson+\(c_\star\) once the arch tail is
reduced (\(T_0\ge 200\)).

## 5. Claims

| ID | Claim | Status |
|----|-------|--------|
| QA-20-basis | origin mode: \(\max|\psi(0)|>0\) | EXPERIMENTAL / DEFINED |
| QA-20-FT | \(\widehat{\psi_\star}=h\,\operatorname{sinhc}^4\) | PROOF_CANDIDATE |
| QA-20-cert | \(G_5\) origin PSD a priori at \(n_t=5\cdot 10^5\), \(T_0=200\) | EXPERIMENTAL |
| SL-02a-full | density in full \(\mathcal{G}_N\) with origin mode | PROOF_CANDIDATE (reopened) |
| CLAIM-RH | RH | OPEN |
