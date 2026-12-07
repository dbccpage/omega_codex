# Convolution support law for discrete positive-type models

**AuthorityEffect:** None  
**Cycle:** 004  
**Status:** DEFINED (kills prior finite-neg Gram claims as \(W_N\) certificates)

## Law

If \(g\) is supported in \([-L,L]\) and \(F=g*g\) (additive convolution), then

\[
\operatorname{supp} F\subset[-2L,2L].
\]

Hence the Weil arithmetic sum for \(F\) involves all prime powers with

\[
\log n\le 2L \quad\Leftrightarrow\quad n\le e^{2L}.
\]

If one sets \(L=\log N\) and only sums \(n\le N=e^{L}\), the arithmetic truncation is **incomplete** by the prime powers in \((N,e^{2L}]\). The resulting functional is **not** \(W_N(F)\) for \(\operatorname{supp}F\subset[-\log N,\log N]\).

## Consistent discrete recipes

**Recipe A (true finite \(W_N\)).**  
Put support of \(g\) in \([-\tfrac12\log N,\tfrac12\log N]\) so \(\operatorname{supp}F\subset[-\log N,\log N]\); sum primes \(n\le N\); add \(W_\infty(F)\).

**Recipe B (renamed window).**  
Keep \(g\) on \([-L,L]\) with \(L=\log N\); sum primes \(n\le\lfloor e^{2L}\rfloor=N^2\); report as \(W_{N^2}\) (or \(W_{e^{2L}}\)), not \(W_N\).

## Cycle-4 zero-side check (Recipe B, min-eigen \(b\) of poisoned Cycle-3 \(G\))

Even cubic B-spline model, \(N=5\), \(L=\log 5\), \(b\) = min-eigenvector of the (invalid) Cycle-3 Gram:

| quantity | value |
|----------|-------|
| \(\widehat F(0)+\widehat F(1)\) via \(\hat g(0)\hat g(1)\) | \(\approx 2.007052\) |
| arith \(n\le 5\) only | \(\approx 0.634864\) |
| arith \(n\le 24= \lfloor e^{2L}\rfloor\) | \(\approx 1.037674\) |
| \(W_\infty\) via \(\varphi=\|\hat g\|^2\) | \(\approx -0.969360\) |
| \(T\) partial arith | \(\approx +0.402828\) (false) |
| \(T\) full arith | \(\approx +1.762\times 10^{-5}\) |
| \(2\sum_{k=1}^{60}\varphi(\gamma_k)\) | \(\approx +1.761\times 10^{-5}\) |
| residual | \(\sim 6\times 10^{-9}\) |

Also: \(\varphi=\|\hat g\|^2\ge 0\) to machine precision.  
FFT/grid \(F\) path (Cycles 2–3) produced \(\varphi_F\not\equiv\|\hat g\|^2\) (convolution alignment defect).

## Consequences

1. **FIN-NEG-001 / FIN-NEG-002** (negative \(\lambda_{\min}\) of hat / B-spline \(G_5\)) are **not** certificates of finite \(W_N\) negativity: arithmetic incomplete + (for FFT path) corrupted \(F\).
2. Corrected \(T(F_b)>0\) and matches the zero side under known ordinates — **consistent with RH**, not a falsifier.
3. Rebuild of discrete \(G\) must follow Recipe A or B; polarization must use \(\varphi=\|\hat g\|^2\) (or proven-accurate \(F\)).

## Fence

Matching \(T\) to a partial zero sum is **not** a proof of RH. It validates the playpen explicit-formula assembly for that test function.
