# G17 — statement, hypotheses, countermodel

## Statement

\[
706440 = 4 \cdot 21 \cdot 841 \cdot 10
\quad\text{and}\quad
88305 \cdot 8 = 706440.
\]

At the single point \((L,M,r) = (4,1,1/10)\), with test vector \(v = (-1,-1,-1,-1,1,1,1,1)\) and \(\sum_i v_i^2 = 8\), these products are the denominators of the recorded eigenvalue \(-1/706440\) and the recorded quadratic value \(-1/88305\). One matrix point is not an all-temperature theorem.

## Hypotheses

Opened in `fm/lean/WitnessedDifference/WdpBatch13.lean` at lines 180–214, and in `atlas/archive/001_witnessed_difference_programme/witnessed_difference_programme.md` at lines 16808–16824.

1. The point is \(L=4\), \(M=1\), \(r=1/10\), and no other radius is substituted.
2. \(v\) is the eight-component integer vector above. Its squared length is the 8 in the second product.
3. The sign of the recorded eigenvalue and of \(v^{\mathsf T} G v\) is negative at that point. The products themselves are positive denominators.
4. Integer multiplication is the whole check. No temperature variable is bound.

## Arithmetic

\[
\begin{align*}
21 \cdot 841 &= 17661,\\
4 \cdot 17661 &= 70644,\\
70644 \cdot 10 &= 706440,\\
88305 \cdot 8 &= 706440.
\end{align*}
\]

Hence \(-8/706440 = -1/88305\). The 8 is \(\lVert v\rVert^2\), not a temperature and not a second matrix.

## Countermodel

The stronger reading "this denominator is the response at every temperature" fails because the equalities do not quantify over a temperature.

Appendix W.8 says the checked point \(r=1/10\) lies outside \(r \le 1/192\), and that one finite point does not establish an unrestricted finite-\(M\) claim or an asymptotic formula. A second radius, including any radius inside that disk, is a different arithmetic problem. This packet does not evaluate it.

The margin bypass in the same Lean theorem is also a different statement. Its hypothesis is \(A < M \cdot \mathrm{limitNum}\). The products \(4\cdot 21\cdot 841\cdot 10\) and \(88305\cdot 8\) do not supply \(A\), \(M\), or \(\mathrm{limitNum}\). Positivity under that extra hypothesis does not spread the one negative eigenvalue across all temperatures.
