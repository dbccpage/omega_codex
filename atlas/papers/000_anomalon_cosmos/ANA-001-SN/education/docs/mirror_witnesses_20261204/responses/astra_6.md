Let \(P_a=Z(D(a,Ta))\) and \(P_b=Z(D(b,Tb))\), with each receipt interpreted in its own run.

**1. Forward rule \(f:P_a\Rightarrow P_b\).** Alice applies \(f\) to her local receipt \(r:P_a\) and obtains \(f(r):P_b\), a derived receipt at the second fibre. Two possible complete verdict tables are
\[
\begin{array}{c|cc}
\text{Table I}&a&b\\ \hline
\text{Alice's run}&P_a&P_b\\
\text{Bob's run}&\neg P_a&P_b
\end{array}
\qquad
\begin{array}{c|cc}
\text{Table II}&a&b\\ \hline
\text{Alice's run}&P_a&P_b\\
\text{Bob's run}&\neg P_a&\neg P_b
\end{array}
\]
Both respect \(f\): every row with \(P_a\) has \(P_b\). Bob has an actual refutation \(\neg P_a\), but it is not an input to \(f\). His two displayed \(b\)-entries are alternative model assignments, not observations he has made. **Neither \(P_b\) nor \(\neg P_b\) follows for Bob.**

**2. Reversed rule \(g:P_b\Rightarrow P_a\).** Now Bob’s receipt travels. Assume \(s:P_b\). Then \(g(s):P_a\), which Bob’s \(\neg P_a\) refutes. Discharging the assumption gives \(\neg P_b\). Alice’s \(P_a\), by contrast, is the consequent of \(g\); both verdict pairs \((P_a,P_b)\) and \((P_a,\neg P_b)\) respect \(g\), so neither \(b\)-verdict follows for her.

**3. Mod-12 character.** Take a multiplicative character \(\chi\) on \(U_{12}=\{1,5,7,11\}\), with \(P_x\) testing whether \(\Delta_x=\chi(x)-\chi(Tx)\) is zero. For a fixed multiplicative shift \(Tx=tx\bmod 12\), put \(u=ba^{-1}\). Then \(b=ua\) and \(Tb=uTa\); for instance, multiplication by \(5\) takes the pair \((1,11)\) to \((5,7)\). Thus
\[
\Delta_b=\chi(ua)-\chi(uTa)=\chi(u)\Delta_a,
\qquad
\chi(u^{-1})\chi(u)=\chi(1)=1.
\]
Multiplication by \(\chi(u)\) takes a zero at \(a\) to a zero at \(b\), proving \(P_a\Rightarrow P_b\). Multiplication back by \(\chi(u^{-1})\) takes a zero at \(b\) to a zero at \(a\), proving \(P_b\Rightarrow P_a\). Hence a local \(P_a\) yields \(P_b\) by the first rule, and a local \(\neg P_a\) yields \(\neg P_b\) using the second rule as in part 2.

**Camera.** Let \(P_a\) mean that two registered pixel readings \(A_0,A_1\) match, and \(P_b\) the corresponding match for \(B_0,B_1\). Suppose the apparatus specifies \(B_i=\lfloor A_i/2\rfloor\) for each synchronized frame. Equal inputs give equal outputs, so \(P_a\Rightarrow P_b\) transports Alice’s match receipt. The converse fails: inputs \(10,11\) both output \(5\). Bob’s mismatch receipt \(\neg P_a\) therefore need not give \(\neg P_b\); it need not give \(P_b\) either, since inputs \(10,12\) output \(5,6\).

To refute the claimed forward rule for the apparatus, the participant could read **matching \(A\)-values and demonstrably different \(B\)-values for the same frame pair**: receipts \(P_a\) and \(\neg P_b\) in one run. A missing \(B\)-receipt is not such a refutation.