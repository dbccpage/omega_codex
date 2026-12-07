\[
P_a=Z(D(a,Ta)),\qquad P_b=Z(D(b,Tb)),\qquad Z(t)=(t=1).
\]

**1. Forward rule: \(P_a\Rightarrow P_b\).** Alice’s receipt \(P_a\) supplies the antecedent, so modus ponens gives her \(P_b\): the second comparison has \(D(b,Tb)=1\).

Bob’s receipt \(\neg P_a\) is a checked negative verdict, not an absence of evidence. The two possible verdict tables for his run are
\[
\begin{array}{c|c}
\text{pair}&Z(D)\\ \hline
(a,Ta)&\mathrm{false}\\
(b,Tb)&\mathrm{true}
\end{array}
\qquad
\begin{array}{c|c}
\text{pair}&Z(D)\\ \hline
(a,Ta)&\mathrm{false}\\
(b,Tb)&\mathrm{false}
\end{array}
\]
Both satisfy the forward rule because its antecedent is false. The second rows are possible verdicts, not observations: Bob can infer neither \(P_b\) nor \(\neg P_b\).

**2. Reverse rule only: \(P_b\Rightarrow P_a\).** Now **Bob’s negative receipt travels**. Suppose \(P_b\). The rule gives \(P_a\), contradicting his receipt \(\neg P_a\). Discharging the supposition gives \(\neg P_b\). Alice’s \(P_a\), by contrast, supplies only the consequent. With \(P_a\) true, either verdict at \(b\) satisfies the reversed rule, so she gets neither second-fibre receipt.

**3. Character and camera rules.**

*Character.* With \(T(x)=5x\bmod 12\), the ordered pairs are \((1,5)\) over \(1\bmod 4\) and \((7,11)\) over \(3\bmod 4\). Multiplication by \(7\) takes the first pair to the second and takes it back, since \(7^2\equiv1\bmod12\). Multiplicativity gives
\[
D_\chi(gu,gv)=\frac{\chi(g)\chi(u)}{\chi(g)\chi(v)}=D_\chi(u,v).
\]
Thus translation by \(7\) preserves the test \(D_\chi=1\) in each direction, proving both \(P_a\Rightarrow P_b\) and \(P_b\Rightarrow P_a\). In fact \(D_\chi(x,Tx)=\chi(x)/(\chi(5)\chi(x))=\chi(5)^{-1}\).

- For \((+,+,-,-)\), the local ratio is \(1\). Alice’s \(P_a\) gives \(P_b\) by the forward rule. This accounts for both fibres; the character descends with reader \(1\mapsto +,\ 3\mapsto -\).
- For \((+,-,+,-)\), the local ratio is \(-1\). Bob’s \(\neg P_a\) gives \(\neg P_b\) by the reversed rule as in part 2. The first mismatch alone already refutes descent; multiplication is what warrants the **second** mismatch.

*Camera.* Let the fibres be fine and coarse display modes, with \(T\) switching between direct and mirror frames within each mode. Add these apparatus premises:

1. Both modes read the **same stored, ordered frame pair**, with raw codes \(r,s\in\{1,2,3,4\}\); any such pair is admissible.
2. The fine display shows \(r,s\) exactly. The coarse display shows \(h(r),h(s)\), using the same deterministic quantizer on both frames, with \(h(1)=h(2)=1\) and \(h(3)=h(4)=2\).
3. The displayed codes are inspectable. Take \(D(x,y)\) to be their ratio, so a verdict records exact code equality.

Alice’s \(P_a\) means \(r=s\), which gives \(h(r)=h(s)\), hence \(P_b\). The converse fails: \((r,s)=(1,2)\) gives \(P_b\) despite \(\neg P_a\). And \((1,3)\) gives \(\neg P_b\) with the same local verdict \(\neg P_a\), so Bob’s verdict alone still does not decide \(P_b\). To refute the **forward** apparatus rule, the participant could record equal fine codes but unequal coarse codes on the same tagged frame pair. That observation would contradict the stated apparatus premises.

**Witnessed:** \(P_a\) for Alice; \(\neg P_a\) for Bob in a separate run.  
**Supplied:** the direction of transport, justified in the examples by multiplication or by the readout premises.  
**Inferred:** \(P_b\) from \(P_a\) with the forward rule; \(\neg P_b\) from \(\neg P_a\) with the reversed rule.