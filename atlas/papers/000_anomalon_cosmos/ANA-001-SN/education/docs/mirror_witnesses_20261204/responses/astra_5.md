**1.** Write \(A\ne B\) for the two reports. Descent means \(f=g\circ q\) for some \(g\), so each fibre must have a single sign. Consider these two tables:
\[
\begin{array}{c|ccc}
x&q(x)&Tx&f_1(x)\\ \hline
a&A&a'&+1\\
a'&A&a&+1\\
b&B&b'&-1\\
b'&B&b&-1
\end{array}
\qquad
\begin{array}{c|ccc}
x&q(x)&Tx&f_2(x)\\ \hline
a&A&a'&+1\\
a'&A&a&+1\\
b&B&b'&+1\\
b'&B&b&-1
\end{array}
\]
For \(f_1\), take \(g(A)=+1\) and \(g(B)=-1\). For \(f_2\), neither choice of \(g(B)\) fits both rows. The receipt certifies **no sign flip on the first fibre**. The missing receipt on the second certifies neither a flip nor its absence.

**2.** Add the premise that there is a *single* \(c\in\{\pm1\}\) such that \(f(Tx)=c\,f(x)\) for every \(x\). At \(a\), the receipt gives
\[
c=\frac{f(a')}{f(a)}=1.
\]
The transfer step is **using that same \(c\) at \(b\)**: \(f(b')=c\,f(b)=f(b)\). Thus \(f\) descends. The law and receipt determine equality on the second fibre, not its common sign.

**3.** On \(U=(\mathbb Z/12\mathbb Z)^\times\), take \(q(x)=x\bmod 4\) and \(Tx=5x\bmod 12\). For any sign character \(\chi\), multiplication gives
\[
\chi(Tx)=\chi(5x)=\chi(5)\chi(x).
\]
Thus \(c=\chi(5)\). The first receipt gives \(\chi(5)=\chi(1)=1\), so \(\chi(11)=\chi(5)\chi(7)=\chi(7)\).

For a concrete character, write each unit uniquely as \(5^i7^j\) with \(i,j\in\{0,1\}\), and set \(\chi(5^i7^j)=(-1)^j\). This is multiplicative since \(5^2=7^2=1\) in \(U\) and the exponents add modulo two. Its rows are
\[
\begin{array}{c|ccc}
x&q(x)&Tx&\chi(x)\\ \hline
1&1&5&+1\\
5&1&1&+1\\
7&3&11&-1\\
11&3&7&-1
\end{array}
\]

The man could test the law by reading \(f\) directly and in the mirror for the second case, then comparing \(f(b')f(b)\) with his checked \(f(a')f(a)=+1\). These products are the two candidate multipliers; reversing either pair leaves its product unchanged. Seeing only the report \(q\) would not provide this test.

For example, let the report name the card he holds, and let \(f\) ask, “Does the visible glyph match a normally printed block capital?” A symmetric block **A** gives yes in both views. A block **F** gives yes directly and no in the mirror. His first receipt stays true, but the multipliers are \(+1\) and \(-1\), so no single \(c\) works.

**Participant witnessed:** \(f(a)=f(a')\), with no check on the second fibre.  
**Model supplied:** a multiplier common to both fibres, justified for \(\chi\) by multiplicativity.  
**Participant can now infer:** given that law, \(c=1\) and \(f\) descends; the original receipt alone does not settle descent.