### 3. Can the same witness detect arithmetic descent?

Assume explicitly that \(q\) and each sign character \(\chi\) are group homomorphisms. Descent through \(q\) means that there is a reader
\[
r:(\mathbb Z/4\mathbb Z)^\times\to\{\pm1\}
\quad\text{with}\quad
\chi=r\circ q.
\]
Equivalently, \(\chi\) must be constant on every fibre of \(q\).

The data are
\[
\begin{array}{c|cccc}
x&1&5&7&11\\ \hline
q(x)&1&1&3&3\\
\chi_1(x)&+&+&-&-\\
\chi_2(x)&+&-&+&-
\end{array}
\]

#### The common probe \((1,5)\)

The mod-\(4\) report says
\[
q(1)=q(5)=1.
\]
Thus it reports “same”: it cannot distinguish \(1\) from \(5\).

For \(\chi_1=(+,+,-,-)\),
\[
D_{\chi_1}(1,5)
=\chi_1(1)\chi_1(5)^{-1}
=(+1)(+1)^{-1}=1,
\]
so \(Z(D_{\chi_1}(1,5))\) is **true**. This character comparison also says “same.”

For \(\chi_2=(+,-,+,-)\),
\[
D_{\chi_2}(1,5)
=\chi_2(1)\chi_2(5)^{-1}
=(+1)(-1)^{-1}=-1,
\]
so \(Z(D_{\chi_2}(1,5))\) is **false**. The character distinguishes two elements that have the same report.

#### Why one pair settles failure

If \(\chi_2\) descended, then for some \(r\),
\[
\chi_2(1)=r(q(1))=r(q(5))=\chi_2(5),
\]
contradicting \(+1\neq-1\). Thus
\[
q(1)=q(5)\quad\text{and}\quad \neg Z(D_{\chi_2}(1,5))
\]
is a positive certificate—or positive negation receipt—of non-descent. One counterexample disproves the universal requirement of fibre constancy.

For \(\chi_1\), however, \(Z(D_{\chi_1}(1,5))\) only says that this particular pair causes no obstruction. As a raw observation, that is absence of a non-descent receipt, not a receipt proving that no obstruction exists.

Successful descent can be established by checking all fibres:
\[
q^{-1}(1)=\{1,5\},\qquad q^{-1}(3)=\{7,11\}.
\]
The values of \(\chi_1\) are respectively \((+,+)\) and \((-,-)\), so it is constant on both. Equivalently, exhibit the reader
\[
r(1)=+1,\qquad r(3)=-1.
\]
Then direct verification gives \(\chi_1=r\circ q\).

#### Exactly what multiplication adds

Multiplication adds structure unavailable in a bare “same report” experiment:

1. **A canonical difference:**
   \[
   D_\chi(a,b)=\chi(ab^{-1}).
   \]

2. **A kernel criterion:**
   \[
   q(a)=q(b)\iff ab^{-1}\in\ker q,
   \qquad
   \ker q=\{1,5\}.
   \]
   Hence
   \[
   \chi\text{ descends through }q
   \iff \ker q\subseteq\ker\chi.
   \]
   Here \(\chi_1(5)=+1\), whereas \(\chi_2(5)=-1\).

3. **Transport between fibres:** multiplicativity gives
   \[
   D_\chi(ua,ub)=D_\chi(a,b).
   \]
   Multiplication by \(7\) sends
   \[
   (1,5)\longmapsto(7,11),
   \]
   so the comparison on the first fibre propagates to the second.

Thus, given the global premise that \(\chi\) is a character, the kernel calculation shows why the single nontrivial comparison represents every fibre. This is a structural proof, not merely the observed receipt from one probe.

Without multiplicativity the inference fails. For example, the arbitrary sign assignment
\[
f=(+,+,+,-)
\]
passes the pair \((1,5)\) but is not constant on \(\{7,11\}\), so it does not descend. Therefore multiplication contributes the difference element, kernel test, and translation principle; it does not erase the basic distinction between a decisive counterexample and mere failure to observe one.