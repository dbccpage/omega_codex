The mod‑4 report displays \((q(1),q(5))=(1,1)\) in both experiments. A participant seeing only those reports sees the same collision. The character comparator gives different results:

\[
\begin{array}{c|c|c}
(\chi(1),\chi(5),\chi(7),\chi(11)) & D_\chi(1,5) & Z(D_\chi(1,5))\\ \hline
(+,+,-,-) & (+1)/(+1)=1 & \text{true}\\
(+,-,+,-) & (+1)/(-1)=-1 & \text{false}
\end{array}
\]
The returned \(-1\) explicitly certifies nonidentity; it is not merely the absence of an equality receipt.

**Descent** means that \(\chi=r\circ q\) for some reader \(r\), equivalently that \(q(a)=q(b)\) implies \(D_\chi(a,b)=1\) for **every** pair. For the second character, \(1,5\) refute this implication: \(r(1)\) would have to take both signs. For the first, the bare comparison verifies one instance. The full check is that \(q^{-1}(1)=\{1,5\}\) has constant sign \(+\), while \(q^{-1}(3)=\{7,11\}\) has constant sign \(-\). Thus the reader is \(r(1)=+1,\ r(3)=-1\).

**Multiplication adds a quotient structure, not a new observation.** Since \(q\) and \(\chi\) are homomorphisms, report fibres are cosets of \(K=\ker q=\{1,5\}\), and \(D_\chi(a,b)=\chi(ab^{-1})\). Descent is therefore exactly \(K\subseteq\ker\chi\), with the reader then a character on the quotient. Concretely, multiplying \((1,5)\) by \(7\) gives \((7,11)\) and preserves the comparison. So the test on \(5\) covers both fibres **by the character law**; agreement on one pair alone has no such force in the mirror experiment.