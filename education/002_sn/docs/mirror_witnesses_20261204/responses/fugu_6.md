Let Alice’s and Bob’s separate runs be indexed \(A\) and \(B\). Thus \(P_a^A\) and \(\neg P_a^B\) are not contradictory. Write \(\neg P:=P\to\bot\).

## 1. Rule \(P_a\to P_b\)

Alice holds
\[
p_A:P_a^A,\qquad h_A:P_a^A\to P_b^A.
\]
Implication elimination gives
\[
h_A(p_A):P_b^A.
\]
Therefore Alice has a receipt for \(P_b\) in her own second fibre. This says nothing about Bob’s separate run.

Bob holds a **positive negation receipt**
\[
n_B:\neg P_a^B,
\]
not merely an absence of a \(P_a^B\)-receipt. Nevertheless, \(n_B\) cannot be supplied as input to \(h_B:P_a^B\to P_b^B\).

### Bob’s semantic possibilities

Assuming sound receipts, \(P_a^B\) is false. Both possible values of \(P_b^B\) satisfy the implication:

| Model-assigned \(P_a^B\) | Model-assigned \(P_b^B\) | \(P_a^B\to P_b^B\) | Consistent? |
|---|---|---|---|
| F | T | T | yes |
| F | F | T | yes |

Thus \((\mathrm F,\mathrm F)\) is a countermodel to deriving \(P_b^B\), while \((\mathrm F,\mathrm T)\) is a countermodel to deriving \(\neg P_b^B\).

### Bob’s participant-accessible receipt possibilities

| Status at fibre \(b\) | Compatible with his premises? | Produced by the rule? |
|---|---:|---:|
| receipt \(P_b^B\) | yes | no |
| positive receipt \(\neg P_b^B\) | yes | no |
| neither receipt | yes | this is the immediate inference status |

The first two receipts could arise later from an independent observation at \(b\). The rule itself gives Bob neither one. A model may assign \(P_b^B\) a definite truth value even when Bob has no participant-accessible receipt; **absence of a receipt for \(P_b\) is not a receipt for \(\neg P_b\).**

## 2. Reversed rule \(P_b\to P_a\)

Now let
\[
g:P_b\to P_a.
\]

Bob’s negative receipt can travel against the arrow. Given \(n:\neg P_a=P_a\to\bot\), define
\[
\lambda q^{P_b}.\,n(g(q)).
\]
For any \(q:P_b\), \(g(q):P_a\), and then \(n(g(q)):\bot\). Hence
\[
\lambda q.\,n(g(q)):P_b\to\bot=\neg P_b.
\]
Therefore
\[
(P_b\to P_a),\ \neg P_a\ \vdash\ \neg P_b
\]
using only implication and negation.

Alice’s \(P_a\)-receipt cannot travel along \(P_b\to P_a\): both
\[
(P_a,P_b)=(\mathrm T,\mathrm T)
\quad\text{and}\quad
(\mathrm T,\mathrm F)
\]
satisfy her premises. She therefore derives neither \(P_b\) nor \(\neg P_b\).

In short: positive receipts travel with an implication; negative receipts travel against it.

## 3. Examples

### Mod-12 character: both directions

Let \(\chi\) be a multiplicative character modulo \(12\), and in this realization put
\[
D(x,Tx)=\chi(x)-\chi(Tx).
\]
Choose the unit \(u=5\), and suppose the fibre transport is
\[
b\equiv 5a,\qquad Tb\equiv5Ta\pmod {12}.
\]
Multiplicativity gives
\[
\begin{aligned}
D(b,Tb)
 &=\chi(5a)-\chi(5Ta)\\
 &=\chi(5)\bigl(\chi(a)-\chi(Ta)\bigr)\\
 &=\chi(5)D(a,Ta).
\end{aligned}
\]
Since \(5^2\equiv1\pmod{12}\),
\[
\chi(5)^2=\chi(1)=1,
\]
so \(\chi(5)\) is invertible.

Consequently:

* If \(D(a,Ta)=0\), multiplication gives \(D(b,Tb)=0\), hence
  \[
  P_a\to P_b.
  \]
* If \(D(b,Tb)=0\), multiplication by \(\chi(5)^{-1}\) gives \(D(a,Ta)=0\), hence
  \[
  P_b\to P_a.
  \]

Thus both directions are derived from multiplicativity and the invertibility of the multiplier, rather than assumed. Invertibility is essential: modulo \(12\), \(4\cdot3\equiv0\) although \(3\not\equiv0\), so multiplication by a nonunit need not reflect zero.

### Camera apparatus: one positive direction only

Suppose comparator \(A\), upon issuing a certified zero-discrepancy receipt \(P_a\), activates a one-way relay that feeds the same frame into both comparison inputs of camera \(B\). This warrants
\[
P_a\to P_b.
\]
The converse is unwarranted because \(B\) can independently produce identical frames—for example from a static scene or its own loopback—even when \(A\) has a certified nonzero discrepancy. Thus \((\neg P_a,P_b)\) is possible.

A participant would refute the stated forward rule by observing, in the **same synchronized, relay-armed trial**:

1. \(A\)’s certified positive receipt \(P_a\), and
2. \(B\)’s certified positive nonzero-discrepancy receipt \(\neg P_b\).

Merely receiving no \(P_b\)-receipt, observing that \(B\) is offline, or having a model assign \(B\) a hidden nonzero state does not refute the rule. Likewise, observing \((\neg P_a,P_b)\) refutes only the unsupported converse.

## Receipt ledger

| Local receipt at \(a\) | Available rule | Result at second fibre \(b\) |
|---|---|---|
| \(P_a\) | \(P_a\to P_b\) | \(P_b\) |
| \(\neg P_a\) | \(P_a\to P_b\) | none |
| \(P_a\) | \(P_b\to P_a\) | none |
| \(\neg P_a\) | \(P_b\to P_a\) | \(\neg P_b\) |

The mod-12 construction supplies both rule directions, so both Alice’s \(P_a\) and Bob’s \(\neg P_a\) can travel. The camera apparatus supplies only \(P_a\to P_b\), so Alice’s receipt travels but Bob’s does not. The finite mod-12 analogy supplies no conclusion about GRH or any other infinite analytic statement.