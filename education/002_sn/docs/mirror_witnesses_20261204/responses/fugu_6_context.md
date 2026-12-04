Let superscripts \(A,B\) distinguish Alice’s and Bob’s separate runs. Evidence from one run is not a premise in the other.

### 1. Original rule \(P_a\Rightarrow P_b\)

Alice has
\[
P_a^A,\qquad P_a^A\Rightarrow P_b^A,
\]
so modus ponens gives the positive receipt
\[
P_b^A=Z(D(b,Tb)).
\]
Thus she knows the second-fibre comparison succeeds. She does not thereby learn the individual values there—for signs, both \(f(b)=f(Tb)=+\) and \(f(b)=f(Tb)=-\) remain possible.

Bob has a positive receipt \(\neg P_a^B\), not merely an absence of a \(P_a^B\) receipt. Nevertheless, denial of the antecedent gives no conclusion about the consequent. Here are two complete possible Bob-run tables, using \(1,5,7,11\), \(T(x)=5x\bmod12\), and \(D(x,Tx)=f(x)f(Tx)^{-1}\).

**Bob completion I: \(P_b\)**

| \(x\) | \(Tx\) | \(f_B(x)\) | \(D_B(x,Tx)\) | Fibre verdict |
|---:|---:|:---:|:---:|:---|
| 1 | 5 | \(+\) | \(-1\) | \(\neg P_a\) |
| 5 | 1 | \(-\) | \(-1\) | \(\neg P_a\) |
| 7 | 11 | \(+\) | \(+1\) | \(P_b\) |
| 11 | 7 | \(+\) | \(+1\) | \(P_b\) |

**Bob completion II: \(\neg P_b\)**

| \(x\) | \(Tx\) | \(f_B(x)\) | \(D_B(x,Tx)\) | Fibre verdict |
|---:|---:|:---:|:---:|:---|
| 1 | 5 | \(+\) | \(-1\) | \(\neg P_a\) |
| 5 | 1 | \(-\) | \(-1\) | \(\neg P_a\) |
| 7 | 11 | \(+\) | \(-1\) | \(\neg P_b\) |
| 11 | 7 | \(-\) | \(-1\) | \(\neg P_b\) |

Both satisfy \(P_a\Rightarrow P_b\), because \(P_a\) is false. These are possible completions, not additional observations by Bob. Therefore Bob receives neither \(P_b\) nor \(\neg P_b\).

### 2. Reversed rule \(P_b\Rightarrow P_a\)

Now Bob’s negative receipt travels. Define
\[
\neg P_a := (P_a\Rightarrow\bot).
\]
Then implication composition gives
\[
P_b\Rightarrow P_a,\qquad P_a\Rightarrow\bot
\quad\Longrightarrow\quad
P_b\Rightarrow\bot,
\]
which is \(\neg P_b\). Equivalently: assume \(P_b\), obtain \(P_a\), and apply Bob’s \(\neg P_a\) receipt to reach contradiction. This uses only implication and negation.

Alice’s \(P_a\) does not travel under \(P_b\Rightarrow P_a\): inferring \(P_b\) from the consequent would affirm the consequent. She gets no second-fibre receipt. Mere absence of a \(P_a\) receipt would not support Bob’s composition; his positive \(\neg P_a\) receipt is essential.

### 3. Multiplicative character versus one-way camera rule

#### Modulo \(12\)

Set
\[
(a,Ta)=(1,5),\qquad (b,Tb)=(7,11).
\]
Multiplication by \(7\) transports the ordered pairs in both directions:
\[
7(1,5)\equiv(7,11),\qquad
7(7,11)\equiv(1,5)\pmod{12}.
\]

For a multiplicative sign character \(\chi\), the model supplies
\[
\chi(Tx)=\chi(5x)=\chi(5)\chi(x),
\]
so
\[
D_\chi(x,Tx)=\frac{\chi(x)}{\chi(5)\chi(x)}
=\chi(5)^{-1},
\]
independently of the fibre. Hence \(P_a\leftrightarrow P_b\).

Explicitly:

* From \(P_a\), \(\chi(1)=\chi(5)\). Multiplying by \(\chi(7)\) gives
  \[
  \chi(7)=\chi(7)\chi(5)=\chi(11),
  \]
  so \(P_b\).

* From \(P_b\), \(\chi(7)=\chi(11)\). Multiplying by \(\chi(7)\) gives
  \[
  \chi(7^2)=\chi(7\cdot11),
  \]
  hence \(\chi(1)=\chi(5)\), since \(49\equiv1\) and \(77\equiv5\pmod{12}\). Thus \(P_a\).

For the listed characters,
\[
(+,+,-,-):\quad(D_a,D_b)=(+1,+1),
\]
\[
(+,-,+,-):\quad(D_a,D_b)=(-1,-1).
\]
These tables illustrate the result; multiplicativity and invertible translation by \(7\) prove it. In particular, with the full character premise, Bob’s \(\neg P_a\) implies \(\neg P_b\). Bob completion I above is therefore allowed by the one-way rule but is not multiplicative.

#### Camera apparatus

Let \(r,r'\) be paired raw measurements. Add these apparatus premises:

1. **Common pairing:** both modes use the same corresponding raws \(r,r'\).
2. **Stable fine quantization:** the same deterministic function \(Q\) processes both readings.
3. **Common coarsening:** the coarse mode applies the same deterministic function \(K\) to both fine codes:
   \[
   y_a=Q(r),\quad y_{Ta}=Q(r'),\quad
   y_b=K(y_a),\quad y_{Tb}=K(y_{Ta}).
   \]

With \(P_x\) meaning equality of the paired displays,
\[
P_a:\ y_a=y_{Ta}
\Longrightarrow K(y_a)=K(y_{Ta})
\Longrightarrow P_b.
\]
Thus the apparatus warrants \(P_a\Rightarrow P_b\).

It need not warrant the converse. If \(K(n)=\lfloor n/2\rfloor\), fine codes \(0\) and \(1\) are unequal, but both coarse codes equal \(0\); hence \(\neg P_a\) and \(P_b\).

A participant could refute the asserted forward rule by observing, in one run,
\[
y_a=y_{Ta}=4,\qquad y_b=2,\quad y_{Tb}=3.
\]
That supplies both \(P_a\) and a positive \(\neg P_b\) receipt, refuting the conjunction of the apparatus premises, though not diagnosing which premise failed. Missing or inconclusive coarse data would not refute the rule.

| Local receipt | Rule direction | Result at other fibre |
|---|---|---|
| Alice \(P_a\) | \(P_a\Rightarrow P_b\) | \(P_b\) |
| Bob \(\neg P_a\) | \(P_a\Rightarrow P_b\) | none |
| Bob \(\neg P_a\) | \(P_b\Rightarrow P_a\) | \(\neg P_b\) |
| Alice \(P_a\) | \(P_b\Rightarrow P_a\) | none |
| Character \(P_a\) | \(a\to b\) by multiplication | \(P_b\) |
| Character \(P_b\) | \(b\to a\) by multiplication | \(P_a\) |
| Camera \(P_a\) | fine \(\to\) coarse | \(P_b\) |
| Camera \(P_b\) | coarse \(\to\) fine | none without injectivity |

The participant observes local display equalities or inequalities. The cross-fibre rule, multiplicativity, and camera factorization are model or apparatus premises.