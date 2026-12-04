### 1. One receipt is local

Let \(q(a)=q(a')=A\), \(q(b)=q(b')=B\), with \(T(a)=a'\), \(T(a')=a\), \(T(b)=b'\), and \(T(b')=b\).

A table in which \(f\) descends:

| \(x\) | \(q(x)\) | \(T(x)\) | \(f(x)\) |
|---|---|---|---:|
| \(a\) | \(A\) | \(a'\) | \(+1\) |
| \(a'\) | \(A\) | \(a\) | \(+1\) |
| \(b\) | \(B\) | \(b'\) | \(-1\) |
| \(b'\) | \(B\) | \(b\) | \(-1\) |

Here \(f=\bar f\circ q\), where \(\bar f(A)=+1\) and \(\bar f(B)=-1\).

A table with the same \(q,T\) and first-fibre receipt, but without descent:

| \(x\) | \(q(x)\) | \(T(x)\) | \(f(x)\) |
|---|---|---|---:|
| \(a\) | \(A\) | \(a'\) | \(+1\) |
| \(a'\) | \(A\) | \(a\) | \(+1\) |
| \(b\) | \(B\) | \(b'\) | \(+1\) |
| \(b'\) | \(B\) | \(b\) | \(-1\) |

The receipt settles exactly that \(f\) is constant on \(q^{-1}(A)\), equivalently that the local mirror factor there is

\[
\frac{f(a')}{f(a)}=+1.
\]

It provides no information about \(q^{-1}(B)\). An observed relation \(f(b')=-f(b)\) would be a positive receipt that descent fails; never inspecting \(b,b'\) is merely absence of a receipt, not such a negative result. Likewise, two recorded values \((-1,-1)\) would confirm equality just as \((+1,+1)\) does.

### 2. A uniform law transports the receipt

Add the premise

\[
\exists c\in\{\pm1\}\ \forall x,\qquad f(Tx)=c\,f(x).
\]

At \(x=a\),

\[
f(a')=f(Ta)=c\,f(a).
\]

But the receipt says \(f(a')=f(a)\). Since \(f(a)\in\{\pm1\}\) is invertible, cancellation gives

\[
c=+1.
\]

Now instantiate the same universally quantified law at \(b\):

\[
\boxed{f(b')=f(Tb)=c\,f(b)=f(b).}
\]

The boxed substitution is the exact transport step: the receipt determines \(c\) on the first fibre, while the premise that the **same** \(c\) applies everywhere licenses its use on the second. Thus \(f\) is constant on both fibres and descends through \(q\).

This conclusion is conditional on the uniform law. Had an actual first-fibre receipt instead shown \(f(a')=-f(a)\), the law would force \(c=-1\) and then \(f(b')=-f(b)\), transporting failure rather than descent.

### 3. The four residues and an empirical mirror test

Let

\[
G=(\mathbb Z/12\mathbb Z)^\times=\{1,5,7,11\},
\qquad T(x)=5x\pmod {12}.
\]

Since \(5^2\equiv1\pmod {12}\), the rows are:

| \(x\) | \(T(x)\) | \(q(x)\) | example \(\chi(x)\) |
|---|---|---|---:|
| \(1\) | \(5\) | \(A\) | \(+1\) |
| \(5\) | \(1\) | \(A\) | \(+1\) |
| \(7\) | \(11\) | \(B\) | \(-1\) |
| \(11\) | \(7\) | \(B\) | \(-1\) |

The displayed example is the character obtained by reduction modulo \(4\): it is \(+1\) on residues \(1\bmod4\) and \(-1\) on residues \(3\bmod4\).

For any multiplicative sign character \(\chi:G\to\{\pm1\}\),

\[
\chi(Tx)=\chi(5x)=\chi(5)\chi(x).
\]

Thus the uniform law follows from multiplication, with \(c=\chi(5)\); it is not inferred merely from one observed pair. Because \(\chi(1)=1\), the receipt \(\chi(1)=\chi(5)\) forces \(\chi(5)=1\), and hence

\[
\chi(11)=\chi(5\cdot7)=\chi(5)\chi(7)=\chi(7).
\]

For the empirical man in the mirror, the accessible test is to inspect both \(b\) and its mirror \(b'=Tb\), then compare

\[
r_B=\frac{f(b')}{f(b)}=f(b')f(b)
\]

with the already observed \(r_A=+1\). Equality on the second pair supports—and, for these four rows, completes—the uniform law; an observed mismatch refutes it. This test also presupposes that both pairs genuinely instantiate the same operation \(T\) and question \(f\), rather than merely resembling one another.

For a failure case, define

\[
h(1)=h(5)=+1,\qquad h(7)=+1,\qquad h(11)=-1.
\]

The original receipt \(h(1)=h(5)\) remains true. But the first fibre requires \(c=+1\), while the second requires \(c=-1\), so no uniform \(c\) exists. This \(h\) is not multiplicative, which is why it does not contradict the character calculation.

**Participant witnessed:** \(f(a)=f(a')\) on the first fibre, with no receipt from the second fibre.  
**Model supplied:** the additional universal premise \(f(Tx)=c\,f(x)\) with one fibre-independent sign \(c\).  
**Participant can now infer:** conditional on that premise, \(c=+1\), \(f(b)=f(b')\), and therefore \(f\) descends through \(q\).