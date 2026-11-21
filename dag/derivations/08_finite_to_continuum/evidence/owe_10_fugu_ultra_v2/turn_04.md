**Source status.** I could not inspect the cited checkout in this turn, so its repository-specific contents are **unverified**. The argument below uses only the supplied tower terms.

## Terms and provenance

- **Original terms:**
  \[
  C_r=\mathbb Z/(2^r),\qquad
  \iota_{r,r+1}([u]_{2^r})=[2u]_{2^{r+1}},
  \]
  \[
  \rho_{m,j}([b]_{2^m})=[b]_{2^j},\qquad
  \langle u,b\rangle_r=\left[\frac{ub}{2^r}\right]\pmod 1.
  \]
- **Derived consequences:** iterated transport
  \[
  \iota_{j,m}([k]_{2^j})=[2^{m-j}k]_{2^m},
  \]
  and the protected question \(Q_u(b):=\langle u,b\rangle_m\).
- **New choice:** replacing the transported mark \(\iota_{j,m}(k)\) by the element carrying the same numeral at level \(m\), such as \([1]_8\). This is a different primal mark, not transport.

## Exact ambiguity under genuine transport

### Precise claim

Fix \(a=b\bmod 2^j\). Although there are \(2^{m-j}\) possible fine probes above \(a\), the character reading at the transported primal mark has no answer ambiguity:
\[
\boxed{
\left\{
\left\langle\iota_{j,m}(k),b\right\rangle_m:
\rho_{m,j}(b)=a
\right\}
=
\left\{
\left[\frac{ka}{2^j}\right]
\right\}.
}
\]

Thus the probe fibre has size \(2^{m-j}\), while the protected-answer fibre has size \(1\).

### Proof

Every lift of \(a\in C_j\) to \(C_m\) has the form
\[
b=a+t2^j,\qquad 0\le t<2^{m-j}.
\]
Therefore
\[
\begin{aligned}
\left\langle\iota_{j,m}(k),b\right\rangle_m
&=
\left[
\frac{2^{m-j}k(a+t2^j)}{2^m}
\right] \\
&=
\left[
\frac{ka}{2^j}+kt
\right]
=
\left[
\frac{ka}{2^j}
\right]\pmod1,
\end{aligned}
\]
because \(kt\) is an integer.

## Hand check: \(k=1,\ j=2,\ m=3\)

Here \(C_2=\mathbb Z/4\), \(C_3=\mathbb Z/8\), and genuine transport gives
\[
[1]_4\longmapsto[2]_8.
\]
The two probes \([1]_8\) and \([5]_8\) both restrict to \([1]_4\). Their readings at the transported mark are
\[
\left\langle[2]_8,[1]_8\right\rangle_3
=\left[\frac28\right]
=\left[\frac14\right],
\]
and
\[
\left\langle[2]_8,[5]_8\right\rangle_3
=\left[\frac{10}{8}\right]
=\left[\frac54\right]
=\left[\frac14\right]\pmod1.
\]
Hence the exact protected-answer fibre is
\[
\boxed{\{[1/4]\}}.
\]

## Newly named generator of \(C_3\)

Now make the new choice \(u=[1]_8\), rather than using the transported mark \([2]_8\). Then
\[
\left\langle[1]_8,[1]_8\right\rangle_3
=\left[\frac18\right],
\qquad
\left\langle[1]_8,[5]_8\right\rangle_3
=\left[\frac58\right].
\]
These are distinct modulo one, so the exact answer fibre is
\[
\boxed{\{[1/8],[5/8]\}}.
\]

This is a countermodel to the claim that \(b\bmod4\) determines every level-\(3\) character reading. It determines the reading at transported \(C_2\)-marks, but not at the newly introduced generator.

### Which protected question changed?

The original protected question was
\[
Q_{[2]_8}(b)=\left[\frac{2b}{8}\right],
\]
evaluation at the transported old mark. It was replaced by
\[
Q_{[1]_8}(b)=\left[\frac b8\right],
\]
evaluation at the new fine-level generator.

Thus the probe and its coarse residue did not change; the **primal evaluation mark, and therefore the protected question, changed**. Keeping the numeral \(1\) is not keeping the same primal mark.

## All-depth finite-stage theorem

### Theorem

For all finite stages \(j\le m\), all \(k\in C_j\), and all \(b\in C_m\),
\[
\boxed{
\left\langle\iota_{j,m}(k),b\right\rangle_m
=
\left\langle k,\rho_{m,j}(b)\right\rangle_j.
}
\]

Consequently, for every \(a\in C_j\),
\[
\boxed{
\left\{
\left\langle\iota_{j,m}(k),b\right\rangle_m:
\rho_{m,j}(b)=a
\right\}
=
\{\langle k,a\rangle_j\}.
}
\]

More generally, let \(u\in C_m\) and \(L=2^{m-j}\). For any integer representative \(\bar u\),
\[
\left|
\left\{
\langle u,b\rangle_m:\rho_{m,j}(b)=a
\right\}
\right|
=
\boxed{\frac{L}{\gcd(\bar u,L)}}.
\]
Indeed, the readings are
\[
\left[
\frac{\bar u a}{2^m}+\frac{\bar u t}{L}
\right],
\qquad 0\le t<L,
\]
and multiplication by \(\bar u\) modulo \(L\) has image size \(L/\gcd(\bar u,L)\).

Therefore the following are equivalent:
\[
\boxed{
Q_u\text{ is determined by }b\bmod2^j
\iff
2^{m-j}\mid \bar u
\iff
u\in\operatorname{im}(\iota_{j,m}).
}
\]
Equivalently, \(Q_u\) factors through \(\rho_{m,j}\) exactly for genuinely transported primal marks.

## What survives

- Genuine transport gives exact finite-stage compatibility and zero answer ambiguity.
- Reusing the same index numeral does not preserve the primal mark or protected question.
- The factorization criterion above survives at every finite pair of stages.

No statement about threads, completions, inverse limits, or continuum carriers follows from this finite-stage theorem.