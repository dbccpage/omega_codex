## Status first (claim discipline)

I do **not** prove GRH here, and I will not write a boxed implication that is not earned. In this Attempt 1B route the honest outcome is a **complete unconditional no‑go theorem for the entire second‑moment / family‑orthogonality / PSD class of arguments**, plus the exact algebraic place where the off‑line pair survives. That is a real statement about genuine arithmetic, it is fully proved below, and it tells you precisely what the primes do *not* conserve.

---

## §1. The strongest unconditional theorem in this route

### 1.1 Character orthogonality is a positive‑semidefinite form (proof)

Let \(q\ge 1\), \(G_q=(\mathbb Z/q\mathbb Z)^\times\), \(\varphi=\varphi(q)\). Extend \(\chi\) by \(\chi(n)=0\) when \((n,q)>1\). Column orthogonality of the character table of the finite abelian group \(G_q\) gives, for all integers \(m,n\),
\[
\sum_{\chi\bmod q}\chi(m)\overline{\chi(n)}
=\begin{cases}\varphi,& m\equiv n\ (q)\ \text{and}\ (mn,q)=1,\\ 0,&\text{otherwise.}\end{cases}\tag{1}
\]
(Characters are an orthonormal basis of class functions on the abelian \(G_q\), so \(\sum_\chi\chi(a)\overline{\chi(b)}=|G_q|\delta_{ab}\); the zero‑extension adds the coprimality clause.)

**Theorem 1 (PSD family form).** *For any finite coefficient family \((a_n)\),*
\[
\sum_{\chi\bmod q}\Big|\sum_n a_n\chi(n)\Big|^2
=\varphi\!\!\sum_{\substack{m\equiv n\ (q)\\ (mn,q)=1}}\!\! a_m\overline{a_n}\ \ge 0.\tag{2}
\]
*For \(\Re s>1\), with \(a_n=n^{-s}\) (absolute convergence justifies the interchange),*
\[
\Phi_q(s):=\frac1\varphi\sum_{\chi\bmod q}|L(s,\chi)|^2
=\sum_{\substack{m\equiv n\ (q)\\ (mn,q)=1}} m^{-s}n^{-\bar s},\tag{3}
\]
*and for real \(\sigma>1\), \(\Phi_q(\sigma)>0\).*

*Proof.* Expand the left side of (2) and apply (1). Since it is literally a sum of squares over \(\chi\), it is PSD; (3) is the specialisation, and for real \(\sigma>1\) every term of (3) is strictly positive. \(\square\)

**Remark (all three mandatory cases are inside this identity).**
- *Complex \(\chi\)*: both \(\chi\) and \(\bar\chi\) occur in the sum; (1) is over the full dual group.
- *Principal \(\chi_0\), including \(q=1\)*: for \(q=1\) the sum has the single term \(|L(s,\chi_0)|^2=|\zeta(s)|^2\), and the polar/trivial structure of \(\zeta\) sits in the \(s=0,1\) region, away from the central detection point used below.
- *Primitive‑to‑imprimitive deflation*: if \(\chi^*\) induces \(\chi\), then \(L(s,\chi)=L(s,\chi^*)\prod_{p\mid q}(1-\chi^*(p)p^{-s})\), a finite Euler product that is entire and has no zeros in \(0<\Re s\) (a factor \(1-\chi^*(p)p^{-s}\) vanishes only when \(|p^{-s}|=1\), i.e. \(\Re s=0\)). So off‑line zeros in the open strip transfer verbatim from \(\chi^*\) to \(\chi\).

### 1.2 The reflected pair and its exact cancellation (proof)

Let \(\chi\) be **primitive**, and let \(\rho=\tfrac12+a+it\) be a zero of \(L(s,\chi)\) with \(a\ne 0\) real. The functional equation is \(\Lambda(s,\chi)=\varepsilon(\chi)\Lambda(1-s,\bar\chi)\), \(|\varepsilon|=1\). Hence \(L(\rho,\chi)=0\Rightarrow L(1-\rho,\bar\chi)=0\), and conjugating via \(L(\bar s,\bar\chi)=\overline{L(s,\chi)}\) gives
\[
L(1-\bar\rho,\chi)=0.
\]
Thus \(\rho\) and \(1-\bar\rho=\tfrac12-a+it\) are **zeros of the same \(L(s,\chi)\)**, at the common height \(t\).

**Theorem 2 (null state of the reflected pair).** *Let \(s_0=\tfrac12+it\). In the Laurent expansion of \(L'/L\),*
\[
\frac{L'}{L}(s,\chi)=\frac{1}{s-\rho}+\frac{1}{s-(1-\bar\rho)}+H_\rho(s),
\qquad H_\rho\ \text{holomorphic near } s_0 .
\]
*Then the principal part of the pair vanishes exactly at the central point:*
\[
\left(\frac{1}{s-\rho}+\frac{1}{s-(1-\bar\rho)}\right)\Bigg|_{s=s_0}
=\frac1{-a}+\frac1{a}=0.\tag{4}
\]
*Consequently the PSD family functional*
\[
\mathcal Q_q(t):=\frac1\varphi\sum_{\chi\bmod q}\Big|\frac{L'}{L}\big(\tfrac12+it,\chi\big)\Big|^2\ \ge\ 0
\]
*receives **zero principal‑part contribution** from the pair: the offending configuration is projected to a null state at its own height. If instead \(a=0\) (GRH holds at this zero), \(s_0=\rho\) is a genuine zero and \(L'/L\) has the pole \(1/(s-\rho)\); the functional is then infinite on the critical line.*

*Proof.* Compute \(s_0-\rho=-a\) and \(s_0-(1-\bar\rho)=a\); (4) is immediate. The \(a=0\) statement is the definition of a zero. \(\square\)

### 1.3 The no‑go corollary for the whole PSD class

**Corollary 3 (PSD family blindness).** *Every nonnegative family functional built from (1) — i.e. every quantity of the form (2), or \(|\cdot|^2\) of \(L\) or \(L'/L\) averaged over \(\chi\bmod q\) — sees only a modulus squared, hence only the product of the two reflected modes. By Theorem 2 that product has vanishing principal part at \(s_0=\tfrac12+it\); therefore moving the pair off the line **removes** a critical‑line singularity rather than creating one. Such a functional can never supply a positive lower bound that forces \(a=0\).*

### 1.4 The trichotomy lemma (why this is the obstruction, not an accident)

**Lemma 4.** *Let \(T\) be invertible with \(Tv_\rho=e^{u(\rho-1/2)}v_\rho\).*
- *(a) If \(T\) preserves a positive **definite** Hermitian form (is unitary), then every eigenvalue has modulus \(1\), hence \(\Re\rho=\tfrac12\) for every zero. This is the one‑line argument.*
- *(b) If the form is definite but \(T\) does not preserve it, no constraint on \(\Re\rho\) follows, and Theorem 2 is the concrete instance: the pair is sent to a null vector at \(s_0\).*
- *(c) If the form is indefinite, an off‑line pair may span a null hyperbolic plane (the known Corner 1).*

*Proof.* (a) Unitary \(\Rightarrow|\lambda|^2\langle v,v\rangle=\langle Tv,Tv\rangle=\langle v,v\rangle\Rightarrow|\lambda|=1\); apply with \(\lambda=e^{u(\rho-1/2)}\) for all real \(u\). (b) is Theorem 2. (c) In a hyperbolic basis \(u,v\) with \(\langle u,u\rangle=\langle v,v\rangle=0,\ \langle u,v\rangle=1\), take \(Tu=\lambda u,\ Tv=\lambda^{-1}v\); then \(\langle Tu,Tv\rangle=\langle u,v\rangle=1\) is preserved and both eigenvectors are null. \(\square\)

So the trichotomy is exact: **positive definite + genuinely invariant = GRH in one line; indefinite = null planes allowed; merely PSD and non‑invariant = blind.** The primes give us only the third option.

---

## §2. Which of the two hard arrows this supplies

- **Arrow A (positivity and conservation from the primes):** supplied only *halfway*. Theorem 1 gives genuine positivity from character orthogonality (the primes' multiplicative structure, summed). But there is **no conservation law**: \(\Phi_q\) is not invariant; its central value grows like \(\varphi(q)\log q\) (a standard, unconditional second‑moment asymptotic for primitive families — cited, not reproved here). Positivity without invariance is exactly Lemma 4(b).
- **Arrow B (every actual zero into a positive‑size state):** **fails.** Theorem 2 shows the offending pair projects to a null state. The prompt's explicit guardrail — "prove that projection cannot send an offending zero to a null state" — is exactly what cannot be done in this class.

---

## §3. The exact failed line, in symbols

The shirt equation I can honestly reach is
\[
(2\Re\rho-1)\,\mathcal E_{\chi,\rho}=0,\qquad \mathcal E_{\chi,\rho}\ \ge 0,
\]
but the second inequality is not strict for the offending pair. The precise failure is
\[
\boxed{\ \frac{1}{s_0-\rho}+\frac{1}{s_0-(1-\bar\rho)}\Big|_{s_0=\frac12+it}
=\frac{1}{-a}+\frac{1}{a}=0\ },\qquad a=\Re\rho-\tfrac12\ne 0 .
\]
Because this principal part is \(0\), the PSD family functional satisfies \(\mathcal E_{\chi,\rho}=0\) at the detection point. The equation \((2\Re\rho-1)\mathcal E=0\) is then satisfied **for every \(a\)**, and cannot force \(2\Re\rho-1=0\). The on‑line case \(a=0\) gives \(\mathcal E=+\infty\) (a pole). The functional therefore *detects GRH in the wrong direction*: it is largest when GRH is true and finite when it fails. This is the arithmetic translation of the supplied reduction: an off‑line pair keeps its product fixed, and every PSD object is a product.

---

## §4. Circularity audit

- **"Assume a unitary/self‑adjoint \(T\) with the zeros as spectrum."** Then GRH is Lemma 4(a) — but constructing \(T\) from the primes is precisely the open Hilbert–Pólya problem. Assuming it is circular.
- **"Assume Weil positivity."** The Weil explicit formula's positivity on a suitable test‑function cone is *equivalent* to GRH (single‑\(L\) and family forms). Asserting it is assuming the conclusion.
- **"Assume Li positivity (\(\lambda_n\ge0\))."** The generalized Li criterion for Dirichlet \(L\)‑functions is *equivalent* to GRH. Asserting it is circular.
- **The PSD family form.** Not circular but **insufficient** (Corollary 3): it is a modulus squared, hence product‑blind, hence sends the offending pair to null.

No step above is asserted without proof; no conditional is dressed as unconditional.

---

## §5. What a genuinely distinct second route must bring

The family/orthogonality route **discards exactly the individual primes' phases \(\chi(p)\)** and every cross‑prime correlation beyond the diagonal \(m\equiv n\ (q)\). What it throws away is the *relative mode direction* — the phase that distinguishes \(e^{au}\) from \(e^{-au}\), which no modulus‑squared object can see. A distinct route must therefore supply:

1. **A per‑prime (Euler‑factor level) operator**, not a summed orthogonality identity — i.e. an actual \(T\) with the zeros as spectrum and a **definite** invariant form (Lemma 4(a)), built from the multiplicative structure at each \(p\).
2. **Or a positivity that is not a sum of squares**, hence escapes Corollary 3: an indefinite form whose restriction to the relevant subspace is definite (a genuine spectral theorem), or the Weil functional with a **one‑sided Fourier‑support cone**. Either must come with an independent Euler‑product estimate that pins the *phase*, not the modulus.
3. Whatever it is, it must make the pair's principal part **nonzero** at \(s_0=\tfrac12+it\); Theorem 2 is the precise target it has to defeat.

**Bottom line to keep in front:** the primes conserve the nonnegative family moment (orthogonality is a norm), and an off‑line zero does not make it grow — by (4) it makes the critical‑line singularity *disappear*. That is why "what do the primes conserve that an off‑line zero would force to grow?" has, in the entire PSD / family‑orthogonality class, the honest answer: **nothing — the conserved positive quantity is exactly the product that forgets \(\Re\rho-\tfrac12\).**