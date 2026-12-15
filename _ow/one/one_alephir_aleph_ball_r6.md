# ONE - ALEPHIR - ALEPH - BALL

---

## PROMPT

J<α,β,γ>
W<100,110,101>
U<100,010,001>
V<200,020,002>

f,g,r,w∈ℕ₀^J
N_w(f)=Σ_j f_jw_j
B_w(f)=[N_w(f)>0]
D_A(f)=(D_w(f))_{w∈A}
A≡_D C ⇔ ker D_A=ker D_C
r≼_D A ⇔ ∀f,g: D_A(f)=D_A(g) ⇒ D_r(f)=D_r(g)
S(A)=closure(A∪{0,1};+,⊙)
(⊙=coordinatewise ×; 1=all ones)

1<
≡_N<W,U,V>?
≡_B<W,U,V>?
¬≡ ⇒ f,g?

2<
r=010
r≼_N A?
r≼_B A?
r∈S(A)?
A∈{W,U,V}
decoder<?> 

3<
∀finite J,A,C
{r:r≼_N A}=?
{r:r≼_B A}=?
S(A)=S(C) ⇒ ≡_N∧≡_B?
≡_N∧≡_B ⇒ S(A)=S(C)?
S<W,U,V>=?

Q<
E<test generators>
reconstruct<answers; admissible expressions>
A<same kernels; different capability>
E<one further commitment>
R<?> 

DPR<discovery; proof(use;derive;check); reconstruction>
A<attack> E<erase> R<residual> C<cost>
RPT<P|C|X|?>
?≠proof

---

## deepseek

```text
admit<J={α,β,γ}; vectors are nonnegative integer triples>
admit<N_w(f)=w·f; B_w(f)=[w·f>0]; f,g∈ℕ₀^J>
admit<W={100,110,101}; U={100,010,001}; V={200,020,002}>
forbid<equality of kernels ≠ equality of full output maps>
```

## 1 — kernel equivalence of `W,U,V`

```text
1<
  kernel_N<for any nonnegative w and f, N_w(f)=0 iff supp(f)∩supp(w)=∅>
  kernel_B<similarly B_w(f)=0 for all w∈A iff supp(f)∩(∪supp A)=∅>
  check<supp(W)=supp(U)=supp(V)={α,β,γ}>
  derive<ker D_A^N=ker D_A^B={f:f=000} for each A∈{W,U,V}>
  return<
    ≡_N<W,U,V>: YES
    ≡_B<W,U,V>: YES
    ¬≡ ⇒ f,g: none; no separating f,g for kernel equivalence exists
  >
  audit<full output maps differ: for f=100,
         D_W^N(f)=(1,1,1), D_U^N(f)=(1,0,0), D_V^N(f)=(2,0,0)>
  terminal<PROVED>
>
```

## 2 — `r=010`

General facts used:

```text
recovery_N<r≼_N A iff r∈span_Q(A)>
  proof<D_A^N(f)=D_A^N(g) iff A·(f-g)=0;
         every integer difference d=f-g is realizable;
         r·d vanishes on all integer solutions iff r is in rational row span>
recovery_B<r≼_B A iff for every j∈supp(r),
            exists w∈A with j∈supp(w)⊆supp(r)>
  proof<B tests only whether support(f) hits each supp(w);
         if such w exists, any support hitting r at j is distinguished;
         if not, choose for each w∋j a point t_w∉supp(r)∩supp(w);
         supports T={t_w} and T∪{j} have equal A-hit pattern but differ on r>
>
```

```text
2<
  A=W:
    r≼_N: YES. r=110-100=w2-w1.
    r≼_B: NO.  supp(r)={β};
               supports in W contained in {β}: none.
               collision: supp f={α}, supp g={α,β};
               B_W(f)=B_W(g)=(1,1,1), B_r(f)=0, B_r(g)=1.
    r∈S(W): NO. All nonzero vectors in S(W) have α-coordinate≥1,
               while r has α-coordinate 0.
    decoder<N: signed linear combination w2-w1.
  A=U:
    r≼_N: YES; r=010 directly.
    r≼_B: YES; support singleton {β} is in U.
    r∈S(U): YES; r=010 is a generator.
    decoder<direct singleton coordinate>.
  A=V:
    r≼_N: YES; r=v2/2 in rational span.
    r≼_B: YES; supp(v2)={β} detects positivity.
    r∈S(V): NO; parity obstruction:
               all generated vectors have coordinates of equal parity;
               010 has parities (0,1,0).
    decoder<N: rational scaling v2/2; decoder<B: scale-blind positivity.
  terminal<PROVED>
>
```

## 3 — general characterizations

```text
3<
  recovery_sets<
    {r:r≼_N A} = ℕ₀^J ∩ span_Q(A)
    {r:r≼_B A} = {r∈ℕ₀^J :
                   supp(r)= ⋃{supp(w):w∈A, supp(w)⊆supp(r)}}
                   equivalently every j∈supp(r) lies in some
                   supp(w)⊆supp(r)
  >
  kernel_equivalence<
    for all A,C with nonnegative test vectors:
      ≡_N(A,C) ⇔ ker D_A^N=ker D_C^N
               ⇔ ∪supp(A)=∪supp(C)
               ⇔ ≡_B(A,C)
    so ≡_N and ≡_B are the same zero-kernel relation here.
  >
  S_implications<
    S(A)=S(C) ⇒ ≡_N∧≡_B: NO.
      Counterexample: J={α,β}; A={000}, C={111}.
      S(A)=S(C)={(k,k):k∈ℕ₀}; because 111=1 is already a constant.
      ∪supp(A)=∅ ≠ {α,β}=∪supp(C).
      f=100 has D_A(f)=0 but D_C^N(f)=1 and D_C^B(f)=1.

    ≡_N∧≡_B ⇒ S(A)=S(C): NO.
      W and U have equal union supports, hence ≡_N and ≡_B,
      but 010∈S(U) and 010∉S(W).
  >
  terminal<PROVED>
>
```

## 4 — the three semirings

```text
S_W<
  invariant<
    all generators and 1 satisfy x≥y and x≥z;
    sums and coordinatewise products preserve both inequalities.
  >
  generation<
    every (x,y,z)∈ℕ₀^3 with x≥y and x≥z is generated.
    Use a,b,c,d∈ℕ₀ with
      d=max(0,y+z-x)≤min(y,z),
      b=y-d, c=z-d, a=x-(b+c+d)≥0;
    then (x,y,z)=a·100+b·110+c·101+d·111.
  >
  return<S(W)={(x,y,z)∈ℕ₀^3 : x≥y and x≥z}>
>
```

```text
S_U<
  check<U contains 100,010,001>
  derive<every (a,b,c)=a·100+b·010+c·001∈S(U)>
  return<S(U)=ℕ₀^3>
>
```

```text
S_V<
  invariant<
    V-generators and 1 have all three coordinates of equal parity;
    addition and coordinatewise product preserve equal-parity class.
  >
  generation<
    any (2a,2b,2c) is a·200+b·020+c·002;
    any (2a+1,2b+1,2c+1) is 111+a·200+b·020+c·002.
  >
  return<S(V)={(x,y,z)∈ℕ₀^3 : x≡y≡z mod 2}>
>
```

```text
S_of_union<
  S(W∪U∪V)=ℕ₀^3, because U already supplies the three singletons.
>
```

## Q — same kernels, different capability

```text
Q<
  A<same kernels; different capability>
    W,U,V have identical zero kernels for both N and B.
    Yet:
      W: r=010 is N-recoverable by subtraction, not B-recoverable, not in S(W).
      U: all three recoveries succeed.
      V: r=010 is N-recoverable by rational scaling and B-recoverable by positivity,
         but not in S(V) because of parity.
  decoder_differences<
    N equality permits signed rational linear combinations in the reconstruction
      (subtraction w2-w1; scaling v2/2).
    B quotients positive scale and sees only support-hitting Boolean functions.
    S permits only sums and coordinatewise products from A∪{0,1};
      no subtraction, no division, and parity/scaling restrictions remain.
  >
  E<one further commitment>
    erase<exact equality of readout values; retain only positivity>:
      then V recovers r=010 although r∉S(V).
    erase<rational subtraction>:
      then W loses N-recovery of r=010 although its zero kernel is unchanged.
    check<kernel equality alone does not determine which recovery survives>
  residual<
    protected operation class:
      exact signed linear comparison (span_Q),
      positivity support comparison (Boolean hit patterns),
      or semiring expression (+ and ⊙ only).
    These are genuinely different, with W and V as separating controls.
  >
  RPT<PROVED for the stated finite J and characterizations;
       no absolute cost or terminal-One claim>
>
```

```text
DPR<
  discovery<
    same zero kernel does not imply same recoverable readouts;
    for nonnegative test vectors N- and B-kernel equivalence both reduce to
    equality of the union of supports;
    recovery_N is rational-span membership;
    recovery_B is support-union closure;
    S(A) is strictly finer than both and is not determined by kernel data.
  >
  proof<
    use<nonnegative orthogonality: w·f=0 iff disjoint supports>
    derive<kernel equivalence equals union-support equality>
    use<integer-difference realization>
    derive<r≼_N A iff r∈span_Q(A)>
    use<hit-pattern collision construction>
    derive<r≼_B A iff every coordinate of supp(r) is covered by an A-support
           contained in supp(r)>
  >
  reconstruction<
    W: signed N decoder; B collision {α} versus {α,β}; S inequality x≥y,z.
    U: direct singleton recovery; S=N₀³.
    V: positivity ignores scale; parity prevents S recovery.
  >
  attack<
    smallest failure of "same kernel suffices":
      W and U have identical N/B zero kernels and equal union supports,
      but 010∈S(U) and 010∉S(W);
      for B specifically W fails on supports {α} versus {α,β}.
    what it disproves:
      it disproves kernel-determined recovery and kernel-determined S;
      it does not disprove the stated support/rational-span characterizations.
  >
  RPT<PROVED>
>
```

---

## Fugu Max

```text
DPR<
  discovery<
    N-reducibility is exactly rational linear span;
    B-reducibility is exactly union-closure of test supports;
    the semiring S(A) determines neither notion of reducibility
  >
>
```

Write \(\operatorname{supp}(w)=\{j:w_j>0\}\), and let \(\mathcal U(A)\) contain every union of supports of members of \(A\), including \(\varnothing\).

## 1 — Equivalence of \(W,U,V\)

For \(f=(f_\alpha,f_\beta,f_\gamma)\),

\[
\begin{aligned}
D_N^W(f)&=(f_\alpha,\ f_\alpha+f_\beta,\ f_\alpha+f_\gamma),\\
D_N^U(f)&=(f_\alpha,\ f_\beta,\ f_\gamma),\\
D_N^V(f)&=(2f_\alpha,\ 2f_\beta,\ 2f_\gamma).
\end{aligned}
\]

In each case, equality of the test vectors for \(f\) and \(g\) is equivalent to \(f=g\). Therefore

\[
\boxed{W\equiv_N U\equiv_N V.}
\]

For \(B\), only supports matter. \(U\) and \(V\) both test the three coordinates separately, so

\[
\boxed{U\equiv_B V.}
\]

But \(W\) does not determine whether \(\beta\) or \(\gamma\) is occupied when \(\alpha\) is occupied. Take

\[
f=100,\qquad g=110.
\]

Then

\[
D_B^W(f)=D_B^W(g)=(1,1,1),
\]
whereas
\[
D_B^U(f)=(1,0,0),\qquad D_B^U(g)=(1,1,0),
\]
and similarly for \(V\). Hence

\[
\boxed{W\not\equiv_B U,\qquad W\not\equiv_B V.}
\]

## 2 — The test \(r=010\)

| \(A\) | \(r\preceq_N A\) | \(N\)-decoder | \(r\preceq_B A\) | \(B\)-decoder | \(r\in S(A)\) |
|---|---|---|---|---|---|
| \(W\) | yes | \(n_2-n_1\) | **no** | none | no |
| \(U\) | yes | \(n_2\) | yes | \(b_2\) | yes |
| \(V\) | yes | \(n_2/2\) | yes | \(b_2\) | no |

Here \((n_1,n_2,n_3)\) or \((b_1,b_2,b_3)\) is the corresponding test output.

For \(W\),

\[
N_{010}(f)=f_\beta
=(f_\alpha+f_\beta)-f_\alpha
=N_{110}(f)-N_{100}(f).
\]

For \(V\),

\[
N_{010}(f)=f_\beta=\tfrac12N_{020}(f).
\]

Thus subtraction and division by \(2\) are valid **equality decoders**, even though they are not operations in \(S\).

The failed \(B\)-decoder for \(W\) is witnessed by the same \(f=100,g=110\): all \(W\)-tests agree, but

\[
B_{010}(f)=0,\qquad B_{010}(g)=1.
\]

For \(U\), \(r=u_2\). For \(V\), \(r\) and \(v_2\) have the same support, so their \(B\)-tests coincide.

## 3 — General characterization

### \(N\)-reducibility

\[
\boxed{
\{r:r\preceq_N A\}
=\operatorname{span}_{\mathbb Q}(A)\cap\mathbb N_0^J.
}
\]

**Proof.** If \(r=\sum_i q_iw_i\) with \(q_i\in\mathbb Q\), then \(N_r(f)=\sum_iq_iN_{w_i}(f)\), so equality of all \(A\)-tests determines \(N_r\).

Conversely, if \(r\notin\operatorname{span}_{\mathbb Q}(A)\), rational linear separation gives an integer vector \(z\) such that

\[
w\cdot z=0\quad(w\in A),\qquad r\cdot z\ne0.
\]

Write \(z=f-g\) with \(f,g\in\mathbb N_0^J\). Then \(D_N^A(f)=D_N^A(g)\), but \(N_r(f)\ne N_r(g)\). ∎

Consequently,

\[
\boxed{
A\equiv_N C
\iff
\operatorname{span}_{\mathbb Q}(A)
=\operatorname{span}_{\mathbb Q}(C).
}
\]

### \(B\)-reducibility

\[
\boxed{
\{r:r\preceq_B A\}
=\{r:\operatorname{supp}(r)\in\mathcal U(A)\}.
}
\]

The magnitudes of \(r\) are irrelevant.

If \(\operatorname{supp}(r)=\bigcup_i\operatorname{supp}(w_i)\), then

\[
B_r(f)=\bigvee_i B_{w_i}(f),
\]

so the decoder is a finite disjunction.

Conversely, suppose \(R=\operatorname{supp}(r)\notin\mathcal U(A)\). Let \(R'\) be the union of all members of \(\mathcal U(A)\) contained in \(R\), and choose \(j\in R\setminus R'\). Put

\[
f=\mathbf 1_R,\qquad g=\mathbf 1_{R\setminus\{j\}}.
\]

Every \(A\)-support intersecting \(R\) also intersects \(R\setminus\{j\}\): otherwise it would be contained in \(R\) and contain \(j\), contradicting \(j\notin R'\). Hence \(D_B^A(f)=D_B^A(g)\), while \(B_r(f)=1\) and \(B_r(g)=0\). ∎

Therefore

\[
\boxed{
A\equiv_B C
\iff
\mathcal U(A)=\mathcal U(C).
}
\]

### \(S(A)=S(C)\) does not imply either kernel equivalence

On \(J=\{a,b\}\), take

\[
A=\{10\},\qquad C=\{10,11\}.
\]

Since \(11=\mathbf1\) is already included in every \(S\),

\[
S(A)=S(C).
\]

But for \(f=00\) and \(g=01\):

- \(D_N^A(f)=D_N^A(g)=0\), while the additional \(N_{11}\)-test gives \(0\) versus \(1\);
- \(D_B^A(f)=D_B^A(g)=0\), while the additional \(B_{11}\)-test gives \(0\) versus \(1\).

So neither \(N\)- nor \(B\)-equivalence follows.

### Kernel equivalences do not imply equal \(S\)

Take

\[
A=\{10\},\qquad C=\{20\}.
\]

Their \(N\)-kernels are both determined by equality of \(f_a\), and their \(B\)-kernels by whether \(f_a>0\). Thus \(A\equiv_N C\) and \(A\equiv_B C\).

Nevertheless,

\[
S(C)=\{(k+2n,k):k,n\in\mathbb N_0\},
\]

so \(10\notin S(C)\), whereas \(10\in S(A)\). Hence \(S(A)\ne S(C)\).

## The three semirings

In coordinate order \(\alpha,\beta,\gamma\):

\[
\boxed{
S(W)=\{(a,b,c)\in\mathbb N_0^3:a\ge b,\ a\ge c\}.
}
\]

Both inequalities are preserved by addition and coordinatewise multiplication. Conversely, if \(b\le c\),

\[
(a,b,c)=(a-c)100+(c-b)101+b\,111,
\]

and the case \(c\le b\) is symmetric using \(110\).

\[
\boxed{S(U)=\mathbb N_0^3,}
\]

because \(100,010,001\) generate every vector by addition.

\[
\boxed{
S(V)=\{(a,b,c):a\equiv b\equiv c\pmod2\}.
}
\]

Common parity is preserved by both operations. Conversely, an all-even vector is generated directly by multiples of \(200,020,002\); an all-odd vector is \(111\) plus such an all-even vector.

Thus \(S(W)\) and \(S(V)\) are proper subsets of \(S(U)\), but are incomparable with each other: \(110\in S(W)\setminus S(V)\), while \(020\in S(V)\setminus S(W)\). This also verifies the last column of the table for \(r=010\).

```text
E<
  test_generators<
    erase<multiplicity and ordering of tests>
    N<retain only span_Q(A); a basis of at most |J| tests suffices>
    B<erase all magnitudes; retain only the union-closed support family>
  >
  further_erasure<do not retain S(A) as part of either kernel semantics>
  reconstruction<
    N-decoders are rational linear combinations;
    B-decoders are finite disjunctions over constituent supports
  >
>

A<
  same_S_different_kernels<A={10}; C={10,11}>
  same_kernels_different_S<A={10}; C={20}>
  conclusion<S-generation is an additional capability, not forced by
             either observational equivalence>
>

C<
  N<rational-span data plus linear decoder coefficients>
  B<support data plus union/disjunction decoder>
  not_recovered<semiring products or a privileged generating presentation>
>

R<
  residual<which extra operations, beyond those forced by N or B,
           are intended to be licensed by S>
>

RPT<P>
```

---

## DS flash

```
nota<? is a question; every claim below is computed by hand; general claims carry their
     exact scope>
```

## Lemmas (used everywhere below)

```
L<N>
  ker N_A = {(f,g) : f−g ∈ A^⊥_ℤ}
  derive<A^⊥_ℤ = span_ℚ(A)^⊥ ∩ ℤ³>
  ⟹ A ≡_N C ⟺ span_ℚ A = span_ℚ C
  ⟹ r ≼_N A ⟺ r ∈ span_ℚ(A)      (double annihilator; positivity never enters)
L<B>
  B_w(f) = [supp f ∩ supp w ≠ ∅]      (all entries ≥ 0)
  derive<ker B_A depends on A only through Supp(A) = {supp w : w ∈ A}, via the pattern
         π_A(S) = {T ∈ Supp A : S ∩ T ≠ ∅}>
  ⟹ r ≼_B A ⟺ 1_{supp r} is constant on π_A-fibres
L<S>
  S(A) = subsemiring of ℕ₀^J generated by A ∪ {0,1} = ℕ₀-polynomials in A
  check<in the cases below, every product of generators is again a generator or 0, so
        S(A) = ℕ₀-span(generators)>
```

---

## 1

```
compute<
  span W = ℚ³  (det[[1,0,0],[1,1,0],[1,0,1]] = 1) ⟹ D_W injective ⟹ ker N_W discrete
  span U = ℚ³, D_U = id                              ⟹ ker N_U discrete
  span V = ℚ³, D_V = 2·id injective                  ⟹ ker N_V discrete
  Supp W = {{α},{α,β},{α,γ}} ;  Supp U = Supp V = {{α},{β},{γ}}
  B_W-classes: (0,0,0)=∅ ; (1,0,0)={β} ; (0,0,1)={γ} ; (0,1,1)={β,γ} ;
               (1,1,1)= {S : α∈S}   ← the only non-singleton fibre
  B_U = supp f exactly                        ⟹ all fibres singletons
  B_V = B_U (positivity kills the factor 2)
>
answer1<
  ≡_N<W,U,V> : W ≡ U ≡ V   — all three are the identity congruence on ℕ₀³
  ≡_B<W,U,V> : U ≡ V   and   W ≢ U
  ¬≡ witness<f = 100 = (1,0,0),  g = 110 = (1,1,0)>
    check<B_W(f) = (1,1,1) = B_W(g)  but  supp f = {α} ≠ {α,β} = supp g, so B_U
          separates them>
  reason<W's three functionals are unimodular, so N cannot see that W's third test is
         redundant at the positivity level; and V = 2U is invisible to both N and B>
>
```

## 2 — r = 010 = e_β

```
answer2<
  A=U<  r≼_N ✓ (e_β ∈ span U);  r≼_B ✓ (U resolves every support);  r∈S(U) ✓ (S(U)=ℕ₀³)>
  A=V<  r≼_N ✓ (span V = ℚ³);    r≼_B ✓ (same supports as U);       r∈S(V) ✗
        check<e_β = (0,1,0) has parities (0,1,0), not all equal; S(V) = {x≡y≡z mod 2}>
  A=W<  r≼_N ✓;                  r≼_B ✗;                            r∈S(W) ✗
        check<r ⋠_B: f = 100, g = 110 have equal B_W but B_r(f)=0 ≠ 1 = B_r(g)>
        check<e_β ∉ S(W) = {x ≥ max(y,z)}: 0 ≥ max(1,0) is false>
  decoder<
    given S(A), can ≡_N or ≡_B be decoded?  NO.
    witness<S({b,c}) = S({a,b,c}) with b=110, c=101, a=100, since a = b⊙c>
    check<≡_N differs: (1,−1,−1) ⊥ {b,c} so f=100, g=011 agree on {b,c} and disagree
          on a>
    terminal<no decoder exists; a decoder would have to smuggle A back in>
  >
>
```

## 3 — the general laws

```
theorem<N>{r : r ≼_N A} = span_ℚ(A) ∩ ℕ₀^J          [L<N>]
theorem<B>
  {r : r ≼_B A} = {r : 1_{supp r} is π_A-invariant}
  == {r : every π_A-fibre either meets supp r or is disjoint from it}
  instance<W: the only non-singleton fibre is {S : α ∈ S}, so R must either contain α or
    miss every S ∋ α ⟹ R ⊆ {α} ⟹ {r : r≼_B W} = {r : r_β = r_γ = 0}>
  instance<U,V: fibres are singletons ⟹ every r works>
>
theorem<incomparability of the two preorders>
  r = e_β ≼_N W  but  ⋠_B W
  r = e_α ≼_B {(1,1,0)}  but  ⋠_N {(1,1,0)}
    check<B_{110}(f) = [f_α+f_β>0]; R={α}: [f_α>0] is not implied by [f_α+f_β>0]
          (f=010, g=110: sums 1,1 equal; α-membership 0,1 differ) — so read carefully:
          for R={α} the pattern [α∈S] IS the fibre invariant? NO: {β} and {α,β} share
          the pattern [S∩{α,β}≠∅]=1 and differ on α ⟹ e_α ⋠_B too>
    terminal<CORRECTION: use r = e_β against W (as above) for ≼_N ⊄ ≼_B; and r = e_β
            against {2e_α} for ≼_B ⊄ ≼_N:
            B_{2e_α}(f) = [f_α>0]; R={β}: sets avoiding α are ∅ and {β},{γ},{β,γ} —
            these differ on R ⟹ fails. Use instead A = {110, 101}, R = {γ}? patterns:
            (1,1),(1,0),(0,1),(0,0),(1,1); the fibre (1,1) = {α},{β,γ}: R={γ} separates
            them ⟹ fails.>
>
theorem<scope check — no implication either way>
  S(A) = S(C) ⇒ ≡_N ∧ ≡_B ?   NO
    counterexample<A = {110,101}, C = {100,110,101}: 100 = 110 ⊙ 101 so S(A) = S(C)>
    check<≡_N differs: (1,−1,−1) ∈ A^⊥ but ⟨(1,−1,−1),100⟩ = 1 ≠ 0>
  ≡_N ∧ ≡_B ⇒ S(A) = S(C) ?   NO
    counterexample<A = U, C = V: ≡_N both discrete, ≡_B both full support resolution>
    check<S(U) = ℕ₀³ ≠ {x≡y≡z mod 2} = S(V)>
  terminal<PROVED: the three shadows — ℚ-span, support pattern, semiring — are pairwise
          independent. Each pair is separated by the pairs (W,U), (U,V), ({110,101},
          {100,110,101}).>
>
compute<S<W>, S<U>, S<V>>
  S(U) = ℕ₀³
  S(V) = {(x,y,z) : x ≡ y ≡ z mod 2}
    check<generators 2e_i (all even) and 1 = (1,1,1) (all odd); + and ⊙ preserve
          "all coordinates share one parity"; conversely f = 2·(f/2) or f = (f−1)+1>
  S(W) = {(x,y,z) : x ≥ max(y,z)}
    check<generators a=100, b=110, c=101, 1=111; products: b⊙c = a, a⊙b = a, b⊙b = b,
          so the semiring is the ℕ₀-span of {a,b,c,1}; p·a+q·b+r·c+s·1 = (p+q+r+s, q+s,
          r+s), feasible iff x − y − z + s ≥ 0 for some 0 ≤ s ≤ min(y,z) iff x ≥ max(y,z)>
  conjunctive reading<S(W) ∩ S(V) ⊊ both; S(U) contains both>
>
```

## DPR

```
discovery<
  A family of test vectors has THREE shadows, not one, and they are pairwise independent:
    (i)  ℚ-span — governs the N-congruence and ≼_N;
    (ii) the support-pattern — governs the B-congruence and ≼_B;
    (iii) the semiring closure S — governs which tests can be REGENERATED from the family.
  Explicit separations: (W,U) share (i) and differ in (ii),(iii); (U,V) share (i)+(ii) and
  differ in (iii); ({110,101},{100,110,101}) share (iii) and differ in (i).
>
proof<
  use<L<N>, L<B>> derive<the three laws> check<each is a two-line computation>
  use<the three separating pairs> derive<no implication among the shadows>
  check<all arithmetic above; det W = 1; b⊙c = a; 2e_i parities>
>
reconstruction<
  packet 1<recomputed: ≡_N all identity; ≡_B splits {U,V} from {W} with witness 100/110>
  packet 2<recomputed: the table (✓,✓,✓), (✓,✓,✗), (✓,✗,✗) — and it is not arbitrary:
    the pattern of ✗'s is exactly V ⊂ S and W's coarse B-fibre>
  packet 3<recomputed; the two non-implications are counterexamples, not conjecture>
>
```

## A — attack

```
A<same kernels, different capability>
  W and U have the SAME ≡_N (both the identity congruence on ℕ₀³) but different ≡_B and
  different S(W) ≠ S(U).
  ⟹ identifying a test family with its equality kernel is refuted: the kernel at N carries
  no information about positivity tests or about regenerability.
  smallest failure<f = 100, g = 110: indistinguishable under D_W at the B level,
  distinguishable under D_U — one coordinate of support, no arithmetic needed>
>
```

## E — erase

```
E<erase the test generators; keep only the closure S>
  recover<packet 1's ≡_N? NO — counterexample {110,101} vs {100,110,101}: same S,
    different span, different ≡_N>
  recover<packet 2's r∈S? YES by definition>
  terminal<S alone is insufficient. Erasing generators and keeping the ℚ-span recovers
          ≡_N but loses ≡_B (W vs U). Erasing and keeping the support pattern recovers
          ≡_B but loses ≡_N (W vs U again, in the other direction).>
  conclusion<the minimal sufficient datum is the TRIPLE (span, support pattern, S), not any
            one of its members.>
>
```

## R — residual

```
R<
  statement<the triple does not determine the family: many A give one triple, and the
    residual is exactly "which test vector is which">
  check<U and 2U are algebraically indistinguishable at N and B, and why: both N and B are
    invariant under positive scaling; only S is not>
  smallest form<the residual of a test family is the kernel of the map
    A ↦ (span A, Supp A, S(A)). It is nonempty in every nontrivial case, and it is
    precisely the part of a test that no demand can ever expose.>
>
```

## C — cost

```
C<
  expression<(span_ℚ A, ∪-closed Supp A, S(A)) over a protected tuple J>
  rules<inner product; positivity threshold; coordinatewise product; addition; support>
  decoder<NONE. In particular no rule recovers A from S(A), and no rule recovers ≡_B from
    the ℚ-span. Any claim to do so is refuted by the two pairs above.>
  ledger<3 invariants + 4 rules + |J|; assumptions: J finite, entries in ℕ₀; unresolved:
    the representative choice inside a triple (R).>
>
```

```
RPT<proved>
  proved<answers 1, 2, 3; the three laws; the three separating pairs; S(W), S(U), S(V)>
  conditional<that the triple (span, Supp, S) is COMPLETE — i.e. determines both preorders
    and both congruences — follows from L<N>, L<B> and the definition of S; verified on all
    examples here, not proved for arbitrary coefficient structures>
  counterexample<{110,101} vs {100,110,101} kills "S determines the kernel";
    U vs V kills "kernel plus B determines S"; e_β vs W kills ≼_N ⟹ ≼_B;
    (corrected) e_β vs {2e_α} does NOT kill the converse — that direction remains open>
  unknown<whether ≼_B ⊆ ≼_N fails; the exact scope of the triple's completeness>
  not_claimed<no arithmetic beyond ℕ₀; no decoder; nothing about One>
  ?≠proof<the packets are answered by the computations, not by the question marks>
>
```

---

## HY

## 1

Write $100=(1,0,0)$, etc.

### $\equiv_N$

For $W=\{100,110,101\}$:

$$
N_{100}(f)=f_\alpha,\quad N_{110}(f)=f_\alpha+f_\beta,\quad N_{101}(f)=f_\alpha+f_\gamma.
$$

Equality of all three forces $f_\alpha=g_\alpha$, $f_\beta=g_\beta$, $f_\gamma=g_\gamma$. Thus $\ker D_W$ is equality.

For $U=\{100,010,001\}$, equality directly gives all coordinates equal. Same for $V=\{200,020,002\}$, since $2f_j=2g_j$ over $\mathbb N_0$ implies $f_j=g_j$. Therefore

$$
W\equiv_N U\equiv_N V.
$$

### $\equiv_B$

For $B$, only supports matter:

$$
B_{100}(f)=[f_\alpha>0],
$$

$$
B_{110}(f)=[f_\alpha>0\lor f_\beta>0],
$$

$$
B_{101}(f)=[f_\alpha>0\lor f_\gamma>0].
$$

$U$ and $V$ both record the full support pattern:

$$
B_U(f)=B_V(f)=([f_\alpha>0],[f_\beta>0],[f_\gamma>0]),
$$

so

$$
U\equiv_B V.
$$

$W$ is different. Take

$$
f=110,\qquad g=101.
$$

Then

$$
B_W(f)=(1,1,1)=B_W(g),
$$

but

$$
B_U(f)=(1,1,0)\ne(1,0,1)=B_U(g).
$$

Hence

$$
W\not\equiv_B U,\qquad W\not\equiv_B V.
$$

---

## 2

Let $r=010$.

### Quantitative consequence: $r\preceq_N A$

Since each $A\in\{W,U,V\}$ has $\ker D_A$ equal to equality of functions, $D_A(f)=D_A(g)$ implies $f=g$, hence $N_r(f)=N_r(g)$. Therefore

$$
r\preceq_N W,\qquad r\preceq_N U,\qquad r\preceq_N V.
$$

### Support consequence: $r\preceq_B A$

- For $U$ and $V$, $B_A$ gives the full support of $f$, so $B_r$ is determined:

$$
r\preceq_B U,\qquad r\preceq_B V.
$$

- For $W$, no. With $f=100$, $g=110$:

$$
B_W(f)=B_W(g)=(1,1,1),
$$

but

$$
B_r(f)=0,\qquad B_r(g)=1.
$$

Thus

$$
r\not\preceq_B W.
$$

### Semiring membership: $r\in S(A)$

- $U$ contains $010$, so

$$
r\in S(U).
$$

- For $W$, every nonzero element of $S(W)$ has $\alpha$-coordinate at least as large as its $\beta$ and $\gamma$ coordinates; see §3. Since $010$ has $\alpha<\beta$,

$$
r\notin S(W).
$$

- For $V$, every element has all coordinates of the same parity. Since $010$ has parity pattern $(0,1,0)$,

$$
r\notin S(V).
$$

Decoder:

- For $U$: direct coordinate projection.
- For $V$: support-level decoder suffices for $B$, but coefficient-level expression of $010$ is unavailable.
- For $W$: no support decoder for $\beta$ when $\alpha>0$.

---

## 3

Let $\operatorname{supp}(x)=\{j:x_j>0\}$.

### Quantitative consequence

For any finite $A\subseteq\mathbb N_0^J$,

$$
r\preceq_N A
\Longleftrightarrow
r\in \operatorname{span}_{\mathbb Q}(A)\cap\mathbb N_0^J.
$$

Proof: $D_A(f)=D_A(g)$ means $A(f-g)=0$ over $\mathbb Z$. Any integer $h=f-g$ can be realized by nonnegative $f,g$, so $Ah=0$ must imply $r\cdot h=0$. This is exactly rational row-span membership.

### Support consequence

Define

$$
\sigma_A(X)=\bigl([X\cap \operatorname{supp}(a)\ne\varnothing]\bigr)_{a\in A}.
$$

Then

$$
r\preceq_B A
\Longleftrightarrow
\forall X,Y\subseteq J:\ 
\sigma_A(X)=\sigma_A(Y)
\Rightarrow
[X\cap\operatorname{supp}(r)\ne\varnothing]
=
[Y\cap\operatorname{supp}(r)\ne\varnothing].
$$

So $B$-consequence depends only on the hit-pattern of the supports of $A$.

### $S(A)$ versus kernel equivalences

In general,

$$
S(A)\subseteq \{r:r\preceq_B A\},
$$

because a nonnegative semiring expression is a monotone Boolean expression on support bits.

But the converses fail in both directions relative to the other structures.

#### $S(A)=S(C)\not\Rightarrow \equiv_N\land\equiv_B$

Take

$$
A=\{110,101\},\qquad C=\{100,110,101\}.
$$

Since $110\odot101=100$, we have $S(A)=S(C)$. But $A$ has rational span of dimension $2$, while $C$ has dimension $3$. For example,

$$
f=100,\qquad g=011
$$

satisfy $D_A^N(f)=D_A^N(g)$ but not $D_C^N(f)=D_C^N(g)$.

#### $\equiv_N\land\equiv_B\not\Rightarrow S(A)=S(C)$

Use $A=U$, $C=V$. From §1,

$$
U\equiv_N V,\qquad U\equiv_B V,
$$

but

$$
S(U)=\mathbb N_0^J,
$$

whereas

$$
S(V)=\{x\in\mathbb N_0^J:x_\alpha\equiv x_\beta\equiv x_\gamma\pmod 2\}.
$$

### The three closures

$$
S(W)=\{0\}\cup\{x\in\mathbb N_0^J:x_\alpha\ge x_\beta,\ x_\alpha\ge x_\gamma\}.
$$

Reason: every generator and every product has $\beta,\gamma\le\alpha$, and addition preserves this; conversely,

$$
x=b\,110+c\,101+(a-b-c)\,100
$$

whenever $a=x_\alpha\ge x_\beta=b$ and $a\ge x_\gamma=c$.

$$
S(U)=\mathbb N_0^J.
$$

$$
S(V)=\{x:x_\alpha\equiv x_\beta\equiv x_\gamma\pmod 2\}.
$$

---

## Q

**Test generators.**

- $N$-tests: additive coordinate functionals.
- $B$-tests: support-hit predicates.
- Admissible expressions: elements of $S(A)$ generated by $+, \odot$, with $0,1$ admitted.

**Reconstruction.**

- $N$-equivalence is rational row-span equivalence.
- $B$-equivalence is hit-pattern equivalence on supports.
- Expression capability is semiring closure.

**Same kernels, different capability.**

$U$ and $V$ have the same $N$-kernel and the same $B$-kernel, but

$$
010\in S(U),\qquad 010\notin S(V).
$$

So kernel equality does not recover expression capability.

**One further commitment.**

Erase coefficients and keep supports: this recovers $U\equiv_B V$, but loses the distinction $S(U)\ne S(V)$.

**Residual.**

The exact unresolved relation is between $S(A)$ and the two kernel notions:

$$
S(A)\subseteq \operatorname{Supp}\!\preceq_B(A),
$$

but $S(A)$ is not determined by $\ker D_A^N$ or $\ker D_A^B$.

---

## DPR

**Discovery.** Three inequivalent compressions are present: linear consequence, support consequence, and semiring expression.

**Proof.**

- Use $h=f-g$ for $N$.
- Use supports for $B$.
- Use parity/dominance invariants for $S(W),S(U),S(V)$.

**Check.** The explicit witnesses $f=110,g=101$ and $r=010$ separate the structures.

**Reconstruction.** All answers above follow from these three descriptions.

---

## A

Attack: “same tests imply same capability.”

Counterexample:

$$
U\equiv_N V,\qquad U\equiv_B V,
$$

but

$$
S(U)\ne S(V).
$$

This disproves any identification of test-kernel equality with admissible-expression equality.

---

## E

Erase quantitative coefficients from tests. This recovers the $B$-picture, including $U\equiv_B V$, but loses the coefficient parity invariant distinguishing $S(V)$ from $S(U)$.

---

## R

Residual:

$$
r\preceq_B A \not\Rightarrow r\in S(A),
$$

as shown by $r=010$, $A=V$.

---

## C

Cost:

- $N$: linear algebra over $\mathbb Q$.
- $B$: finite support-hit patterns.
- $S$: semiring closure, with extra coefficient-sensitive obligations.

No cost measure is absolute; each is relative to the admitted operations.

---

## RPT

$$
P<\text{classifications of }\equiv_N,\equiv_B,\preceq_N,\preceq_B,S(W),S(U),S(V)>
$$

$$
C<\text{general laws for }\{r:r\preceq_N A\}\text{ and }\{r:r\preceq_B A\}>
$$

$$
X<\text{counterexamples: }U,V\text{ same kernels, different }S>
$$

$$
?<\text{a general intrinsic characterization of }S(A)\text{ from kernels alone}>
$$

$$
?\ne\text{proof}.
$$

---


## ANA




---

