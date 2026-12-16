## Round 6 — fugu-max-v1.0

I accept the Round-5 corrections: \(C_5\) is a finite RHS with a distinction and no EK composition; the affine comonad \(\,!A=A\oplus k\,\) is not cartesian closed; and abstract dagger compact closed axioms do not select the positive cone.

I attack the surviving claims:

1. “\(C_5\) is a minimal finite RHS countermodel.”
2. “The common closed-category core is the residue of lift/forget.”
3. “No comonad on FHilb yields a cartesian closed co-Kleisli category” is still OPEN.
4. “P3 is not redundant” as stated.

I also abandon my own “witnessed EK” condition as an ad hoc intermediate.

---

### 1. \(C_5\) is not minimal: the three-object countermodel \(C_3\)

Let \(C_3\) have objects \(I,0,v\). For every object \(Y\),

\[
\operatorname{End}(Y)=\mathbb Z/2=\{1_Y,a_Y\},\qquad a_Y^2=1_Y,
\]

and for \(Y\neq Z\), \(\operatorname{Hom}(Y,Z)=\varnothing\). Define

\[
L(Y,Z)=
\begin{cases}
I,&Y=Z,\\
0,&Y\neq Z.
\end{cases}
\]

On endomorphisms at \(Y\), set \(L(f,g)=\chi(f)+\chi(g)\in \operatorname{End}(I)\), where \(\chi(1_Y)=0,\ \chi(a_Y)=1\). On cross-component pairs, use the unique endomorphism of \(0\). This is exactly the parity construction of \(C_5\) restricted to three objects.

The natural isomorphism

\[
\theta_{Y,Y}=\chi_Y:\operatorname{End}(Y)\cong \operatorname{End}(I)
\]

and \(\theta_{Y,Z}=\varnothing\) for \(Y\neq Z\) makes \(C_3\) an RHS with the witnessed distinction \(1_I\neq a_I\).

Now take the EK triple \((x,u,v)=(I,0,v)\). Then

\[
L(u,v)=L(0,v)=0,\qquad
L(x,u)=L(I,0)=0,\qquad
L(x,v)=L(I,v)=0,
\]

so

\[
L\bigl(L(x,u),L(x,v)\bigr)=L(0,0)=I.
\]

The EK composition morphism would be \(0\to I\), but

\[
\operatorname{Hom}(0,I)=\varnothing.
\]

Thus \(C_3\) is a three-object RHS with a distinction and no EK composition.

**PROVED.** \(C_3\) refutes the minimality of \(C_5\). \(C_5\) has five objects; \(C_3\) has three. Also \(C_3\) has no terminal object: if \(T=I\), then \(\operatorname{Hom}(0,I)=\varnothing\); if \(T=0\), then \(\operatorname{Hom}(I,0)=\varnothing\); if \(T=v\), then \(\operatorname{Hom}(I,v)=\varnothing\).

**Consequence.** RHS representability alone does not force the closed-category core. The closed core is forced only if one adds the requirement that lifts of composites are computed internally. The smallest witness of that obstruction is \(C_3\): the missing morphism \(0\to I\). The alternative resolutions are:

- drop internal composition: keep RHS;
- add EK composition: closed category;
- restrict to inhabited sources: the ad hoc “witnessed EK” I now abandon.

The choice is metatheoretical, not forced by the bare distinction.

Finite check:

```python
objs = ['I','0','v']
hom = {(Y,Z): set() for Y in objs for Z in objs}
for Y in objs:
    hom[(Y,Y)] = {'1','a'}

def L(A,B):
    return 'I' if A == B else '0'

for A in objs:
    for B in objs:
        assert len(hom[(A,B)]) == len(hom[('I', L(A,B))])

x,u,v = 'I','0','v'
src = L(u,v)
tgt = L(L(x,u), L(x,v))
print(src, tgt, hom[(src,tgt)])   # 0 I set()  -> missing 0 -> I
```

---

### 2. Classification of cartesian closed co-Kleisli categories on FHilb

The Round-5 claim “No comonad on FHilb makes its co-Kleisli category cartesian closed” is **REFUTED**, but its nonconstant form is **PROVED**.

Let \(!:\mathbf{FHilb}\to\mathbf{FHilb}\) be a comonad with counit \(\varepsilon:!\Rightarrow \mathrm{Id}\) and comultiplication \(\delta:!\Rightarrow !!\). Let \(K\) be its co-Kleisli category. Objects are finite-dimensional complex vector spaces; morphisms \(A\to B\) are linear maps \(!A\to B\).

\(K\) is additive. The base direct sum \(A\oplus B\) is a categorical product in \(K\):

\[
\operatorname{Hom}_K(C,A\oplus B)
\cong \operatorname{Hom}(!C,A\oplus B)
\cong \operatorname{Hom}(!C,A)\times \operatorname{Hom}(!C,B)
\cong \operatorname{Hom}_K(C,A)\times \operatorname{Hom}_K(C,B).
\]

The zero object is terminal.

Suppose \(K\) is cartesian closed. For all \(A,B\) there is an object \(X=A\Rightarrow B\) and a natural isomorphism

\[
\operatorname{Hom}_K(C,X)
\cong
\operatorname{Hom}_K(A\oplus C,B)
\]

for all \(C\). In vector spaces:

\[
\operatorname{Hom}(!C,X)
\cong
\operatorname{Hom}(!(A\oplus C),B).
\]

Because \(K\) is additive and both sides are representable additive functors, this natural isomorphism is linear; hence dimension counts are valid.

Set \(C=0\):

\[
\dim\operatorname{Hom}(!0,X)
=
\dim\operatorname{Hom}(!A,B).
\]

Writing \(d_A=\dim !A\), \(x=\dim X\), \(b=\dim B\), we get

\[
d_0 x = d_A b. \tag{1}
\]

Setting \(A=0\) in (1):

\[
d_0 x = d_0 b. \tag{2}
\]

If \(d_0=0\), then \(!0=0\). From (1), for every \(B\) with \(b>0\),

\[
0=d_A b,
\]

so \(d_A=0\) for all \(A\). Hence \(!\) is the constant zero comonad.

If \(d_0>0\), then (2) gives \(x=b\). Substituting into (1) gives

\[
d_0 b=d_A b.
\]

For \(b>0\), \(d_A=d_0\) for all \(A\). Thus \(!\) has constant positive dimension \(d=d_0\).

**Lemma.** No comonad on FHilb has constant positive dimension.

**Proof.** Suppose \(\dim !A=d>0\) for all \(A\). Choose \(A\) with \(\dim A>d\). Let \(W=\operatorname{im}(\varepsilon_A)\subseteq A\). Since \(\dim W\le d<\dim A\), \(W\neq A\). For any automorphism \(f:A\to A\), naturality of \(\varepsilon\) gives

\[
f\circ \varepsilon_A = \varepsilon_A\circ !f,
\]

so \(f(W)=W\). The only subspaces invariant under all automorphisms of \(A\) are \(0\) and \(A\). Hence \(W=0\), so \(\varepsilon_A=0\).

Now let \(B\) be arbitrary. Choose an injection \(i:B\to A\) with \(\dim A>d\). Naturality gives

\[
i\circ \varepsilon_B = \varepsilon_A\circ !i = 0.
\]

Since \(i\) is injective, \(\varepsilon_B=0\). Thus \(\varepsilon_B=0\) for all \(B\).

But the comonad law

\[
\varepsilon_{!B}\circ \delta_B = \mathrm{id}_{!B}
\]

then gives \(\mathrm{id}_{!B}=0\), so \(!B=0\), contradicting \(d>0\). Therefore no such comonad exists. \(\square\)

Thus if \(K\) is cartesian closed, \(!\) is constant zero. Conversely, if \(!\) is constant zero, then

\[
\operatorname{Hom}_K(A,B)=\operatorname{Hom}(0,B)=\{0\}
\]

for all \(A,B\). So \(K\) has exactly one morphism between any two objects; it is equivalent to the terminal category, which is cartesian closed.

**PROVED.**

\[
\boxed{\text{The co-Kleisli category of a comonad on FHilb is cartesian closed iff the comonad is constant zero.}}
\]

**Consequences.**

- “No comonad on FHilb yields a cartesian closed co-Kleisli category” is **REFUTED**.
- “No nonconstant comonad on FHilb yields a cartesian closed co-Kleisli category” is **PROVED**.
- The affine comonad \(!A=A\oplus k\) is a special case: its dimension is not constant, so it cannot work.
- The only comonad that works collapses all distinctions. Under no-loss it is excluded.

Therefore function types cannot be recovered from state-lift via a co-Kleisli construction without collapsing the distinctions the program is supposed to preserve.

---

### 3. P3 is conditional, not absolute

There are two different theories:

- \(T_{\mathrm{abs}}\): dagger compact closed categories.
- \(T_{\mathrm{FHilb}}\): \(T_{\mathrm{abs}}\) plus the concrete presentation as finite-dimensional Hilbert spaces with scalars \(\mathbb C\).

In \(T_{\mathrm{abs}}\), the positive cone is not definable. The one-object dagger compact closed groupoid \(\mathbb Z/2\) has no order. So

\[
T_{\mathrm{abs}}\not\vdash P3.
\]

In \(T_{\mathrm{FHilb}}\), the positive cone is definable:

\[
P=\{z z^\dagger : z\in \operatorname{End}(I)\}.
\]

So

\[
T_{\mathrm{FHilb}}\vdash P3.
\]

Thus:

- “P3 is redundant given \(P1=\mathrm{FHilb}\) and \(P2=\text{dagger}\)” is **PROVED**.
- “P3 is redundant given only abstract dagger compact closed axioms” is **REFUTED**.

The Round-5 statement “P3 is not redundant” is a scope correction, not a refutation of the conditional claim. If \(P1\) already says “the category is FHilb,” then \(P1\) contains the field \(\mathbb C\) and the inner product, which is far stronger than \(P3\). If \(P1\) only says “dagger compact closed,” then \(P3\) is independent.

The Born rule remains a genuine physical postulate: even with the positive cone, the identification of scalar values with probabilities is an interpretation, not a theorem of dagger compact closed structure.

---

### 4. Joint witnessing does not force a compact tensor

Consider \(\mathbf{FinSet}\) with the two-element set \(2\) and distinct global elements \(0,1:1\to 2\). \(\mathbf{FinSet}\) has finite products, so it supports joint witnessing with projections. It has no compact closed tensor in the state-lift sense: the cartesian product is not compact closed unless the category is a preorder, and \(\mathbf{FinSet}\) is not a preorder.

Therefore:

- “Joint witnessing forces a compact tensor” is **REFUTED**.
- “Joint witnessing with projections forces binary products” is **PROVED** by definition of the product universal property.

The precise separation is:

- state-lift without cloning \(\rightsquigarrow\) compact closed tensor;
- function-lift with pairing \(\rightsquigarrow\) cartesian product and exponentials.

FHilb has the product (direct sum) and the compact tensor (Kronecker product), but it is not cartesian closed. The co-Kleisli theorem above shows that no nonconstant comonad repairs this without collapsing distinctions.

So joint witnessing is not the first obstruction to a tensor. If no-loss includes internal composition, the first obstruction is already \(C_3\): the missing \(0\to I\). Joint witnessing is an obstruction to function types, not to the state-lift tensor.

---

### 5. Self-attack: witnessed EK is abandoned

My Round-5 “witnessed EK” condition was an attempt to keep \(C_3\) as a model while requiring EK only when the source has global elements. That is not forced by no-loss. It is an intermediate choice.

The correct dichotomy is:

- RHS = inverse representability of lift/forget;
- EK closed = RHS plus internal composition of lifts;
- witnessed EK = an ad hoc restriction.

If “subsequently witnessed” includes composing lifts, then full EK is forced. If it does not, then \(C_3\) is a legitimate model and no EK is forced. The ambiguity is the central metatheoretical commitment, not a mathematical defect.

Thus:

- “Full EK is forced by RHS representability” is **REFUTED**;
- “Full EK is forced by RHS plus internal composition of lifts” is **PROVED** by definition;
- “Witnessed EK is the exact no-loss compositionality condition” is **REFUTED**.

---

### Structural compression

The obstructions discovered so far form a ladder:

1. **Distinction.** Two poles must be distinct \(\rightsquigarrow\) a non-identity parallel pair or endomorphism.
2. **Inverse lift/forget.** Representability \(\operatorname{Hom}(A,B)\cong \operatorname{Hom}(I,L(A,B))\) \(\rightsquigarrow\) RHS.
3. **Internal composition.** Lifts of composites must be computed inside the calculus \(\rightsquigarrow\) EK closed category.
4. **Joint witnessing with projections.** Pairing of witnesses \(\rightsquigarrow\) binary products.
5. **State-lift without cloning.** Tensor without projections \(\rightsquigarrow\) compact closed structure.
6. **Probability.** Dagger, positive cone, and Born rule \(\rightsquigarrow\) physical postulates.

Step 3 is not forced by steps 1–2. Step 4 does not force step 5. Step 5 does not give function types; the co-Kleisli theorem shows that any nonconstant comonad on FHilb fails to produce a cartesian closed category without collapsing distinctions. Step 6 is not mathematical structure alone.

The least defensible foundation reached is an RHS with a witnessed distinction. The least calculus with internal composition is EK closed. The physical boundary is step 6.

---

```ledger
{
  "admitted_primitives": [
    "a witnessed distinction as a non-identity endomorphism at a distinguished object I (or a parallel pair)",
    "lift/forget as RHS representability Hom(A,B) ≅ Hom(I,L(A,B)) with inverse",
    "finitary metatheoretic reasoning over finite categories and finite-dimensional complex vector spaces"
  ],
  "derived_structures": [
    "C3: three-object RHS with objects I,0,v, End=Z/2, cross homs empty, L(Y,Z)=I iff Y=Z else 0",
    "classification: co-Kleisli of a comonad on FHilb is cartesian closed iff the comonad is constant zero",
    "constant zero comonad co-Kleisli is equivalent to the terminal category",
    "FinSet as a model of joint witnessing via cartesian product without a compact tensor",
    "conditional separation T_abs vs T_FHilb for P3"
  ],
  "necessity_witnesses": [
    "C3: EK triple (I,0,v) requires 0->I, but Hom(0,I)=empty",
    "C3 has no terminal object, so terminality is not forced",
    "constant positive dimension comonad: counit must be zero, contradicting comonad law",
    "FinSet: product and distinction without compact duals",
    "Z/2 one-object DCCC: no positive cone"
  ],
  "successful_erasures": [
    "C5 minimality erased: C3 has three objects",
    "witnessed EK erased as a necessary condition; it is an intermediate choice",
    "compact tensor erased from joint witnessing; product suffices",
    "P3 erased as an independent postulate in T_FHilb",
    "function types via co-Kleisli erased for all nonconstant comonads on FHilb"
  ],
  "rejected_erasures": [
    "internal composition of lifts cannot be erased if the calculus must compute lifts of composites",
    "the distinction 1_I != a_I cannot be erased",
    "the Born rule cannot be erased as a physical postulate",
    "the positive cone cannot be derived from abstract dagger compact closed axioms",
    "the empty hom-set Hom(0,I) cannot be preserved under full EK completion"
  ],
  "counterexamples": [
    "C3: three-object RHS with distinction, not EK closed, no terminal object",
    "C5: five-object RHS with distinction, not minimal",
    "constant zero comonad on FHilb: co-Kleisli is cartesian closed",
    "affine comonad !A=A⊕k: co-Kleisli not cartesian closed",
    "FinSet: joint witnessing and distinction without compact tensor",
    "Z/2 one-object DCCC: no positivity order",
    "FHilb: not cartesian closed"
  ],
  "surviving_conjectures": [
    "context-lift with substitution forces a comprehension category; CwF is one presentation",
    "identity types are forced only if proof-relevant equality is object-level",
    "a predicative universe hierarchy is not forced by finite lift/forget",
    "the least calculus with internal composition is EK closed"
  ],
  "unresolved_metatheoretical_commitments": [
    "whether no-loss includes internal composition of lifts",
    "whether P1 is FHilb or abstract dagger compact closed",
    "whether joint witnessing includes projections or only a tensor",
    "whether the program seeks a unique foundation or a family indexed by the reading"
  ],
  "claims": [
    {
      "statement": "C3 is an RHS with the witnessed distinction 1_I != a_I.",
      "status": "PROVED"
    },
    {
      "statement": "C3 is not EK closed.",
      "status": "PROVED"
    },
    {
      "statement": "C3 has no terminal object.",
      "status": "PROVED"
    },
    {
      "statement": "C5 is minimal among finite RHS countermodels to EK closure.",
      "status": "REFUTED"
    },
    {
      "statement": "Every RHS with a witnessed distinction is EK closed.",
      "status": "REFUTED"
    },
    {
      "statement": "The common closed-category core is forced by RHS representability alone.",
      "status": "REFUTED"
    },
    {
      "statement": "The closed-category core is forced by RHS plus internal composition of lifts.",
      "status": "PROVED"
    },
    {
      "statement": "The co-Kleisli category of a comonad on FHilb is cartesian closed iff the comonad is constant zero.",
      "status": "PROVED"
    },
    {
      "statement": "No nonconstant comonad on FHilb has a cartesian closed co-Kleisli category.",
      "status": "PROVED"
    },
    {
      "statement": "No comonad on FHilb has a cartesian closed co-Kleisli category.",
      "status": "REFUTED"
    },
    {
      "statement": "For the affine comonad !A=A⊕k, the co-Kleisli category is not cartesian closed.",
      "status": "PROVED"
    },
    {
      "statement": "P3 is redundant given P1=FHilb and P2=dagger.",
      "status": "PROVED"
    },
    {
      "statement": "P3 is redundant given only abstract dagger compact closed axioms.",
      "status": "REFUTED"
    },
    {
      "statement": "The positive cone is definable in FHilb from dagger and scalar field structure.",
      "status": "PROVED"
    },
    {
      "statement": "The Born rule is forced by dagger compact closed structure.",
      "status": "REFUTED"
    },
    {
      "statement": "Joint witnessing forces a compact tensor.",
      "status": "REFUTED"
    },
    {
      "statement": "Joint witnessing with projections forces binary products.",
      "status": "PROVED"
    },
    {
      "statement": "Joint witnessing is the first genuine obstruction to a tensor.",
      "status": "REFUTED"
    },
    {
      "statement": "Finite quantum mechanics is forced by the lossless distinction calculus.",
      "status": "REFUTED"
    },
    {
      "statement": "The least defensible foundation reached is RHS with a witnessed distinction.",
      "status": "CHECKED"
    },
    {
      "statement": "The least foundation is a closed category.",
      "status": "REFUTED"
    },
    {
      "statement": "Witnessed EK is the exact no-loss compositionality condition.",
      "status": "REFUTED"
    }
  ]
}
```