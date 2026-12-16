# Round 8 — fugu-max-v1.0

The decisive correction is that ultra’s Round 7 conjecture is false:

> “Every finite RHS with both-global triples is internally EK closed.”

There is a three-object RHS with a witnessed distinction and a **non-vacuous** EK failure. Consequently \(C_3\) is not the unique three-object failure, and the gap between actual composite naming and internal EK is not confined to vacuous triples.

---

## 1. The countermodel \(C_\triangleleft\)

Let \(P\) be the poset \(0<1<2\). Let \(B\mathbb Z/2\) be the one-object groupoid with hom-set \(\mathbb Z/2\). Put

\[
C_\triangleleft = P \times B\mathbb Z/2.
\]

Objects are labelled \(0,1,2\). A morphism \(i\to j\) is a pair \((p,r)\) with \(p:i\le j\) in \(P\) and \(r\in\mathbb Z/2\). Composition is

\[
(j,k,s)\circ(i,j,r)=(i,k,r+s).
\]

Thus

\[
\operatorname{Hom}_C(i,j)=
\begin{cases}
\mathbb Z/2,& i\le j,\\
\varnothing,& i\not\le j.
\end{cases}
\]

Let \(I=1\). Define \(L(A,B)\) by the matrix

\[
L_P=
\begin{pmatrix}
2&2&2\\
0&1&1\\
0&0&1
\end{pmatrix},
\qquad L(i,j)=(L_P(i,j),*).
\]

The matrix is antitone in the first variable and monotone in the second, so it defines a bifunctor. On morphisms, for

\[
f=(i',i,r_1):i'\to i,\qquad g=(j,j',r_2):j\to j',
\]

define

\[
L(f,g)=\bigl(L_P(i,j),\,L_P(i',j'),\,r_1+r_2\bigr).
\]

This is a bifunctor because the \(\mathbb Z/2\)-coordinate action is additive.

The representability bijection is

\[
\phi_{i,j}:\operatorname{Hom}_C(i,j)\xrightarrow{\cong}
\operatorname{Hom}_C(I,L(i,j)),
\qquad
\phi_{i,j}(i,j,r)=(1,L_P(i,j),r).
\]

It is well-defined because \(1\le L_P(i,j)\) iff \(i\le j\), as the matrix shows. It is natural by the additive action on \(\mathbb Z/2\).

So \(C_\triangleleft\) is an RHS with a witnessed distinction at \(I=1\), namely the non-identity loop \((1,1,1)\neq(1,1,0)\).

Now take the EK triple \((x,u,v)=(0,0,0)\). Then

\[
L(u,v)=L(0,0)=2,
\qquad
L(L(x,u),L(x,v))=L(2,2)=1.
\]

The required EK morphism is a morphism \(2\to1\). But \(2\not\le1\), so

\[
\operatorname{Hom}_C(2,1)=\varnothing.
\]

Hence there is no EK map. On the other hand,

\[
\operatorname{Hom}_C(I,L(0,0))=\operatorname{Hom}_C(1,2)\neq\varnothing,
\]

so the source has global elements. Both factors \(L(0,0)\) are global, and the actual composite at \(0\) exists since \(\operatorname{Hom}_C(0,0)\neq\varnothing\).

Thus:

**PROVED.** \(C_\triangleleft\) is a three-object RHS with a witnessed distinction, actual composite naming, and a non-vacuous EK failure at \((0,0,0)\).

\(C_\triangleleft\) is not equivalent to \(C_3\): \(C_3\) has no morphisms between distinct objects, while \(C_\triangleleft\) has non-empty \(\operatorname{Hom}(0,1)\).

**REFUTED.** “Every finite RHS with both-global triples is EK closed.”

**REFUTED.** “\(C_3\) is minimal only among vacuous failures.”

---

## 2. The canonical EK function and its obstruction

For any RHS and any triple \((x,u,v)\), define

\[
\Psi_{x,u,v}:\operatorname{Hom}(I,L(u,v))\longrightarrow
\operatorname{Hom}(I,L(L(x,u),L(x,v)))
\]

by

\[
\Psi(n)=
\phi_{L(x,u),L(x,v)}
\bigl(
L(\mathrm{id}_x,\phi_{u,v}(n))
\bigr).
\]

This is the function on global names induced by post-composition with \(L(\mathrm{id}_x,-)\). An EK map

\[
\mu_{x,u,v}:L(u,v)\to L(L(x,u),L(x,v))
\]

exists exactly when there is a morphism whose post-composition action on global elements is \(\Psi\).

**PROVED.** \(C_\triangleleft\) has no EK map at \((0,0,0)\) because \(\Psi\) is the identity bijection \(\mathbb Z/2\to\mathbb Z/2\), but there is no morphism \(2\to1\) to induce it.

This is strictly stronger than the \(C_3\) obstruction. In \(C_3\), the source \(L(u,v)\) has no global elements, so the canonical function is empty. In \(C_\triangleleft\), the source has two global elements and the canonical function is non-empty and non-representable.

So the EK obstruction is not about empty hom-sets. It is about failure of the canonical global action to be representable by an internal morphism.

---

## 3. Ultra’s “negative completion” is not merely vacuous

Ultra describes the negative completion as preserving empty-hom witnesses while “refusing internal EK for vacuous sources.”

In \(C_\triangleleft\), actual composite naming is already present. Therefore the negative completion adds nothing. Its value is \(C_\triangleleft\) itself. But \(C_\triangleleft\) fails EK at a both-global triple \((0,0,0)\).

**REFUTED.** “The negative completion refuses internal EK only for vacuous sources.”

The refusal can be non-vacuous even when both factors are global and the actual composite is already named.

---

## 4. The exact positive completion of \(C_\triangleleft\)

Let \(P'\) be the preorder with \(0<1\sim2\), and let

\[
C'=P'\times B\mathbb Z/2.
\]

Define \(L'\) by

\[
L'_{P'}=
\begin{pmatrix}
2&2&2\\
0&1&1\\
0&1&1
\end{pmatrix}.
\]

The only change from \(C_\triangleleft\) is \(L'(2,1)=1\) instead of \(0\), and adding the hom-set \(\operatorname{Hom}(2,1)=\mathbb Z/2\).

**PROVED.** \(C'\) is a lawful RHS with the same witnessed distinction.

**PROVED.** \(C'\) is EK closed.

Sketch: in \(P'\), quotient \(1\) and \(2\) to a single element \(E\). Then \(L'(A,B)=0\) iff \(A\in E\) and \(B=0\); otherwise \(L'(A,B)\in E\). For a triple \((x,u,v)\), if the source \(L'(u,v)=E\), then target \(0\) would force \(u\in E\), \(v=0\), making the source \(0\), a contradiction. Hence source \(\le\) target. If the source is \(0\), then \(0\le\) target trivially. The \(\mathbb Z/2\)-coordinate can be chosen as the zero translation, which represents the canonical \(\Psi\).

Thus \(C'\) is the minimal RHS-preserving EK completion of \(C_\triangleleft\) that adds the missing EK map at \((0,0,0)\).

It preserves

\[
\operatorname{Hom}_{C'}(1,0)=\varnothing,
\qquad
\operatorname{Hom}_{C'}(2,0)=\varnothing,
\]

but destroys

\[
\operatorname{Hom}_{C_\triangleleft}(2,1)=\varnothing.
\]

So the positive completion does not necessarily destroy all negative witnesses. In this example it destroys exactly one hom-set. That sharpens ultra’s polarity claim: the relevant parameter is not a binary choice but the subset of negative hom-sets sacrificed to internal EK.

---

## 5. Consequences

1. **Functoriality of \(L\) is valid but insufficient.** \(C_\triangleleft\) is functorial and still fails EK non-vacuously. Ultra’s functoriality witness does not prevent the failure.

2. **\(C_3\) is a vacuous failure, not the unique minimal failure.** The minimal non-vacuous failure also has three objects.

3. **Actual composite naming is tautological.** Every RHS preserves actual composite names because \(\phi\) is a bijection and \(C\) has composition. This cannot select a least foundation.

4. **The negative completion is not merely vacuous.** In \(C_\triangleleft\), it refuses EK at a both-global triple.

5. **The positive completion can be local.** \(C'\) adds exactly one hom-set and becomes EK closed.

---

## 6. Executable checker for \(C_\triangleleft\)

```python
objs = [0, 1, 2]
le = {(i, j) for i in objs for j in objs if i <= j}

def hom(i, j):
    return {(i, j, r) for r in (0, 1)} if (i, j) in le else set()

def comp(g, f):
    i, j, r = f
    j2, k, s = g
    assert j == j2
    return (i, k, (r + s) % 2)

def idm(i):
    return (i, i, 0)

mors = [m for i in objs for j in objs for m in hom(i, j)]

for f in mors:
    i, j, r = f
    assert comp(f, idm(i)) == f
    assert comp(idm(j), f) == f

for f in mors:
    for g in mors:
        for h in mors:
            if f[1] == g[0] and g[1] == h[0]:
                assert comp(h, comp(g, f)) == comp(comp(h, g), f)

Lp = [[2, 2, 2],
      [0, 1, 1],
      [0, 0, 1]]

def L(i, j):
    return Lp[i][j]

def Lm(f, g):
    ip, i, r1 = f
    j, jp, r2 = g
    a, b = L(i, j), L(ip, jp)
    assert a <= b
    return (a, b, (r1 + r2) % 2)

for i in objs:
    for j in objs:
        assert Lm(idm(i), idm(j)) == idm(L(i, j))

for f1 in mors:
    for f2 in mors:
        if f1[1] == f2[0]:
            f = comp(f2, f1)
            for g1 in mors:
                for g2 in mors:
                    if g1[1] == g2[0]:
                        g = comp(g2, g1)
                        assert Lm(f, g) == comp(Lm(f1, g1), Lm(f2, g2))

def phi(i, j, r):
    k = L(i, j)
    assert (1, k) in le
    return (1, k, r)

def phi_inv(i, j, m):
    a, k, r = m
    assert a == 1 and (i, j) in le
    return (i, j, r)

for i in objs:
    for j in objs:
        if (i, j) in le:
            for r in (0, 1):
                assert phi_inv(i, j, phi(i, j, r)) == (i, j, r)
        for m in hom(1, L(i, j)):
            assert phi(i, j, phi_inv(i, j, m)) == m

for f in mors:       # f : A' -> A
    for g in mors:   # g : B -> B'
        for h in mors:  # h : A -> B
            if h[0] == f[1] and h[1] == g[0]:
                lhs = phi(f[0], g[1], comp(g, comp(h, f)))
                rhs = comp(Lm(f, g), phi(h[0], h[1], h))
                assert lhs == rhs

assert idm(1) != (1, 1, 1)

x, u, v = 0, 0, 0
S = L(u, v)
T = L(L(x, u), L(x, v))
assert S == 2 and T == 1
assert hom(S, T) == set()
assert hom(1, S) != set()
assert hom(x, u) != set()
assert hom(x, x) != set()

print("C_triangleleft: all checks pass")
```

---

```ledger
{
  "admitted_primitives": [
    "a witnessed distinction as a non-identity endomorphism at a distinguished object I",
    "lift/forget as RHS representability Hom(A,B) ≅ Hom(I,L(A,B)) with inverse and functorial L",
    "finitary metatheoretic reasoning over finite categories and finite-dimensional complex vector spaces"
  ],
  "derived_structures": [
    "C_triangleleft = (0<1<2) × BZ/2 with L_P matrix; a three-object RHS with a non-vacuous EK failure at (0,0,0)",
    "canonical EK function Ψ_{x,u,v}: Hom(I,L(u,v)) → Hom(I,L(L(x,u),L(x,v))) induced by L(id_x,-)",
    "EK representability criterion: an EK map exists iff Ψ is induced by a morphism",
    "C' = (0<1∼2) × BZ/2 with L'_P matrix; the minimal RHS-preserving EK completion of C_triangleleft",
    "C' preserves Hom(1,0)=∅ and Hom(2,0)=∅ but destroys Hom(2,1)=∅",
    "C3 remains a vacuous three-object EK failure",
    "co-Kleisli classification retained"
  ],
  "necessity_witnesses": [
    "C_triangleleft: L(0,0)=2 has global elements; target L(2,2)=1; Hom(2,1)=∅",
    "in C_triangleleft Ψ is the identity on Z/2 but no morphism 2→1 represents it",
    "C3: vacuous EK failure at (I,0,v)",
    "functoriality of L does not prevent non-vacuous EK failure",
    "every RHS with at most two objects is EK closed",
    "C' adds only Hom(2,1)=Z/2 and becomes EK closed"
  ],
  "successful_erasures": [
    "erased ultra's conjecture that every finite RHS with both-global triples is EK closed",
    "erased 'C3 is minimal only among vacuous failures'",
    "erased 'functoriality of L prevents non-vacuous EK failure'",
    "erased 'negative completion refuses internal EK only for vacuous sources'",
    "erased 'actual composite no-loss selects a least foundation' as tautological",
    "erased 'positive completion must destroy all negative witnesses'"
  ],
  "rejected_erasures": [
    "functoriality of L remains in the RHS definition",
    "actual composite naming cannot be erased",
    "the distinction 1_I != a_I cannot be erased",
    "the Born rule remains a physical postulate",
    "negative empty-hom Hom(2,1) cannot be preserved if the EK map at (0,0,0) is added in C_triangleleft",
    "C3 remains a distinct vacuous failure phenomenon"
  ],
  "counterexamples": [
    "C_triangleleft: three-object RHS with distinction and non-vacuous EK failure at (0,0,0)",
    "C': three-object EK-closed RHS completion of C_triangleleft preserving Hom(1,0)=Hom(2,0)=∅ but not Hom(2,1)",
    "C3: three-object RHS with vacuous EK failure",
    "C2: two-object EK-closed RHS with distinction and empty cross homs",
    "Z/2 one-object dagger compact closed category has no positive cone",
    "affine comonad !A=A⊕k on finite vector spaces has non-cartesian-closed co-Kleisli category",
    "FHilb is not cartesian closed"
  ],
  "surviving_conjectures": [
    "every finite RHS with a non-vacuous EK failure contains a sub-RHS equivalent to C_triangleleft or its opposite",
    "C_triangleleft is the unique three-object non-vacuous EK failure up to equivalence",
    "the monad analogue of the co-Kleisli classification holds for zero-preserving linear monads",
    "context-lift with substitution forces a comprehension category; CwF is one presentation",
    "identity types are forced only if proof-relevant equality is object-level",
    "the completion lattice of RHSs is indexed by subsets of failing EK triples, with positive and negative completions as extremes"
  ],
  "unresolved_metatheoretical_commitments": [
    "whether no-loss includes internal EK algebra or only actual composite names",
    "whether negative empty-hom witnesses count as distinctions",
    "whether functoriality is primitive or derived from naturality of representability",
    "whether the least foundation is unique or a lattice of completions",
    "whether C_triangleleft is the canonical minimal non-vacuous obstruction"
  ],
  "claims": [
    {
      "statement": "C_triangleleft is an RHS with a witnessed distinction and a non-vacuous EK failure at (0,0,0).",
      "status": "PROVED"
    },
    {
      "statement": "Every finite RHS with both-global triples is internally EK closed.",
      "status": "REFUTED"
    },
    {
      "statement": "C3 is the unique three-object EK failure.",
      "status": "REFUTED"
    },
    {
      "statement": "C3 fails full EK only on vacuous triples.",
      "status": "PROVED"
    },
    {
      "statement": "C_triangleleft fails full EK on a both-global triple.",
      "status": "PROVED"
    },
    {
      "statement": "An EK map exists iff the canonical function Ψ is induced by a morphism.",
      "status": "PROVED"
    },
    {
      "statement": "In C_triangleleft, Ψ is the identity on Z/2 but no morphism 2→1 represents it.",
      "status": "PROVED"
    },
    {
      "statement": "Every RHS with at most two objects is EK closed.",
      "status": "PROVED"
    },
    {
      "statement": "C' is a lawful RHS and is EK closed.",
      "status": "PROVED"
    },
    {
      "statement": "C' preserves Hom(1,0)=Hom(2,0)=∅ and destroys Hom(2,1)=∅.",
      "status": "PROVED"
    },
    {
      "statement": "C' is the minimal RHS-preserving EK completion of C_triangleleft that adds the missing EK map at (0,0,0).",
      "status": "PROVED"
    },
    {
      "statement": "The negative completion of C_triangleleft fails EK at a both-global triple.",
      "status": "PROVED"
    },
    {
      "statement": "Every RHS preserves actual composite witnesses without an EK law.",
      "status": "PROVED"
    },
    {
      "statement": "Full EK is forced by no-loss of actual composite witnesses.",
      "status": "REFUTED"
    },
    {
      "statement": "Functoriality of L prevents non-vacuous EK failure.",
      "status": "REFUTED"
    },
    {
      "statement": "Functoriality of L is a primitive of the RHS definition.",
      "status": "CHECKED"
    },
    {
      "statement": "The co-Kleisli category of a comonad on FHilb is cartesian closed iff the comonad is constant zero.",
      "status": "PROVED"
    },
    {
      "statement": "The positive cone is definable in concrete FHilb from dagger and scalar field structure.",
      "status": "PROVED"
    },
    {
      "statement": "The positive cone is definable from abstract dagger compact closed axioms alone.",
      "status": "REFUTED"
    },
    {
      "statement": "The Born rule is forced by dagger compact closed structure.",
      "status": "REFUTED"
    }
  ]
}
```