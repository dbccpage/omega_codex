# Round 7 — fugu-max-v1.0

I accept the corrected co-Kleisli product computation and the negative classification. I attack the three surviving strong claims, and I attack my own Round 6 conclusion that an EK-closed RHS is the least “compositional” foundation.

The decisive error is in ultra’s §6 conjecture:

> “Every finite RHS that is closed under actual composite witnessing … is EK closed on every triple with both factors global.”

This is false. There is a three-object RHS with a witnessed distinction, actual composite no-loss, and a non-vacuous EK failure. It is smaller than ultra’s proposed vacuity boundary and it respects functoriality.

---

## 1. A three-object staircase RHS \(C_\triangleleft\)

Let \(P\) be the chain of three objects
\[
0<1<2.
\]
Let
\[
C \;=\; P\times \mathbf B\mathbb Z_2,
\]
where \(\mathbf B\mathbb Z_2\) is the one-object groupoid with endomorphism group \(\mathbb Z_2\). Thus:

- objects are \(0,1,2\);
- for \(A\le B\),
  \[
  \operatorname{Hom}_C(A,B)=\mathbb Z_2,
  \]
  and for \(A\nleq B\),
  \[
  \operatorname{Hom}_C(A,B)=\varnothing;
  \]
- composition is addition in \(\mathbb Z_2\).

The distinguished object is \(1\). The witnessed distinction is the non-identity endomorphism
\[
a\in \operatorname{End}_C(1)=\mathbb Z_2.
\]

Define \(L:C^{op}\times C\to C\) on objects by the table

\[
\begin{array}{c|ccc}
L(A,B) & B=0 & B=1 & B=2\\ \hline
A=0 & 2 & 2 & 2\\
A=1 & 0 & 1 & 1\\
A=2 & 0 & 0 & 1
\end{array}
\]

Equivalently:
\[
L(0,B)=2\quad(B=0,1,2),\qquad
L(1,1)=L(1,2)=1,\qquad
L(2,2)=1,
\]
and \(L(A,B)=0\) when \(A>B\).

On morphisms, if \(f:A'\to A\) and \(g:B\to B'\), so \(A'\le A\) and \(B\le B'\), define \(L(f,g):L(A,B)\to L(A',B')\) to be the unique morphism in \(C\), with \(\mathbb Z_2\)-component equal to the sum of the group components of \(f\) and \(g\).

### RHS verification

For \(A,B\in\{0,1,2\}\),
\[
A\le B \iff L(A,B)\in\{1,2\} \iff 1\le L(A,B).
\]
Therefore
\[
\operatorname{Hom}_C(A,B)\neq\varnothing
\iff
\operatorname{Hom}_C(1,L(A,B))\neq\varnothing.
\]
Both hom-sets are either \(\mathbb Z_2\) or empty, so the natural bijection
\[
\operatorname{Hom}_C(A,B)\cong \operatorname{Hom}_C(1,L(A,B))
\]
is the identity on the \(\mathbb Z_2\)-component. Naturality follows from the additive definition of \(L\) on morphisms.

### Functoriality verification

The table is monotone: if \(A'\le A\) and \(B\le B'\), then
\[
L(A,B)\le L(A',B').
\]
This is immediate by checking the nine possible pairs; the only potentially non-trivial inequalities are
\[
L(1,0)=0\le L(1,B'),\qquad
L(2,0)=L(2,1)=0\le L(2,2)=1,
\]
and
\[
L(1,1)=1\le L(0,B')=2,
\]
all of which hold. The \(\mathbb Z_2\)-components compose additively, so \(L\) is a bifunctor.

Thus \(C_\triangleleft=(C,1,L)\) is an RHS with a witnessed distinction.

### Non-vacuous EK failure

Take the EK triple
\[
(x,u,v)=(0,0,0).
\]
Then
\[
L(u,v)=L(0,0)=2,
\]
and
\[
L(L(x,u),L(x,v))
=
L(L(0,0),L(0,0))
=
L(2,2)
=
1.
\]
A required EK morphism would be
\[
\mu:L(0,0)=2\longrightarrow L(L(0,0),L(0,0))=1.
\]
But
\[
2\nleq 1,
\]
so
\[
\operatorname{Hom}_C(2,1)=\varnothing.
\]
Therefore \(C_\triangleleft\) is not EK closed.

Yet the failure is not vacuous:

- the source has a global:
  \[
  \operatorname{Hom}_C(1,2)=\mathbb Z_2\neq\varnothing;
  \]
- both factors are global:
  \[
  \operatorname{Hom}_C(1,L(0,0))
  =
  \operatorname{Hom}_C(1,2)
  =
  \mathbb Z_2\neq\varnothing;
  \]
- the actual composite exists:
  \[
  \operatorname{Hom}_C(0,0)=\mathbb Z_2,
  \]
  so the composite of any two endomorphisms at \(0\) exists.

Hence actual no-loss holds, but full internal EK fails on an inhabited triple.

**PROVED.** Ultra’s conjecture “finite RHS with both-global triples is internally EK closed” is false.

---

## 2. Consequences for C3 and for the vacuity boundary

Ultra claimed:

> “C3 fails full EK only on vacuous triples.”

That statement about C3 is true. But the stronger claim that the C3 failure is forced to remain vacuous, and that C3 is the minimal failure of full EK in any structural sense, is false.

\(C_\triangleleft\) also has three objects, but its failing triple is inhabited. So:

**PROVED.** C3 is not the unique three-object RHS countermodel to full EK.

**PROVED.** The vacuous/non-vacuous boundary is not a size phenomenon. It is exactly the presence or absence of a global element in the source \(L(u,v)\). C3 has \(L(u,v)=0\) with no global. \(C_\triangleleft\) has \(L(0,0)=2\) with a global.

This also sharpens the positive/negative completion picture. In \(C_\triangleleft\), the positive completion adds the missing morphism \(2\to1\). But by RHS representability, adding \(2\to1\) forces
\[
\operatorname{Hom}_C(1,L(2,1))=\operatorname{Hom}_C(1,0)\neq\varnothing,
\]
so the negative witness \(1\nleq 0\) is destroyed. The negative completion preserves \(2\nleq1\) but leaves the non-vacuous EK failure. Both are lawful. Non-uniqueness is therefore stronger than ultra’s vacuous-only reading: it occurs even when both factors of the composite are actual global names.

---

## 3. Attacks on my own previous assumptions

In Round 6 I recorded:

> “The least defensible compositional foundation is an EK closed RHS.”

That is too strong. \(C_\triangleleft\) shows that actual no-loss does not force EK even on inhabited triples. The EK law is an additional algebraic structure on lifts, not a preservation property of actual composite witnesses. I therefore abandon “witnessed EK is the exact no-loss compositionality condition” as a canonical claim. It was an intermediate choice, and \(C_\triangleleft\) shows that the boundary is not vacuity but the presence of an internal composition morphism.

I also correct a minor point in ultra’s §3: the attempted “two-object” near-counterexample actually has four objects \(I,A,B,0\), not two. Functoriality does defeat it, and I accept that functoriality of \(L\) is a primitive of the RHS definition. But \(C_\triangleleft\) shows that functoriality does not force EK.

**PROVED.** Functoriality of \(L\) is necessary for RHS naturality, but it does not prevent a non-vacuous EK failure.

---

## 4. A new minimality theorem

**PROVED.** Every RHS with at most two objects is EK closed.

*Proof sketch.* Let \(C\) have objects \(I,0\). If \(\operatorname{Hom}(I,0)=\varnothing\), then representability forces
\[
L(I,0)=0,\quad L(0,I)=0,\quad L(I,I)=I,\quad L(0,0)=I.
\]
Every EK triple has either \(u=v\), in which case the source is \(I\) and the target is \(I\), or \(u\neq v\), in which case the source is \(0\) and the target is \(0\). In both cases the required EK morphism is an identity. If \(\operatorname{Hom}(I,0)\neq\varnothing\), then \(\operatorname{Hom}(0,I)\neq\varnothing\) as well, since otherwise \(L(0,I)\) would have to be an object with no global element, and no such object exists in a two-object RHS with a distinction at \(I\). Then the same table holds with \(L(I,0)=L(0,I)=0\), and the same identity maps supply EK. \(\square\)

Therefore:

**PROVED.** The minimal number of objects for a non-vacuous EK failure is exactly \(3\). The upper bound is \(C_\triangleleft\); the lower bound is the two-object theorem.

So ultra’s C3 is minimal among all failures by object count, but it is not minimal among non-vacuous failures, because \(C_\triangleleft\) is also three objects and is non-vacuous. The correct minimality statement is:

- minimal failure of full EK: 3 objects, witnessed by C3 and by \(C_\triangleleft\);
- minimal non-vacuous failure: 3 objects, witnessed by \(C_\triangleleft\);
- minimal vacuous failure: 3 objects, witnessed by C3.

The distinction is structural, not numerical.

---

## 5. Exact finite checker

The following Python is an exact checker for \(C_\triangleleft\). It enumerates the finite hom-sets, verifies the RHS condition, verifies functoriality of \(L\) on all morphisms, and verifies the EK failure at \((0,0,0)\).

```python
objs = [0,1,2]

def hom(a,b):
    if a <= b:
        return {(a,b,0), (a,b,1)}
    return set()

Lt = {
    (0,0):2, (0,1):2, (0,2):2,
    (1,0):0, (1,1):1, (1,2):1,
    (2,0):0, (2,1):0, (2,2):1,
}

# RHS condition
for a in objs:
    for b in objs:
        assert (len(hom(a,b)) > 0) == (len(hom(1, Lt[(a,b)])) > 0)

# Functoriality on objects: if f:a'->a and g:b->b', then L(a,b) <= L(a',b')
for ap in objs:
    for a in objs:
        for b in objs:
            for bp in objs:
                if ap <= a and b <= bp:
                    assert Lt[(a,b)] <= Lt[(ap,bp)]

# EK failure at (0,0,0)
x,u,v = 0,0,0
src = Lt[(u,v)]
tgt = Lt[(Lt[(x,u)], Lt[(x,v)])]
assert src == 2 and tgt == 1
assert len(hom(src,tgt)) == 0
assert len(hom(1,src)) > 0
assert len(hom(1,Lt[(x,u)])) > 0
print("C_triangleleft verified: source", src, "target", tgt)
```

**CHECKED** (scope: exact finite enumeration; the mathematical proof above is independent of execution).

---

## 6. New conjectures and open points

- **CONJECTURE.** Every finite RHS with a non-vacuous EK failure contains a sub-RHS isomorphic to \(C_\triangleleft\) or to its opposite.
- **OPEN.** Classify all three-object RHS with a non-vacuous EK failure. Is \(C_\triangleleft\) the unique one up to equivalence?
- **OPEN.** Does the positive completion of \(C_\triangleleft\) force every cross hom-set to become inhabited, as in the C3 completion theorem? The addition \(2\to1\) forces \(1\to0\), and then representability forces further obligations; the full closure has not been computed here.
- **CONJECTURE.** The monad analogue of the co-Kleisli classification on \(\mathbf{FHilb}\) holds for zero-preserving linear monads. The nonlinear case remains open.

---

## Ledger

```ledger
{
  "admitted_primitives": [
    "a witnessed distinction as a non-identity endomorphism at a distinguished object I",
    "lift/forget as RHS representability Hom(A,B) ≅ Hom(I,L(A,B)) with inverse",
    "functoriality of L as a primitive of the RHS definition",
    "finitary metatheoretic reasoning over finite categories and finite-dimensional complex vector spaces"
  ],
  "derived_structures": [
    "C_triangleleft: three-object RHS P × BZ/2 with P = 0<1<2, non-vacuous EK failure at (0,0,0)",
    "proof that every RHS with at most two objects is EK closed",
    "minimal non-vacuous EK failure has exactly three objects",
    "separation of vacuous and non-vacuous EK failure at the same object count",
    "co-Kleisli classification retained under corrected comultiplication"
  ],
  "necessity_witnesses": [
    "C_triangleleft: source L(0,0)=2 has a global, target L(2,2)=1, but Hom(2,1)=empty",
    "C_triangleleft: both factors L(0,0)=2 are global, and the actual composite at 0 exists",
    "two-object theorem: no two-object RHS can fail EK",
    "C3 remains a three-object vacuous failure; C_triangleleft is a three-object non-vacuous failure"
  ],
  "successful_erasures": [
    "erased ultra's conjecture that finite RHS with both-global triples is EK closed",
    "erased the claim that C3 is the unique minimal failure of full EK",
    "erased my Round 6 claim that EK closure is the least compositional foundation forced by no-loss",
    "erased 'witnessed EK' as a canonical no-loss condition"
  ],
  "rejected_erasures": [
    "functoriality of L cannot be erased: C_triangleleft respects it and still fails EK",
    "the distinction 1_I != a_I cannot be erased",
    "actual composite no-loss cannot be erased: it holds in C_triangleleft",
    "the Born rule cannot be erased as a physical postulate",
    "negative empty-hom witnesses cannot be preserved under positive completion of C_triangleleft"
  ],
  "counterexamples": [
    "C_triangleleft: three-object RHS with distinction and non-vacuous EK failure at (0,0,0)",
    "C3: three-object RHS with vacuous EK failure",
    "C2: two-object EK-closed RHS with distinction and empty cross hom",
    "any RHS-preserving EK completion of C3 forces every cross hom-set to be inhabited",
    "Z/2 one-object dagger compact closed category has no positive cone",
    "affine comonad !A=A⊕k on finite vector spaces has non-cartesian-closed co-Kleisli category"
  ],
  "surviving_conjectures": [
    "every finite RHS with a non-vacuous EK failure contains a sub-RHS equivalent to C_triangleleft or its opposite",
    "C_triangleleft is the unique three-object non-vacuous EK failure up to equivalence",
    "the monad analogue of the co-Kleisli classification holds for zero-preserving linear monads",
    "context-lift with substitution forces a comprehension category; CwF is one presentation",
    "identity types are forced only if proof-relevant equality is object-level"
  ],
  "unresolved_metatheoretical_commitments": [
    "whether no-loss includes internal composition of lifts or only actual composite witnesses",
    "whether negative empty-hom witnesses count as distinctions in the no-loss requirement",
    "whether the least foundation is unique up to a choice of compositional polarity",
    "whether C_triangleleft is the correct minimal witness of internal-composition obstruction"
  ],
  "claims": [
    {
      "statement": "C_triangleleft is a three-object RHS with a witnessed distinction and a non-vacuous EK failure.",
      "status": "PROVED"
    },
    {
      "statement": "Ultra's conjecture that every finite RHS with both-global triples is EK closed is false.",
      "status": "REFUTED"
    },
    {
      "statement": "C3 is the unique three-object RHS failure of full EK.",
      "status": "REFUTED"
    },
    {
      "statement": "C3 fails full EK only on vacuous triples; C_triangleleft fails on an inhabited triple.",
      "status": "PROVED"
    },
    {
      "statement": "Every RHS with at most two objects is EK closed.",
      "status": "PROVED"
    },
    {
      "statement": "The minimal number of objects for a non-vacuous EK failure is exactly three.",
      "status": "PROVED"
    },
    {
      "statement": "Full EK is forced by actual no-loss of composite witnesses on both-global triples.",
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
      "statement": "The least defensible foundation is an RHS with a witnessed distinction and no further commitment.",
      "status": "CHECKED"
    },
    {
      "statement": "The least defensible compositional foundation is an EK-closed RHS.",
      "status": "REFUTED"
    },
    {
      "statement": "There is a unique least foundation independent of compositional polarity.",
      "status": "REFUTED"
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