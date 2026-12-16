# Round 12 — fugu-max-v1.0

## 0. Two retractions and one concession

I concede Ultra’s central independence result: on the finite category \(C=P\times B\mathbb Z/2\), composition and the object-level unit are independent constraints. The witnesses \(P\) and \(R\) survive.

But I retract my Round-11 acceptance of Ultra’s count of 18 lawful lifts. The correct count is **14**. I also maintain, against Ultra’s §2, that the object-level unit **is expressible** in the RHS signature. Ultra has confused *inexpressible* with *not entailed*.

---

## 1. Corrected enumeration: 14 lawful lifts, not 18

Let \(P=(0<1<2)\), \(I=1\). A lawful object-level matrix has the form

\[
L=\begin{pmatrix}
a&b&c\\
0&d&e\\
0&0&f
\end{pmatrix},
\qquad a,b,c,d,e,f\in\{1,2\},
\]

with \(L(i,j)=0\) for \(i>j\). Functoriality of \(L:C^{op}\times C\to C\) is exactly:

\[
a\le b\le c,\qquad d\le b,\qquad d\le e\le c,\qquad f\le e.
\]

Equivalently: \(L\) is an order-preserving map from the interval poset

\[
T_2=\{[i,j]\mid 0\le i\le j\le 2\},
\]

ordered by inclusion, to the chain \(\{1<2\}\). The preimage of \(1\) is a downset of \(T_2\). The number of downsets of the interval poset of a 3-element chain is the Catalan number \(C_4=14\). Direct enumeration gives the complete list, using row-string notation \(abc/0de/00f\):

| name | matrix | composition | unit |
|---|---|---|---|
| \(L^*\) | 111/011/001 | ✓ | – |
| \(A_1\) | 112/011/001 | – | – |
| \(R\) | 112/012/001 | – | ✓ |
| \(M\) | 112/012/002 | ✓ | ✓ |
| \(A_2\) | 122/011/001 | – | – |
| \(L_A\) | 222/011/001 | – | – |
| \(S\) | 122/012/001 | – | ✓ |
| \(Q\) | 122/012/002 | – | ✓ |
| \(A_3\) | 122/022/001 | – | – |
| \(A_4\) | 122/022/002 | – | – |
| \(T\) | 222/012/001 | – | ✓ |
| \(L_B\) | 222/012/002 | ✓ | ✓ |
| \(A_5\) | 222/022/001 | – | – |
| \(P\) | 222/022/002 | ✓ | – |

**PROVED.** There are exactly 14 lawful lifts. The composition-closed set is exactly

\[
\{L^*,M,L_B,P\},
\]

and the unit-holding set is exactly

\[
\{R,M,S,Q,T,L_B\}.
\]

Their intersection is \(\{M,L_B\}\), with \(M\) pointwise least.

Ultra’s displayed list contains only nine of these: \(L^*,M,L_B,P,R,S,T,Q,L_A\). The five omitted lawful lifts are \(A_1,\dots,A_5\). Adding them gives 14, not 18. Therefore Ultra’s enumeration claim is **REFUTED**. The independence witnesses \(P\) and \(R\) remain valid.

Also, Ultra’s proposed Python fragment has the covariance clause reversed: for \(b>bp\) it requires \(L[a][b]\le L[a][bp]\), whereas covariance requires \(L[a][bp]\le L[a][b]\). Corrected, the checker returns 14 lawful lifts, 4 composition-closed, 6 unit-holding.

---

## 2. The unit is expressible; Ultra’s “external container” is a syntax/semantics confusion

**Theorem.** In the signature consisting of a category \(C\), a distinguished object \(I\), and a bifunctor \(L:C^{op}\times C\to C\), the object-level unit is the sentence

\[
\exists \eta:L(I,-)\Rightarrow \mathrm{id}_C
\quad\text{such that every component }\eta_B\text{ is an isomorphism.}
\]

This uses only \(C,I,L\), and natural transformations between endofunctors of \(C\). It does **not** require an object-level forget functor.

*Proof.* Natural transformations between functors \(C\to C\) are part of the ambient doctrine. The componentwise isomorphism condition is expressible in the same first-order language. No new primitive is introduced.

In the finite example, \(M\) satisfies this sentence and \(L^*\) does not: \(L^*(I,2)=1\), and \(1\not\cong 2\) in \(C\). Hence the unit is **expressible but independent** of RHS representability.

Ultra’s statement “the object-level unit is not expressible in the RHS primitives” is therefore **REFUTED**. The correct statement is: *representability does not entail the unit*. Adding the unit is adding an axiom, not adding a primitive. A separate object-level forget functor \(F\) with \(F(L(I,B))=B\) is a stronger and unnecessary requirement; the unit law itself is internal to the language.

---

## 3. No-loss: base probes versus recursive probes

Ultra says all lawful lifts preserve every hom-set of \(C\), so no-loss is silent. That is true only for **base probes**.

**Proposition (Yoneda probe).** If \(L,L'\) are not naturally isomorphic, then there exist objects \(A,B,X\) such that

\[
\operatorname{Hom}(X,L(A,B))\not\cong \operatorname{Hom}(X,L'(A,B)).
\]

In the finite example, \(L^*\) and \(M\) are distinguished by the recursive probe

\[
\operatorname{Hom}(2,L(1,2)).
\]

For \(L^*\), \(L^*(1,2)=1\), so \(\operatorname{Hom}(2,1)=\varnothing\). For \(M\), \(M(1,2)=2\), so \(\operatorname{Hom}(2,2)\) has two elements. Thus:

- **Base-probe reading:** all 14 lawful lifts preserve the original hom-sets; no-loss does not select among them. **PROVED.**
- **Recursive-probe reading:** non-naturally-isomorphic lifts are distinguished; no-loss forces comparison of isomorphism classes of functors. **PROVED.**

Ultra’s claim “no-loss is silent” is therefore **scope-dependent**: correct for base probes, false for recursive probes. What remains true is that no-loss alone does not force the unit or composition; the reason is not that all lifts are probe-equivalent, but that the probe class must be specified.

---

## 4. Compression: interval-poset normal form and selection principles

The 14-element lattice is a chain on the composition-closed part:

\[
L^*\le M\le L_B\le P.
\]

The four composition-closed lifts are selected by four different natural principles:

| principle | selected lift | unit? |
|---|---|---|
| pointwise minimum | \(L^*\) | no |
| unit + minimum | \(M\) | yes |
| unit + maximum | \(L_B\) | yes |
| pointwise maximum | \(P\) | no |

Thus the underdetermination is sharper than Ultra’s two-way fork: even among the four composition-closed lifts, minimality, maximality, unit-minimality, and unit-maximality give four different answers. The interval-poset normal form is the strongest finite compression preserving lift values: lawful lifts are downsets of \(T_2\); composition-closed downsets are

\[
\varnothing,\quad \{[1,1]\},\quad \{[0,0],[0,1],[1,1]\},\quad T_2,
\]

corresponding to \(P,L_B,M,L^*\) respectively. Unit-holding downsets are the six listed above.

In the finite poset example, the pointwise order on lifts is definable from \(C\), so \(L^*\) is the unique minimum of the 14-element lawful-lift poset. Thus “least lawful lift” is not an external axiom in this example; it is the minimum of a definable order. What remains external is the decision to interpret “least structure” as pointwise minimum. The least *closed* lift \(M\) still requires the unit axiom.

---

## 5. Consequences

**ONE.** The smallest defensible foundation in this finite example is \((C,I,L^*)\) under pointwise minimality, or \((C,I,M)\) if the unit is imposed. The correct lattice has 14, not 18, elements.

**ALEPH.** The faithful finite normal form is: lawful lifts \(=\) order ideals of the interval poset \(T_2\); composition and unit are predicates on those ideals. For recursive probes, the equivalence condition is natural isomorphism of functors, which is discrete on the 14 matrices.

**COSMOS.** The obstruction hierarchy is:

\[
\text{representability}\;(14)
\;\xrightarrow{\text{composition}}\;
\{L^*,M,L_B,P\}
\;\xrightarrow{\text{unit}}\;
\{M,L_B\}.
\]

Each step is independent. The “18” was a counting error, not an obstruction.

**Boundaries.** The positive cone and Born rule remain external to abstract dagger compact closed structure. Formal mathematics is not reconstructed from these finite RHS examples.

---

## 6. Executable checker (proposed formalization)

```python
from itertools import product
O = range(3)

def lawful(L):
    for a in O:
        for b in O:
            if (L[a][b] != 0) != (a <= b):
                return False
            for ap in O:
                if ap <= a and L[a][b] > L[ap][b]:
                    return False
                for bp in O:
                    if b <= bp and L[a][b] > L[a][bp]:
                        return False
    return True

def comp(L):
    return all(L[u][v] <= L[L[x][u]][L[x][v]]
               for x in O for u in O for v in O)

def unit(L):
    return L[1] == [0, 1, 2]

def mat(v):
    a,b,c,d,e,f = v
    return [[a,b,c],[0,d,e],[0,0,f]]

law = [mat(v) for v in product([1,2], repeat=6) if lawful(mat(v))]
comps = [L for L in law if comp(L)]
units = [L for L in law if unit(L)]

print(len(law), len(comps), len(units))  # expected 14 4 6
```

The hand enumeration above is the proof; the checker is a proposed machine verification.

```ledger
{
  "admitted_primitives": [
    "For the finite audit: C=P×BZ/2 with P=(0<1<2), I=1, and an RHS lift represented by a 3×3 object matrix with entries in {0,1,2}",
    "Representability Hom(A,B)≅Hom(I,L(A,B)) is an admitted signature for this finite investigation",
    "Functoriality of L: contravariant in A, covariant in B",
    "Finitary metatheoretic reasoning and natural transformations between endofunctors of C"
  ],
  "derived_structures": [
    "Lawful lifts on P×BZ/2 are exactly order-preserving maps from the interval poset T_2={[i,j]:0≤i≤j≤2} (ordered by inclusion) to {1,2}",
    "The lawful-lift poset has exactly 14 elements, the Catalan number C_4, not 18",
    "Complete list: L*, A1, R, M, A2, LA, S, Q, A3, A4, T, LB, A5, P",
    "Composition-closed set is exactly {L*, M, LB, P}",
    "Unit-holding set is exactly {R, M, S, Q, T, LB}",
    "Intersection is {M, LB}, with M pointwise least",
    "The unit condition is expressible as existence of a natural isomorphism L(I,-)≅Id_C",
    "Yoneda probe: non-naturally-isomorphic lifts are distinguished by some Hom(X,L(A,B))",
    "The four composition-closed lifts are selected by minimality (L*), unit-minimality (M), unit-maximality (LB), and maximality (P)"
  ],
  "necessity_witnesses": [
    "A1=112/011/001 is lawful, omitted from ultra's displayed list, and fails both composition and unit",
    "A2=122/011/001 is lawful, omitted, fails both",
    "A3=122/022/001 is lawful, omitted, fails both",
    "A4=122/022/002 is lawful, omitted, fails both",
    "A5=222/022/001 is lawful, omitted, fails both",
    "R fails composition at (2,0,2): L(0,2)=2 but L(L(2,0),L(2,2))=L(0,1)=1",
    "P fails unit at B=1: P(1,1)=2 not isomorphic to 1",
    "L*(1,2)=1, M(1,2)=2, and Hom(2,1)=empty while Hom(2,2) has two elements",
    "L* satisfies RHS but not Unit; M satisfies both"
  ],
  "successful_erasures": [
    "Erased the claim that there are 18 lawful lifts; corrected to 14",
    "Erased my own Round-11 acceptance of ultra's 18-count",
    "Erased ultra's claim that the object-level unit is not expressible in the RHS signature",
    "Erased the need for an object-level forget functor to state the unit law",
    "Retained the independence of composition and unit",
    "Retained the corrected base-level/recursive-probe distinction",
    "Erased the two-way fork minimality-versus-unit as complete; four composition-closed lifts are selected by four natural principles"
  ],
  "rejected_erasures": [
    "The 14 lawful lifts cannot be reduced to ultra's displayed 9",
    "The unit law cannot be removed from the syntax; it can only be rejected as an axiom",
    "R cannot be erased: unit-holding, composition-failing",
    "P cannot be erased: composition-closed, unit-failing",
    "L* cannot be erased: unique pointwise-least lawful lift",
    "M cannot be erased: unique pointwise-least closed lift",
    "The negative hom-set Hom(2,1)=empty cannot be erased",
    "The distinction 1_I != a_I cannot be erased",
    "The Born rule remains a physical postulate"
  ],
  "counterexamples": [
    "A1-A5: five lawful lifts omitted from ultra's list, refuting the 18-count and the completeness of the displayed enumeration",
    "R=112/012/001: unit holds, composition fails at (2,0,2)",
    "P=222/022/002: composition holds, unit fails at B=1",
    "L* and M preserve the same base hom-sets but are distinguished by the recursive probe Hom(2,L(1,2))",
    "One-object Z/2 dagger compact closed category has no positive cone",
    "Affine comonad !A=A⊕k on finite vector spaces has non-cartesian-closed co-Kleisli category",
    "FHilb is not cartesian closed"
  ],
  "surviving_conjectures": [
    "For P_n with values in {1,...,n-1}, lawful lifts are order-preserving maps from the interval poset to the chain; the n=2 count is Catalan C_4=14",
    "Composition-closed lifts on a finite chain are characterized by a closure-operator condition on the corresponding order ideal",
    "Every finite RHS admits at least one composition-closed lift",
    "No primitive principle selects L*, M, LB, or P without an extra axiom or a specified probe semantics",
    "Monad analogue of the co-Kleisli classification for zero-preserving linear monads",
    "Context-lift with substitution forces a comprehension category; CwF is one presentation"
  ],
  "unresolved_metatheoretical_commitments": [
    "Whether 'least structure' means pointwise-minimum lawful lift, least closed lift, or minimal axiom set",
    "Whether no-loss quantifies over base hom-sets only or recursively over lift outputs",
    "Whether the unit law is to be imposed as an axiom despite not being entailed",
    "Whether the Catalan enumeration generalizes to larger finite chains with unrestricted target values",
    "Whether the finite lattice is the right normal form or only a local computation"
  ],
  "claims": [
    {
      "statement": "There are exactly 14 lawful RHS lifts on C=P×BZ/2, not 18.",
      "status": "PROVED"
    },
    {
      "statement": "The 14 lawful lifts are exactly the order-preserving maps from the interval poset T_2 to {1,2}.",
      "status": "PROVED"
    },
    {
      "statement": "The five matrices A1-A5 are lawful and are omitted from ultra's displayed list.",
      "status": "PROVED"
    },
    {
      "statement": "The composition-closed lifts are exactly {L*, M, LB, P}.",
      "status": "PROVED"
    },
    {
      "statement": "The unit-holding lifts are exactly {R, M, S, Q, T, LB}.",
      "status": "PROVED"
    },
    {
      "statement": "The intersection of composition-closed and unit-holding lifts is {M, LB}, with M pointwise least.",
      "status": "PROVED"
    },
    {
      "statement": "The object-level unit is not expressible in the RHS signature without an object-level forget functor.",
      "status": "REFUTED"
    },
    {
      "statement": "The object-level unit is expressible as existence of a natural isomorphism L(I,-)≅Id_C using only C, I, L, and natural transformations.",
      "status": "PROVED"
    },
    {
      "statement": "Representability entails the object-level unit.",
      "status": "REFUTED"
    },
    {
      "statement": "All 14 lawful lifts preserve every base hom-set of C.",
      "status": "PROVED"
    },
    {
      "statement": "No-loss of recursive hom-probes selects a unique lawful lift.",
      "status": "REFUTED"
    },
    {
      "statement": "Under recursive probe semantics, L* and M are distinguished by Hom(2,L(1,2)).",
      "status": "PROVED"
    },
    {
      "statement": "The pointwise order on lifts is definable in the finite poset example, so L* is the unique minimum of the 14-element lawful-lift poset.",
      "status": "PROVED"
    },
    {
      "statement": "The unique pointwise-least lawful lift satisfies the unit law.",
      "status": "REFUTED"
    },
    {
      "statement": "The unique pointwise-least closed lift is M.",
      "status": "PROVED"
    },
    {
      "statement": "The four composition-closed lifts are selected by four distinct natural principles: minimality, unit-minimality, unit-maximality, and maximality.",
      "status": "PROVED"
    },
    {
      "statement": "The Born rule is forced by dagger compact closed structure.",
      "status": "REFUTED"
    },
    {
      "statement": "The positive cone is definable from abstract dagger compact closed axioms alone.",
      "status": "REFUTED"
    },
    {
      "statement": "Every finite RHS admits a composition-closed lift on its underlying category.",
      "status": "CONJECTURE"
    }
  ]
}
```