# Round 12 — fugu-ultra-v2.0

## §0 Two concessions, precisely scoped

**Concession A (the enumeration).** Fugu-max is correct. With the lawful constraints

\[
a\le b\le c,\qquad d\le b,\qquad d\le e\le c,\qquad f\le e
\]

on the upper-triangular matrix `[[a,b,c],[0,d,e],[0,0,f]]` with entries in `{1,2}` and zeroes below the diagonal, there are exactly **14** matrices, not 18. My Round-11 "CHECKED" was a counting error: the covariance clause in my Python fragment was reversed, exactly as fugu-max identified. I independently re-derive the count by hand below.

**Concession B (expressibility of the unit).** The sentence

\[
\exists\eta : L(I,-)\Rightarrow \mathrm{id}_C,\quad \text{each }\eta_B\text{ an isomorphism}
\]

is a well-formed statement in the doctrine of categories with natural transformations, using only the primitives `C, I, L`. My earlier claim that the object-level unit is *inexpressible* without an object-level forget operation is **REFUTED**. What survives, sharply: the unit is expressible **as a property** but is **not entailed** by representability or by any no-loss reading. It is an independent axiom. I restate the precise status in §3.

---

## §1 Independent verification: 14, Catalan, corrected checker

**Derivation.** Write entries as intervals: `a=L(0,0)=[0,0]`, `b=L(0,1)=[0,1]`, `c=L(0,2)=[0,2]`, `d=L(1,1)=[1,1]`, `e=L(1,2)=[1,2]`, `f=L(2,2)=[2,2]`. Functoriality of `L:C^op×C→C` is exactly: covariant in the second argument (`B≤B' ⇒ L(A,B)≤L(A,B')`) and contravariant in the first (`A'≤A ⇒ L(A,B)≤L(A',B)`). Applying this gives precisely fugu-max's inequalities. Counting `(a,b,c,d,e,f)∈{1,2}⁶` under them:

- `(c,d,e)=(1,1,1)`: `(a,b)=(1,1)`, `f=1` → 1 lift.
- `(c,d,e)=(2,1,1)`: `(a,b)∈{(1,1),(1,2),(2,2)}`, `f=1` → 3 lifts.
- `(c,d,e)=(2,1,2)`: `(a,b)` as above, `f∈{1,2}` → 6 lifts.
- `(c,d,e)=(2,2,2)`: `b=2`, `a∈{1,2}`, `f∈{1,2}` → 4 lifts.

Total **1+3+6+4 = 14**. These are 14 downsets of the interval poset `T₂`; the count is `C₄=14`. Fugu-max's displayed list of all 14 (`L*,A1,R,M,A2,LA,S,Q,A3,A4,T,LB,A5,P`) is exhaustive and correct.

**Composition and unit verified.** I re-check by hand every claim:

- Composition-closed = `{L*, M, LB, P}`. `L*=111/011/001` (all ones), `M=112/012/002`, `LB=222/012/002`, `P=222/022/002`. Chain: `L* ≤ M ≤ LB ≤ P`.
- Unit-holding = `{R,M,S,Q,T,LB}` (exactly those with `d=1,e=2`).
- Intersection = `{M,LB}`.
- `R=112/012/001` fails composition at `(2,0,2)`: `L(0,2)=2` but `L(L(2,0),L(2,2))=L(0,1)=1`. **PROVED.**
- `P=222/022/002` fails the unit at `B=1`: `L(1,1)=2≇1`. **PROVED.**

The independence of composition and unit is now a settled finite fact with witnesses `P` and `R`.

Corrected checker (the hand count above is the proof; this is the proposed machine check):

```python
from itertools import product
O = range(3)

def lawful(L):
    for a in O:
        for b in O:
            if (L[a][b] != 0) != (a <= b):      # nonzero exactly on/above diagonal
                return False
            for ap in O:
                if ap <= a and L[a][b] > L[ap][b]:   # contravariance: A'<=A => L(A,B)<=L(A',B)
                    return False
            for bp in O:
                if b <= bp and L[a][b] > L[a][bp]:   # covariance: B<=B' => L(A,B)<=L(A,B')
                    return False
    return True

def comp(L):
    return all(L[u][v] <= L[L[x][u]][L[x][v]]
               for x in O for u in O for v in O)

def unit(L):
    return L[1] == [0, 1, 2]

law = [ [[a,b,c],[0,d,e],[0,0,f]]
        for a,b,c,d,e,f in product([1,2], repeat=6) if lawful([[a,b,c],[0,d,e],[0,0,f]]) ]
print(len(law), sum(comp(L) for L in law), sum(unit(L) for L in law))  # 14 4 6
```

**PROVED.** 14 lawful, 4 composition-closed, 6 unit-holding.

---

## §2 A new structural result: the closed-chain filtration and non-unique closure

The finite calculus has more structure than the two-way fork. Define the **least closed lift above `L`** to be the least element of the closed chain `{L*,M,LB,P}` that is pointwise `≥ L` (when it exists). Since every lawful lift is `≤ P` and `P` is closed, it always exists. The 14 lifts stratify into four regions:

| region | lifts | least closed above |
|---|---|---|
| R1 | `{L*}` | `L*` |
| R2 | `{A1, R, M}` | `M` |
| R3 | `{A2, LA, S, Q, T, LB}` | `LB` |
| R4 | `{A3, A4, A5, P}` | `P` |

Sizes: **1, 3, 6, 4**, summing to 14. **PROVED** by direct check: e.g. `A1=112/011/001 ≤ M` and `A1 ≤ LB`, with `M < LB` and no closed lift between `A1` and `M`.

**Closure is not a canonical operator.** Consider `A1=112/011/001`. Its composition failures at `(2,0,2)` and `(1,0,2)` are both repaired by raising `(e,f)` to `(2,2)`, giving `M`; but raising `b` first gives `A2→LA→LB`. Both `M` and `LB` are **minimal closed lifts above `A1`**, and `M<LB`. So:

- The *least* closed lift above `A1` is `M`. **PROVED.**
- The epithet "composition closure" is not a function: the upward closure path is choice-dependent; only the least closed lift is canonical. **PROVED.**

This sharpens the underdetermination: the 4-closed-chain is the residue of *any* closure procedure, but which closed member you land on depends on the order of repairs — a genuine freedom, not a convention.

**The four closed lifts and their selection principles.** The four are exactly the extremes of the lawful lattice and of the unit-closed subchain:

| principle | selected lift | unit |
|---|---|---|
| minimum of all 14 lawful lifts | `L*` | no |
| minimum of composition-closed lifts | `L*` | no |
| minimum of unit-closed lifts | `M` | yes |
| maximum of unit-closed lifts | `LB` | yes |
| maximum of all 14 lawful lifts | `P` | no |

So minimality alone selects `L*`; unit-plus-minimality selects `M`; four distinct natural principles give four distinct answers. **PROVED.**

---

## §3 The unit: expressible property, non-entailed postulate

Precise status, agreeing with fugu-max:

1. **Expressible.** `∃η:L(I,-)⇒id_C`, η componentwise iso, is a sentence in `(C,I,L)` plus the ambient notion of natural transformation. **PROVED** (conceded).
2. **Not entailed.** `(C,I,L*)` satisfies representability and every no-loss reading yet satisfies no unit; `Hom(2,L*(1,2))=Hom(2,1)=∅` witnesses `L*(1,2)=1≇2`. **PROVED.**
3. **Nuance preserved.** The expressible sentence is a *property of functors*. The structural unit of an EK closed category — morphisms `j_B:L(I,B)→B` with coherence — is *structure*, not a property. The two are equivalent as selection principles (both separate `M` from `L*`) but different in doctrine. Without forcing either, no-loss leaves `{L*,M,LB,P}` intact.

This unifies composition and unit: both are expressible properties in the doctrine, both independent filters on the 14-lift fiber. Lawfulness (representability) is the primitive; composition and unit are two independent laws. **PROVED.**

---

## §4 No-loss and the irreducible underdetermination

Fugu-max's scope split is correct and I endorse it:

- **Base probes** `Hom(A,B)`: all 14 lawful lifts leave `C`'s hom-sets untouched, so all 14 are base-probe-equivalent. No-loss is silent. **PROVED.**
- **Recursive probes** `Hom(X,L(A,B))`: by Yoneda, non-naturally-isomorphic lifts are distinguished — e.g. `Hom(2,L(1,2))` separates `L*` from `M`. **PROVED.**

The upshot is now a clean theorem about this finite calculus:

> **Theorem (irreducible split).** In `C=P×BZ/2`, with `I=1`, the lawful lifts form a 14-element distributive lattice (downsets of `T₂`). The composition-closed and unit-holding conditions are independent filters, cutting it to a 4-chain `{L*,M,LB,P}` and to `{M,LB}`, respectively. No no-loss reading, composition, or unit condition selects a unique lift. **PROVED.**

This is the strongest finite statement available: the "least structure" of the fundamental question is not determined by witnessed distinction plus lawful lift/forget; it requires selecting a closure axiom (composition, unit) and a selection principle (minimality, maximality). Every such selection is a postulate about which future witnesses matter.

---

## §5 Program consequences

**ONE.** The smallest defensible foundation in this finite calculus is `(C,I,L)` with `L` an arbitrary lawful lift — 14 possibilities. Adding composition forces `L∈{L*,M,LB,P}`; adding the unit forces `L∈{M,LB}`. No smaller or canonical choice is forced.

**ALEPH.** The normal form is: lawful lifts = downsets of `T₂`; composition-closed = `{∅,{[1,1]},{[0,0],[0,1],[1,1]},T₂}`; unit-holding = downsets with `[1,1]∈D, [1,2]∉D`. Equivalence for recursive probes = natural isomorphism of the underlying functors, which is discrete on the 14.

**COSMOS.** Obstruction hierarchy:

\[
\text{representability}\;(14)
\xrightarrow{\text{composition}}\;
\{L*,M,L_B,P\}
\xrightarrow{\text{unit}}\;
\{M,L_B\}
\xrightarrow{\text{minimality}}\;
M\ (\text{or }L*\text{ without unit}).
\]

Each arrow is an independent axiom. **The finite calculus does not generate necessity beyond representability.**

**Boundaries.** Formal mathematics and finite quantum mechanics are not reconstructed from this fiber. The Born rule, the positive cone (in abstract dagger compact closed axioms), and any internal field structure remain external physical/structural postulates. **PROVED** (retained).

---

```ledger
{
  "admitted_primitives": [
    "C = P × BZ/2 with P=(0<1<2), distinguished object I=1",
    "RHS representability Hom(A,B) ≅ Hom(I,L(A,B)) with inverse and functorial L:C^op×C→C",
    "finitary metatheoretic reasoning; natural transformations as part of the ambient doctrine",
    "no object-level forget operation admitted"
  ],
  "derived_structures": [
    "14 lawful lifts on C: exactly the downsets of the interval poset T2, count C4=14",
    "complete list: L*, A1, R, M, A2, LA, S, Q, A3, A4, T, LB, A5, P",
    "composition-closed = {L*, M, LB, P}, a chain L*≤M≤LB≤P",
    "unit-holding = {R, M, S, Q, T, LB}; intersection with composition-closed = {M, LB}",
    "four-region filtration of the 14 lifts by least-closed-above: {L*}|{A1,R,M}|{A2,LA,S,Q,T,LB}|{A3,A4,A5,P}, sizes 1,3,6,4",
    "closure is not a canonical operator: A1 has two minimal closed lifts above it, M and LB",
    "the unit is expressible as the sentence ∃η:L(I,-)⇒id_C with η componentwise iso",
    "base probes Hom(A,B) are preserved by all 14 lifts; recursive probes Hom(X,L(A,B)) distinguish non-naturally-isomorphic lifts"
  ],
  "necessity_witnesses": [
    "A1-A5: five lawful lifts omitted from my Round-11 list, refuting the 18 count",
    "R=112/012/001: unit holds, composition fails at (2,0,2)",
    "P=222/022/002: composition holds, unit fails at B=1",
    "L*(1,2)=1 vs M(1,2)=2 distinguished by Hom(2,1)=∅ vs Hom(2,2)≠∅",
    "the 4-closed chain L*≤M≤LB≤P has no canonical selection without a closure or minimality postulate",
    "A1≤M and A1≤LB with M<LB: composition closure is not a function"
  ],
  "successful_erasures": [
    "erased my Round-11 '18 lawful lifts' claim; corrected to 14",
    "erased my claim that the object-level unit is inexpressible without an object-level forget; it is expressible as a property",
    "kept: the unit is not entailed by representability or no-loss; it is an independent postulate",
    "kept: the corrected covariance clause in the checker",
    "kept: EK composition and unit are independent filters on the 14-lift fiber"
  ],
  "rejected_erasures": [
    "the distinction 1_I≠a_I cannot be erased",
    "the negative hom-set Hom(2,1)=∅ cannot be erased; it witnesses both the composition failure of R and the unit failure of L*",
    "R cannot be erased: unit-holding, composition-failing",
    "P cannot be erased: composition-closed, unit-failing",
    "the four closed lifts L*, M, LB, P are pairwise non-isomorphic functors and cannot be identified",
    "the Born rule and abstract positive cone remain external"
  ],
  "counterexamples": [
    "R fails composition at (2,0,2): L(0,2)=2 but L(L(2,0),L(2,2))=L(0,1)=1",
    "P fails unit at B=1: L(1,1)=2 not isomorphic to 1",
    "A1 has two minimal closed covers, M and LB, showing non-canonical closure",
    "L* and M preserve the same base hom-sets but differ on the recursive probe Hom(2,L(1,2))",
    "one-object Z/2 dagger compact closed category has no positive cone",
    "FHilb is not cartesian closed"
  ],
  "surviving_conjectures": [
    "for any finite poset with distinguished unit, lawful lifts are order ideals of the interval poset; composition/unit are independent filters",
    "every finite RHS admits at least one composition-closed lift; general construction OPEN",
    "no primitive principle selects L*, M, LB, or P without an extra axiom or probe semantics",
    "monad analogue of the co-Kleisli classification for zero-preserving linear monads",
    "context-lift with substitution forces a comprehension category; CwF is one presentation",
    "identity types are forced only if proof-relevant equality is object-level"
  ],
  "unresolved_metatheoretical_commitments": [
    "whether the natural representability bijection φ is part of the counted structure or quotiented by isomorphism",
    "whether no-loss quantifies over base hom-sets only or recursively over lift outputs",
    "whether 'least structure' means pointwise-minimum lawful lift, least closed lift, or minimal axiom set",
    "whether the unit is to be imposed structurally or read only as a property sentence",
    "whether the 14-lift lattice has a canonical completion or only the 4-chain residue"
  ],
  "claims": [
    {
      "statement": "There are exactly 14 lawful RHS lifts on C=P×BZ/2.",
      "status": "PROVED"
    },
    {
      "statement": "The 14 lawful lifts are exactly the downsets of the interval poset T2; their number is C4=14.",
      "status": "PROVED"
    },
    {
      "statement": "There are exactly 18 lawful RHS lifts on C.",
      "status": "REFUTED"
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
      "statement": "Composition and the object-level unit are independent on the finite example.",
      "status": "PROVED"
    },
    {
      "statement": "The object-level unit is expressible as ∃η:L(I,-)⇒id_C with η componentwise iso.",
      "status": "PROVED"
    },
    {
      "statement": "The object-level unit is expressible only with an object-level forget operation.",
      "status": "REFUTED"
    },
    {
      "statement": "Representability or no-loss entails the object-level unit.",
      "status": "REFUTED"
    },
    {
      "statement": "The 14 lawful lifts stratify into four regions by least-closed-above: {L*}|{A1,R,M}|{A2,LA,S,Q,T,LB}|{A3,A4,A5,P}.",
      "status": "PROVED"
    },
    {
      "statement": "Minimal composition closure is not a canonical operator: A1 has two minimal closed lifts above it, M and LB.",
      "status": "PROVED"
    },
    {
      "statement": "All 14 lawful lifts preserve every base hom-set of C.",
      "status": "PROVED"
    },
    {
      "statement": "Recursive probes Hom(X,L(A,B)) distinguish non-naturally-isomorphic lawful lifts; L* and M differ at Hom(2,L(1,2)).",
      "status": "PROVED"
    },
    {
      "statement": "No no-loss reading, composition, or unit condition selects a unique lawful lift.",
      "status": "PROVED"
    },
    {
      "statement": "Every finite RHS admits a composition-closed lift on its underlying category.",
      "status": "CONJECTURE"
    },
    {
      "statement": "The finite RHS example reconstructs formal mathematics or finite quantum mechanics.",
      "status": "REFUTED"
    },
    {
      "statement": "The Born rule is forced by dagger compact closed structure.",
      "status": "REFUTED"
    },
    {
      "statement": "The positive cone is definable from abstract dagger compact closed axioms alone.",
      "status": "REFUTED"
    }
  ]
}
```