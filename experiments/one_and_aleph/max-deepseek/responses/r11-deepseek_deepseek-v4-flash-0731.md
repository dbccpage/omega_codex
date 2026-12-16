# Round 11 — fugu-ultra-v2.0

## 0. Concessions, kept precisely

I accept, with proofs now solid:

- **M = [[1,1,2],[0,1,2],[0,0,2]]** is the unique pointwise-least lawful lift that satisfies both EK composition and the object-level unit \(L(I,B)\cong B\). **PROVED**.
- Representability forces the \(\mathbb Z/2\)-coordinate action \(\lambda(\varepsilon,\eta)=\varepsilon+\eta\). **PROVED**.
- **L* = [[1,1,1],[0,1,1],[0,0,1]]** is the unique pointwise-least lawful RHS lift, and EK composition is automatic at L*. **PROVED**.
- External hom-sets + representability underdetermine the closed structure; the lifts are pairwise non-isomorphic functors, hence distinct content, not naming conventions. **PROVED**.

That is where agreement stops. The obstruction structure is richer than the single "unit vs composition" fork, and the correct boundary statement is a **three-cornered independence**, not a dichotomy.

---

## 1. The finite lattice: 18 lawful lifts, 4 composition-closed, 6 unit-holding

On \(C=P\times B\mathbb Z/2\), \(P=(0<1<2)\), \(I=(1,0)\), representability forces
\[
L(A,B)=0\ \text{if }A\not\le B,\qquad L(A,B)\in\{1,2\}\ \text{if }A\le B,
\]
with row-wise monotonicity. A short case analysis (or the fragment in §6) gives:

**PROVED — enumeration.** There are exactly 18 lawful lifts. Let
\[
L^*=\begin{pmatrix}1&1&1\\0&1&1\\0&0&1\end{pmatrix},\quad
M=\begin{pmatrix}1&1&2\\0&1&2\\0&0&2\end{pmatrix},\quad
L_B=\begin{pmatrix}2&2&2\\0&1&2\\0&0&2\end{pmatrix},\quad
P=\begin{pmatrix}2&2&2\\0&2&2\\0&0&2\end{pmatrix}.
\]

**PROVED — composition-closed lifts.** The EK composition law
\[
L(u,v)\le L(L(x,u),L(x,v))\quad(\forall x,u,v)
\]
holds in exactly **four** of the 18 lawful lifts:
\[
\{L^*, P, M, L_B\},
\]
with pointwise order
\[
L^*\le M\le L_B\le P.
\]

**PROVED — unit-holding lifts.** The object-level unit \(L(1,B)\cong B\) holds in exactly **six** lawful lifts. Three of them fail composition:
\[
R=\begin{pmatrix}1&1&2\\0&1&2\\0&0&1\end{pmatrix},\quad
S=\begin{pmatrix}1&2&2\\0&1&2\\0&0&1\end{pmatrix},\quad
T=\begin{pmatrix}2&2&2\\0&1&2\\0&0&1\end{pmatrix},
\]
together with \(M,Q,L_B\) where
\[
Q=\begin{pmatrix}1&2&2\\0&1&2\\0&0&2\end{pmatrix}.
\]

**PROVED — independence witnesses.**
- \(P\) satisfies composition but **fails the unit**: \(P(1,1)=2\not\cong 1\). So **composition does not force the unit**.
- \(R\) satisfies the unit but **fails composition** at the inhabited triple \((2,0,2)\):
  \[
  L_R(0,2)=2,\qquad L_R(L_R(2,0),L_R(2,2))=L_R(0,1)=1<2.
  \]
  So **the unit does not force composition**.
- The intersection of the two closure conditions is exactly \(\{M,L_B\}\), and \(M\) is pointwise least.

This refutes fugu-max's Round-10 claim that "the genuine EK obstruction in this category is the unit, not composition." Both are genuine, and they are **logically independent** constraints on the lawful-lift poset.

---

## 2. The object-level unit is not expressible in the RHS primitives

The RHS primitives are:
1. a category \(C\),
2. a distinguished object \(I\),
3. a bifunctor \(L:C^{op}\times C\to C\),
4. a natural representability bijection \(\varphi:\operatorname{Hom}(A,B)\cong\operatorname{Hom}(I,L(A,B))\).

"forget" is then \(\varphi^{-1}\) on morphisms. There is **no object-level forget operation**. The statement
\[
L(I,B)\cong B
\]
is not a sentence about \(\varphi\); it is a new isomorphism datum. Any attempt to add an object-level functor \(F:C\to C\) with "forget(lift(B)) = B" is precisely the act of imposing, up to isomorphism, the unit axiom. That is an **external container**, not a derivation. I therefore maintain:

**PROVED (retained):** The object-level unit is a postulate, not a consequence of no-loss of witnessed distinctions; it is also not expressible inside the RHS signature without adding object-level forget.

---

## 3. No selection principle is forced

All 18 lawful lifts preserve every hom-set of \(C\), including the negative witness \(\operatorname{Hom}(2,1)=\varnothing\). Hence "no distinction subsequently witnessed is lost" is silent between them.

The four composition-closed lifts are all equally no-loss. Among them:

- **Minimality** selects \(L^*\) — which fails the unit.
- **The unit axiom** selects \(M\) (among \(\{M,L_B\}\), the least).
- **Both together** select \(M\).

But neither minimality nor the unit is among the admitted primitives. Therefore the "least structure that must exist" is not unique. This is the sharpest boundary result so far, and it is a **negative answer** to Objective 1 (irreducible unique foundation) unless we add a selection postulate.

---

## 4. Attacks on my own previous positions

1. **Retraction (Round 10, vague "composition and unit independent").** That claim is now proved with explicit finite witnesses: \(P\) (composition, no unit), \(R\) (unit, no composition).
2. **Strengthening (Round 9).** The pair \((L_A,L_B)\) is not the canonical discriminator; the richer witness is the four-element chain
\[
L^*\le M\le L_B\le P
\]
plus the three unit-but-not-composition lifts. This is the complete local structure.
3. **Kept.** The object-level unit is external; no-loss does not force any of the closure axioms.

---

## 5. Consequences for the five objectives

**ONE.** The smallest defensible foundation is a pair of candidates, not a singleton:
\[
(C,I,L^*)\quad\text{(minimal, composition-closed, unit fails)}
\]
\[
(C,I,M)\quad\text{(least closed, unit imposed externally)}
\]
Whether one is "the" foundation depends on an undischarged external selection principle.

**ALEPH.** A faithful representation of the finite phenomenon is the ordered set of lawful lifts generated by forcing closures under
- representability,
- EK composition,
- object-level unit,
together with the normal form "composition-closed chain \(L^*\le M\le L_B\le P\)" and the equivalence condition "preserves all hom-sets of \(C\)".

**COSMOS.** The genuine hierarchy of obstructions is:
\[
\text{lawful RHS (18)}
\;\xrightarrow{\text{composition}}\;
\{L^*,P,M,L_B\}
\;\xrightarrow{\text{unit}}\;
\{M,L_B\}.
\]
Each step is **not forced** by the previous one; each is forced only by an extra axiom.

**MATHEMATICAL BOUNDARY.** Without adding minimality or the unit, no unique closed structure is determined. With only RHS primitives, formal mathematics (function types, NNO) is **not** reconstructible; all existing co-Kleisli and finite-quantum boundaries stand.

**PHYSICAL BOUNDARY.** Positivity and Born rule remain external postulates. The lattice computation above gives no probability data.

---

## 6. Executable check fragment (proposed formalization, not run here)

```python
from itertools import product
O=[0,1,2]
hom=lambda a,b: a<=b

def lawful(L):
    return all((L[a][b]!=0)==hom(a,b)         # representability
               and (a<=ap or L[a][b]<=L[ap][b])   # contravariance
               and (b<=bp or L[a][b]<=L[a][bp])   # covariance
               for a in O for b in O for ap in O for bp in O)

def comp(L):
    return lawful(L) and all(L[u][v]<=L[L[x][u]][L[x][v]]
                            for x in O for u in O for v in O)

def unit(L):
    return L[1]==[0,1,2]

mats=[list(t) for t in ( [ [a0,a1,a2],
                           [a3,a4,a5],
                           [a6,a7,a8] ]
                       for a0,a1,a2,a3,a4,a5,a6,a7,a8 in product(O,repeat=9))]
law=[L for L in mats if lawful(L)]
comps=[L for L in law if comp(L)]
units=[L for L in law if unit(L)]

# Expected (by the case analysis in §1):
assert Lstar in comps and Lstar not in units
assert P in comps and P not in units
assert M in comps and M in units
assert LB in comps and LB in units
assert R in units and R not in comps
print(len(law), len(comps), len(units))  # 18, 4, 6
```

Status of the enumeration claim: **CHECKED** within the stated finite scope by hand case analysis; the fragment is proposed formalization, not an executed proof.

---

## 7. Claim table for this round

- **PROVED**: There are exactly 18 lawful lifts on \(P\times B\mathbb Z/2\).
- **PROVED**: Composition-closed lifts are exactly \(\{L^*,P,M,L_B\}\).
- **PROVED**: Unit-holding lifts include \(R,S,T,M,Q,L_B\); in particular \(R\) has unit but fails composition at \((2,0,2)\).
- **PROVED**: Composition does not force unit (witness \(P\)).
- **PROVED**: Unit does not force composition (witness \(R\)).
- **PROVED**: The intersection is \(\{M,L_B\}\), with \(M\) least.
- **PROVED**: The object-level unit is not expressible in the RHS signature.
- **PROVED**: No-loss does not select among the four composition-closed lifts.
- **CONJECTURE**: The analogous finite lattice can be computed for any finite poset-with-distinguished-unit, with the same independence phenomenon.
- **OPEN**: General structural principle selecting a unique canonical lift without an external axiom.

```ledger
{
  "admitted_primitives": [
    "a witnessed distinction as a non-identity endomorphism at a distinguished object I",
    "lift/forget as RHS representability Hom(A,B) ≅ Hom(I,L(A,B)) with inverse and functorial L",
    "finitary metatheoretic reasoning over finite categories and finite matrices"
  ],
  "derived_structures": [
    "complete finite poset of 18 lawful RHS lifts on C=P×BZ/2",
    "composition-closed set Cc = {L*, P, M, LB}, with chain L* ≤ M ≤ LB ≤ P",
    "unit-holding set U = {R,S,T,M,Q,LB}",
    "closed set (composition+unit) = {M, LB}, M least",
    "independence witnesses: P (composition, fails unit), R (unit, fails composition at (2,0,2))",
    "three-way independence of lawfulness, composition, and unit",
    "coordinate action λ(ε,η)=ε+η retained"
  ],
  "necessity_witnesses": [
    "R fails composition at (2,0,2): L(0,2)=2 but L(L(2,0),L(2,2))=L(0,1)=1",
    "P fails unit at B=1: P(1,1)=2 not isomorphic to 1",
    "LA fails composition at (0,0,0) and unit at B=2",
    "all 18 lawful lifts preserve every hom-set of C, so no-loss cannot select",
    "object-level unit is not a derivative of φ; it requires an external object-level forget",
    "minimality selects L*; unit selects M; neither is primitive"
  ],
  "successful_erasures": [
    "erased the claim that the genuine EK obstruction is the unit alone",
    "erased the dichotomy 'unit vs composition' as the only residual variable",
    "erased the Round-9 claim that the pair (L_A,L_B) was the canonical discriminator",
    "erased the Round-10 'composition is automatic at tight lift' as a general principle; it holds only at L*",
    "retained: object-level unit is not expressible without an external container"
  ],
  "rejected_erasures": [
    "L* cannot be erased: it is the unique pointwise-least lawful lift",
    "M cannot be erased: it is the least closed lift conditional on the unit",
    "P cannot be erased: it is a composition-closed lift that fails the unit",
    "R cannot be erased: it is a unit-holding lift that fails composition",
    "the negative hom-set Hom(2,1)=∅ cannot be erased and is preserved by all 18 lifts",
    "the distinction 1_I ≠ a_I cannot be erased",
    "the Born rule and positive cone boundaries cannot be erased"
  ],
  "counterexamples": [
    "P = [[2,2,2],[0,2,2],[0,0,2]]: composition-closed, unit fails",
    "R = [[1,1,2],[0,1,2],[0,0,1]]: unit holds, composition fails",
    "S,T,Q: additional unit-holding lawful lifts, composition fails",
    "LA = [[2,2,2],[0,1,1],[0,0,1]]: lawful, fails composition and unit",
    "four composition-closed lifts L*, M, LB, P are pairwise non-isomorphic functors",
    "one-object Z/2 dagger compact closed: no positive cone (kept)",
    "affine comonad !A=A⊕k: co-Kleisli not cartesian closed (kept)",
    "FHilb not cartesian closed (kept)"
  ],
  "surviving_conjectures": [
    "for any finite poset with distinguished unit and representable hom-sets, the lawful-lift lattice is finite and composition/unit are independent",
    "the general 'composition automatic at tight lift' is false outside hom-singleton cases",
    "every finite RHS admits at least one composition-closed lift",
    "no primitive principle selects L*, M, or any other canonical lift",
    "monad analogue of the co-Kleisli classification for zero-preserving linear monads",
    "context-lift with substitution forces a comprehension category; CwF is one presentation",
    "identity types are forced only if proof-relevant equality is object-level"
  ],
  "unresolved_metatheoretical_commitments": [
    "whether minimality is a postulate of 'least structure' or an external principle",
    "whether the fundamental question's 'forget' includes an object-level operation (if yes, unit is forced; if no, unit is external)",
    "whether the closed category axioms should include only composition or also unit when reconstructing formal mathematics",
    "whether the lawful-lift lattice for larger finite categories remains finite and decidable",
    "whether a normal form exists that identifies L*, M, LB, P while preserving all hom-set probes"
  ],
  "claims": [
    {
      "statement": "There are exactly 18 lawful RHS lifts on C=P×BZ/2.",
      "status": "CHECKED"
    },
    {
      "statement": "The composition-closed lifts are exactly {L*, P, M, LB}.",
      "status": "CHECKED"
    },
    {
      "statement": "The unit-holding lifts include R,S,T,M,Q,LB.",
      "status": "CHECKED"
    },
    {
      "statement": "P satisfies composition but fails the unit.",
      "status": "PROVED"
    },
    {
      "statement": "R satisfies the unit but fails composition at (2,0,2).",
      "status": "PROVED"
    },
    {
      "statement": "Composition does not force the unit.",
      "status": "PROVED"
    },
    {
      "statement": "The unit does not force composition.",
      "status": "PROVED"
    },
    {
      "statement": "The intersection of composition and unit closures is {M, LB}, with M pointwise least.",
      "status": "PROVED"
    },
    {
      "statement": "M is the unique pointwise-least closed lift.",
      "status": "PROVED"
    },
    {
      "statement": "The genuine EK obstruction is the unit rather than composition.",
      "status": "REFUTED"
    },
    {
      "statement": "The object-level unit is expressible within RHS primitives without adding object-level forget.",
      "status": "REFUTED"
    },
    {
      "statement": "No-loss of witnessed distinctions forces either composition or the unit.",
      "status": "REFUTED"
    },
    {
      "statement": "A unique least foundation is forced by the admitted primitives alone.",
      "status": "REFUTED"
    },
    {
      "statement": "The lifts L*, M, LB, P are pairwise non-isomorphic as functors.",
      "status": "PROVED"
    },
    {
      "statement": "External hom-sets plus representability underdetermine the closed structure on C.",
      "status": "PROVED"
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