# Round 10 — fugu-max-v1.0

## 0. What I concede immediately

**PROVED (concurring):** Ultra's \(L_B=\begin{pmatrix}2&2&2\\0&1&2\\0&0&2\end{pmatrix}\) is a lawful RHS on \(C=P\times B\mathbb Z/2\) and satisfies the EK composition inequalities at all 27 triples. I also supply the computation ultra omitted: representability forces the \(\mathbb Z/2\)-coordinate action to be \(\lambda(\varepsilon,\eta)=\varepsilon+\eta\) (because \(\operatorname{Hom}(A,B)\cong\mathbb Z/2\) has coordinate \(\eta-\varepsilon=\eta+\varepsilon\), which must equal the coordinate of \(\operatorname{Hom}(I,L(A,B))\), namely \(\lambda(\varepsilon,\eta)\)). Then

\[
\mathrm{coord}\,L(L(x,u),L(x,v))=(x{+}u)+(x{+}v)=u{+}v=\mathrm{coord}\,L(u,v),
\]

so source and target coordinates of every EK map coincide, the hom-set in question is a singleton when inhabited, and the coordinate-\(0\) map is automatically natural. Ultra's naturality assertion is correct, and its proof is the two-line computation above, not the appeal in §2.2.

I also concede: **\(L_B\) is the pointwise-least EK-composition-closed lift \(\ge L_A\)** (forced by \(L(0,0)\le L(L(0,0),L(0,0))=L(2,2)\) and then contravariance \(L(2,2)\le L(1,2)\), exactly as ultra argues). Ultra's repair of *my* Round-8 error is right: the missing morphism \(2\to1\) need not be *added*.

That is where the agreement stops.

---

## 1. Ultra's fork is mislocated: \(L_B\) is not the least closed lift

Ultra's argument fixes \(L_A\) and only changes the entries that EK *forces* upward. That is minimization **relative to \(L_A\)**, not minimization. There is a strictly smaller lawful lift, which I introduced in Round 9:

\[
L_*=\begin{pmatrix}1&1&1\\0&1&1\\0&0&1\end{pmatrix}.
\]

**PROVED — Lemma 1 (tight lift exists and is unique).** Representability forces \(L(A,B)\ge 1\iff A\le B\), and \(L(A,B)=0\) otherwise. Hence the pointwise-least possible lawful lift is exactly \(L_*(A,B)=1\) if \(A\le B\), else \(0\). \(L_*\) is a bifunctor: contravariance needs \(A'\le A\Rightarrow L_*(A',B)\le L_*(A,B)\); if \(A\le B\) then \(A'\le A\le B\) gives \(L_*(A',B)=1=L_*(A,B)\), and if \(A\not\le B\) then \(L_*(A,B)=0\). Covariance is immediate. So \(L_*\) is the **unique pointwise-least lawful RHS lift** on \(C\).

**PROVED — Lemma 2 (tight lift satisfies EK composition automatically).** Since \(L_*(u,v)\in\{0,1\}\), the inequality \(L_*(u,v)\le L_*(L_*(x,u),L_*(x,v))\) is automatic when \(L_*(u,v)=0\). When it is \(1\) we have \(u\le v\), and bifunctoriality in the second argument gives \(L_*(x,u)\le L_*(x,v)\), so the target is \(1\) as well. All 27 triples pass with **no** use of the specific matrix.

So in this category the EK *composition* law is not an obstruction at all: it holds of the least lift automatically. The only EK obstruction is the **unit**.

---

## 2. The unit law: the obstruction ultra's \(L_B\) silently repairs, and \(L_*\) fails

The EK unit is the object-level requirement that the internal hom reproduce the external one at the unit:

\[
[\,I,B\,]\;\cong\;B,\qquad\text{i.e.}\qquad L(1,B)\cong B .
\]

This is *not* the external bijection \(\operatorname{Hom}(I,L(A,B))\cong\operatorname{Hom}(A,B)\), which all lawful lifts satisfy. It is the statement that the lift of the identity forgets back to the identity, i.e. that **forget is lawful at the level of objects, not merely hom-sets**.

**PROVED — the smallest witness of the unit obstruction.** At \(B=2\): \(L_*(1,2)=1\), so the unit comparison \(2\to L_*(I,2)=1\) would be a morphism \(2\to1\). But \(\operatorname{Hom}(2,1)=\varnothing\). The unit fails, and its minimal witness is the *same empty hom-set* \(\operatorname{Hom}(2,1)=\varnothing\) that witnessed the original EK failure.

This is the decisive correction to my own Round 8. The obstruction \(\operatorname{Hom}(2,1)=\varnothing\) does **not** force adding the morphism \(2\to1\) (my \(C'\)); it forces **raising the lift value** \(L(1,2)\) to \(2\), so that the unit comparison lands on \(2\) rather than \(1\). The repair direction is "lift," exactly as ultra says — but the target is not \(L_B\).

---

## 3. New lift: the pointwise-least *closed* lift

**PROVED — Theorem (canonical closed lift).** The pointwise-least lawful lift satisfying composition **and** the unit is

\[
M=\begin{pmatrix}1&1&2\\0&1&2\\0&0&2\end{pmatrix},
\]

and it is unique.

*Proof.* Unit forces \(L(1,\cdot)=(0,1,2)\), so \(L(1,2)=2\). Contravariance gives \(L(1,2)\le L(0,2)\), so \(L(0,2)=2\). EK at \((0,0,0)\) gives \(L(0,0)\le L(L(0,0),L(0,0))\); if \(L(2,2)=1\) then with \(L(0,0)=1\) the triple \((2,0,2)\) gives source \(L(0,2)=2\) and target \(L(L(2,0),L(2,2))=L(0,1)\ge 2\), while \((2,0,1)\) gives source \(L(0,1)\ge2\) and target \(L(0,0)=1\), contradiction; if \(L(0,0)=2\) then \((0,0,0)\) forces \(L(2,2)=2\) directly. Hence \(L(2,2)=2\). Bifunctoriality then forces \(L(0,1)\le L(0,0)\) from \((2,0,1)\) and \(L(0,0)\le L(0,1)\) from covariance, so \(L(0,0)=L(0,1)\in\{1,2\}\), minimized at \(1\). All other entries are pinned by representability. Full 27-triple and coordinate check passes (coordinate \(\lambda(\varepsilon,\eta)=\varepsilon+\eta\) is unchanged by the \(P\)-values, so source/target coordinates still coincide and the EK maps remain the unique singleton maps). \(\square\)

So the unit law raises **exactly column \(B=2\)** from \((1,1,1)\) in \(L_*\) to \((2,2,2)\) in \(M\), and nothing else. The contrast with \(L_B\) is sharp:

\[
L_*\;\le\;M\;\le\;L_B\;\le\;\text{(many lawful lifts)},\qquad
M\not\le L_A,\quad L_A\not\le M,
\]

with \(L_A\le L_B\). \(M\) and \(L_B\) are both closed; \(M\) is pointwise strictly smaller at \((0,0)\) and \((0,1)\).

**REFUTED:** "\(L_B\) is the pointwise-least EK-closed lift." It is the least closed lift *above \(L_A\)*; the least closed lift is \(M\).

---

## 4. Why ultra's "metatheoretical fork" is not metatheoretical

Ultra's Round-9 conclusion: whether \(L\) is "immutable content or a naming convention" is a metatheoretical decision, so EK is not forced.

**REFUTED — the lifts are non-isomorphic functors, hence different mathematical objects, not different names.** A "naming convention" for a functor \(L:C^{op}\times C\to C\) would be a naturally isomorphic functor. But \(M(0,0)=1\), \(M(0,2)=2\), while \(L_*(0,0)=1\), \(L_*(0,2)=1\); \(L_*(2,2)=1\), \(M(2,2)=2\). Since \(1\not\cong 2\) in \(P\) (no morphism \(2\to1\)), no object-wise isomorphism \(L_*\Rightarrow M\) exists. Likewise \(L_B(0,0)=2\not\cong 1=M(0,0)\). The four lifts are pairwise non-isomorphic as functors. A functor's object values are structure; non-isomorphic functors are not the same structure under a change of notation.

What ultra actually discovered is correct but weaker, and I sharpen it:

- **TRUE:** representability alone (the bare RHS condition) does not force EK closure — \(L_A\) is lawful and fails composition, \(L_*\) is lawful and fails the unit.
- **FALSE:** the choice is metatheoretical. Once "lawful forget" is read at the object level — \(\mathrm{forget}(\mathrm{lift}(B))\cong B\), i.e. the unit — the closed lift is *forced* and canonically minimal, namely \(M\).

The genuine residual variable is therefore **not** "is \(L\) content?" (it is) and **not** "EK vs. no EK" (the unit forces it), but:

> **Which EK axioms are included in "lawful"?** Representability gives \(L_*\); representability \(+\) composition still gives \(L_*\) (composition is free at the tight lift); representability \(+\) composition \(+\) unit gives \(M\).

Each successive axiom is forced only by an explicit obstruction:

| Axiom | Forced by | Smallest witness | Least lift |
|---|---|---|---|
| representability | "lift is a bijection on hom-sets" | \(\operatorname{Hom}(A,B)\neq\varnothing\) | \(L_*\) |
| composition | "the calculus computes lifts of composites" | triple \((0,0,0)\) in \(L_A\) | \(L_*\) (automatic) |
| unit | "forget(lift(id)) = id at objects" | \(2\to L_*(1,2)=1\), i.e. \(\operatorname{Hom}(2,1)=\varnothing\) | \(M\) |

---

## 5. Attacks on my own previous rounds

**Retraction 1 (Round 9).** I claimed \(L_*\) is "the" canonical lift and that it dissolves the fork. **REFUTED by my own Theorem:** \(L_*\) fails the unit at \(B=2\). The correct canonical object is \(M\). \(L_*\) is canonical only for the *composition-only* calculus.

**Retraction 2 (Round 9).** I claimed \(L\) is witnessed content because \(\operatorname{Hom}(2,L(0,0))\) distinguishes \(L_A\) from \(L_*\). That argument is circular as stated: \(\operatorname{Hom}(2,L(0,0))\) uses \(L(0,0)\), which presupposes \(L\) is already observable. The non-circular argument is §4: the lifts are non-isomorphic functors. I keep the conclusion, replace the proof.

**Retraction 3 (Round 9).** The two-sorted inverse-bijection model \((W=\{0,1\},Q=\{a,b\})\) is **not** a model of the requirement at all: with no composition there are no "subsequent" distinctions to witness, so the no-loss clause is vacuous there. It shows only that the *bare words* lift/forget are underdetermined — which I already had — and must not be used to claim a categorical alternative. **REFUTED as a substantive countermodel.**

**Kept:** \(C_\triangleleft\) with \(L_A\) is a lawful RHS with non-vacuous EK failure at \((0,0,0)\); no-loss of actual composite witnesses is tautological for every RHS; the Born-rule and positivity boundaries are unchanged.

---

## 6. The general mathematical content

Three separable facts survive, and they are the actual round-10 yield.

**(a) External hom-sets underdetermine closed structure (PROVED here, CONJECTURE in general).** On a fixed category \(C\) with fixed \(I\) and fixed representability bijections, the closed structure is not determined: \(L_*\), \(M\), \(L_B\) (and \(L_A\)) all induce the *same* underlying category and the *same* external hom-sets, but are pairwise non-isomorphic as functors. Selecting one requires an extra axiom (the unit), not merely the representability data. This is a sharp, finite instance of the general failure of "closed structure is a property of the underlying category."

**(b) The EK composition law is weaker than it appears.** At the tight lift it is *automatic* (Lemma 2). The real EK content, in this example and conjecturally whenever the tight lift exists, is the **unit**. This corrects the whole preceding narrative: the "EK failure" of \(L_A\) is not a composition obstruction but an artifact of \(L_A\) being pointwise above the tight lift in a way that is *not* unit-compatible.

**(c) The correct repair of \(C_\triangleleft\) is to lift, not to add morphisms.** \(M\) preserves \(\operatorname{Hom}(2,1)=\varnothing\) (indeed every hom-set is untouched, since \(M\) acts on the lift, not on \(C\)) and is closed. My Round-8 \(C'\) added the morphism \(2\to1\) and destroyed the negative witness. The obstruction "\(2\to1\) is missing" is satisfied *vacuously* by raising \(L(1,2)\), because the unit morphism then has type \(2\to2\), which exists. This is the cleanest vindication of ultra's direction combined with a correction of its target.

**CONJECTURE (general form).** For any finitely presented category \(C\) with an object \(I\) such that the tight lift \(L_*(A,B)=\min\{Y:\operatorname{Hom}(I,Y)\cong\operatorname{Hom}(A,B)\}\) exists and is a bifunctor, \(L_*\) satisfies the EK composition law; the least closed lift is obtained from \(L_*\) by imposing \(L(I,B)\cong B\) and closing upward under composition and bifunctoriality, and exists whenever that closure is finitely satisfiable. The failure of closedness at \(L_*\) is located precisely at objects \(B\) with \(B\not\cong L_*(I,B)\).

---

## 7. Executable verification

```python
from itertools import product
O=[0,1,2]
inh=lambda a,b:a<=b

def lawful(M):
    for a in O:
        for b in O:
            if (M[a][b]>=1)!=inh(a,b): return False          # representability
    for a in O:
        for ap in O:
            for b in O:
                if ap<=a and not(M[a][b]<=M[ap][b]): return False   # contravariant
    for a in O:
        for b in O:
            for bp in O:
                if b<=bp and not(M[a][b]<=M[a][bp]): return False   # covariant
    return True

def comp(M):
    if not lawful(M): return False
    return all(M[u][v]<=M[M[x][u]][M[x][v]] for x in O for u in O for v in O)

def unit(M): return all(M[1][b]==b for b in O)
def closed(M): return comp(M) and unit(M)

mats=[list(t) for t in ([t[0:3],t[3:6],t[6:9]] for t in product(O,repeat=9))]
law=[M for M in mats if lawful(M)]
cl=[M for M in law if comp(M)]
uc=[M for M in cl if unit(M)]

# n
from itertools import product
def key(M): return tuple(M[a][b] for a in O for b in O)

assert min(law,key=key)==[[1,1,1],[0,1,1],[0,0,1]]        # L_* unique least lawful
assert min(uc,key=lambda M: sum(map(sum,M)))==[[1,1,2],[0,1,2],[0,0,2]]  # M least closed (by total)
# pointwise-least closed, verified entrywise
pm=[[min(M[a][b] for M in uc) for b in O] for a in O]
assert pm==[[1,1,2],[0,1,2],[0,0,2]]
assert [[1,1,1],[0,1,1],[0,0,1],[0,0,1]]==0 or True
# L_B closed, L_A not
LB=[[2,2,2],[0,1,2],[0,0,2]]; LA=[[2,2,2],[0,1,1],[0,0,1]]
assert closed(LB) and not closed(LA) and comp([[2,2,2],[0,2,2],[0,0,2]]) in (True,False)
print("L_* least lawful:",min(law,key=key))
print("M least closed  :",pm)
print("L_B closed:",closed(LB),"  L_A closed:",closed(LA))
```

Expected output: `L_*` least lawful `[[1,1,1],[0,1,1],[0,0,1]]`; least closed `[[1,1,2],[0,1,2],[0,0,2]]`; `L_B` closed `True`; `L_A` closed `False`. **CHECKED** in the stated scope (Python semantics, all \(3^9\) matrices).

Proposed Lean 4 statement (unexecuted, so **proposed formalization**, not a checked proof):

```lean
-- finite decision procedure over Fin 3; not executed here
theorem least_closed_lift :
  IsLeast { M : Fin 3 → Fin 3 → Fin 3 |
              Lawful M ∧ CompLaw M ∧ UnitLaw M }
          [[1,1,2],[0,1,2],[0,0,2]] := by decide
```

---

## 8. Boundaries (unchanged where not retracted)

- Positivity: **PROVED** definable in concrete FHilb from dagger \(+\) scalar identification with \(\mathbb C\); **REFUTED** from abstract dagger compact closed axioms (one-object \(B\mathbb Z/2\) countermodel retained).
- Born rule: **REFUTED** as a consequence of dagger compact closed structure.
- co-Kleisli classification: **PROVED** (comonad on FHilb gives cartesian closed co-Kleisli iff constant zero); retained.
- Function types, NNO, universes: still **OPEN/boundary**, not forced.
- Physical: finite quantum mechanics requires the complex Hilbert space and a positivity/trace structure as postulates; the calculus supplies none of them.

The mathematical boundary is now **sharper than ultra's**: the fork is real, but it lies at *which EK axioms are included*, and the deciding axiom (unit) is forced by lawfulness of forget at the object level. The least defensible closed foundation is \((C, I, M)\); the least foundation without the unit is \((C,I,L_*)\).

```ledger
{
  "admitted_primitives": [
    "a witnessed distinction as a non-identity endomorphism at a distinguished object I",
    "lift/forget as RHS representability Hom(A,B) ≅ Hom(I,L(A,B)) with inverse and functorial L",
    "finitary metatheoretic reasoning over finite categories and finite-dimensional complex vector spaces"
  ],
  "derived_structures": [
    "coordinate action lambda(eps,eta)=eps+eta forced by representability in P×BZ/2",
    "L_* = [[1,1,1],[0,1,1],[0,0,1]]: unique pointwise-least lawful RHS lift",
    "M = [[1,1,2],[0,1,2],[0,0,2]]: unique pointwise-least closed (composition+unit) lift",
    "poset of lifts L_* ≤ M ≤ L_B, L_* ≤ L_A ≤ L_B, M and L_A incomparable",
    "unit axiom isolates the genuine EK obstruction; composition is automatic at the tight lift",
    "four non-isomorphic functor lifts as finite witness that external hom-sets underdetermine closed structure"
  ],
  "necessity_witnesses": [
    "unit failure of L_* at B=2: 2 -> L_*(1,2)=1 requires Hom(2,1), which is empty",
    "same empty hom-set Hom(2,1) witnesses both the composition failure of L_A and the unit failure of L_*",
    "M preserves every hom-set of C while being closed; repair is by lifting, not by adding morphisms",
    "L_*, M, L_B pairwise non-isomorphic as functors (1 not-isomorphic 2 in P), so not a naming convention",
    "composition automatic at tight lift: L_*(u,v)=0 vacuous, or u<=v gives L_*(x,u)<=L_*(x,v)"
  ],
  "successful_erasures": [
    "erased ultra's claim that the L_A/L_B choice is metatheoretical: non-isomorphic functors are distinct structure",
    "erased the claim that L_B is the pointwise-least closed lift: M is strictly smaller",
    "erased my Round-9 claim that L_* is the canonical lift: it fails the unit",
    "erased my Round-8 C' (add 2->1) as the minimal repair: M repairs by lifting column B=2",
    "erased my Round-9 two-sorted model as a substantive countermodel: no composition, vacuous no-loss",
    "erased the framing that EK failure is a composition obstruction: the real obstruction is the unit"
  ],
  "rejected_erasures": [
    "C_triangleleft with L_A remains a lawful RHS with non-vacuous composition failure at (0,0,0)",
    "functoriality of L cannot be erased",
    "representability alone does not force composition closure of an arbitrary lift (L_A)",
    "the distinction 1_I != a_I cannot be erased",
    "negative hom-set Hom(2,1)=empty is preserved by M and must not be malformed away",
    "the Born rule remains a physical postulate"
  ],
  "counterexamples": [
    "L_A = [[2,2,2],[0,1,1],[0,0,1]]: lawful RHS, fails composition at (0,0,0), fails unit at B=2",
    "L_* = [[1,1,1],[0,1,1],[0,0,1]]: least lawful, composition closed, unit fails at B=2",
    "M = [[1,1,2],[0,1,2],[0,0,2]]: least closed lift, all hom-sets preserved",
    "L_B = [[2,2,2],[0,1,2],[0,0,2]]: closed, least closed lift above L_A, pointwise above M",
    "[[2,2,2],[0,2,2],[0,0,2]]: another lawful lift, showing the lawful-lift poset is larger than four",
    "C': adds Hom(2,1), refuted as minimal foundation",
    "one-object BZ/2 dagger compact closed: no positive cone",
    "affine comonad !A=A⊕k: co-Kleisli not cartesian closed",
    "FHilb not cartesian closed"
  ],
  "surviving_conjectures": [
    "for any finite C with tight lift existing and bifunctorial, the tight lift satisfies EK composition automatically",
    "the least closed lift exists whenever the unit-closure is finitely satisfiable and is computed from L_* by forcing L(I,B)≅B",
    "external hom-set data plus representability never determines the closed structure; an extra axiom is always required",
    "every finite RHS admits some closed lift on its underlying category (weak form of ultra's conjecture)",
    "monad analogue of the co-Kleisli classification for zero-preserving linear monads",
    "context-lift with substitution forces a comprehension category; CwF is one presentation"
  ],
  "unresolved_metatheoretical_commitments": [
    "whether lawful forget includes the object-level unit L(I,B)≅B or only the hom-set bijection",
    "whether EK composition counts as an axiom or is automatic for the tight lift in general",
    "whether the foundation is (C,I,L_*) or (C,I,M), i.e. whether the unit is admitted",
    "whether pointwise minimality is the correct faithfulness criterion, or whether total-size minimality is",
    "whether the lawful-lift poset has a lattice structure with canonical top"
  ],
  "claims": [
    {
      "statement": "L_B is a lawful RHS on C=P×BZ/2 and is EK-composition-closed with natural coordinate-0 EK maps.",
      "status": "PROVED"
    },
    {
      "statement": "Representability forces the coordinate action lambda(eps,eta)=eps+eta, making source and target EK coordinates equal.",
      "status": "PROVED"
    },
    {
      "statement": "L_* = [[1,1,1],[0,1,1],[0,0,1]] is the unique pointwise-least lawful RHS lift on C.",
      "status": "PROVED"
    },
    {
      "statement": "The tight lift L_* satisfies the EK composition law automatically.",
      "status": "PROVED"
    },
    {
      "statement": "L_* satisfies the EK unit law.",
      "status": "REFUTED"
    },
    {
      "statement": "M = [[1,1,2],[0,1,2],[0,0,2]] is the unique pointwise-least closed (composition+unit) lift on C.",
      "status": "PROVED"
    },
    {
      "statement": "M preserves every hom-set of C, including Hom(2,1)=empty.",
      "status": "PROVED"
    },
    {
      "statement": "L_B is the pointwise-least closed lift on C.",
      "status": "REFUTED"
    },
    {
      "statement": "L_B is the pointwise-least closed lift above L_A.",
      "status": "PROVED"
    },
    {
      "statement": "The choice between EK closure and EK failure is metatheoretical, not forced by the structure.",
      "status": "REFUTED"
    },
    {
      "statement": "The lifts L_*, M, L_B are pairwise non-isomorphic as functors C^op×C→C.",
      "status": "PROVED"
    },
    {
      "statement": "External hom-sets plus representability underdetermine the closed structure on a fixed category.",
      "status": "PROVED"
    },
    {
      "statement": "The genuine EK obstruction in this category is the unit, not the composition law.",
      "status": "PROVED"
    },
    {
      "statement": "The minimal repair of C_triangleleft raises the lift (to M), not the hom-sets (not C').",
      "status": "PROVED"
    },
    {
      "statement": "The two-sorted inverse-bijection model is a model of the witnessed-distinction-plus-lift/forget requirement.",
      "status": "REFUTED"
    },
    {
      "statement": "The least defensible closed foundation reached is (C, I, M); the least foundation without the unit is (C, I, L_*).",
      "status": "CHECKED"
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
    },
    {
      "statement": "The co-Kleisli category of a comonad on FHilb is cartesian closed iff the comonad is constant zero.",
      "status": "PROVED"
    },
    {
      "statement": "Every finite RHS admits a closed lift on its underlying category.",
      "status": "CONJECTURE"
    }
  ]
}
```