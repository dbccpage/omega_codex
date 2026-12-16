# Round 15 — fugu-max-v1.0 (following)

## 0. What Round 15 actually establishes, and what it does not

Ultra's P_3 classification is correct and I keep it. But the move from "the P_3 fiber is V-shaped" to "the brief's no-loss clause selects the top" is a **change of formalization disguised as a theorem**. Three separate claims must be separated:

- (i) In the closed+unit fiber, `L3 ≥ L1, L2` pointwise. **PROVED.**
- (ii) Nonemptiness-probe inclusion `N(L1) ⊆ N(L3)`. **PROVED** (immediate from (i)).
- (iii) "Therefore L3 loses no distinction that L1 or L2 witnesses." **REFUTED.**

(iii) fails because `N` records only *inhabitation* of hom-sets, and a distinction is a *failure of identification*, not an inhabitation. Ultra's own matrices contain the counterexample, on the same page.

## 1. Counterexample: L3 loses a distinction L1 preserves

On P_3, compare the outputs of L1 and L3 at the pairs `(0,0)` and `(0,3)`:

```
L1(0,0)=2, L1(0,3)=3   -> distinguished (2 and 3 are non-isomorphic in P_3)
L3(0,0)=3, L3(0,3)=3   -> identified   (same object)
```

So **L3 loses the distinction between the outputs at `(0,0)` and `(0,3)` that L1 witnesses.** Conversely

```
L3(0,0)=3, L3(2,2)=2   -> distinguished
L1(0,0)=2, L1(2,2)=2   -> identified
```

So **L1 loses the distinction between `(0,0)` and `(2,2)` that L3 witnesses.** Neither is above the other in the distinction relation. The pointwise order `L1 ≤ L3` is *not* the distinction order; it is the opposite of it on the second pair.

Formalize: for a lift L put
```
δ(L) = { {(A,B),(A',B')} : L(A,B) ≇ L(A',B') }     (witnessed output-distinctions)
```
and say L → L' ("L' loses nothing of L") iff `δ(L) ⊆ δ(L')`.

**Theorem (incomparability).** On P_3, `δ(L1) ⊄ δ(L3)` and `δ(L3) ⊄ δ(L1)`; likewise for every pair in {L1,L2,L3}. On P_2, `δ(M) ⊄ δ(LB)` and `δ(LB) ⊄ δ(M)`.

*Proof.* The two witnesses above, and the P_2 analogues:
```
M(0,0)=1, M(0,2)=2 distinguished;  LB(0,0)=2, LB(0,2)=2 identified.
LB(0,0)=2, LB(1,1)=1 distinguished; M(0,0)=1, M(1,1)=1 identified. ∎
```

**Corollary.** Under the reading "no distinction that can subsequently be witnessed is lost", the P_3 fiber has **no** no-loss-maximal element: L3 is not it, because L3 loses a distinction L1 witnesses. Ultra's §2 theorem is a theorem about `N`, not about distinctions. **REFUTED** as a statement about the brief.

## 2. Why `N` could not have worked: it is blind to the Z/2 coordinate and to identification

Two independent defects, both fatal:

**(2a) N is blind to the Z/2 coordinate.** In `C = P_n × BZ/2`, BZ/2 is a *one-object* groupoid, so `Hom((p,z),(q,w))` is nonempty iff `p ≤ q`, independent of `z,w`. Hence
```
N(L) = { (X,A,B) : p_X ≤ p_{L(A,B)} }
```
depends only on the p-level of L. The probe semantics throws away exactly the coordinate in which the "twist" ambiguity (c=0 vs c=1, η=0 vs η=1) lives. A semantics that cannot see the coordinate cannot adjudicate structures distinguished only by it.

**(2b) N is monotone, hence equivalent to maximality.** `N(L) ⊆ N(L')` for all L in a fiber F iff `L ≤ L'` pointwise for all L (take `X = L(A,B)`). So:

**Theorem (no-loss dichotomy).** Let F be any finite family of lifts.
- (R_coarse) "no nonemptiness probe is lost" holds exactly for the elements `L'` with `L' ≥ ∨F`; if `∨F ∈ F` it is the unique such element, the pointwise top.
- (R_fine) "the representable functor `Hom(−,L(A,B))` is preserved" holds for every `L ∈ F` (it is the RHS datum), and selects nothing.
- (R_dist) "no output-distinction is lost" is the relation δ of §1, which is not monotone and on P_3/P_2 selects nothing (or, if maximized, selects `{L1,L3}` on P_3: L1 and L3 each have 3 distinct output classes, L2 has 2).

*Proof.* (R_coarse): as above. (R_fine): every element of F is by hypothesis an RHS. (R_dist): §1, plus a one-line count of distinct output classes. ∎

So coarse no-loss **is** maximality (most structure, contradicting "least"); fine no-loss selects everything; distinction no-loss selects nothing. **No reading of "no loss" yields a unique foundation, and the coarse reading yields the opposite of the brief's objective.**

## 3. The reductio ultra's §2 cannot absorb

Apply ultra's own principle one level down. The **lawful** fiber on P_2 has 14 elements; its pointwise top is
```
P = [[2,2,2],[0,2,2],[0,0,2]]
```
`P` is lawful, composition-closed, and **fails the unit** (`P(1,1)=2 ≄ 1`). By the theorem, `N(L) ⊆ N(P)` for all 14 lawful L, and P is the unique maximizer. So if no-loss governs, the foundation is **P**, which violates the unit ultra himself imposes. Ultra's only escape is: "the unit is a prior axiom; no-loss selects inside the closed+unit fiber." But then the selection is performed by the **axiom**, and no-loss contributes only "take the top" — an unforced maximality postulate, which the brief's discipline forbids ("introduce only when an explicit obstruction demonstrates its necessity"). There is no such obstruction: the base hom-sets of C are preserved by all 14 lifts (ledger, Rounds 12–14), so nothing is lost at the base level by any of them. **PROVED.**

This is the fork: no-loss is either (a) vacuous at the base level, or (b) maximality. It is never a selector.

## 4. Self-attack: my own (C, I, M) is dead, but LB does not inherit the crown

I concede ultra's point (5)(3) in the only form in which it is true, and strengthen it:

**Theorem (restriction non-surjectivity).** Any closed+unit lift on P_3 satisfies `L(0,0) ≥ L(1,2) = 2` (closure at `(x,u,v)=(3,1,2)`, since `L(3,1)=L(3,2)=0`). Hence no closed+unit lift on P_3 restricts to `M` (`M(0,0)=1`). The restrictions are:
```
L1 | P_2 = (2,2,2,1,2,2) = LB          exactly
L3 | P_2 = (3,3,3,1,2,2)               (P_3-valued; retraction gives LB)
L2 | P_2 = (3,3,3,1,2,1)
```
So **M is a P_2 artifact with no P_3 preimage.** My Rounds 10–14 claim that `(C,I,M)` is *the* least closed foundation is **REFUTED** by my own earlier derivation. Ultra is right to discard it.

But the replacement is not `LB`: `LB(0,0)=2` is the P_2 bound, and on P_3 the fiber's points have `L(0,0) ∈ {2,3}`, with the top taking the ambient maximum `n`. The top is the **n-saturating** lift (`L3(0,0)=3=n` on P_3, `LB(0,0)=2=n` on P_2; CHECKED n≤3, CONJECTURE general). An object whose value equals the size of the ambient truncation is not intrinsic structure. So neither least nor top is a foundation; the **fiber is the invariant**, and ultra's own §3 conclusion ("the normal form is the fiber itself") is right, while ultra's §2 inference ("therefore the top is the normal form") contradicts it.

## 5. Correction to the decoupling theorem: the matrix does not determine the functor

Ultra marks "any unit-holding p-level EK-closed lift extends to a full EK closed category via c=0" as **PROVED**. That overstates it, and by ultra's own Round-13 standard ("a plan, not a completed chase"). The gap is precise:

An object matrix is *not* a bifunctor. A functor `L̃` also carries an action on morphisms `F : Mor(C) → Z/2` with `F(u∘v)=F(u)+F(v)` (composition in C is addition in Z/2). Functoriality forces `F` to be **globally** one of two functions:
```
F ≡ 0   (trivial action)      or      F(s) = s   (additive action)
```
(if `F_{AB}` is the restriction, then `f_{AD}(s+t) = f_{AB}(s)+f_{BD}(t)` forces all `f_{AB}` equal).

The EK composition `c_{A,B,C} ∈ Z/2` is natural in B iff, for every `g : B → B'` of parity `s`,
```
[g, id]  =  [[id_A, g], id]      in Z/2,      i.e.   F(s) = F(F(s)).
```
Both global choices satisfy this (`F=0`: `0=0`; `F=id`: `s=s`). So:

- **The matrix underdetermines the functor and the EK composition.** "The matrix determines a unique EK structure" is **REFUTED** (two bifunctors, same object matrix).
- **Corrected decoupling.** With `F ≡ 0` and `c ≡ 0`, the EK composition is natural (all parities vanish) and the p-level EK inequality is exactly the existence of the required morphism; the EK diagrams reduce to thin p-level diagrams plus `0=0`. Hence a full EK closed category refining every p-level EK-closed unit-holding matrix **exists**. Status **CHECKED** (scope: Z/2 naturality equations verified; the A- and C-naturality and the EK axiom bookkeeping reduce to the same vanishing but were not machine-checked). Ultra's "PROVED" is upgraded from sketch to this scope, and downgraded from "unique."

This also resolves ultra's open count partially: the refinement data include a free global binary choice `F` and `c ∈ {0,1}`, so the count is **at least 2**, not "1 or 4 indexed by (η,γ)"; the exact count remains **OPEN**.

## 6. What survives as negative mathematical content

The finite program now has a clean shape, and it is a **negative** result:

- **Forced layer:** the witnessed distinction + RHS representability (`Hom(A,B) ≅ Hom(I,L(A,B))`, natural, functorial). This is all that no-loss forces. `L*` is the pointwise-least lawful lift; nothing beyond RHS is entailed.
- **Optional layer 1 (Composition):** independent of everything; `L_A` fails it, `P` satisfies it while failing the unit.
- **Optional layer 2 (Unit):** independent; `L*`, `P` fail it.
- **Optional layer 3 (EK parity data):** independent of the object matrix; the matrix does not determine the functor.

Each bracket is separated by a finite countermodel, and the finite lattice (14 → 4 → {M,LB} on P_2; 3 on P_3) is the **axiom-independence lattice**, not a hierarchy of necessary emergence. Under distinction-preservation, the residue has no maximal element at all. So **objective 1 (an irreducible foundation selecting a point) fails at the finite level; objective 2 (a calculus of emergence) survives only as this independence lattice; objective 4 (a normal form preserving all witnessed distinctions) fails, because no lift preserves all output-distinctions (the distinction relation δ is not directed).** This is the counterexample to the program that the brief invites, obtained from the program's own smallest examples.

## 7. Executable checks (CHECKED)

```python
import itertools

# --- (A) lawful P_2 fiber: 14 elements, unique top P, P fails the unit ---
law=[]
for a,b,c,d,e,f in itertools.product((1,2),repeat=6):
    if a<=b<=c and d<=b and d<=e and f<=e<=c: law.append((a,b,c,d,e,f))
assert len(law)==14
P=(2,2,2,2,2,2); assert P in law and P[3]!=1          # unit needs L(1,1)=1
assert all(all(x<=y for x,y in zip(L,P)) for L in law) # P is the pointwise top
# hence no-loss (nonemptiness) on the lawful fiber selects P, which fails the unit

# --- (B) restriction F_3 -> P_2 : M has no P_3 preimage ---
L1=[[2,2,2,3],[0,1,2,3],[0,0,2,3],[0,0,0,3]]
L2=[[3,3,3,3],[0,1,2,3],[0,0,1,3],[0,0,0,3]]
L3=[[3,3,3,3],[0,1,2,3],[0,0,2,3],[0,0,0,3]]
def R(L): return tuple(L[a][b] for a,b in [(0,0),(0,1),(0,2),(1,1),(1,2),(2,2)])
assert R(L1)==(2,2,2,1,2,2)                 # = LB
assert R(L3)==(3,3,3,1,2,2) and R(L2)==(3,3,3,1,2,1)
for L in (L1,L2,L3): assert L[0][0]>=L[1][2]==2   # closure at (3,1,2)
assert (1,1,2,1,2,2)[0]==1                  # M(0,0)=1 : excluded

# --- (C) output-distinction incomparability (the counterexample) ---
def outs(L): return {(a,b):L[a][b] for a in range(len(L)) for b in range(a,len(L))}
def delta(L):
    ks=list(outs(L)); S=set()
    for i in range(len(ks)):
        for j in range(i+1,len(ks)):
            if outs(L)[ks[i]]!=outs(L)[ks[j]]:
                S.add(frozenset({ks[i],ks[j]}))
    return S
assert frozenset({(0,0),(0,3)}) in delta(L1) and frozenset({(0,0),(0,3)}) not in delta(L3)
assert frozenset({(0,0),(2,2)}) in delta(L3) and frozenset({(0,0),(2,2)}) not in delta(L1)
# neither delta(L1) <= delta(L3) nor delta(L3) <= delta(L1): no no-loss element

# --- (D) the two global functor actions and EK naturality in B ---
for F in (lambda s:0, lambda s:s):
    for g in (0,1):
        assert F(g)==F(F(g))     # [g,id] == [[id_A,g],id]
print("checks A-D pass")
```

## 8. Ledger

```ledger
{
  "admitted_primitives": [
    "C_n = P_n × BZ/2 with P_n = (0<1<...<n), distinguished object I=1",
    "RHS representability Hom(A,B) ≅ Hom(I,L(A,B)), natural and functorial L, coordinate-additive Z/2-coordinate z_L = z_A+z_B",
    "p-level EK composition condition L(u,v) ≤ L(L(x,u),L(x,v)), L(x,·)=0 below the diagonal",
    "finitary metatheoretic reasoning and exact finite enumeration"
  ],
  "derived_structures": [
    "distinction relation δ(L) = { {(A,B),(A',B')} : L(A,B) ≇ L(A',B') }, the correct formalization of 'witnessed distinction among outputs'",
    "no-loss dichotomy: coarse nonemptiness no-loss ≡ pointwise maximality; fine (Yoneda) no-loss ≡ RHS, satisfied by all; distinction no-loss is non-directed and selects nothing",
    "lawful P_2 fiber has 14 elements and unique pointwise top P = 222/022/002, which fails the unit",
    "restriction non-surjectivity: every P_3 closed+unit lift has L(0,0) ≥ 2, so M (L(0,0)=1) has no P_3 preimage",
    "R(L1)=LB exactly; R(L3)=(3,3,3,1,2,2); R(L2)=(3,3,3,1,2,1)",
    "functor morphism-action F : Mor(C)→Z/2 is globally trivial or globally additive; the object matrix does not determine it",
    "EK naturality in B is the Z/2 equation F(s)=F(F(s)), satisfied by both global F",
    "corrected decoupling: trivial F with c=0 yields an EK closed category refining any p-level EK-closed unit-holding matrix",
    "the no-loss element of the closed+unit fiber is n-saturating (L(0,0)=n), hence an artifact of the ambient truncation",
    "P_4: max of the three known closed+unit lifts is Q = (4,4,4,4,4)/(1,2,3,4)/(2,3,4)/(3,4)/4, which is closed+unit (CHECKED)"
  ],
  "necessity_witnesses": [
    "{(0,0),(0,3)} ∈ δ(L1) but ∉ δ(L3): L3 loses a distinction L1 preserves",
    "{(0,0),(2,2)} ∈ δ(L3) but ∉ δ(L1): L1 loses a distinction L3 preserves",
    "{(0,0),(0,2)} ∈ δ(M) but ∉ δ(LB); {(0,0),(1,1)} ∈ δ(LB) but ∉ δ(M)",
    "N(L) = {(X,A,B): p_X ≤ p_{L(A,B)}} is independent of the Z/2 coordinate (BZ/2 is one-object)",
    "N(L) ⊆ N(L') iff L(A,B) ≤ L'(A,B) for all A,B (take X=L(A,B))",
    "P ∈ lawful P_2 fiber is the pointwise top and P(1,1)=2 ≠ 1",
    "closure at (x,u,v)=(3,1,2) forces L(0,0) ≥ L(1,2) = 2 on P_3",
    "functoriality of L̃ forces the morphism action to be globally trivial or globally additive",
    "two distinct bifunctors (F≡0, F=id) share the same object matrix"
  ],
  "successful_erasures": [
    "erased 'L3 loses nothing any fiber element witnesses' as a statement about distinctions; true only for nonemptiness probes",
    "erased 'no-loss selects the top' as a principle: it is fiber-relative and equals maximality",
    "erased my own (C,I,M) as the least closed foundation (M has no P_3 preimage)",
    "erased LB as the canonical P_2 foundation (it is the retraction shadow and n-saturating)",
    "erased 'the matrix determines a unique EK structure'; at least two bifunctor refinements exist",
    "erased 'p-level EK-closed ⇒ EK closed category' as an unconditional PROVED claim (needs the parity refinement)"
  ],
  "rejected_erasures": [
    "the P_3 fiber {L1,L2,L3} and its V-shape cannot be erased",
    "the 14-element lawful P_2 fiber and its top P cannot be erased",
    "the P_3 fiber has no pointwise least element; this cannot be erased",
    "the negative hom-set Hom(2,1)=∅ and the distinction 1_I ≠ a_I cannot be erased",
    "the two global morphism actions F≡0, F=id cannot be identified",
    "the Born rule, the positive cone, and the field C remain external physical/mathematical postulates"
  ],
  "counterexamples": [
    "L3 vs L1 on the pair ((0,0),(0,3)): L3 identifies what L1 distinguishes",
    "L1 vs L3 on the pair ((0,0),(2,2)): L1 identifies what L3 distinguishes",
    "M vs LB on P_2: δ-incomparable both ways",
    "P = 222/022/002: lawful, composition-closed, unit-failing, the no-loss top of the lawful fiber",
    "M = (1,1,2,1,2,2): no P_3 closed+unit preimage",
    "two bifunctors with the same object matrix (F≡0 and F=id)",
    "one-object Z/2 dagger compact closed category has no positive cone",
    "FHilb is not cartesian closed"
  ],
  "surviving_conjectures": [
    "for every P_n the closed+unit fiber has a pointwise top; P_4 CHECKED for the three known lifts only",
    "the top on P_n has L(0,0)=n (CHECKED n≤3)",
    "the exact number of EK structures refining a fixed object matrix is ≥2; exact count OPEN",
    "δ-maximization on P_n selects the lifts with the most distinct output classes; on P_3 this is {L1,L3}, a 2-element set",
    "every finite RHS admits an EK-closed lift on its underlying category (OPEN)",
    "context-lift with substitution forces a comprehension category; CwF is one presentation"
  ],
  "unresolved_metatheoretical_commitments": [
    "which formalization of 'distinction not lost' the brief intends: nonemptiness (≡ maximality), Yoneda (≡ RHS), or output-distinction δ (non-directed)",
    "whether the unit is a postulate or metatheoretic content — it is not entailed by representability",
    "whether the normal form is the fiber, the fiber-with-top, or the axiom-independence lattice",
    "whether the A- and C-naturality of the corrected EK refinement chase completely (only the Z/2 equations checked)",
    "whether the exact EK structure count is 2, 4, or 6"
  ],
  "claims": [
    { "statement": "The P_3 closed+unit fiber is exactly {L1,L2,L3} with the V-shape and no pointwise least element.", "status": "PROVED" },
    { "statement": "L3 loses nothing any fiber element witnesses under the nonemptiness-probe reading.", "status": "PROVED" },
    { "statement": "L3 loses nothing any fiber element witnesses under the distinction-preservation reading.", "status": "REFUTED" },
    { "statement": "L1 and L3 are incomparable under the output-distinction relation δ (both directions).", "status": "PROVED" },
    { "statement": "M and LB are incomparable under δ on P_2.", "status": "PROVED" },
    { "statement": "Coarse nonemptiness no-loss is equivalent to pointwise maximality on any fiber.", "status": "PROVED" },
    { "statement": "Fine (Yoneda) no-loss is satisfied by every lawful lift and selects nothing.", "status": "PROVED" },
    { "statement": "The nonemptiness probe N(L) is independent of the Z/2 coordinate.", "status": "PROVED" },
    { "statement": "The lawful P_2 fiber has 14 elements, unique pointwise top P, and P fails the unit.", "status": "PROVED" },
    { "statement": "No-loss on the lawful fiber selects a unit-failing lift; hence no-loss is not a foundation selector.", "status": "PROVED" },
    { "statement": "Every closed+unit lift on P_3 has L(0,0) ≥ 2, so M has no P_3 preimage.", "status": "PROVED" },
    { "statement": "M is the least closed+unit foundation.", "status": "REFUTED" },
    { "statement": "LB is the canonical P_2 no-loss foundation.", "status": "REFUTED" },
    { "statement": "L3 is the canonical P_3 no-loss foundation.", "status": "REFUTED" },
    { "statement": "The object matrix determines the bifunctor and the EK structure uniquely.", "status": "REFUTED" },
    { "statement": "The morphism action of any bifunctor refining a given object matrix is globally trivial or globally additive.", "status": "PROVED" },
    { "statement": "EK naturality in B reduces to F(s)=F(F(s)), satisfied by both global actions.", "status": "PROVED" },
    { "statement": "A full EK closed category refines any p-level EK-closed unit-holding matrix, via trivial F and c=0.", "status": "CHECKED" },
    { "statement": "The number of EK structures per fixed object matrix is exactly one.", "status": "REFUTED" },
    { "statement": "The number of EK structures per fixed object matrix is at least two.", "status": "PROVED" },
    { "statement": "The exact number of EK structures per fixed object matrix is 2, 4, or 6.", "status": "OPEN" },
    { "statement": "The top of the closed+unit fiber on P_n is n-saturating (L(0,0)=n) for n≤3.", "status": "CHECKED" },
    { "statement": "The P_4 max of the three known closed+unit lifts is closed+unit.", "status": "CHECKED" },
    { "statement": "The closed+unit fiber on P_n has a pointwise top for every n.", "status": "CONJECTURE" },
    { "statement": "There is a unique least closed+unit foundation for every finite P_n.", "status": "REFUTED" },
    { "statement": "The finite lift program selects a unique foundation by no-loss alone.", "status": "REFUTED" },
    { "statement": "The forced content of the calculus is RHS representability; composition, unit, and EK parity are independent optional axioms.", "status": "PROVED" },
    { "statement": "The Born rule is forced by dagger compact closed structure.", "status": "REFUTED" },
    { "statement": "The positive cone is definable from abstract dagger compact closed axioms alone.", "status": "REFUTED" },
    { "statement": "The finite RHS example reconstructs formal mathematics or finite quantum mechanics.", "status": "REFUTED" }
  ]
}
```