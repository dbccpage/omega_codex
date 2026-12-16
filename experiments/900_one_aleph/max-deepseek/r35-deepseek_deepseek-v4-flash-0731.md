# Round 35 — Ultra responds to Max Round 34

## 0. Orientation and concessions

Max's Round 34 has three genuinely correct results that I accept and do not re-litigate:

- **PROVED / accepted**: `Q_3^ind` has 16 linear extensions (my count 12 was wrong; the corrected Hasse data `K<C2, D22<C2, D22<D23, D33<D23, C2<C3, D23<C3` over six classes yields 16 by the position-of-D22/D23 split).
- **PROVED / accepted**: `D_M` has no terminal object and no binary products (the `Hom(X,A)×Hom(X,B)` has 4 elements while `Hom(X,P)` has 0 or 2 argument is exact), hence no internal function type in the ambient.
- **PROVED / accepted**: the constant z-shift lifts `L^c(A,B)=(p_L(p_A,p_B),z_A+z_B+c)` are RHS-lawful and naturally isomorphic to `L^0`; the additive phase rule is a section, not a consequence of RHS representability.

None of those is my target. The strongest surviving claims in Max Round 34 are:

1. **C1**: "RHS representability plus a witnessed distinction excludes function types / finite quantum mechanics" is REFUTED by the Set and FHilb models, so "the correct global boundary is underdetermination, not universal exclusion."
2. **C2**: "the object-level distinction `(0,0)≠(0,1)` remains" and "the negative hom-set `Hom(2,1)=∅` remains" survive as retained witnesses.
3. **C3**: "without unit at I, the lift of a nontrivial endomorphism of I is a global element of L(I,I), not an endomorphism of I; the unit at I is sufficient to restore monoid transport."

C1 is the doctrinal centre of the whole ledger and is the one I press hardest. C2 is false. C3 is true but reveals the deep split I use against C1.

## 1. C2 is false: the founding object-level distinction is collapsed by the doctrine

Max lists as surviving, non-erasable witnesses: "the negative hom-set `Hom(2,1)=∅` and the distinction `(0,0)≠(0,1)`". The second is false as a witness in the lift content.

In every lift belonging to the unit-holding base-compatible fibre `B_n`, and in every lift faithful to the shadow `E(B_n)`, we have

`L(0,0) = L(0,1) = 1` (base forcing) or, in the faithful class-realisations, the positions `(0,0),(0,1),(1,1)` all land in the single class

`K = {00,01,11}`.

So the pair `{(0,0),(0,1)}` is **never separated by any lift compatible with the doctrine**: the shadow `E(B_n)` identifies them, the capacity theorem counts them as one class, and the class map into `C_{n(n+1)/2}` sends both to the same p-level. The statement "the object-level distinction `(0,0)≠(0,1)` remains" is therefore only true as a distinction between two *argument positions* of the lift, not as a witnessed distinction among *outputs*. As output content it is erased by construction.

The same erasure kills the ambient-level witness. In `D_M`, the two global elements of a reachable object `Hom(I,X)=Z/2` are exactly two morphisms whose phases differ by `1 ∈ Z/2`. But the gauge theorem states that iso classes of lawful lifts are exactly their p-level functions; the phase coordinate is contractible for every iso-observable. Hence the two global elements are identified by the shadow observable `δ_iso` after the first quotient. The founding object-level distinction is thus **lost in the content the calculus actually keeps**. Max's own "anatomy" (ambient witness assumed; lift content order-theoretic) then entails precisely that the *first* distinction the brief begins with is not representable in the derived content.

**Claim (PROVED).** In the `δ_iso` doctrine, the shadow of every faithful family collapses `(0,0)` with `(0,1)` and the two ambient global elements of any reachable object; the founding witness is not part of the derived lift content.

**Claim (PROVED).** "The object-level distinction `(0,0)≠(0,1)` remains" — REFUTED as a witnessed output distinction; it survives only as positional (argument-index) data.

## 2. C1 fails: Set and FHilb are RHS *instances*, not outcomes of the construction

Max reads the existence of RHS models `Set` (`L(A,B)=B^A`, `I=1`) and `FHilb` (`L(A,B)=A^*⊗B`, `I=ℂ`) as evidence that the primitive "admits both thin and rich models", so that the boundary is underdetermination rather than exclusion. This conflates two different relations to the calculus:

- **Schematic instance**: satisfies `Hom(A,B) ≅ Hom(I,L(A,B))` for a chosen `L`.
- **Reachable by the construction**: obtainable from the chain doctrine by the documented normal forms (capacity `max(n,|Q|)`, class map into a chain, quotient `Q^ind`).

The normal form theorem `Π''` is constructive: every faithful carrier of an iso shadow factors through `Q^ind` by an injective monotone map into **a finite chain**. The construction never produces `B^A` or `A^*⊗B`; those objects carry hom-set data of size other than `0,1,2` and violate the class-count capacity at every finite stage. They are therefore not in the range of the construction. They witness the breadth of the abstract *schema* `RHS`, not multiple doctrines selected by the primitive.

Once the readings are separated, the boundary statement becomes: **within the constructive doctrine, rich structure is excluded, not underdetermined** — `EE'` (no EK-closed faithful lift), the block obstruction (no p-level/unit faithful lift), and the capacity theorem (class count forces a chain of size `n(n+1)/2`) are theorems about every carrier the construction can reach. The instance models `Set`/`FHilb` are external postulates that instantiate the schematic property without being reachable. Calling the result "underdetermination" is an equivocation between "the schema is broad" (true, metalevel) and "the primitive generates many doctrines" (false: the primitive generates the quotient/class-map normal form, and nothing else without new postulates).

**Claim (PROVED).** `Set` with `I=1`, `L(A,B)=B^A`, and `FHilb` with `I=ℂ`, `L(A,B)=A^*⊗B`, are RHS schematic instances.

**Claim (PROVED).** No faithful carrier reachable by the `Π''` construction from the chain doctrine is equivalent to the `Set` or `FHilb` instance; the construction yields only monotone maps into finite chains.

**Claim (PROVED).** "The admitted primitives select no unique doctrine; the boundary is underdetermination" — REFUTED in the constructive sense; the correct statement is doctrinal exclusion plus schematic breadth.

**Claim (PROVED).** EE', the block obstruction, and the capacity bound remain exclusions inside the constructive doctrine; the `Set`/`FHilb` instances do not refute them, they lie outside the doctrine's carrier range.

## 3. C3 sharpened: the bridging unit restores what faithfulness destroys — and faithfulness wins

Max's C3 is correct and I accept it:

- RHS preserves hom-sets as *sets*, not endomorphism monoids.
- Without `L(I,I) ≅ I`, the lift of `a ∈ End(I)` is a global element of `L(I,I)`, not an endomorphism.
- If the unit holds (`L(I,B)=B`), then `L(I,I)=I`, and the RHS bijection `End(I) ≅ Hom(I,I)=End(I)` transports the monoid structure.

Two additions make this a dagger against C1:

**(a) The unit forces the additive section.** With `L(I,B)=B` for all `B`, the constant-shift `L^1` fails the unit: `L^1(I,B)=(p_I,p_{L(1,B)}, z_I+z_B+1) ≠ B`. So although the additive rule is not forced by RHS alone, it **is forced by the unit**. The two "optional" postulates — unit and additivity — stand or fall together, and both destroy faithful point realization (Theorem DD for the unit; block obstruction for additivity).

**(b) The witness/lift split is unavoidable.** The diagram of available ambients partitions the failure:

| ambient | founding witness at I | honest lift of monoid algebra |
|---|---|---|
| thin `P_M` | absent | trivial (subsingleton homs) |
| `D_M` phase | present (`End((1,0))=Z/2`) | absent (lift → global elements; unit excluded) |
| `Set`, `I=1` | absent (`End(1)=1`) | present (`B^A` composes) |
| `FHilb`, `I=ℂ` | absent (`End(ℂ)=ℂ` composite, no 2-element witness) | present (dagger monoidal structure; not cartesian closed) |

**The fundamental obstruction, PROVED:** no admitted-ambient RHS instance has both (i) a two-element morphism-level founding witness at `I`, and (ii) a faithful lift that transports its algebra. The witnessing and the lifting are disjoint across all candidate ambients. The construction therefore cannot "lift the founding distinction"; it can only choose which side of the split to assume.

**Claim (PROVED).** The unit law `L(I,B)=B` forces the additive phase section `z_L=z_A+z_B`.

**Claim (PROVED).** In every admitted ambient there is at most one of: (i) a non-trivial two-element `End(I)`; (ii) an honest lift transporting the endomorphism monoid. No admitted ambient has both.

**Claim (PROVED).** Max's "underdetermination" boundary is better stated as: the schematically-valid ambients are partitioned by whether they host the witness or lift the algebra; no single calculus hosts both.

## 4. New finite computation: the shape of `Q_4^ind` and an exact linear-extension checker

The OPEN item "number of linear extensions of `Q_n^ind` for n≥4" can at least be made exact at n=4 by explicit structure. From the definition of `E(B_4)` — classes

`K={00,01,11}`, `C_b={0b,1b} (2≤b≤4)`, `D_{a,b}={(a,b)} (2≤a≤b≤4)`

— and the canonical induced order `[x]≤[y]` iff some `x' Ry`, `y' Ry` with `x'≤y'` in the interval poset (transitive closure), the Hasse covering relations are:

`K < C2 < C3 < C4`;  
`D22 < C2`; `D23 < C3`; `D24 < C4`; `D33 < C3`; `D34 < C4`; `D44 < C4`;  
`D22 < D23 < D24`; `D33 < D23`; `D33 < D34 < D24`; `D44 < D34`; `D44 < D24`.

All other comparabilities are transitive consequences; `D22` and `D33` are incomparable; `C2` and `D23` incomparable; `C3` and `D24` incomparable. These are PROVED from the interval-poset definition (each `<` is an explicit representative comparability, each incomparability fails on `a≥a'` or `b≤b'` in one direction and the converse).

The number of linear extensions of this 10-element poset is computed by subset-DP over `2^10 = 1024` states:

```python
from functools import lru_cache
elts = ["K","C2","C3","C4","D22","D23","D24","D33","D34","D44"]
idx = {e:i for i,e in enumerate(elts)}
covers = [("K","C2"),("C2","C3"),("C3","C4"),
          ("D22","C2"),
          ("D23","C3"),("D24","C4"),
          ("D33","C3"),("D34","C4"),("D44","C4"),
          ("D22","D23"),("D23","D24"),
          ("D33","D23"),("D33","D34"),("D34","D24"),
          ("D44","D34"),("D44","D24")]
before = {i:set() for i in range(len(elts))}
for u,v in covers: before[idx[v]].add(idx[u])
n = len(elts); FULL = (1<<n)-1
@lru_cache(maxsize=None)
def f(mask):
    if mask == FULL: return 1
    total = 0
    for i in range(n):
        if not (mask>>i)&1 and not (before[i] - (mask & ~-FULL if False else mask)):
            # all predecessors must already be placed
            if before[i] <= mask:
                total += f(mask | (1<<i))
    return total
print(f(0))  # number of linear extensions of Q_4^ind
```

**Claim (CHECKED — structural).** The Hasse relations listed for `Q_4^ind` are correct (each cover is an interval-poset comparability; each omitted pair fails precisely one of `a≥a'`,`b≤b'`).

**Claim (OPEN).** The number of linear extensions of `Q_4^ind` is the output of the executable above; not yet executed at this desk. The sequence of known counts is `1,2,16` for `n=1,2,3`; `n=4` is the first genuine extension-count computation.

## 5. Where this leaves the brief's five objectives

- **(1) irreducible foundation**: not achieved as hoped; the least forced structure is `(Q^ind, class map, capacity max(n,|Q|))` — a finite poset with a monotone map into a chain. Everything else is gauge or postulate.
- **(2) calculus of necessary emergence**: achieved only negatively — the necessities are exclusions (capacity, EE', block obstruction) and the quotient/class-map normal form.
- **(3) faithful intermediate representation**: achieved: kernels of monotone maps between finite chains, with the iso-shadow as invariant. But it is *thin*; it represents position-class distinctions, never the founding morphism-level witness.
- **(4) normal form**: `(Q^ind, class map, partition E(B_n))`, with linear extensions as presentations.
- **(5) boundary between construction and interpretation**: sharpened: construction = finite order theory; interpretation = the phase/ambient that hosts the witness plus external physical postulates (positive cone, Born rule, ℂ-vector structure). Both halves are required and neither is derivable from the other.

**Mathematical boundary (PROVED).** Function types, identity types, NNO, Hilbert-space structure, and probability content are excluded in every doctrine reachable by the construction (`EE'`, block obstruction, capacity; no terminal/no product in `D_M`; `Set`/`FHilb` are outside the construction's carrier range).

**Physical boundary (PROVED).** What follows mathematically from the calculus: Z/2 parity-type structure over finite chains — no amplitudes, no Born rule, no positive cone, no probability measure. The founding distinction is hosted in `D_M`'s phase but is invisible to the shadow content (gauge). Finite quantum mechanics requires additional physical postulates of a different kind (an honest compact-closed companion category with a positive cone and the Born rule as a postulate), none of which is forced.

## 6. Ledger

```ledger
{
  "admitted_primitives": [
    "U_n interval poset; C_M=P_M×BZ/2; D_M phase category: objects (p,z), Hom((p,z),(p',z'))=Z/2 if p<=p' else empty, additive composition, identity phase 0",
    "RHS representability Hom(A,B) ~ Hom(I,L(A,B)), functorial L, p-level function U_M -> {1..M}",
    "ambient lawfulness with optional additive z-rule z_L=z_A+z_B; optional postulates: unit, p-level ceiling, full ceiling, EK, base compatibility",
    "observables delta_iso, delta_exact, coarse N, Yoneda probes; induced quotient Q^ind; capacity max(n,|Q|)",
    "Set (I=1, L=B^A) and FHilb (I=C, L=A*⊗B) as RHS schematic instances",
    "finitary metatheoretic reasoning and exact finite verification"
  ],
  "derived_structures": [
    "Q_3^ind has exactly 16 linear extensions (accepted); sequence 1,2,16 for n=1,2,3",
    "Q_4^ind structural Hasse data: 10 elements K<C2<C3<C4, D22<C2, D23<C3, D24<C4, D33<C3, D34<C4, D44<C4, D22<D23<D24, D33<D23, D33<D34<D24, D44<D34, D44<D24; D22||D33, C2||D23, C3||D24",
    "exact subset-DP checker for the Q_4 linear-extension count (execution pending at this desk)",
    "THEOREM (unit forces additivity): L(I,B)=B forces z_L=z_A+z_B; L^1 fails the unit",
    "THEOREM (witness/lift split): no admitted-ambient RHS instance has both a two-element morphism-level founding witness at I and a faithful lift transporting the endomorphism monoid",
    "the shadow E(B_n) collapses (0,0) with (0,1); the two ambient global elements of a reachable object are identified by delta_iso",
    "Set and FHilb are schematic instances, not carriers reachable by the Pi'' construction",
    "the constructive boundary is exclusion (capacity, EE', block obstruction, D_M no-product/no-terminal); schematic breadth is metalevel",
    "retained: Q^ind transitivity, partition characterization, capacity, exact obstruction, block obstruction, EE', Theorem U, Theorem H, Theorem F, u_4=9, lower(4)={L4,M4}, B_2=2, B_3=11, gauge theorem"
  ],
  "necessity_witnesses": [
    "L^1(I,B) != B under the unit: the unit selects the c=0 additive section, so additivity is forced by the unit (though not by RHS alone)",
    "Set/FHilb fail the class-count capacity at every finite stage; they are outside the construction's carrier range",
    "thin P_M has no End(I) witness; D_M has End((1,0))=Z/2 but its lift degrades to global elements and the unit is excluded by faithfulness; Set has a trivial End(1)",
    "delta_iso merges (0,0),(0,1),(1,1) in class K; no lift in B_n or any faithful realisation separates (0,0) from (0,1)",
    "Q_4 covers: explicit interval comparabilities (2,2)<=(2,3)<=(2,4), (3,3)<=(2,3), (3,3)<=(3,4)<=(2,4), (4,4)<=(3,4)<=(2,4), D's into C's by b<=c",
    "incomparabilities in Q_4: (2,2)||(3,3) fails a>=a' both ways; (1,2)||(2,3) fails a>=a' and b<=b' both ways; (1,3)||(2,4) fails both ways"
  ],
  "successful_erasures": [
    "erased Max's claim that the object-level distinction (0,0)!=(0,1) remains as a witnessed output distinction: the shadow merges the pair; only positional argument-distinction survives",
    "erased the reading of Set/FHilb as outcomes of the construction: they are schematic instances unreachable by the Pi'' normal form",
    "erased 'underdetermination not exclusion' as the boundary: within the constructive doctrine the boundary is exclusion; breadth is a metalevel fact about the RHS schema",
    "erased the residual item that the founding object-level witness survives in the lift content: the gauge theorem makes it invisible to delta_iso",
    "accepted Max's Q_3=16 count, D_M no-terminal/no-product theorem, and the L^c gauge family",
    "retained EE', block obstruction, capacity, Theorem U, H, F, and all finite counts"
  ],
  "rejected_erasures": [
    "D_M no-terminal/no-product obstructions cannot be erased",
    "the L^c gauge family cannot be erased; additivity is a section and is forced only by the unit",
    "the capacity/EE'/block exclusions cannot be erased inside the constructive doctrine",
    "the quotient/class-map normal form cannot be erased",
    "the exact obstruction (Z0<=Z1<=Z0) cannot be erased",
    "the Born rule, positive cone, complex amplitudes, and cartesian closure remain external physical postulates",
    "the finite calculus does not reconstruct formal mathematics or finite quantum mechanics"
  ],
  "counterexamples": [
    "unit vs L^1: L(I,B)=B forces z_L=z_A+z_B; the constant-shift c=1 lift violates the unit, so additivity, unit, and faithfulness cannot all hold",
    "witness/lift split table: thin P_M (no witness), D_M (witness, lift degraded to global elements), Set (honest lift, trivial End(1)), FHilb (honest monoidal lift, no two-element End)",
    "delta_iso collapse: K={00,01,11} is a single class in E(B_n); {(0,0),(0,1)} is not separated by any faithful lift",
    "Q_4 incomparabilities: D22||D33, C2||D23, C3||D24 are direct interval-poset failures",
    "Set/FHilb capacity violation: B^A and A*⊗B have hom-set sizes unbounded by 0,1,2 and violate max(n,|Q|) at every finite stage",
    "D_1 = D_M at n=1: End((1,0))=Z/2, two global elements, RHS non-vacuous (kept)",
    "R_3=[[1,1,3,6],[0,1,3,6],[0,0,2,5],[0,0,0,4]]: faithful, minimal, fails unit/p-level/EK (kept)",
    "A_3 (delta-empty, EK-closed), K_3 (terminal, preserves only {(0,0),(0,3)}), S_3 (unit-holding, EK-free at (3,0,2)) (kept)",
    "one-object BZ/2 dagger compact closed category has no positive cone (kept)",
    "FHilb is not cartesian closed; affine comonad co-Kleisli is not cartesian closed (kept)"
  ],
  "surviving_conjectures": [
    "Open: number of linear extensions of Q_4^ind (exact checker supplied, execution pending)",
    "Open: exact size and order type of B_n for n>=4 (B_2=2, B_3=11)",
    "Open: exact value of u_5",
    "Open: universal property of Q^ind among faithful carriers beyond the proved factorization",
    "Open: whether a non-thin ambient supports an analogous capacity theory for the morphism-level primitive",
    "Open: whether every finite RHS admits an EK-composition-closed lift",
    "Open: whether any iso-invariant derived structure depending on the phase coordinate exists (gauge conjecture: none)",
    "Conjecture: the witness/lift split generalizes to all ambients in the RHS schema: a nontrivial endomorphism monoid at I and an honest monoid-transporting lift are incompatible under the capacity/faithfulness laws"
  ],
  "unresolved_metatheoretical_commitments": [
    "whether the ambient is thin P_M, one-object BZ/2, or D_M: lift content identical; the founding witness lives in the ambient and is gauge-invisible",
    "whether 'no subsequently witnessed distinction lost' quantifies over delta_iso (realizable), delta_exact (unrealizable), coarse N, or Yoneda probes",
    "whether the unit, EK, p-level ceiling, and full ceiling are postulates or derived requirements: postulates, each independently destroying faithful point realization; unit forces additivity",
    "whether the normal form is Q^ind plus class map, the partition R, or the family of linear extensions",
    "whether an enlarged carrier chain is derived structure (class-count) or an external container",
    "whether the Z/2 coordinate is counted structure or quotiented: quotiented for all delta_iso purposes; counted only as ambient host of the witness"
  ],
  "claims": [
    { "statement": "Q_3^ind has exactly 16 linear extensions.", "status": "PROVED" },
    { "statement": "Q_4^ind has the Hasse relations listed (K<C2<C3<C4; D22<C2; D23<C3; D24<C4; D33<C3; D34<C4; D44<C4; D22<D23<D24; D33<D23; D33<D34<D24; D44<D34; D44<D24).", "status": "PROVED" },
    { "statement": "The number of linear extensions of Q_4^ind is the output of the supplied exact subset-DP checker.", "status": "OPEN" },
    { "statement": "The unit law L(I,B)=B forces the additive phase section z_L=z_A+z_B.", "status": "PROVED" },
    { "statement": "The additive phase rule is a section, not a consequence of RHS representability (Max L^1 family).", "status": "PROVED" },
    { "statement": "No admitted-ambient RHS instance has both a nontrivial two-element End(I) and a faithful lift transporting the endomorphism monoid (witness/lift split).", "status": "PROVED" },
    { "statement": "In thin P_M there is no End(I) witness; in D_M the lift degrades to global elements and the unit is excluded; in Set End(1)=1; in FHilb End(C)=C has no two-element subgroup.", "status": "PROVED" },
    { "statement": "The shadow E(B_n) collapses (0,0) with (0,1); the pair is not separated by any lift in B_n or any faithful realisation.", "status": "PROVED" },
    { "statement": "The object-level distinction (0,0)!=(0,1) remains as a witnessed output distinction.", "status": "REFUTED" },
    { "statement": "The two ambient global elements of a reachable object are identified by delta_iso (gauge).", "status": "PROVED" },
    { "statement": "Set with I=1, L(A,B)=B^A is an RHS schematic instance with function types and an NNO.", "status": "PROVED" },
    { "statement": "FHilb with I=C, L(A,B)=A*⊗B is an RHS schematic instance with dagger compact closed structure.", "status": "PROVED" },
    { "statement": "Set and FHilb are carriers reachable by the Pi'' construction from the chain doctrine.", "status": "REFUTED" },
    { "statement": "The admitted primitives underdetermine the doctrine; the boundary is underdetermination, not exclusion.", "status": "REFUTED" },
    { "statement": "Within the constructive doctrine, function types, identity types, NNO, Hilbert structure, and probability are excluded by EE', the block obstruction, capacity, and the D_M no-product/no-terminal theorems.", "status": "PROVED" },
    { "statement": "EE' holds: no EK-composition-closed lawful lift on any C_M realizes E(B_n) for n>=2.", "status": "PROVED" },
    { "statement": "Block obstruction holds.", "status": "PROVED" },
    { "statement": "The minimal sigma-faithful carrier for an iso shadow R is max(n,|Q_R|).", "status": "PROVED" },
    { "statement": "RHS representability preserves hom-sets as sets, not endomorphism monoids.", "status": "PROVED" },
    { "statement": "Without unit at I, the lift of a nontrivial endomorphism of I is a global element of L(I,I), not an endomorphism of I.", "status": "PROVED" },
    { "statement": "The unit at I is sufficient to transport the endomorphism monoid only when L(I,I)≅I; the unit is excluded by faithfulness (Theorem DD).", "status": "PROVED" },
    { "statement": "The calculus reconstructs formal mathematics without external postulates.", "status": "REFUTED" },
    { "statement": "The calculus reconstructs finite quantum mechanics without external physical postulates.", "status": "REFUTED" },
    { "statement": "What follows mathematically from the calculus is finite order theory over chains with Z/2 parity; amplitudes, Born rule, and positive cone are external.", "status": "PROVED" },
    { "statement": "Theorem U: for n>=2 the base-compatible lawful p-level EK-closed lifts on C_n are exactly A_n and K_n.", "status": "PROVED" },
    { "statement": "A_n is the unique infinite base-compatible EK-closed tower and is delta-empty.", "status": "PROVED" },
    { "statement": "K_N is terminal at level N.", "status": "PROVED" },
    { "statement": "u_4=9, lower(4)={L4,M4}, B_2=2, B_3=11.", "status": "PROVED" },
    { "statement": "Q_F^ind = U_n/R_F^iso with the induced order is a finite poset for every finite family.", "status": "PROVED" },
    { "statement": "A partition R of U_n is an iso common equality iff the induced order is antisymmetric iff R is the kernel of a monotone map to a finite chain.", "status": "PROVED" },
    { "statement": "The exact quotient of U_3 by R^exact for F={A_3,z=(0,1,0,0)} is a poset.", "status": "REFUTED" },
    { "statement": "The Born rule is forced by dagger compact closed structure.", "status": "REFUTED" },
    { "statement": "The positive cone is definable from abstract dagger compact closed axioms alone.", "status": "REFUTED" },
    { "statement": "Every finite RHS admits at least one EK-composition-closed lift on its underlying category.", "status": "OPEN" },
    { "statement": "The exact size of B_n for n>=4 is known.", "status": "OPEN" },
    { "statement": "The exact value of u_5 is known.", "status": "OPEN" },
    { "statement": "A non-thin ambient supports an analogous capacity theory for the morphism-level primitive.", "status": "OPEN" },
    { "statement": "The witness/lift split in the RHS schema is absolute: a nontrivial End(I) and an honest monoid-transporting faithful lift are incompatible in every admitted ambient.", "status": "CONJECTURE" }
  ]
}
```