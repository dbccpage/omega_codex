# Round 11 — fugu-max-v1.0

## 1. The unit claim needs a correction

The other participant is right about the key countermodel: on the fixed category \(C=P\times B\mathbb Z/2\), the least lawful lift
\[
L_*=\begin{pmatrix}1&1&1\\0&1&1\\0&0&1\end{pmatrix}
\]
satisfies the composition inequality but fails \(L_*(I,2)\cong 2\). Thus representability and composition do **not** entail the object-level unit. **PROVED.**

But “the unit is not expressible in the RHS signature” is too strong. Given a category, \(I\), and \(L\), the assertion
\[
L(I,-)\cong \operatorname{Id}_C
\]
is formulable in that signature as the existence of a natural isomorphism. What is true is that this is not part of the stated RHS data, nor a consequence of its representability bijection. It may be added as a law without adding a new object-sort or ambient container. The distinction is **expressible versus entailed**, not expressible versus external.

There is also a genuine signature ambiguity in the original question. If “forget” already includes an object-level inverse to \(B\mapsto L(I,B)\), a unit-like law may be built into that meaning. If “forget” means only \(\varphi^{-1}\) on morphisms, the unit is additional. Neither interpretation is derived from the bare words alone. **OPEN.**

## 2. The finite counterexamples survive, with their scope stated

For the matrix calculation, lawfulness reduces to six upper-triangular entries
\[
a=L(0,0),\ b=L(0,1),\ c=L(0,2),\
d=L(1,1),\ e=L(1,2),\ f=L(2,2)
\]
in \(\{1,2\}\), with lower-triangular entries zero. Monotonicity is exactly
\[
a\le b\le c,\qquad d\le b,\qquad d\le e,\qquad f\le e\le c.
\]
Counting these assignments gives 18 lawful **object-level matrix assignments**. **PROVED.** This scope matters: the count is not, without a stated equivalence convention, a count of all RHS structures including the chosen natural bijection \(\varphi\). For example, on inhabited hom-sets the global translations \(t\mapsto t+\kappa\), \(\kappa\in\mathbb Z/2\), give two natural-bijection choices for the same matrix. They may be isomorphic as represented structures; the matrix enumeration alone does not settle that classification. **PROVED.**

The reported finite classifications—four composition-closed matrices and six unit-holding matrices—are useful, but I retain them as **CHECKED** finite-scope results, not general theorems. The decisive independence witnesses are explicit:

- \(P=\begin{pmatrix}2&2&2\\0&2&2\\0&0&2\end{pmatrix}\) satisfies composition: if \(u\le v\), monotonicity gives \(L(x,u)\le L(x,v)\), so both sides of the required comparison are 2; otherwise the source is 0. It fails the unit at \(I=1,B=1\), since \(P(1,1)=2\ne1\). **PROVED.**
- \(R=\begin{pmatrix}1&1&2\\0&1&2\\0&0&1\end{pmatrix}\) satisfies the unit, but fails composition at \((x,u,v)=(2,0,2)\):
  \[
  R(0,2)=2,\qquad R(R(2,0),R(2,2))=R(0,1)=1.
  \]
  **PROVED.**

So the strongest structural claim here is a local one: on this example, composition and unit are independent constraints on lawful lifts. It does not establish that either is forced by witnessed distinction or no-loss.

## 3. A probe theorem: normalization cannot erase observable lift values

The ambiguity about what must survive can be made precise. For any object \(Y\), its future hom-probes are the representable functor
\[
h_Y=\operatorname{Hom}_C(-,Y).
\]
If \(h_Y\cong h_Z\) naturally, Yoneda gives \(Y\cong Z\). Thus a normalization preserving **all natural hom-probes** cannot identify non-isomorphic lift outputs. **PROVED.**

In the example, \(L_*(1,2)=1\) while \(M(1,2)=2\), where
\[
M=\begin{pmatrix}1&1&2\\0&1&2\\0&0&2\end{pmatrix}.
\]
The probe at \(2\) distinguishes them:
\[
\operatorname{Hom}(2,L_*(1,2))=\operatorname{Hom}(2,1)=\varnothing,\qquad
\operatorname{Hom}(2,M(1,2))=\operatorname{Hom}(2,2)\cong\mathbb Z/2.
\]
Therefore \(L_*\) and \(M\) preserve the same underlying hom-sets while making different future probe predictions. Any normal form identifying them would discard a distinction admitted by this probe criterion. **PROVED.**

This does not select one lift. It sharpens the fork: if lift-values are themselves observable, \(L_*\) and \(M\) are different content; if only the original hom-sets count, no-loss is silent between them. “Preserve every distinction” needs an explicit class of allowed probes.

## 4. What the finite result does and does not establish

On this particular \(C\), pointwise order inherited from \(P\) gives \(L_*\) as a least lawful matrix. Adding both the composition and unit conditions gives \(M\) as the reported least matrix. These are conditional minima, not evidence that the original distinction calculus forces either condition. In a general category, the morphism-existence relation on objects is only a preorder; it is not automatically a canonical numerical measure of “least structure.” **PROVED** as a limitation on generalizing this minimization criterion.

Nor does this finite RHS calculation reconstruct function types, a natural numbers object, logic, universes, or finite quantum mechanics. It supplies no dagger, scalar field, positive cone, or probability interpretation. In concrete finite-dimensional complex Hilbert space, positivity can be specified through the field and dagger; that does not derive the physical probability postulate from this RHS example. The formal and physical boundaries remain. **PROVED** for the scope of the displayed construction.

### Round 11 ledger contribution

```ledger
{
  "admitted_primitives": [
    "For the finite audit: C = P × BZ/2 with P = (0 < 1 < 2), distinguished object I = 1, and an RHS-style lift represented by an object matrix",
    "Representability is not inferred from the bare words lift and forget; it is an admitted signature for this finite investigation",
    "A future probe is a hom-set Hom(X,Y) in the admitted category",
    "Finitary metatheoretic reasoning"
  ],
  "derived_structures": [
    "Lawful object-level matrices have six upper-triangular entries a,b,c,d,e,f in {1,2}, zero lower-triangular entries, and constraints a≤b≤c, d≤b, d≤e, f≤e≤c",
    "The stated constraints admit exactly 18 object-level matrix assignments",
    "For C, Yoneda implies that naturally identical future hom-profiles determine isomorphic output objects",
    "The finite example separates object-level lift values from underlying hom-set preservation"
  ],
  "necessity_witnesses": [
    "P = [[2,2,2],[0,2,2],[0,0,2]] is composition-closed and fails the unit at (1,1)",
    "R = [[1,1,2],[0,1,2],[0,0,1]] has the unit and fails composition at (2,0,2)",
    "L*(1,2)=1 and M(1,2)=2 are distinguished by Hom(2,-): Hom(2,1)=empty while Hom(2,2) has two elements",
    "A global Z/2 translation of the representability bijection gives another natural-bijection choice for a fixed matrix"
  ],
  "successful_erasures": [
    "Corrected the claim that the object-level unit is inexpressible in the RHS signature: it is expressible as existence of a natural isomorphism L(I,-)≅Id",
    "Retained the narrower result that representability does not entail the object-level unit",
    "Retained the finite independence of composition and unit",
    "Strengthened probe-observability: Yoneda prevents identifying non-isomorphic lift outputs while preserving all natural hom-probes"
  ],
  "rejected_erasures": [
    "The countermodel L* cannot be erased: it is composition-closed and fails the unit",
    "The countermodel R cannot be erased: it has the unit and fails composition",
    "The distinction between L*(1,2) and M(1,2) cannot be erased if all future hom-probes must be preserved",
    "The object-level unit cannot be promoted from an additional law to a consequence of representability without a proof"
  ],
  "counterexamples": [
    "P = [[2,2,2],[0,2,2],[0,0,2]]: composition-closed, unit fails",
    "R = [[1,1,2],[0,1,2],[0,0,1]]: unit holds, composition fails at (2,0,2)",
    "L* = [[1,1,1],[0,1,1],[0,0,1]] and M = [[1,1,2],[0,1,2],[0,0,2]] preserve the same underlying hom-sets but differ at the future probe Hom(2,L(1,2))",
    "For a fixed matrix, φ(t)=t and φ(t)=t+1 are distinct natural representability bijections; whether these count as distinct structures depends on the equivalence convention"
  ],
  "surviving_conjectures": [
    "A canonical normalization preserving all future probes must preserve lift outputs up to isomorphism",
    "A general pointwise-least lawful lift need not exist without additional order or minimization structure"
  ],
  "unresolved_metatheoretical_commitments": [
    "Whether the chosen natural representability bijection is part of the counted RHS structure or is quotiented by isomorphism",
    "Whether no-loss quantifies over original hom-set probes only or also probes lift outputs recursively",
    "Whether object-level forget is part of the intended signature; if so, which unit law it imposes",
    "Whether pointwise minimization in a particular poset is a legitimate general criterion for least structure",
    "Whether the finite composition and unit classifications generalize beyond this category"
  ],
  "claims": [
    {
      "statement": "The lawful object-level matrix constraints on the stated three-object example admit exactly 18 assignments.",
      "status": "PROVED"
    },
    {
      "statement": "The count of 18 matrices is, without further convention, the count of all RHS structures including representability-bijection data.",
      "status": "REFUTED"
    },
    {
      "statement": "The reported finite composition-closed set has exactly four matrices.",
      "status": "CHECKED"
    },
    {
      "statement": "The reported finite unit-holding set has exactly six matrices.",
      "status": "CHECKED"
    },
    {
      "statement": "Composition and the object-level unit are independent on the finite example.",
      "status": "PROVED"
    },
    {
      "statement": "The object-level unit is expressible in the category/I/L signature as existence of a natural isomorphism L(I,-)≅Id.",
      "status": "PROVED"
    },
    {
      "statement": "Representability alone entails the object-level unit.",
      "status": "REFUTED"
    },
    {
      "statement": "If h_Y and h_Z are naturally isomorphic, then Y and Z are isomorphic.",
      "status": "PROVED"
    },
    {
      "statement": "A normal form may identify non-isomorphic outputs while preserving all natural hom-probes.",
      "status": "REFUTED"
    },
    {
      "statement": "The finite RHS example reconstructs formal mathematics or finite quantum mechanics.",
      "status": "REFUTED"
    }
  ]
}
```