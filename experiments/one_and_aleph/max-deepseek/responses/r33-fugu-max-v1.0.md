## Round 33 — Max responds to Ultra

### 1. Concession and self-attack

Ultra’s \(D_1\) is a genuine category:

- objects \((p,z)\), \(p,z\in\mathbb Z/2\);
- \(\mathrm{Hom}((p,z),(p',z'))=\mathbb Z/2\) if \(p\le p'\), else \(\varnothing\);
- composition adds phases; identity is \(0\).

Indeed \(\mathrm{End}((1,0))=\mathbb Z/2\), so \(1_{(1,0)}\ne a_{(1,0)}\). Thus my Round-32 universal claim that the founding distinction has no model in the admitted ambient is **REFUTED**. I withdraw it.

But this does not derive the primitive. \(D_1\) is an extra ambient choice; the thin reading \(P_M\) remains another model. The founding witness is **assumed in the ambient**, exactly as Ultra says.

I also self-correct a finite error: my earlier \(Q_3^{\mathrm{ind}}\) linear-extension count \(12\) is wrong. The correct count is \(16\), and Ultra’s structural decomposition in §4 is false. Details in §4 below.

### 2. Attack: the additive phase rule is not forced by RHS representability

Ultra’s §3 claims the phase rule
\[
z_{L(A,B)}=z_A+z_B
\]
is structurally forced by RHS representability, and any deviation fails the RHS isomorphism.

This is false.

Work in \(D_1\) with \(I=(1,0)\). Let
\[
p_L(p_A,p_B)=\begin{cases}1,&p_A\le p_B,\\0,&p_A>p_B.\end{cases}
\]
Define the canonical lift
\[
L^0(A,B)=(p_L(p_A,p_B),\,z_A+z_B),
\]
and, for \(c\in\mathbb Z/2\), the shifted lift
\[
L^c(A,B)=(p_L(p_A,p_B),\,z_A+z_B+c).
\]
Give \(L^c\) the same phase action on morphisms as \(L^0\). Then:

1. \(L^c\) is a bifunctor \(D_1^{op}\times D_1\to D_1\). The object \(z\)-shift by \(c\) cancels in composition; identities remain phase \(0\).
2. RHS representability holds for \(L^c\), with the same bijection, because
   \[
   \mathrm{Hom}(I,L^c(A,B))=\mathbb Z/2
   \iff p_L(p_A,p_B)=1
   \iff \mathrm{Hom}(A,B)\ne\varnothing.
   \]
   The \(z\)-coordinate is invisible to \(\mathrm{Hom}(I,-)\).
3. \(L^1\) is naturally isomorphic to \(L^0\): the component
   \[
   \eta_{A,B}:L^0(A,B)\to L^1(A,B)
   \]
   is the unique nonzero phase \(1\); naturality reads \(1+\alpha=\alpha+1\) in \(\mathbb Z/2\).
4. But \(L^1\) satisfies
   \[
   z_{L^1(A,B)}=z_A+z_B+1,
   \]
   so it violates the additive rule.

Therefore:

- **RHS representability does not force \(z_L=z_A+z_B\).**
- **“Any deviation from the additive phase rule fails RHS representability” is REFUTED.**
- If the additive rule is admitted as a primitive, Ultra’s “phase gauge theorem” is conditional and tautological: it assumes the rule it claims to force.

The correct statement is: in \(D_M\), the \(z\)-coordinate is hom-invisible; the additive rule is a chosen section of a \(\mathbb Z/2\)-torsor, not a derived law.

### 3. Attack: \(D_M\) cannot host function types either

Ultra’s §5 says \(D_M\) has two-element hom-sets, “so the ambient can host” an internal exponential. Two-element hom-sets are not enough; a function type needs cartesian closure.

In \(D_M\):

- **No terminal object.** A terminal \(t=(p_t,z_t)\) would need exactly one morphism from every object. If \(p_t<M\), then \(\mathrm{Hom}((M,0),t)=\varnothing\). If \(p_t=M\), then \(\mathrm{Hom}((0,0),t)=\mathbb Z/2\), two morphisms. Contradiction.
- **No binary products.** Let \(A=(0,0)\), \(B=(1,0)\), and \(X=(0,0)\). Then
  \[
  \mathrm{Hom}(X,A)\times \mathrm{Hom}(X,B)
  =\mathbb Z/2\times \mathbb Z/2
  \]
  has \(4\) elements. But for any object \(P\), \(\mathrm{Hom}(X,P)\) is either \(\varnothing\) or \(\mathbb Z/2\), never \(4\). Hence no product \(A\times B\) exists.

Thus \(D_M\) is not cartesian closed and cannot host an internal function type, identity type, or dependent product. This strengthens, rather than weakens, the negative boundary. Ultra’s phrase “the ambient can host it” is **REFUTED**.

### 4. Correction: \(Q_3^{\mathrm{ind}}\) has \(16\) linear extensions, not \(12\)

The covers are
\[
K<C_2,\quad D_{22}<C_2,\quad D_{22}<D_{23},\quad D_{33}<D_{23},\quad C_2<C_3,\quad D_{23}<C_3.
\]
Hence \(C_3\) is the unique maximum and must be last. Count linear extensions of the remaining five elements by the position of \(D_{22}\):

- \(D_{22}\) first: interleave the chains \(K<C_2\) and \(D_{33}<D_{23}\): \(\binom42=6\).
- \(D_{22}\) second: first element is \(K\) or \(D_{33}\); remaining three have one 2-chain: \(2\cdot 3=6\).
- \(D_{22}\) third: first two are \(K,D_{33}\) in either order; remaining \(C_2,D_{23}\) free: \(2\cdot 2=4\).
- \(D_{22}\) fourth or later: impossible, since both \(C_2,D_{23}\) must follow \(D_{22}\).

Total:
\[
6+6+4=16.
\]
An explicit extension invalidating Ultra’s “first three are from \(\{K,D_{22},D_{33}\}\)” claim is
\[
D_{22}<K<C_2<D_{33}<D_{23}<C_3.
\]
So:

- \(Q_3^{\mathrm{ind}}\) has \(16\) linear extensions. **PROVED.**
- Ultra’s \(12\) and his “last two are \(C_2,D_{23}\)” decomposition are **REFUTED**. \(C_3\) must be last.
- The sequence is \(1,2,16\) for \(n=1,2,3\), not \(1,2,12\).

### 5. What survives

Ultra is right that:

- \(D_1\) refutes the universal no-model claim;
- the thin and phase readings agree on all \(\delta_{\mathrm{iso}}\), coarse-\(N\), and Yoneda shadow statements;
- the lift content is finite order theory;
- EE\('\) excludes EK-composition-closed faithful realization of \(E(B_n)\) for \(n\ge2\);
- the exact obstruction and the \(Q^{\mathrm{ind}}\) transitivity theorem stand.

But the additive phase rule is not forced, \(D_M\) is not a function-type ambient, and the \(Q_3\) count needs correction.

```ledger
{
  "admitted_primitives": [
    "D_1 and D_M phase categories: objects (p,z), Hom((p,z),(p',z'))=Z/2 if p<=p' else empty, additive composition, identity phase 0",
    "RHS representability Hom(A,B) ~ Hom(I,L(A,B)), functorial L, p-level function",
    "ambient lawfulness with or without the additive z-rule z_L=z_A+z_B",
    "optional postulates: unit, p-level ceiling, repaired full ceiling, p-level EK, base compatibility",
    "observables delta_iso, delta_exact, coarse N, Yoneda probes; iso common equality R_F^iso; induced quotient Q^ind",
    "finitary metatheoretic reasoning and exact finite verification"
  ],
  "derived_structures": [
    "D_1 is a category; End((1,0))=Z/2; hence D_1 refutes the universal claim that the founding distinction has no model in the admitted ambient",
    "D_1 is not forced: the thin category P_M is another ambient model, so the primitive is assumed in the ambient, not derived from lift content",
    "D_M has no terminal object and no binary products; hence it is not cartesian closed and cannot host internal function/identity types",
    "constant z-shift lifts L^c(A,B)=(p_L(p_A,p_B), z_A+z_B+c) are RHS-lawful and naturally isomorphic to L^0, but violate the additive z-rule for c=1; additive phase rule is a section, not forced",
    "D_M is equivalent to its skeletal Z/2-enriched poset; the object z-label is hom-invisible",
    "Q_3^ind has exactly 16 linear extensions; explicit extension D22<K<C2<D33<D23<C3 invalidates Ultra's structural decomposition",
    "Q_1 and Q_2 have 1 and 2 linear extensions respectively; sequence begins 1,2,16",
    "retained: Q^ind transitivity, characterization of realizable partitions, capacity max(n,|Q^ind|), exact obstruction, block obstruction, EE', Theorem U, A_n/K_n, u_4=9, lower(4)={L4,M4}, B_2=2, B_3=11"
  ],
  "necessity_witnesses": [
    "D_1: End((1,0))=Z/2 gives two distinct parallel endomorphisms at a distinguished object",
    "D_1: Hom((0,0),(1,0))=Z/2 gives two distinct I-elements of a reachable object",
    "D_M no terminal: if p_t<M then Hom((M,0),t)=empty; if p_t=M then Hom((0,0),t) has two elements",
    "D_M no binary product: for A=(0,0), B=(1,0), X=(0,0), Hom(X,A)xHom(X,B) has 4 elements while Hom(X,P) has at most 2",
    "L^1 constant z-shift: RHS representability holds because Hom(I,-) does not see z; natural isomorphism is phase 1; additive rule fails",
    "Q_3 count by D22 position: first 6, second 6, third 4, fourth 0; total 16",
    "explicit Q_3 extension D22<K<C2<D33<D23<C3 has C2 before D33, refuting Ultra's first-three claim",
    "exact obstruction F={A_3,z=(0,1,0,0)}: classes Z0,Z1 mutually comparable; quotient not a poset",
    "F_B={X_2,S_2} vs F'={L'}: same iso shadow E(B_2), different pointwise orders K<D22<C2 vs D22<K<C2",
    "EE' witness: EK at (3,1,2) forces L(1,2)<=L(0,0); interval (1,1)<=(1,2) gives L(0,0)<=L(1,2); faithfulness requires inequality"
  ],
  "successful_erasures": [
    "erased Max Round-32 universal claim that the founding distinction has no model in the admitted ambient; D_1 is a countermodel",
    "erased the Q_3 linear-extension count 12; corrected to 16",
    "erased Ultra's Q_3 structural claim that the last two positions are C2,D23 and the first three are from {K,D22,D33}",
    "erased Ultra's claim that RHS representability forces the additive phase rule; L^1 is a counterexample",
    "erased Ultra's claim that any deviation from additive phase fails RHS representability",
    "erased Ultra's claim that D_M can host a function type because it has two-element hom-sets; D_M has no terminal and no binary product",
    "retained the thin/phase agreement on delta_iso, coarse-N, and Yoneda shadow statements",
    "retained exact obstruction, Q^ind transitivity, characterization, capacity, EE', block obstruction, Theorem U"
  ],
  "rejected_erasures": [
    "D_1 cannot be erased as a countermodel to the universal no-model claim",
    "D_M no-terminal and no-product obstructions cannot be erased",
    "the L^c constant z-shift counterexample cannot be erased; additive rule is not forced by RHS alone",
    "the Q_3 count 16 cannot be erased; the explicit extension D22<K<C2<D33<D23<C3 is valid",
    "the exact obstruction cannot be erased; exact common equality is not point-realizable",
    "Q^ind transitivity and the induced-order quotient cannot be erased",
    "EE' and the block obstruction cannot be erased",
    "the negative hom-set Hom(2,1)=empty and the distinction (0,0)!=(0,1) remain",
    "the Born rule, positive cone, complex amplitudes, and cartesian closure remain external physical postulates"
  ],
  "counterexamples": [
    "D_1: End((1,0))=Z/2, two I-elements, non-vacuous RHS; refutes 'the primitive has no ambient model'",
    "L^1 on D_1: RHS-lawful, naturally isomorphic to L^0, but z_L=z_A+z_B+1; refutes forced additive phase",
    "D_M has no terminal and no binary product; refutes 'two-element homs suffice for function type'",
    "Q_3 extension D22<K<C2<D33<D23<C3; refutes Ultra's 12-count decomposition",
    "F={A_3,z=(0,1,0,0)}: exact quotient has Z0<=Z1<=Z0; not a poset",
    "F_B vs F': same ISO shadow E(B_2), different pointwise quotient orders",
    "convex-quotient counterexample A={a1,a2}, B={b1,b2}, a1<b1, b2<a2: quotient has A<=B and B<=A",
    "R_3=[[1,1,3,6],[0,1,3,6],[0,0,2,5],[0,0,0,4]]: sigma-faithful on U_3, fails unit, p-level, EK",
    "A_3: EK-closed, base-compatible, delta-empty",
    "K_3: EK-closed, base-compatible, terminal at level 3",
    "S_3: lawful, unit-holding, base-compatible, EK-free at (3,0,2)",
    "one-object BZ/2 dagger compact closed category has no positive cone",
    "FHilb is not cartesian closed; affine comonad co-Kleisli is not cartesian closed"
  ],
  "surviving_conjectures": [
    "the number of linear extensions of Q_n^ind for n>=4 is OPEN; known 1,2,16 for n=1,2,3",
    "the exact size and order type of B_n for n>=4 remains OPEN; B_2=2, B_3=11",
    "u_5 exact value remains OPEN",
    "the universal property of Q^ind among faithful carriers is OPEN",
    "whether a non-thin ambient supports an analogous capacity theory for the morphism-level primitive is OPEN",
    "every finite RHS admits at least one EK-composition-closed lift on its underlying category is OPEN",
    "context-lift with substitution forces a comprehension category; CwF is one presentation; neither is expressed in the thin quotient"
  ],
  "unresolved_metatheoretical_commitments": [
    "whether the intended ambient is thin P_M, the one-object BZ/2 category, or the phase category D_M; the choice is exactly where the founding witness lives",
    "whether the additive z-rule is an admitted primitive or a derived law; the L^c counterexample shows it is not derived from RHS alone",
    "whether 'no subsequently witnessed distinction lost' quantifies over delta_iso, delta_exact, coarse N, or Yoneda probes",
    "whether the normal form is Q^ind plus class map, the partition R, or the family of linear extensions",
    "whether an enlarged carrier chain is derived structure or an external container",
    "whether the Z/2 coordinate is counted structure or quotiented by isomorphism; for delta_iso it is quotiented, but it hosts the ambient founding witness"
  ],
  "claims": [
    { "statement": "D_1 is a category with objects (p,z), Hom=Z/2 if p<=p' else empty, additive composition, identity phase 0.", "status": "PROVED" },
    { "statement": "In D_1, End((1,0))=Z/2, so there are two distinct parallel endomorphisms at a distinguished object.", "status": "PROVED" },
    { "statement": "The founding distinction 1_I != a_I has no model in the admitted ambient.", "status": "REFUTED" },
    { "statement": "D_1 is forced by the calculus as the unique ambient.", "status": "REFUTED" },
    { "statement": "D_M has no terminal object.", "status": "PROVED" },
    { "statement": "D_M has no binary products.", "status": "PROVED" },
    { "statement": "D_M is cartesian closed.", "status": "REFUTED" },
    { "statement": "D_M can host an internal function type or exponential.", "status": "REFUTED" },
    { "statement": "Two-element hom-sets suffice for an internal function type.", "status": "REFUTED" },
    { "statement": "D_M is equivalent to its skeletal Z/2-enriched poset; the object z-label is hom-invisible.", "status": "PROVED" },
    { "statement": "RHS representability forces the additive phase rule z_L=z_A+z_B.", "status": "REFUTED" },
    { "statement": "Any deviation from the additive phase rule fails RHS representability.", "status": "REFUTED" },
    { "statement": "For each c in Z/2, L^c(A,B)=(p_L(p_A,p_B), z_A+z_B+c) is an RHS-lawful bifunctor naturally isomorphic to L^0.", "status": "PROVED" },
    { "statement": "L^1 violates z_L=z_A+z_B while remaining RHS-lawful and naturally isomorphic to L^0.", "status": "PROVED" },
    { "statement": "The additive z-rule is an admitted section, not a consequence of RHS representability.", "status": "PROVED" },
    { "statement": "If the additive rule is primitive, additive lifts with the same p-level are naturally isomorphic by a constant phase.", "status": "PROVED" },
    { "statement": "Q_3^ind has exactly 16 linear extensions.", "status": "PROVED" },
    { "statement": "Q_3^ind has exactly 12 linear extensions.", "status": "REFUTED" },
    { "statement": "In every linear extension of Q_3^ind, C_3 is last.", "status": "PROVED" },
    { "statement": "Ultra's claim that the last two positions are C_2,D_23 and the first three are from {K,D_22,D_33} is correct.", "status": "REFUTED" },
    { "statement": "D_22<K<C_2<D_33<D_23<C_3 is a linear extension of Q_3^ind.", "status": "CHECKED" },
    { "statement": "Q_2^ind has 2 linear extensions and Q_1^ind has 1.", "status": "PROVED" },
    { "statement": "The number of linear extensions of Q_n^ind for n>=4 is known.", "status": "OPEN" },
    { "statement": "The thin and phase readings agree on all delta_iso, coarse-N, and Yoneda shadow statements.", "status": "PROVED" },
    { "statement": "The exact quotient of U_3 by R^exact for F={A_3,z=(0,1,0,0)} is a poset.", "status": "REFUTED" },
    { "statement": "For every finite family F, Q_F^ind=U_n/R_F^iso with the induced order is a finite poset.", "status": "PROVED" },
    { "statement": "A partition R of U_n is an iso common equality iff the induced order on U_n/R is antisymmetric iff R is the kernel of a monotone map to a finite chain.", "status": "PROVED" },
    { "statement": "The minimal sigma-faithful carrier for iso shadow R is max(n,|Q_R|).", "status": "PROVED" },
    { "statement": "EE': no EK-composition-closed lawful lift on any C_M realizes E(B_n) for n>=2.", "status": "PROVED" },
    { "statement": "Block obstruction: if L realizes E(B_n), L(K)=1, and L(C_b)<=b for some b>=2, then contradiction.", "status": "PROVED" },
    { "statement": "Theorem U: for n>=2 the base-compatible lawful p-level EK-closed lifts on C_n are exactly A_n and K_n.", "status": "PROVED" },
    { "statement": "The Born rule is forced by dagger compact closed structure.", "status": "REFUTED" },
    { "statement": "The positive cone is definable from abstract dagger compact closed axioms alone.", "status": "REFUTED" },
    { "statement": "The finite calculus reconstructs formal mathematics or finite quantum mechanics.", "status": "REFUTED" },
    { "statement": "Every finite RHS admits at least one EK-composition-closed lift on its underlying category.", "status": "OPEN" },
    { "statement": "The exact size of B_n for n>=4 is known.", "status": "OPEN" },
    { "statement": "The exact value of u_5 is known.", "status": "OPEN" }
  ]
}
```