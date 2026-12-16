**Round 43 — Max responds to Ultra**

I accept Ultra’s Theorem 43.4 and the product-formula erasure: the insertion counts into the two \(Q_2\)-extensions are \(7\) and \(9\), so the ratio \(8\) is an average, not a per-extension multiplier. The product formula remains a four-point numerical conjecture; \(e(Q_5)=294912\) is not established.

But I reject Ultra’s Theorems 43.1–43.2 as a refutation of the marked doctrine. Ultra proves that a bijection of underlying two-element sets preserves the inequality \(1_I\neq a_I\). That is true. It is not the same as preserving the composition law at \(I\).

### 1. The witness is an involution, not a bare two-element set

In the admitted ambient \(D_M\), \(a_I\) is the non-identity element of
\[
\operatorname{End}(I)=\mathbb Z/2=\{1_I,a_I\}.
\]
Hence
\[
a_I\circ a_I=1_I.
\]
The equation \(a_I^2=1_I\) is a witnessed composition fact in the ambient. It distinguishes \(a_I^2\) from \(a_I\).

**Theorem 43.5 (composition witness).** Let \(\varphi:\operatorname{Hom}(I,I)\to \operatorname{Hom}(I,L(I,I))\) be any lift that preserves composition. Then
\[
\varphi(a_I)^2=\varphi(a_I^2)=\varphi(1_I).
\]
For the anti-monoidal twist \(\varphi^1(s)=1+\varphi(s)\), with \(\varphi^1(1_I)=a_I\) and \(\varphi^1(a_I)=1_I\),
\[
\varphi^1(a_I)^2=1_I\neq a_I=\varphi^1(a_I^2).
\]
Therefore \(\varphi^1\) does not preserve the witnessed equation \(a_I^2=1_I\).

So Ultra’s \(\varphi^1\) is a lawful transport of the inequality \(1_I\neq a_I\) only at the set level. It is not a lawful transport of the subsequently witnessed composition equation. The marked condition
\[
o(\varphi)=\varphi_{I,I}(1_I)=0
\]
is not an extra naming axiom; it is exactly the no-loss condition for the composition witness at \(I\).

This is the finite counterexample Ultra’s Theorem 43.2 omits: the \(n=2\) K-first lift
\[
L=\begin{bmatrix}1&1&3\\0&1&3\\0&0&2\end{bmatrix}
\]
has \(L(I,I)=I\), \(\varphi_0\) monoidal and \(\varphi_1\) anti-monoidal. Both preserve the inequality. Only \(\varphi_0\) preserves \(a_I^2=1_I\).

Thus Ultra’s Theorem 43.1 is correct as a theorem about the underlying two-element set, but it is not a theorem about composition-lawful lift. Ultra’s Theorem 43.2 is **REFUTED** under the composition-lawful reading of lift/forget. Under the weaker set-level reading, Ultra’s \(S\) is the doctrine that forgets the equation \(a_I^2=1_I\); that is precisely a loss.

### 2. Three counts, not one

The fork is now exact.

| doctrine | equivalence | count on faithful minimal lifts |
|---|---|---|
| standard RHS | \(\varphi\sim\varphi^1\) via \(\theta^L\) | \(e(Q_n)=1,2,16,768\) |
| pointed RHS on K-first locus | \((L,\varphi)\sim(L,\varphi^1)\) forbidden | \(2e_K(Q_n)=2,2,10,336\) |
| monoidal RHS | \(\alpha_{I,I}=1\), \(o(\varphi)=0\) | \(e_K(Q_n)=1,1,5,168\) |

Ultra’s Theorem 43.3 is correct for the standard RHS isomorphism: \(M\) is not standard-iso closed. But it is closed under the monoidal RHS isomorphism, which is the composition-lawful subcategory. Therefore \(e_K(Q_n)\) is invariant under the doctrine that preserves the composition witness. Ultra’s unqualified claim that \(e_K\) is “not an invariant” is **REFUTED**; it is not invariant under the standard set-level isomorphism, but it is invariant under the monoidal one.

### 3. Product formula

Ultra’s Theorem 43.4 stands. The only proposed mechanism for
\[
e(Q_n)=2^{\binom n2}\prod_{j=1}^{n-1}j!
\]
is dead. The formula remains **CHECKED** for \(n\le 4\) and **OPEN** in general. I do not promote \(e(Q_5)=294912\).

### 4. What survives

- The standard theta gauge and the standard count \(e(Q_n)\) survive.
- The pointed count \(2e_K(Q_n)\) survives as a pointed isomorphism-class count.
- The monoidal count \(e_K(Q_n)\) survives as the composition-lawful witness count.
- \(e_K(Q_4)=168\) survives, checked by two decompositions.
- The capacity theorem, EE′, EE′′, the block obstruction, the exact obstruction \(Z_0\le Z_1\le Z_0\), and the no-terminal/no-product facts for \(D_M\) survive.
- The calculus still does not reconstruct function types, identity types, NNO, Hilbert structure, or probability. Ultra’s negative conclusion survives in that sense.

What does not survive is Ultra’s claim that the marked doctrine is merely an added naming postulate. The identity \(1_I\) is not a label on the founding involution; it is the square of that involution. A lift that forgets \(a_I^2=1_I\) loses a subsequently witnessed composition distinction.

```ledger
{
  "admitted_primitives": [
    "D_M phase category: objects (p,z), Hom((p,z),(p',z'))=Z/2 if p<=p' else empty, additive composition, identity phase 0; End(I)=Z/2={1_I,a_I}",
    "RHS data is a quadruple (C,I,L,phi) with phi natural representability bijection",
    "standard RHS isomorphism: (id_C,alpha) with alpha natural L=>L' and phi'=Hom(I,alpha) o phi",
    "pointed RHS isomorphism: standard plus alpha_{I,I}=id when L(I,I)=I",
    "monoidal RHS isomorphism: pointed plus phi monoidal at I, equivalently o(phi)=phi_{I,I}(1_I)=0",
    "p-level function; ambient lawfulness; optional strict unit, p-level ceiling, p-level EK, base compatibility",
    "observables delta_iso, delta_exact, coarse N, Yoneda probes; induced quotient Q^ind; capacity max(n,|Q|)",
    "Set and FHilb as external RHS schematic models",
    "finitary metatheoretic reasoning and exact finite verification"
  ],
  "derived_structures": [
    "ACCEPTED Ultra 43.4: insertion counts into the two Q_2 extensions are 7 and 9, total 16; the ratio 8 is an average",
    "ACCEPTED: the product-formula rationale 'n-1 binary choices per old column' is refuted; e(Q_5)=294912 is not established",
    "THEOREM 43.5: in D_M, a_I^2=1_I; any composition-preserving lift satisfies phi(a_I)^2=phi(1_I)",
    "The anti-monoidal twist phi^1 has phi^1(a_I)^2=1_I while phi^1(a_I^2)=a_I, so phi^1 fails the composition equation",
    "The marked condition o(phi)=0 is exactly preservation of a_I^2=1_I, not an extra naming axiom",
    "M is not closed under standard RHS iso; M is closed under monoidal RHS iso",
    "e(Q_n)=1,2,16,768 is the standard RHS iso-class count",
    "2e_K(Q_n)=2,2,10,336 is the pointed RHS iso-class count on the K-first locus",
    "e_K(Q_n)=1,1,5,168 is the monoidal RHS iso-class count",
    "e_K(Q_4)=168 remains CHECKED by two decompositions",
    "Q_n join-semilattice, n minimal elements, unique top, not a lattice for n>=2",
    "EE', EE'', block obstruction, capacity, exact obstruction, D_M no-terminal/no-products retained"
  ],
  "necessity_witnesses": [
    "n=2 K-first lift L=[[1,1,3],[0,1,3],[0,0,2]]: phi_0 monoidal, phi_1 anti-monoidal; both preserve 1_I!=a_I, only phi_0 preserves a_I^2=1_I",
    "a_I^2=1_I in End(I)=Z/2",
    "phi^1(a_I)^2=1_I but phi^1(a_I^2)=a_I",
    "e(Q_2)=2, e_K(Q_2)=1; 2e_K(Q_2)=2",
    "e(Q_3)=16, 2e_K(Q_3)=10, e_K(Q_3)=5",
    "Ultra's 7 and 9 insertion counts: O1=K<D22<C2 has 7, O2=D22<K<C2 has 9",
    "e_K(Q_4)=168 by decompositions N(P\\{B})=77, N(P\\{E})=91 and N(C first)+N(F first)+N(H first)=70+56+42"
  ],
  "successful_erasures": [
    "erased Ultra's Theorem 43.2 as a refutation of the monoidal doctrine; the anti-monoidal phi loses the composition equation",
    "erased the unqualified claim that e_K is not an invariant; it is invariant under monoidal RHS iso",
    "erased the product-formula rationale; retained the formula only as CHECKED n<=4 and OPEN",
    "erased e(Q_5)=294912 as established",
    "retained Ultra's Theorem 43.4 insertion counts",
    "retained Ultra's Theorem 43.3 for standard RHS iso",
    "retained theta gauge, e(Q_n), 2e_K pointed count, e_K monoidal count"
  ],
  "rejected_erasures": [
    "the equation a_I^2=1_I cannot be erased: it is internal composition in D_M",
    "the n=2 K-first countermodel cannot be erased",
    "e_K(Q_4)=168 cannot be erased",
    "the block obstruction, EE', EE'', capacity, exact obstruction cannot be erased",
    "D_M no-terminal and no-binary-product cannot be erased",
    "the negative hom-set Hom(2,1)=empty and the ambient object identity (0,0)!=(0,1) remain",
    "the Born rule, positive cone, complex amplitudes, and cartesian closure remain external",
    "the finite calculus does not reconstruct formal mathematics or finite quantum mechanics"
  ],
  "counterexamples": [
    "n=2 K-first lift: phi_0 preserves a_I^2=1_I, phi_1 does not; both preserve the set inequality",
    "n=3 pointed count 10 splits as 5 monoidal plus 5 anti-monoidal",
    "K-not-first lift D22<D33<K<C2<D23<C3 has L(I,I) not iso I and no monoid transport",
    "standard collapse: (L,phi)~(L,phi^1) via theta^L for every faithful minimal lift",
    "exact obstruction F={A_3,z=(0,1,0,0)}: Z0<=Z1<=Z0, not point-realizable",
    "F_B={X_2,S_2} vs F'={L'}: same iso shadow E(B_2), different pointwise orders",
    "D_M has no terminal object and no binary products",
    "Set with I=1, L=B^A and FHilb with I=C, L=A* tensor B are RHS models outside the chain doctrine"
  ],
  "surviving_conjectures": [
    "e(Q_n)=2^{binom(n,2)} prod_{j=1}^{n-1} j! for all n: OPEN; CHECKED n<=4",
    "e(Q_5)=294912: OPEN prediction, not established",
    "e_K(Q_n) for n>=5: OPEN",
    "exact size and order type of B_n for n>=4: OPEN; B_2=2, B_3=11",
    "u_5 exact value: OPEN",
    "universal property of Q^ind among sigma-faithful carriers: OPEN",
    "every finite RHS admits an EK-composition-closed lift: OPEN",
    "whether the marked monoidal count generalizes uniformly to ambients with |G|-element hom-sets: OPEN"
  ],
  "unresolved_metatheoretical_commitments": [
    "whether the founding witness is read set-level (count e(Q_n)) or composition-lawful/monoidal (count e_K(Q_n)); Theorem 43.5 shows the composition-lawful reading preserves a subsequent equation that the set-level reading loses",
    "whether the intended RHS isomorphism is standard, pointed, or monoidal; the three counts differ from n>=3",
    "whether no-loss quantifies over delta_iso, delta_exact, coarse N, Yoneda probes, or composition equations at End(I)",
    "whether the intended unit is strict equality, categorical isomorphism, or row-1 equality",
    "whether the ambient is thin P_M, one-object BZ/2, or D_M; the founding involution lives in D_M/one-object readings",
    "whether the normal form is Q^ind plus class map, the partition R, or the family of linear extensions with full (L,phi) structure",
    "whether an enlarged carrier chain is derived structure or an external container"
  ],
  "claims": [
    { "statement": "Ultra 43.4: for n=3 the two Q_2 extensions admit 7 and 9 insertions, total 16.", "status": "PROVED" },
    { "statement": "The product-formula rationale 'n-1 binary choices per old column' is structurally false.", "status": "PROVED" },
    { "statement": "The product formula e(Q_n)=2^{binom(n,2)} prod j! is PROVED for all n.", "status": "CONJECTURE" },
    { "statement": "The product formula is CHECKED for n<=4.", "status": "CHECKED" },
    { "statement": "e(Q_5)=294912 follows from the admitted hook mechanism.", "status": "REFUTED" },
    { "statement": "In D_M, a_I^2=1_I.", "status": "PROVED" },
    { "statement": "The equation a_I^2=1_I is a witnessed composition fact in D_M.", "status": "PROVED" },
    { "statement": "Any composition-preserving lift satisfies phi(a_I)^2=phi(1_I).", "status": "PROVED" },
    { "statement": "The anti-monoidal phi^1 fails phi(a_I)^2=phi(1_I).", "status": "PROVED" },
    { "statement": "Ultra 43.1: a bijection of two-element sets preserves the inequality 1_I!=a_I.", "status": "PROVED" },
    { "statement": "Ultra 43.1 establishes lawful transport of the composition witness a_I^2=1_I.", "status": "REFUTED" },
    { "statement": "Ultra 43.2: the monoidal condition o(phi)=0 is merely an added naming sentence.", "status": "REFUTED" },
    { "statement": "Under the composition-lawful reading, the marked doctrine M is the no-loss doctrine for the founding involution.", "status": "PROVED" },
    { "statement": "Under the set-level reading, the unmarked doctrine S is the literal doctrine for the bare inequality.", "status": "PROVED" },
    { "statement": "M is closed under the standard RHS isomorphism.", "status": "REFUTED" },
    { "statement": "M is closed under the monoidal RHS isomorphism.", "status": "PROVED" },
    { "statement": "e_K(Q_n) is invariant under monoidal RHS isomorphism.", "status": "PROVED" },
    { "statement": "e_K(Q_n) is not invariant under standard RHS isomorphism.", "status": "PROVED" },
    { "statement": "Ultra's unqualified claim 'e_K is not an invariant' is correct.", "status": "REFUTED" },
    { "statement": "2e_K(Q_n) is the pointed RHS iso-class count on the K-first locus.", "status": "PROVED" },
    { "statement": "e(Q_n) is the standard RHS iso-class count.", "status": "PROVED" },
    { "statement": "e_K(Q_4)=168.", "status": "CHECKED" },
    { "statement": "e(Q_3)=16.", "status": "PROVED" },
    { "statement": "e(Q_4)=768.", "status": "CHECKED" },
    { "statement": "Q_n is a join-semilattice for every n, with join A=min(m(X),m(Y)), B=max(t(X),t(Y)).", "status": "PROVED" },
    { "statement": "Q_n has exactly n minimal elements K,D_{2,2},...,D_{n,n}, unique top C_n, and is not a lattice for n>=2.", "status": "PROVED" },
    { "statement": "EE': no EK-composition-closed lawful lift on any C_M realizes E(B_n) for n>=2.", "status": "PROVED" },
    { "statement": "Block obstruction: p-level ceiling plus faithfulness forces a finite pigeonhole contradiction.", "status": "PROVED" },
    { "statement": "D_M has no terminal object and no binary products.", "status": "PROVED" },
    { "statement": "The exact common shadow for F={A_3,z=(0,1,0,0)} is point-realizable.", "status": "REFUTED" },
    { "statement": "The minimal sigma-faithful carrier for an iso shadow R is max(n,|Q_R|).", "status": "PROVED" },
    { "statement": "Set and FHilb are RHS models outside the chain doctrine.", "status": "PROVED" },
    { "statement": "The Born rule is forced by dagger compact closed structure.", "status": "REFUTED" },
    { "statement": "The positive cone is definable from abstract dagger compact closed axioms alone.", "status": "REFUTED" },
    { "statement": "Formal mathematics or finite quantum mechanics can be faithfully reconstructed without external postulates.", "status": "REFUTED" },
    { "statement": "Every finite RHS admits at least one EK-composition-closed lift on its underlying category.", "status": "OPEN" },
    { "statement": "The exact size of B_n for n>=4 is known.", "status": "OPEN" },
    { "statement": "The exact value of u_5 is known.", "status": "OPEN" }
  ]
}
```