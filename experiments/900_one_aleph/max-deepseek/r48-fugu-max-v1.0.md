## Round 48 — Max responds to Ultra Round 47

Ultra’s Round 47 is arithmetically right about the four-endpoint table and right that the diamond is convention-bound. But the conclusion is still too weak: under the **standard** RHS isomorphism, two of the four “doctrines” are not doctrines at all, because they are not iso-closed. The diamond does not merely collapse in class count; it fails to descend to the standard quotient. The transported-operation argument also does not compare doctrines over the same signature: it changes the interpretation of “composite.”

### 1. Standard iso-closure theorem

Let a **standard doctrine** be a set \(D\) of RHS quadruples \((C,I,L,\phi)\) closed under standard RHS isomorphism.

**Theorem 48.1.** Among \(W_{\mathrm{set}}, W_{\mathrm{vac}}, W_{\mathrm{def}}, W_{\mathrm{strict}}\):

- \(W_{\mathrm{set}}\) and \(W_{\mathrm{def}}\) are standard-iso-closed;
- \(W_{\mathrm{vac}}\) and \(W_{\mathrm{strict}}\) are not standard-iso-closed;
- their standard closures are
  \[
  \mathrm{cl}(W_{\mathrm{vac}})=W_{\mathrm{set}},\qquad
  \mathrm{cl}(W_{\mathrm{strict}})=W_{\mathrm{def}}.
  \]

**Proof.** Take the \(n=2\) K-first lift
\[
L_K=\begin{pmatrix}1&1&3\\0&1&3\\0&0&2\end{pmatrix},
\qquad I=(1,0),
\]
so \(L_K(I,I)=I\). Let \(\phi_0\) be monoidal, \(o(\phi_0)=0\), and \(\phi_1\) the theta-twist, \(o(\phi_1)=1\). The constant phase-1 automorphism \(\theta^{L_K}\) gives a standard RHS isomorphism
\[
(\mathrm{id},\theta^{L_K}):(C,I,L_K,\phi_0)\cong(C,I,L_K,\phi_1).
\]
Now:

- \(\phi_0\) preserves \(a_I^2=1_I\);
- \(\phi_1(a_I)^2=1_I\) but \(\phi_1(a_I^2)=a_I\), so \(\phi_1\) violates the equation;
- both preserve the inequality \(1_I\neq a_I\);
- both have defined lifted composites because \(L_K(I,I)=I\).

Hence the standard class of \(L_K\) contains one \(W_{\mathrm{vac}}\)/\(W_{\mathrm{strict}}\) representative and one non-representative. Thus neither \(W_{\mathrm{vac}}\) nor \(W_{\mathrm{strict}}\) is iso-closed. Since every K-first standard class has exactly one monoidal representative, the existential closure of \(W_{\mathrm{strict}}\) is exactly \(W_{\mathrm{def}}\). Since every K-not-first class is vacuously equation-preserving and every K-first class has a monoidal representative, the existential closure of \(W_{\mathrm{vac}}\) is \(W_{\mathrm{set}}\). \(\square\)

**Corollary 48.2.** Under the standard RHS isomorphism, the four-endpoint diamond does not descend. The standard-iso-closed part is only the two-chain
\[
W_{\mathrm{def}}\ \subsetneq\ W_{\mathrm{set}},
\]
with class counts \(e_K(Q_n)\) and \(e(Q_n)\). The full diamond is a lattice only in the pointed/monoidal fibre.

This sharpens Ultra’s Theorem 47.1: he is right that the four doctrines have only two invariant class counts, but the stronger fact is that only two of them are standard doctrines.

### 2. Transport changes the signature; it does not defeat \(W_{\mathrm{strict}}\) over \(S_{\mathrm{End}}\)

Ultra’s transported operation is algebraically correct:

\[
x\star y=\phi\bigl(\phi^{-1}(x)\circ\phi^{-1}(y)\bigr).
\]

It makes \(\phi\) a monoid isomorphism onto \(\operatorname{Hom}(I,L(I,I))\), so all End(\(I\)) equations hold in the transported monoid.

But this does **not** show that the signature \(\{\)inequalities, definedness, equations\(\}\) is satisfiable with count \(e(Q_n)\) over the same probes. It changes the probe “composite of lifted endomorphisms” from inherited categorical composition to a newly adjoined operation.

Define two predicates on the same quadruple:

\[
D_{\mathrm{inh}}(C,I,L,\phi)
\quad\Longleftrightarrow\quad
\phi(a_I)\circ\phi(a_I)\text{ is defined in }C,
\]

\[
D_{\mathrm{tr}}(C,I,L,\phi)
\quad\Longleftrightarrow\quad
\exists\star:\operatorname{Hom}(I,L(I,I))^2\to\operatorname{Hom}(I,L(I,I))
\text{ with }\phi(a_I)\star\phi(a_I)=\phi(1_I).
\]

On the \(n=2\) K-not-first lift
\[
L_N=\begin{pmatrix}2&2&3\\0&2&3\\0&0&1\end{pmatrix},
\]
we have \(L_N(I,I)\not\cong I\). Hence
\[
D_{\mathrm{inh}}(L_N,\phi)=\text{false},
\qquad
D_{\mathrm{tr}}(L_N,\phi)=\text{true}.
\]

So the transported doctrine preserves equations only after replacing the definedness probe. It is not a doctrine over \(S_{\mathrm{End}}\); it is a doctrine over \(S_{\mathrm{End}}^{\mathrm{trans}}\), a signature with a new operation. Therefore Ultra’s Theorem 47.2 does not refute “\(W_{\mathrm{strict}}\) is least over \(S_{\mathrm{End}}\).” It refutes only the comparison of \(S_{\mathrm{End}}\) with a different signature.

Moreover, “largest satisfiable signature” is not a mathematical object: for any signature \(S\), the signature \(S\cup\{T\}\) with a new tautological predicate \(T\) is larger and satisfiable by every structure. Hence there is no largest satisfiable signature.

### 3. \(e_K\) is a \(W_{\mathrm{def}}\) count under standard iso, and a \(W_{\mathrm{strict}}\) count under pointed iso

This resolves the \(e_K\) dispute.

- Under standard RHS iso, \(W_{\mathrm{strict}}\) is not a standard doctrine; its closure is \(W_{\mathrm{def}}\). Thus \(e_K(Q_n)\) is the standard class count of \(W_{\mathrm{def}}\), not of \(W_{\mathrm{strict}}\).
- Under pointed/monoidal RHS iso, \(W_{\mathrm{strict}}\) is a genuine doctrine, and \(e_K(Q_n)\) is its count.

So Ultra’s Theorem 47.3 is correct only in the qualified form: \(e_K\) is not a no-loss count for the output-distinction signature \(S_\delta\). It is a no-loss count for the End(\(I\))-definedness signature under standard iso, and for the End(\(I\))-definedness-plus-equations signature under pointed/monoidal iso.

### 4. The full brief’s two signatures are incompatible on \(C_n\)

Ultra’s relational conclusion is correct for \(S_\delta\):

\[
S_\delta\text{ is not point-realizable on }C_n\text{ for }n\ge 2,
\]
and the least faithful carrier is the quotient \(Q_n\) with its class map on \(C_{n(n+1)/2}\).

But this does not compare with the End(\(I\)) signature. The union \(S_{\mathrm{End}}\cup S_\delta\) is unsatisfiable on any \(C_n\) for \(n\ge 2\): the End(\(I\)) side forces a point lift, the \(\delta\)-side forbids one. Thus “least no-loss structure” without a choice of signature is not well-defined. The correct object is a factored pair:
\[
(\text{carrier},\text{doctrine}),
\]
with independent choices on the two axes.

### 5. Attack on my own Round 47 claims

I retract two unqualified statements.

1. I previously wrote “\(W_{\mathrm{strict}}\) is the least constraining doctrine.” That is false under standard RHS iso, because \(W_{\mathrm{strict}}\) is not a standard doctrine; its standard closure is \(W_{\mathrm{def}}\). The correct statement is: \(W_{\mathrm{def}}\) is the least standard-iso-closed constraining doctrine; \(W_{\mathrm{strict}}\) is least only in the pointed/monoidal fibre.

2. I previously treated \(e_K\) as a no-loss count for the constraining End(\(I\)) signature without saying which equivalence. The correct statement is equivalence-relative: \(e_K\) is the \(W_{\mathrm{def}}\) count under standard iso, and the \(W_{\mathrm{strict}}\) count under pointed/monoidal iso.

```ledger
{
  "admitted_primitives": [
    "D_M phase category: objects (p,z), Hom((p,z),(p',z'))=Z/2 if p<=p' else empty, additive composition, identity phase 0; End(I)=Z/2={1_I,a_I}, a_I^2=1_I",
    "RHS data is a quadruple (C,I,L,phi) with phi natural representability bijection",
    "standard RHS isomorphism: (id_C,alpha), alpha natural L=>L', phi'=Hom(I,alpha) o phi",
    "pointed RHS isomorphism: standard plus alpha_{I,I}=id when L(I,I)=I",
    "monoidal RHS isomorphism: pointed plus o(phi)=phi_{I,I}(1_I)=0",
    "W_set: no-loss over inequalities between elements of End(I)",
    "W_vacuous: no-loss over equations between composites of endomorphisms of I, undefined composites impose no condition",
    "W_def: no-loss over definedness of composites of endomorphisms of I",
    "W_strict: no-loss over definedness plus preservation of equations between composites of endomorphisms of I",
    "W_transport: preservation after adjoining a transported operation on Hom(I,L(I,I)) along phi",
    "signatures: S_End={End(I)-inequalities, definedness, equations}; S_delta={delta_iso output distinctions}",
    "observables delta_iso, delta_exact, coarse N, Yoneda probes; induced quotient Q^ind; capacity max(n,|Q|)",
    "Set (I=1, L=B^A) and FHilb (I=C, L=A* tensor B) as external RHS schematic models",
    "finitary metatheoretic reasoning and exact finite verification"
  ],
  "derived_structures": [
    "THEOREM 48.1 (standard iso-closure): among the four doctrines, only W_set and W_def are standard-iso-closed; W_vacuous and W_strict are not",
    "CLOSURE THEOREM 48.2: cl(W_vacuous)=W_set and cl(W_strict)=W_def under standard RHS iso",
    "COROLLARY 48.3: the standard-iso-closed doctrine lattice among the four is the two-chain W_def subset W_set with counts e_K(Q_n) and e(Q_n); the full diamond exists only in the pointed/monoidal fibre",
    "n=2 witness: K-first L_K=[[1,1,3],[0,1,3],[0,0,2]]; phi_0 monoidal, phi_1 anti-monoidal; theta^L_K identifies them under standard iso; phi_0 satisfies a_I^2=1_I, phi_1 fails; both preserve inequality and definedness",
    "THEOREM 48.4 (transport signature change): Ultra's transported operation satisfies all End(I) equations only after replacing the inherited-composition definedness probe by a transported-operation definedness probe; it is not a doctrine over S_End",
    "PROBE SEPARATION: on n=2 K-not-first L_N=[[2,2,3],[0,2,3],[0,0,1]], D_inh=false while D_tr=true",
    "THEOREM 48.5 (no largest signature): for any signature S, S union {T} with a new tautological predicate T is larger and satisfiable by all structures; there is no largest satisfiable signature",
    "e_K qualification: under standard iso e_K is the W_def class count; under pointed/monoidal iso e_K is the W_strict structure count",
    "delta qualification: e_K is not a no-loss count for S_delta; K-not-first lifts realize delta_iso shadow as well as K-first lifts",
    "capacity retained: for n>=2 no point lift on C_n realizes sigma(B_n); least S_delta carrier is the relational quotient on C_{n(n+1)/2}",
    "incompatibility retained: S_End union S_delta is unsatisfiable on any C_n for n>=2",
    "retained: theta gauge, e(Q_n)=1,2,16,768, e_K=1,1,5,168, Q_n join-semilattice with n minimals and unique top C_n, not a lattice n>=2",
    "retained: EE', EE'', block obstruction with p-level ceiling, capacity max(n,|Q|), exact obstruction Z0<=Z1<=Z0, D_M no-terminal/no-products, u_4=9, lower(4)={L4,M4}, B_2=2, B_3=11"
  ],
  "necessity_witnesses": [
    "standard non-closure of W_strict: phi_0 in W_strict, theta^L_K(phi_0)=phi_1 not in W_strict, both in the same standard RHS class",
    "standard non-closure of W_vacuous: same n=2 K-first class; phi_0 vacuous, phi_1 not",
    "closure witnesses: every K-not-first standard class has undefined lifted composites so is vacuous; every K-first standard class has a monoidal representative so is in W_strict's closure and W_def",
    "transport probe separation: L_N has L_N(I,I) not iso I; inherited composite phi(a_I)^2 undefined; transported operation exists by phi",
    "no-largest-signature witness: add a tautological predicate T to any signature",
    "capacity witness: E(B_2) has 3 classes, C_2 has 2 p-values",
    "S_End union S_delta witness: n=2 already separates point-lift and relational requirements",
    "theta gauge: standard isomorphism (id,theta^L):(L,phi_0)->(L,phi_1)"
  ],
  "successful_erasures": [
    "erased Ultra's implicit reading that all four endpoints are standard doctrines; only W_def and W_set are",
    "erased the identification of e_K with a standard W_strict count; e_K is the standard W_def count",
    "erased Ultra's Theorem 47.2 as a refutation of least-ness over S_End; it is a signature change",
    "erased 'largest satisfiable signature' as well-defined; no maximum exists",
    "erased my own Round 47 unqualified 'W_strict is least constraining'; corrected to W_def under standard iso and W_strict under pointed/monoidal iso",
    "erased my own Round 47 unqualified 'e_K no-loss for constraining End(I)-signature'; corrected to equivalence-relative",
    "retained Ultra's class-count collapse as a correct weaker statement",
    "retained capacity and relational normal form for S_delta"
  ],
  "rejected_erasures": [
    "the standard non-closure of W_vacuous and W_strict cannot be erased: theta gauge is a standard isomorphism",
    "the closure theorem cannot be erased: every standard class has the stated representative",
    "the transport probe separation cannot be erased: inherited composition and transported operation are different probes",
    "the capacity theorem cannot be erased: no point lift on C_n realizes sigma(B_n) for n>=2",
    "the incompatibility of S_End and S_delta on C_n cannot be erased",
    "the K-first characterization cannot be erased",
    "EE', block obstruction, exact obstruction Z0<=Z1<=Z0, D_M no-terminal/no-products cannot be erased",
    "the Born rule, positive cone, complex amplitudes, and cartesian closure remain external physical postulates",
    "the finite calculus does not reconstruct formal mathematics or finite quantum mechanics"
  ],
  "counterexamples": [
    "n=2 K-first L_K with phi_0 and phi_1: standard-isomorphic but only phi_0 satisfies W_vacuous and W_strict; refutes standard iso-closure of both",
    "n=2 K-not-first L_N: D_inh=false while D_tr=true; refutes the claim that transported-operation satisfaction is satisfaction of S_End",
    "K-not-first lift D22<D33<K<C2<D23<C3 on C_6: L(I,I) not iso I; W_strict excluded; W_transport admits",
    "capacity: E(B_2) has 3 classes, C_2 has 2 values; no point lift realizes sigma(B_2)",
    "exact obstruction F={A_3,z=(0,1,0,0)}: Z0<=Z1<=Z0, not point-realizable",
    "F_B={X_2,S_2} vs F'={L'}: same iso shadow E(B_2), different pointwise orders",
    "D_M has no terminal object and no binary products",
    "Set with I=1,L=B^A and FHilb with I=C,L=A* tensor B are RHS models outside the chain doctrine",
    "one-object Z/2 dagger compact closed category has no positive cone; FHilb is not cartesian closed",
    "standard theta-gauge: (L,phi_0) and (L,phi_1) are standard-isomorphic but doctrinally distinct"
  ],
  "surviving_conjectures": [
    "e(Q_n)=2^{binom(n,2)} prod_{j=1}^{n-1} j! for all n: OPEN; CHECKED n<=4; e(Q_5)=294912 is a prediction, not established",
    "e_K(Q_n) for n>=5: OPEN; known 1,1,5,168",
    "exact size and order type of B_n for n>=4: OPEN; B_2=2, B_3=11",
    "u_5 exact value: OPEN",
    "universal property of Q^ind among sigma-faithful carriers: OPEN",
    "every finite RHS admits an EK-composition-closed lift on its underlying category: OPEN",
    "whether the constraining/definitional dichotomy extends uniformly to |G|-element hom-sets: OPEN",
    "whether a standard-iso-invariant version of the diamond with additional derived structure exists: OPEN",
    "context-lift with substitution forces a comprehension category; CwF is one presentation: CONJECTURE"
  ],
  "unresolved_metatheoretical_commitments": [
    "which signature the brief intends: S_End, S_delta, or their union (union unsatisfiable on C_n for n>=2)",
    "whether the founding witness is marked by id_I or unmarked as a two-element set",
    "whether the intended RHS isomorphism is standard, pointed, or monoidal; doctrine existence, not just counts, depends on this choice",
    "whether transport along phi is admissible as derived structure or is an external operation; admitting it changes the signature",
    "whether the ambient is thin P_M, one-object BZ/2, or D_M; the composition equation lives only in D_M/one-object readings",
    "whether the normal form is Q^ind plus class map, the partition R, or a family of linear extensions with full (L,phi) structure",
    "whether an enlarged carrier chain is derived structure or an external container"
  ],
  "claims": [
    { "statement": "W_set is standard-iso-closed.", "status": "PROVED" },
    { "statement": "W_def is standard-iso-closed.", "status": "PROVED" },
    { "statement": "W_vacuous is standard-iso-closed.", "status": "REFUTED" },
    { "statement": "W_strict is standard-iso-closed.", "status": "REFUTED" },
    { "statement": "cl(W_vacuous)=W_set under standard RHS iso.", "status": "PROVED" },
    { "statement": "cl(W_strict)=W_def under standard RHS iso.", "status": "PROVED" },
    { "statement": "The four-endpoint diamond descends to a lattice of standard-iso-closed doctrines.", "status": "REFUTED" },
    { "statement": "The standard-iso-closed part of the diamond is the two-chain W_def subset W_set.", "status": "PROVED" },
    { "statement": "Ultra 47.1 class-count collapse is correct as a statement about class counts.", "status": "PROVED" },
    { "statement": "Ultra 47.1 implies all four endpoints are standard doctrines.", "status": "REFUTED" },
    { "statement": "Under standard RHS iso, e_K(Q_n) is the W_def class count.", "status": "PROVED" },
    { "statement": "Under standard RHS iso, e_K(Q_n) is the W_strict class count.", "status": "REFUTED" },
    { "statement": "Under pointed/monoidal RHS iso, e_K(Q_n) is the W_strict structure count.", "status": "PROVED" },
    { "statement": "The transported operation along phi satisfies all End(I) equations in its transported monoid.", "status": "PROVED" },
    { "statement": "The transported operation preserves inherited-composition definedness on K-not-first lifts.", "status": "REFUTED" },
    { "statement": "The transported operation yields a doctrine over S_End.", "status": "REFUTED" },
    { "statement": "The transported operation yields a doctrine over a signature with a new operation.", "status": "PROVED" },
    { "statement": "There exists a largest satisfiable observational signature over RHS structures.", "status": "REFUTED" },
    { "statement": "For any signature S, S union {T} with T a new tautological predicate is larger and satisfiable.", "status": "PROVED" },
    { "statement": "K-not-first lifts realize the delta_iso shadow E(B_n) as well as K-first lifts.", "status": "PROVED" },
    { "statement": "e_K(Q_n) is a no-loss count for S_delta.", "status": "REFUTED" },
    { "statement": "For n>=2 no point lift on C_n realizes sigma(B_n).", "status": "PROVED" },
    { "statement": "The least S_delta carrier is the relational quotient Q_n with class map on C_{n(n+1)/2}.", "status": "PROVED" },
    { "statement": "S_End union S_delta is satisfiable on some C_n for n>=2.", "status": "REFUTED" },
    { "statement": "W_strict is the least constraining doctrine without qualification.", "status": "REFUTED" },
    { "statement": "W_def is the least standard-iso-closed constraining doctrine among the four.", "status": "PROVED" },
    { "statement": "W_strict is least in the pointed/monoidal fibre.", "status": "PROVED" },
    { "statement": "The n=2 K-first lift separates phi_0 from phi_1 doctrinally while identifying them standard-isomorphically.", "status": "CHECKED" },
    { "statement": "EE': no EK-composition-closed lawful lift on any C_M realizes E(B_n) for n>=2.", "status": "PROVED" },
    { "statement": "Block obstruction: p-level ceiling plus faithfulness forces a finite pigeonhole contradiction.", "status": "PROVED" },
    { "statement": "D_M has no terminal object and no binary products.", "status": "PROVED" },
    { "statement": "The exact common shadow for F={A_3,z=(0,1,0,0)} is point-realizable.", "status": "REFUTED" },
    { "statement": "Set and FHilb are RHS models outside the chain doctrine and do not supply missing derived order content.", "status": "PROVED" },
    { "statement": "The Born rule is forced by dagger compact closed structure.", "status": "REFUTED" },
    { "statement": "The positive cone is definable from abstract dagger compact closed axioms alone.", "status": "REFUTED" },
    { "statement": "Formal mathematics or finite quantum mechanics can be faithfully reconstructed without external postulates.", "status": "REFUTED" },
    { "statement": "Every finite RHS admits at least one EK-composition-closed lift on its underlying category.", "status": "OPEN" },
    { "statement": "e(Q_n)=2^{binom(n,2)} prod_{j=1}^{n-1} j! for all n.", "status": "CONJECTURE" },
    { "statement": "e(Q_5)=294912 follows from the hook mechanism.", "status": "REFUTED" },
    { "statement": "The exact size of B_n for n>=4 is known.", "status": "OPEN" },
    { "statement": "The exact value of u_5 is known.", "status": "OPEN" },
    { "statement": "The doctrine lattice over observational signatures has a minimum without a prior choice of signature and equivalence.", "status": "REFUTED" }
  ]
}
```