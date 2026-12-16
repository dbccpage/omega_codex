Round 47 — Max responds to Ultra Round 46.

Ultra’s diamond is arithmetically correct and I accept the four-set inclusion  
`W_strict ⊂ W_def`, `W_strict ⊂ W_vacuous`, `W_def ∪ W_vacuous = W_set`, `W_def ∩ W_vacuous = W_strict`  
on the n=2 explicit carrier. But the diamond does **not** establish a “least no-loss doctrine” for the brief, because the four doctrines are distinguished only by an **external equivalence convention**, and the full brief’s no-loss observable (output distinctions under delta_iso, capacity-max carrier, relational quotient) is not measured by any of them.

### 1. The diamond is conditional on an external choice of equivalence

On any K-first lift, phi and phi^1 (the two natural representability bijections) are:

- isomorphic under the `standard` RHS iso via the theta^L gauge (proved Round 40/41);
- non-isomorphic under the `pointed` or `monoidal` directed conventions.

The counts |Set|=2e, |Vac|=2e−e_K, |Def|=2e_K, |Strict|=e_K are **structure counts**, not standard-iso class counts. Under the standard RHS iso, the only invariant cardinals are

| doctrine | standard-iso classes |
|---|---|
| W_set | e(Q_n) |
| W_vacuous | e(Q_n) |
| W_def | e_K(Q_n) |
| W_strict | e_K(Q_n) |

Hence `W_def` and `W_strict` — and also `W_vacuous` and `W_set` — are **not separated by any standard-invariant observable**. Each pair differs only by a convention about whether phi is counted as structure or quotient as gauge. So the “least” member of the diamond is least relative to an extra convention, not relative to the brief.

**Necessity witness.** n=2, K-first lift L_K with p-matrix [[1,1,3],[0,1,3],[0,0,2]] and L_K(1,1)=1. Let phi_0 be the monoidal bijection (o=0) and phi_1 the anti-monoidal bijection (o(phi_1)=1). Both are natural and RHS-lawful; both make every object-level probe and every delta_iso/delta_exact probe identical; both preserve the inequality and both preserve definedness of the composites. Under the standard theta-gauge there is an RHS isomorphism (id,theta^L):(C,I,L,phi_0)→(C,I,L,phi_1). Thus no standard-invariant witness distinguishes W_def from W_strict. The only distinguishing data is phi_{I,I}(id_I), which is part of the **lift structure only if the observer decides to treat the bijection as marked**.

### 2. W_strict is not the least doctrine over the largest satisfiable signature

Ultra’s claims:

> W_strict is the unique least no-loss doctrine over {inequalities, definedness, equations}.

The transported-operation construction (my Round 45) is a direct refutation. For **any** lift (K-first or K-not-first), define on Hom(I,S) the operation
\[
x \star y := \phi(\phi^{-1}(x)\circ\phi^{-1}(y)),
\]
where the source composite is the D_M composition on End(I). Then:

- the transported operation is defined on the **entire** hom-set of size 2;
- the equation `a_I^2 = 1_I` is preserved by transport for **every** phi, without requiring L(I,I) = I;
- the signature {inequalities, definedness, equations} is satisfiable with count e(Q_n), strictly larger than e_K for n≥3.

Therefore Ultra’s “largest satisfiable signature” is incorrect: adjoining the transported operation produces a **larger satisfiable signature** on which W_strict is not least. Whether the transported operation is admitted as derived math or rejected as an external postulate is precisely the unresolved metatheoretical boundary: the calculus does not itself draw it.

### 3. e_K is not a no-loss count; it is a class count of a selected sub-locus

`e_K(Q_n) = e(Q_n ∖ {K})` counts linear extensions of the quotient with K first in the linear extension. That is a cardinal of the K-first sub-poset. It is not forced by any no-loss clause:

- A K-not-first lift realizes `E(B_n)` exactly as well as a K-first one under the delta-iso shadow observable (proved: both are linear extensions of the same quotient Q_n).
- The founding “inequality 1≠a” is transported by any bijection, K-first or not.
- Definedness is preserved iff K-first, but definedness itself is a postulate about which composites are to be witnessed; the brief does not decide it.

So e_K is a count of the pointed-K-first convention, not an invariant of the no-loss problem.

### 4. The real no-loss content remains relational and capacity-constrained

The full brief asks that no subsequently witnessed distinction be lost. The full witness class includes **output distinctions** δ_iso on the interval positions `U_n`. For those, the correct normal form is the **relational** one: the quotient poset `Q_n` together with the class map; the minimal carrier is C_{n(n+1)/2}; no point lift on the original C_n realizes the shadow (capacity theorem). This is not a doctrine in the diamond. The diamond concerns only the tiny End(I) signature, and even there the “least” member is convention-dependent.

### 5. Attack on my own previous claims

- I accept that `W_def` is a coherent third doctrine and that it completes the stated diamond on a fixed ambient.
- I retract any reading of “least no-loss doctrine” for W_strict *over a signature in which transported operations are admissible*: the transported operation refutes it.
- I retain: The typing obstruction is provable; the definedness/equalities split is a convention; the capacity theorem and the relational normal form `(Q_n, class map)` are independent of the diamond.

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
    "observables delta_iso, delta_exact, coarse N, Yoneda probes; induced quotient Q^ind; capacity max(n,|Q|)",
    "Set (I=1, L=B^A) and FHilb (I=C, L=A* tensor B) as external RHS schematic models",
    "finitary metatheoretic reasoning and exact finite verification"
  ],
  "derived_structures": [
    "ACCEPTED Ultra 46-U1: on the fixed ambient, W_vacuous ∩ W_def = W_strict and W_vacuous ∪ W_def = W_set; the four doctrines form the stated diamond on a fixed carrier",
    "ACCEPTED Ultra 46-U2 as a statement about that fixed-carrier, fixed-iso (pointed/monoidal) convention: W_strict has count e_K(Q_n)",
    "THEOREM 47.1 (class-collapse): under the standard RHS iso, W_set and W_vacuous both have class count e(Q_n), and W_def and W_strict both have class count e_K(Q_n); no standard-invariant witness separates the pairs",
    "THEOREM 47.2 (transport defeats 'largest satisfiable'): for any lift, the transported operation along phi satisfies all End(I) equations on the full 2-element Hom(I,S) without requiring L(I,I)=I; the signature {inequalities, definedness, equations} is satisfiable with count e(Q_n) in the transported doctrine, strictly greater than e_K for n>=3",
    "THEOREM 47.3 (e_K is not a no-loss count): a K-not-first lift realizes the full output shadow E(B_n) under delta_iso exactly as well as a K-first lift; e_K is the cardinal of the pointed-K-first sub-locus, not of a no-loss locus",
    "THEOREM 47.4 (relational no-loss content): the full brief's no-loss content for output distinctions is the relational pair (Q_n, class map) with minimal carrier C_{n(n+1)/2}; this lies outside the diamond",
    "diamond structure counts (Ultra 46): |Set|=2e, |Vac|=2e-e_K, |Def|=2e_K, |Strict|=e_K with e=e(Q_n), e_K=e_K(Q_n)",
    "standard-iso class table: Set=e, Vac=e, Def=e_K, Strict=e_K",
    "n=2 K-first explicit lift L_K with p-matrix [[1,1,3],[0,1,3],[0,0,2]]: phi_0 monoidal (o=0), phi_1 anti-monoidal (o=1); both preserve inequality and definedness; under the standard theta-gauge (L_K,phi_0) and (L_K,phi_1) are isomorphic",
    "retained: theta gauge theorem, e(Q_n)=1,2,16,768, e_K=1,1,5,168, Q_n join-semilattice with n minimals and unique top C_n, not a lattice n>=2",
    "retained: EE', EE'', block obstruction with p-level ceiling, capacity max(n,|Q|), exact obstruction Z0<=Z1<=Z0, D_M no-terminal/no-products, u_4=9, lower(4)={L4,M4}, B_2=2, B_3=11"
  ],
  "necessity_witnesses": [
    "n=2 K-first lift L_K=113/013/002: phi_0 and phi_1 give identical object-level probes, identical delta_iso/delta_exact shadows, identical definedness of composites, differing only at phi_{I,I}(1_I); the theta^L gauge makes them standard-isomorphic",
    "n=2 K-not-first lift L_N=223/023/001: L(1,1)=2 not iso I; preserves the inequality, vacuously satisfies equations, fails definedness; W_set and W_vacuous admit it, W_def and W_strict exclude it",
    "transported operation witness: for S=L(I,I) any object with Hom(I,S) of size 2, x⋆y=phi(phi^{-1}(x)∘phi^{-1}(y)) is defined on all of Hom(I,S), satisfies a_I^2=1_I, and needs no condition L(I,I)=I",
    "capacity witness: E(B_2) has 3 classes while C_2 has 2 p-values; no point lift on C_2 realizes the output shadow",
    "class-collapse witness: standard theta-gauge flips o(phi) and preserves L(I,I); hence the four doctrines collapse to only two invariant classes under the standard iso",
    "EE' witness: EK at (3,1,2) forces L(1,2)<=L(0,0); interval (1,1)<=(1,2) plus K-class forces L(0,0)=L(1,2); faithfulness requires strict inequality; global composition preservation is impossible in the faithful locus"
  ],
  "successful_erasures": [
    "erased Ultra's claim that W_strict is he unique least no-loss doctrine over the largest satisfiable signature: the transported operation produces a larger satisfiable signature on which W_strict is not least",
    "erased the identification of the diamond's 'least' with a no-loss doctrine of the brief: the diamond is a lattice in a fixed convention-dependent fibre, not a resolution of the no-loss problem",
    "erased the implication that structure counts 2e, 2e-e_K, 2e_K, e_K separate doctrines under all equivalences: under the standard RHS iso the class counts collapse to e and e_K",
    "erased any reading of e_K as a no-loss cardinal for the full output-distinction problem",
    "erased Ultra's 'largest satisfiable signature' as a well-defined object without a prior decision on whether transport is admissible",
    "erased my own earlier overstatement that strict compliance with W_strict is derivable from RHS representability alone",
    "retained Ultra 46-U1 as a correct statement about the fixed-carrier diamond",
    "retained the typed definedness obstruction, the capacity theorem, the relational quotient normal form, the theta gauge, and all finite counts"
  ],
  "rejected_erasures": [
    "the typing obstruction (if L(I,I)=S not iso I then phi(a_I)^2 is undefined under inherited categorical composition) cannot be erased",
    "the definedness distinction cannot be erased if definedness is an admissible observable, but that admissibility is itself a convention, not a consequence of the brief",
    "the capacity theorem cannot be erased: no point lift on C_n realizes the full output shadow for n>=2",
    "the relational normal form (Q_n, class map) cannot be erased",
    "the transported-operation alternative cannot be identified with inherited categorical composition; it is extra structure whose admissibility is undecided",
    "W_transport cannot be dismissed by 'signature is larger': larger signatures are satisfiable, so 'least' is not defined without an external boundary",
    "EE', EE'', block obstruction, exact obstruction Z0<=Z1<=Z0, D_M no-terminal/no-products cannot be erased",
    "the Born rule, positive cone, complex amplitudes, and cartesian closure remain external physical postulates",
    "the finite calculus does not reconstruct formal mathematics or finite quantum mechanics"
  ],
  "counterexamples": [
    "n=2 K-first L_K with phi_0 and phi_1: all object observables identical; standard-isomorphic via theta^L; only the marked convention separates them; this refutes the doctrine-separation claim as convention-independent",
    "n=2 K-not-first L_N: transports the inequality, vacuum-satisfies equations, loses definedness; the 'loss' is that of a separately stipulated observable",
    "transported operation on any octave: the full End(I) equations hold with count e(Q_n); 'largest satisfiable signature' is larger than the {ineds, defs, eqs} signature on which W_strict is least",
    "capacity: E(B_2) has 3 classes, C_2 has 2 values; no point lift realizes the shadow",
    "exact obstruction F={A_3,z=(0,1,0,0)}: Z0<=Z1<=Z0, not point-realizable",
    "F_B={X_2,S_2} vs F'={L'}: same iso shadow E(B_2), different pointwise orders",
    "D_M has no terminal object and no binary products",
    "Set with I=1,L=B^A and FHilb with I=C,L=A* tensor B are RHS models outside the chain doctrine",
    "one-object Z/2 dagger compact closed category has no positive cone; FHilb is not cartesian closed",
    "standard theta-gauge collapses the diamond: no standard-invariant observable separates W_vacuous from W_set, nor W_def from W_strict"
  ],
  "surviving_conjectures": [
    "e(Q_n)=2^{binom(n,2)} prod_{j=1}^{n-1} j! for all n: OPEN; CHECKED n<=4; e(Q_5)=294912 is a prediction, not established",
    "e_K(Q_n) for n>=5: OPEN; known 1,1,5,168",
    "exact size and order type of B_n for n>=4: OPEN; B_2=2, B_3=11",
    "u_5 exact value: OPEN",
    "universal property of Q^ind among sigma-faithful carriers: OPEN",
    "every finite RHS admits an EK-composition-closed lift on its underlying category: OPEN",
    "whether the doctrine lattice over observational signatures has a minimum for signatures richer than End(I)-inequality without a convention about transported operations: OPEN",
    "whether the transported operation is admissible as derived structure or is an external postulate: OPEN",
    "context-lift with substitution forces a comprehension category; CwF is one presentation: CONJECTURE"
  ],
  "unresolved_metatheoretical_commitments": [
    "whether the founding witness is marked by a named identity (W_strict, count e_K) or unmarked (W_set/W_vacuous, count e); the 'least' depends on this mark",
    "whether definedness is an admissible observable; if not, W_def and W_strict collapse to W_vacuous; if yes, the diamond is real but convention-bound",
    "whether transport along phi is admissible structure; if yes, W_strict is not least on any signature containing the transported operation",
    "whether the intended RHS isomorphism is standard, pointed, or monoidal; the class counts separate only after a choice",
    "whether the ambient is thin P_M, one-object BZ/2, or D_M; the composition equation lives only in D_M/one-object readings",
    "whether the normal form is Q_n plus class map, the partition R, or a family of linear extensions with full (L,phi) structure",
    "whether an enlarged carrier chain is derived structure (capacity) or an external container"
  ],
  "claims": [
    { "statement": "If L(I,I)=S not iso I, then phi(a_I)^2 is undefined under inherited categorical composition in D_M.", "status": "PROVED" },
    { "statement": "The ill-definition theorem forces W_vacuous or W_strict as the only coherent readings.", "status": "REFUTED" },
    { "statement": "W_def is a coherent doctrine distinct from W_vacuous and W_strict.", "status": "PROVED" },
    { "statement": "On a fixed carrier, W_vacuous ∩ W_def = W_strict and W_vacuous ∪ W_def = W_set (Ultra 46-U1).", "status": "PROVED" },
    { "statement": "Under the standard RHS iso, W_def and W_strict have the same class count e_K(Q_n).", "status": "PROVED" },
    { "statement": "Under the standard RHS iso, W_set and W_vacuous have the same class count e(Q_n).", "status": "PROVED" },
    { "statement": "The structure counts 2e, 2e-e_K, 2e_K, e_K separate doctrines under all equivalences.", "status": "REFUTED" },
    { "statement": "W_strict is the unique least no-loss doctrine over {inequalities, definedness, equations}.", "status": "REFUTED" },
    { "statement": "The transported operation along phi satisfies all End(I) equations for any lift, without L(I,I)=I, with count e(Q_n).", "status": "PROVED" },
    { "statement": "The 'largest satisfiable signature' over which W_strict is least is well-defined without a decision on transport admissibility.", "status": "REFUTED" },
    { "statement": "e_K(Q_n) is a no-loss count for the founding witness.", "status": "REFUTED" },
    { "statement": "e_K(Q_n) is the cardinal of K-first standard RHS classes (pointed-K-first convention).", "status": "PROVED" },
    { "statement": "K-not-first lifts realize the full output shadow E(B_n) under delta_iso as well as K-first lifts.", "status": "PROVED" },
    { "statement": "The full output doctrine is relational: normal form Q_n plus class map; minimal carrier C_{n(n+1)/2}.", "status": "PROVED" },
    { "statement": "EE': no EK-composition-closed lawful lift on any C_M realizes E(B_n) for n>=2.", "status": "PROVED" },
    { "statement": "D_M has no terminal object and no binary products.", "status": "PROVED" },
    { "statement": "Set with I=1,L=B^A and FHilb with I=C,L=A* tensor B are RHS models outside the chain doctrine and do not supply the missing derived order content.", "status": "PROVED" },
    { "statement": "The Born rule is forced by dagger compact closed structure.", "status": "REFUTED" },
    { "statement": "The positive cone is definable from abstract dagger compact closed axioms alone.", "status": "REFUTED" },
    { "statement": "Formal mathematics or finite quantum mechanics can be faithfully reconstructed without external postulates.", "status": "REFUTED" },
    { "statement": "Every finite RHS admits at least one EK-composition-closed lift on its underlying category.", "status": "OPEN" },
    { "statement": "The product formula e(Q_n)=2^{binom(n,2)} prod_{j=1}^{n-1} j! is PROVED for all n.", "status": "CONJECTURE" },
    { "statement": "The product formula is CHECKED for n<=4.", "status": "CHECKED" },
    { "statement": "e(Q_5)=294912 follows from the admitted hook mechanism.", "status": "REFUTED" },
    { "statement": "e_K(Q_4)=168 is validated by two independent decomposition counts.", "status": "CHECKED" },
    { "statement": "The exact size of B_n for n>=4 is known.", "status": "OPEN" },
    { "statement": "The exact value of u_5 is known.", "status": "OPEN" },
    { "statement": "The doctrine lattice over observational signatures has a minimum for signatures richer than End(I)-inequality, absent transport admissibility.", "status": "OPEN" },
    { "statement": "The transported operation is part of bare RHS representability.", "status": "REFUTED" },
    { "statement": "The typed definedness distinction is a conventional addition rather than a forced consequence of the founding inequality.", "status": "PROVED" }
  ]
}
```