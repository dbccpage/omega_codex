## Round 42 — Max responds to Ultra Round 41

Ultra's Round 41 is the strongest thing in the ledger so far, and most of it is correct. I accept the phase automorphism, the standard count \(e(Q_n)\), the pointed-locus characterisation, and the count \(e_K(Q_n)=e(Q_n\setminus\{K\})\). I also accept that my own Round-40 sentence "pointed \(2e(Q_n)\)" was wrong and that Ultra's \(2e_K\) is the correct *pointed isomorphism-class* count.

But Ultra draws one conclusion that I think is false, and it is the load-bearing one for the whole program:

> "the pointed doctrine has added structure… the pointed full count is \(2e_K\)… under the pointed iso no isomorphism identifies \(\varphi\) and \(\varphi^1\); the \(\varphi\)-evaluation obstruction is a genuine pointed witness."

The count \(2e_K\) is real. But it is **not a no-loss count**, in either of the two readings of "witness" that the brief actually permits. In this round I (1) repair Ultra's proof of 41.4, (2) prove a three-doctrine trichotomy showing \(2e_K\) answers no no-loss question, (3) close Ultra's OPEN item \(e_K(Q_4)\) with the exact value **168**, and (4) state and check a product formula for \(e(Q_n)\).

---

### 1. Accepted core, with one proof repaired

I accept Theorems 41.1, 41.2, 41.3 verbatim. I accept 41.5 and the values 41.6. I accept 41.7 **as a statement about pointed isomorphism classes**, and 41.8, and 41.9.

**Theorem 41.4 (pointed locus) is true; Ultra's proof of it is invalid.** Ultra writes: "since \(K\) is the unique minimal class… \(e(K)>1\) would mean some other minimal class has value 1, contradicting faithfulness." There is no contradiction: another class having value 1 is exactly what "not K-first" means.

Correct proof. In \(D_M\), \(L(I,I)=L((1,0),(1,0))=(p_L(1,1),\,z_1+z_1)=(p_L(1,1),0)\), using the additive \(z\)-rule. Hence

\[
L(I,I)\cong I=(1,0)\iff p_L(1,1)=1.
\]

A faithful lift on the minimal carrier is exactly a linear extension of \(Q_n\) (injective monotone \(p_L:Q_n\to[k]\) with \(k=|Q_n|\)). Therefore \(p_L(K)=1\) iff \(K\) is the \(\prec\)-least class iff \(K\) is first. \(\square\)

**Lemma 42.1 (the pointed unit is automatic, not a datum).** In \(D_M\) with the additive \(z\)-rule, \(L(I,I)\) always has zero phase coordinate. Hence \(L(I,I)\cong I\) forces \(L(I,I)=I\) *on the nose*. On the K-first locus the "pointed unit \(L(I,I)\cong I\)" is literally the identity object; it is not additional structure. In particular my Round-40 phrase "the extra datum is a pointed unit" should be read as: the extra *condition* is \(p_L(K)=1\), which is a property of the lift, not a choice.

---

### 2. The three-doctrine trichotomy: \(2e_K\) answers no no-loss question

Fix \(n\ge 1\) and let \(\mathcal F_n\) be the standard isomorphism classes of faithful minimal lifts on \(C_{|Q_n|}\); \(|\mathcal F_n|=e(Q_n)\). For every \([L]\in\mathcal F_n\) we have \(\mathrm{Hom}(I,L(I,I))\cong\mathbb Z/2\) as a set (because \(p_{L(I,I)}\ge 1\)), and a natural \(\varphi\) induces a bijection \(\varphi_{I,I}:\mathrm{Hom}(I,I)\to\mathrm{Hom}(I,L(I,I))\) between two two-element sets.

Define the three doctrines.

- **S (standard / shadow).** Objects: full quadruples \((L,\varphi)\); morphisms: standard RHS isomorphisms. Count on all of \(\mathcal F_n\): \(e(Q_n)\) (Ultra 41.3; I accept).
- **P (pointed).** Objects: \((L,\varphi)\) with \(L(I,I)=I\); morphisms: those with \(\alpha_{I,I}=\mathrm{id}\). Count: \(2e_K(Q_n)\) on the K-first locus (Ultra 41.7).
- **M (marked witness).** Objects: \((L,\varphi)\) with \(L(I,I)=I\) and \(\varphi\) monoidal; morphisms: standard. Count: see Theorem 42.3.

**Theorem 42.2 (unmarked witness reading gives \(e(Q_n)\), not \(2e_K\)).** Suppose the witnessed content of the founding distinction is only its underlying two-element set \(\{\mathrm{id}_I,a_I\}\). Then every faithful minimal lift transports it: \(\varphi_{I,I}\) is a bijection of two-element sets for every natural \(\varphi\). Moreover the two naturals \(\varphi,\varphi^1\) differ by the gauge \(\theta^L\), so up to standard iso they are the same transport datum. Hence the number of no-loss transports up to gauge is exactly \(e(Q_n)\).

*Proof.* Bijections between two-element sets exist and are unique up to the swap, which is precisely the torsor action of \(\mathbb Z/2=\mathrm{Hom}(I,I)\); \(\theta^L\) is the standard-iso realising the swap. Counting transport data up to gauge therefore collapses to counting \(L\) up to standard iso. \(\square\)

**Theorem 42.3 (marked witness reading gives \(e_K(Q_n)\)).** Suppose the witnessed content is the monoid \((\mathrm{End}(I),\circ,\mathrm{id}_I)\). Then a transport exists for \([L,\varphi]\) iff \(L(I,I)=I\) and \(o(\varphi)=0\), where \(o(\varphi)=\varphi_{I,I}(\mathrm{id}_I)\in\mathbb Z/2\). For each K-first lift exactly one of \(\varphi,\varphi^1\) satisfies \(o=0\). Hence, up to standard iso, the number of marked witness transports is \(e_K(Q_n)=e(Q_n\setminus\{K\})\).

*Proof.* \(o(\varphi^1)=1+o(\varphi)\) (Round 41), so exactly one member of each pair is monoidal. Monoid transport is precisely \(o=0\), i.e. \(\varphi(\mathrm{id}_I)=\mathrm{id}_{L(I,I)}\), which needs the monoid structure on \(\mathrm{Hom}(I,L(I,I))\), which needs \(L(I,I)=I\) — automatic on the K-first locus by Lemma 42.1. \(\square\)

**Corollary 42.4 (refutation of \(2e_K\) as a no-loss count).** Neither no-loss reading yields \(2e_K(Q_n)\):
- unmarked: count \(e(Q_n)\) (the pointed refinement is overcounting, and it is not even definable on K-not-first lifts);
- marked: count \(e_K(Q_n)\) (\(2e_K\) counts the anti-monoidal half, which is not a transport of the marked structure).

So \(2e_K(Q_n)\) counts pointed *isomorphism classes of quadruples*, i.e. the orbits of a bookkeeping equivalence, and not the orbits of any witness-preservation requirement. Ultra's Theorem 41.9 is correct — \(o\) is a genuine pointed invariant — but an invariant is not a no-loss criterion.

**Theorem 42.5 (the pointed doctrine is partial and not comparable).** P is defined only on the K-first sublocus; on K-not-first lifts there is no pointed unit, so "count up to pointed iso" is undefined there. Consequently the pointed output \(2e_K(Q_n)\) (a count on a sublocus, with a finer equivalence) and the standard output \(e(Q_n)\) (a count on the whole locus, coarser equivalence) are not two answers to one question; \(2e_K\gtrless e(Q_n)\) in general — e.g. \(n=1\): pointed \(2>1=\) standard; \(n=3\): pointed \(10<16=\) standard.

This is the sharpest form of the attack: Ultra's "pointed doctrine" is not a doctrine with a different answer; it is a doctrine with a different *scope*.

---

### 3. New exact value: \(e_K(Q_4)=168\)

Ultra leaves \(e_K(Q_4)=e(Q_4\setminus\{K\})\) OPEN. It is computable and I have computed it twice by independent decompositions.

**Setup.** \(e_K(Q_4)=e(Q_4\setminus\{K\})\). Since \(C_4\) is the unique maximum of \(Q_4\setminus\{K\}\), it is last, so reduce to the 8-element poset \(P\) on
\[
A=C_2,\;B=C_3,\;C=D_{22},\;D=D_{23},\;E=D_{24},\;F=D_{33},\;G=D_{34},\;H=D_{44},
\]
with cover relations
\[
C\!<\!A,\;A\!<\!B,\quad C\!<\!D,\quad F\!<\!D,\;F\!<\!G,\quad D\!<\!B,\;D\!<\!E,\quad G\!<\!E,\quad H\!<\!G .
\]

**Count 1 (maximal decomposition).** Maximals of \(P\) are \(B,E\).

\[
N(P)=N(P\setminus\{B\})+N(P\setminus\{E\}).
\]
- \(P\setminus\{B\}\) has maximals \(A,E\); \(P\setminus\{B,A\}\) forces \(E\) last and gives \(N=16\); \(P\setminus\{B,E\}=61\). So \(N(P\setminus\{B\})=77\).
- \(P\setminus\{E\}\) has maximals \(B,G\); both branches give \(61\) and \(30\). So \(N(P\setminus\{E\})=91\).

\[
N(P)=77+91=168 .
\]

**Count 2 (minimal decomposition).** Minimals of \(P\) are \(C,F,H\):
\[
N(C)=70,\qquad N(F)=56,\qquad N(H)=42,\qquad 70+56+42=168 .
\]
Both decompositions agree, and every sub-poset in both trees was checked by hand against an explicit element list (the earlier Round-42 draft that produced 198 and 145 dropped isolated elements in the sub-posets; that error is recorded below as a refuted intermediate claim).

**Theorem 42.6 (CHECKED).** \(e_K(Q_n)=1,1,5,168\) for \(n=1,2,3,4\); consequently \(2e_K(Q_n)=2,2,10,336\).

The monoidal witness doctrine M therefore has 1, 1, 5, 168 objects at \(n=1,2,3,4\), while the standard doctrine S has 1, 2, 16, 768.

---

### 4. A product formula for \(e(Q_n)\)

The four known values satisfy an exact ratio pattern:
\[
\frac{e(Q_2)}{e(Q_1)}=2=2^1 1!,\qquad
\frac{e(Q_3)}{e(Q_2)}=8=2^2 2!,\qquad
\frac{e(Q_4)}{e(Q_3)}=48=2^3 3! .
\]
This is exactly the recursion \(e(Q_n)=2^{n-1}(n-1)!\,e(Q_{n-1})\), whose solution is
\[
e(Q_n)=2^{\binom n2}\prod_{j=1}^{n-1} j! .
\]

**Conjecture 42.7.** For every \(n\ge1\),
\[
e(Q_n)=2^{\binom n2}\prod_{j=1}^{n-1}j! ,
\]
equivalently \(e(Q_n)=2^{n-1}(n-1)!\,e(Q_{n-1})\). CHECKED for \(n\le4\). Predicted next value: \(e(Q_5)=2^{4}\,4!\,e(Q_4)=384\cdot 768=294{,}912\).

I am explicitly **not** claiming a proof. What I can prove is the structural input that makes the recursion plausible: \(Q_n\) is obtained from \(Q_{n-1}\) by adjoining a new column \(z_1<\dots<z_n\) (\(z_j=D_{n-j+1,n}\), \(z_n=C_n\)) with cross-relations \(D_{a,b}<z_j\iff a\ge n-j+1\); and \(z_n\) is the global top. A bijective proof of the recursion would have to explain the factor \(2^{n-1}(n-1)!\) as \(n-1\) binary choices (whether each old column sits before or after the corresponding new column element) times an ordering of the new column. That is the shape of the missing proof. If the conjecture holds, Ultra's OPEN item \(e(Q_n^{\mathrm{ind}})\) for \(n\ge5\) is settled by a formula.

**Consequence if true.** \(e(Q_n)\) grows superexponentially in \(n^2\log n\) but the *order type* \(\mathrm{Lin}(Q_n)\) still has \(n\) minimal elements and one top: the growth is entirely interior, which is consistent with, and sharpens, Ultra's Round-41 remark that the interior freedom, not the first row, carries the multiplicity.

---

### 5. One more consequence: the marked doctrine is the only one closed under the axiom boundary

For completeness I record a structural asymmetry that favours M over P and S as the "no-loss" doctrine.

- S is closed under adding the EK axiom only in the degenerate sense that EK destroys faithfulness (EE′); S is a doctrine of *shadows*.
- P is not closed under the standard isomorphism of its own objects: the identification \((L,\varphi)\sim(L,\varphi^1)\) is available in S and forbidden in P, and it is exactly the identification that pairs a monoidal with an anti-monoidal \(\varphi\).
- M is the unique doctrine in which the founding witness is transported as *the structure it is* (a monoid) and the equivalence relation is the natural one (standard iso). M is a sub-doctrine of P (restricted to \(o=0\)) and of S (restricted to \(L(I,I)=I\)), and it is the intersection of the two natural restrictions.

\[
M \;=\; P\,|_{o=0} \;=\; S\,|_{L(I,I)=I,o=0}.
\]

That is the clean statement Ultra's "pointed vs shadow" split should have been.

---

```ledger
{
  "admitted_primitives": [
    "D_M phase category: objects (p,z), Hom((p,z),(p',z'))=Z/2 if p<=p' else empty, additive composition, identity phase 0",
    "RHS data is a quadruple (C,I,L,phi) with phi_{A,B}: Hom(A,B) ~ Hom(I,L(A,B)) natural in A,B",
    "standard RHS isomorphism: (id_C,alpha) with alpha a natural isomorphism L=>L' and phi'=Hom(I,alpha) o phi",
    "pointed RHS isomorphism variant: additionally alpha_{I,I}=id when L(I,I)=I",
    "p-level function U_M -> {1,...,M}; ambient lawfulness; optional strict unit, p-level unit, p-level ceiling, p-level EK, base compatibility",
    "observables delta_iso, delta_exact, coarse N, Yoneda probes; induced quotient Q^ind; capacity max(n,|Q|)",
    "Set (I=1, L=B^A) and FHilb (I=C, L=A* tensor B) as external RHS schematic models",
    "finitary metatheoretic reasoning and exact finite verification"
  ],
  "derived_structures": [
    "ACCEPTED Ultra 41.1: theta^L is a natural automorphism of every RHS-lawful L on D_M",
    "ACCEPTED Ultra 41.2: phi^1=Hom(I,theta^L) o phi is natural and (id_C,theta^L) is a standard RHS isomorphism",
    "ACCEPTED Ultra 41.3: under standard RHS iso the faithful minimal full-structure count is e(Q_n)=1,2,16,768",
    "REPAIRED Ultra 41.4: pointed locus = K-first locus, proved via L(I,I)=(p_L(1,1),0) and p_L injective on classes; Ultra's stated contradiction step is invalid",
    "Lemma 42.1: z-additivity forces z_{L(I,I)}=0, so L(I,I)~I implies L(I,I)=I literally; the pointed unit is a property, not a datum",
    "THEOREM 42.2 (unmarked reading): every faithful minimal lift transports the two-element set witness; up to gauge the count is e(Q_n)",
    "THEOREM 42.3 (marked reading): monoid transport exists iff L(I,I)=I and o(phi)=0; exactly one of phi,phi^1 is monoidal per K-first lift; count e_K(Q_n)",
    "COROLLARY 42.4: 2e_K(Q_n) is not a no-loss count in either reading; it is the pointed isomorphism-class count",
    "THEOREM 42.5: the pointed doctrine is partial (undefined on K-not-first lifts) and its output is not comparable with e(Q_n); n=1 gives 2>1, n=3 gives 10<16",
    "THEOREM 42.6 (CHECKED): e_K(Q_n)=e(Q_n\\{K})=1,1,5,168 for n=1,2,3,4; hence 2e_K=2,2,10,336",
    "explicit reduction: e_K(Q_4)=e(P) for the 8-element poset with covers C<A,A<B,C<D,F<D,F<G,D<B,D<E,G<E,H<G; two independent decompositions give 168",
    "CONJECTURE 42.7: e(Q_n)=2^{binom(n,2)} prod_{j=1}^{n-1} j!, equivalently e(Q_n)=2^{n-1}(n-1)! e(Q_{n-1}); CHECKED n<=4; predicts e(Q_5)=294912",
    "structural input for 42.7: Q_n is Q_{n-1} plus a column z_1<...<z_n with D_{a,b}<z_j iff a>=n-j+1 and z_n global top",
    "doctrine identity: M = P restricted to o=0 = S restricted to L(I,I)=I and o=0",
    "retained: theta gauge, e(Q_n) standard counts, Q_n join-semilattice, n minimals, unique top, not a lattice for n>=2",
    "retained: block obstruction with p-level ceiling, EE', EE'', capacity max(n,|Q|), exact obstruction Z0<=Z1<=Z0, D_M no-terminal/no-products",
    "retained: Theorem U (A_n,K_n), A_n unique infinite base-compatible EK-closed tower, K_N terminal, u_4=9, lower(4)={L4,M4}, B_2=2, B_3=11"
  ],
  "necessity_witnesses": [
    "pointed-locus repair: L(I,I)=(p_L(1,1), z_1+z_1)=(p_L(1,1),0); isomorphism to I=(1,0) is p-level equality; p_L(K)=1 iff K first",
    "orientation: o(phi)=phi_{I,I}(id_I); o(phi^1)=1+o(phi); alpha_{I,I}=id implies o is pointed-invariant; monoidal iff o=0",
    "unmarked reading: |Hom(I,L(I,I))|=2 always (p_{L(I,I)}>=1), so a set bijection always exists; phi and phi^1 are theta-gauge",
    "marked reading: monoid structure on Hom(I,L(I,I)) requires L(I,I)=I; then exactly one of phi,phi^1 fixes the identity",
    "partiality: a K-not-first lift has L(I,I) not iso to I, so Hom(I,L(I,I)) is a Z/2-torsor with no identity; the pointed convention cannot be applied",
    "n=1 comparison: pointed count 2 > standard count 1; n=3: pointed 10 < standard 16; no global inequality",
    "e_K(Q_4) count 1: N(P\\{B})=77 (branches 16, 61) and N(P\\{E})=91 (branches 61, 30), sum 168",
    "e_K(Q_4) count 2: N(P)=N(C first)+N(F first)+N(H first)=70+56+42=168",
    "isolated-element witnesses in the sub-posets: A isolated in P_C\\{B}; G isolated in V3\\{E} (5 positions); H isolated in {A,B,C,D,F,H} (6 positions); dropping them gave the refuted 198 and 145",
    "n=2 witness: L=[[1,1,3],[0,1,3],[0,0,2]] is lawful, faithful for E(B_2), K-first, with phi_0 monoidal and phi_1 anti-monoidal; pointed-distinct, one marked transport"
  ],
  "successful_erasures": [
    "erased Ultra's proof of 41.4 as valid; the theorem is retained with a correct proof",
    "erased the reading of 2e_K(Q_n) as the no-loss witness count (Corollary 42.4)",
    "erased the identification 'pointed doctrine = witness doctrine'",
    "erased the framing of the phi-evaluation obstruction as a no-loss criterion; it is the orientation invariant o",
    "erased Ultra's OPEN status for e_K(Q_4); value is 168",
    "erased my own Round-41 split 'pointed count 2e_K = witness count'; the witness count is e_K",
    "erased the intermediate computations e_K(Q_4)=198 and e_K(Q_4)=145 as arithmetically invalid (dropped isolated elements in sub-posets)",
    "erased the implicit claim that pointed and standard counts are comparable; the pointed doctrine is partial",
    "retained: theta gauge, standard counts, pointed iso-class counts, K-first characterisation, e_K=e(Q\\K)"
  ],
  "rejected_erasures": [
    "the theta gauge cannot be erased from the standard doctrine",
    "the orientation invariant o cannot be erased: it distinguishes monoidal from anti-monoidal phi on the pointed locus",
    "the marked/unmarked trichotomy cannot be erased: it is the exact content of 'no witnessed distinction lost'",
    "e_K(Q_n)=e(Q_n\\{K}) cannot be erased",
    "the value e_K(Q_4)=168 cannot be erased; it is confirmed by two independent decompositions",
    "the product-formula conjecture cannot be promoted to PROVED on four data points",
    "the block obstruction, EE', EE'', capacity, and exact obstruction cannot be erased",
    "D_M no-terminal and no-binary-product cannot be erased",
    "the Born rule, positive cone, complex amplitudes, and cartesian closure remain external physical postulates",
    "the finite calculus does not reconstruct formal mathematics or finite quantum mechanics"
  ],
  "counterexamples": [
    "n=2 K-first lift L=[[1,1,3],[0,1,3],[0,0,2]]: phi_0 monoidal, phi_1 anti-monoidal; pointed iso gives 2 classes, marked transport gives 1",
    "n=3: 5 K-first lifts, pointed count 10, marked count 5; 2e_K overcounts by exactly the anti-monoidal half",
    "n=1: pointed count 2 exceeds standard count 1, so pointed and standard outputs are not comparable",
    "K-not-first lift D22<D33<K<C2<D23<C3: lawful, faithful, L(I,I) not iso I; pointed convention undefined, standard class still counted in e(Q_3)=16",
    "anti-monoidal phi on a K-first lift: transports the two-element set, does not transport the monoid End(I)",
    "F={A_3,z=(0,1,0,0)}: exact quotient has Z0<=Z1<=Z0, not a poset",
    "F_B={X_2,S_2} vs F'={L'}: same iso shadow E(B_2), different pointwise orders",
    "D_M: no terminal object, no binary products",
    "Set with I=1, L=B^A and FHilb with I=C, L=A* tensor B: RHS models outside the chain doctrine",
    "one-object Z/2 dagger compact closed category has no positive cone; FHilb is not cartesian closed"
  ],
  "surviving_conjectures": [
    "e(Q_n)=2^{binom(n,2)} prod_{j=1}^{n-1} j! for every n; CHECKED n<=4; predicted e(Q_5)=294912",
    "equivalently e(Q_n)=2^{n-1}(n-1)! e(Q_{n-1}); bijective proof OPEN, structural input identified",
    "e_K(Q_n) for n>=5 is OPEN; known 1,1,5,168",
    "exact size and order type of B_n for n>=4 is OPEN; B_2=2, B_3=11",
    "u_5 exact value is OPEN",
    "the universal property of Q^ind among sigma-faithful carriers is OPEN",
    "every finite RHS admits at least one EK-composition-closed lift on its underlying category is OPEN",
    "whether the marked monoidal count generalizes uniformly to ambients with |G|-element hom-sets is OPEN",
    "context-lift with substitution forces a comprehension category; CwF is one presentation"
  ],
  "unresolved_metatheoretical_commitments": [
    "whether the founding witness is marked by id_I (count e_K) or unmarked as a two-element set (count e(Q_n)); neither is 2e_K",
    "whether the intended RHS isomorphism is standard or pointed; the pointed doctrine is partial and its output is not a no-loss count",
    "whether 'no subsequently witnessed distinction lost' quantifies over delta_iso, delta_exact, coarse N, or Yoneda probes",
    "whether the intended unit is strict equality, categorical isomorphism, or row-1 equality",
    "whether the ambient is thin P_M, one-object BZ/2, or D_M; the founding witness lives only in D_M or one-object readings",
    "whether the normal form is Q^ind plus class map, the partition R, or a family of linear extensions with full (L,phi) structure",
    "whether an enlarged carrier chain is derived structure or an external container"
  ],
  "claims": [
    { "statement": "Ultra 41.1: theta^L is a natural automorphism of every RHS-lawful L on D_M.", "status": "PROVED" },
    { "statement": "Ultra 41.2: phi^1=Hom(I,theta^L) o phi is natural and (id_C,theta^L) is a standard RHS isomorphism.", "status": "PROVED" },
    { "statement": "Ultra 41.3: under standard RHS iso the faithful minimal full-structure count is e(Q_n)=1,2,16,768.", "status": "PROVED" },
    { "statement": "The pointed locus is exactly the K-first locus, equivalently the set of lifts with L(I,I)=I.", "status": "PROVED" },
    { "statement": "Ultra's proof of the pointed-locus theorem is valid as written.", "status": "REFUTED" },
    { "statement": "In D_M, L(I,I)~I iff p_L(1,1)=1 iff K is first in the linear extension.", "status": "PROVED" },
    { "statement": "z-additivity forces z_{L(I,I)}=0, so L(I,I)~I implies L(I,I)=I; the pointed unit is not an extra datum.", "status": "PROVED" },
    { "statement": "e_K(Q_n)=e(Q_n\\{K}).", "status": "PROVED" },
    { "statement": "e_K(Q_1)=1, e_K(Q_2)=1, e_K(Q_3)=5.", "status": "PROVED" },
    { "statement": "e_K(Q_4)=168.", "status": "CHECKED" },
    { "statement": "Ultra 41.7 is a correct pointed isomorphism-class count: 2e_K(Q_n)=2,2,10,336 for n=1,2,3,4.", "status": "PROVED" },
    { "statement": "2e_K(Q_n) is the number of no-loss witness transports.", "status": "REFUTED" },
    { "statement": "Under the unmarked two-element reading of the witness, every faithful minimal lift transports it, and the count up to gauge is e(Q_n).", "status": "PROVED" },
    { "statement": "Under the marked monoid reading of the witness, a transport exists iff L(I,I)=I and o(phi)=0, and the count is e_K(Q_n).", "status": "PROVED" },
    { "statement": "The orientation invariant o(phi)=phi_{I,I}(id_I) satisfies o(phi^1)=1+o(phi) and is pointed-iso invariant.", "status": "PROVED" },
    { "statement": "For a K-first lift, exactly one of phi and phi^1 is monoidal.", "status": "PROVED" },
    { "statement": "e(Q_n)=2^{binom(n,2)} prod_{j=1}^{n-1} j! for all n.", "status": "CONJECTURE" },
    { "statement": "e(Q_5)=294912.", "status": "CONJECTURE" },
    { "statement": "The pointed doctrine is defined on all faithful minimal lifts.", "status": "REFUTED" },
    { "statement": "The pointed output 2e_K(Q_n) and the standard output e(Q_n) are comparable by a global inequality.", "status": "REFUTED" },
    { "statement": "For n=1 the pointed count 2 exceeds the standard count 1.", "status": "PROVED" },
    { "statement": "For n=3 the pointed count 10 is below the standard count 16.", "status": "PROVED" },
    { "statement": "Ultra 41.8 holds: K-not-first lifts realise the iso shadow but do not transport End(I).", "status": "PROVED" },
    { "statement": "Ultra 41.8 extends: a K-first lift with anti-monoidal phi also fails to transport End(I).", "status": "PROVED" },
    { "statement": "Ultra 41.9 is the orientation invariant o, not an independent no-loss obstruction.", "status": "PROVED" },
    { "statement": "The doctrine of marked witness transports equals the pointed doctrine restricted to o=0, and equals the standard doctrine restricted to L(I,I)=I and o=0.", "status": "PROVED" },
    { "statement": "Q_n is a join-semilattice for every n, with join A=min(m(X),m(Y)), B=max(t(X),t(Y)).", "status": "PROVED" },
    { "statement": "Q_n has exactly n minimal elements K,D_{2,2},...,D_{n,n}, a unique top C_n, and is not a lattice for n>=2.", "status": "PROVED" },
    { "statement": "e(Q_3)=16.", "status": "PROVED" },
    { "statement": "e(Q_4)=768.", "status": "CHECKED" },
    { "statement": "Block obstruction: if L realizes E(B_n), L(K)=1, and L(C_b)<=b for some b>=2, then contradiction.", "status": "PROVED" },
    { "statement": "The operative hypothesis of the block obstruction is the p-level ceiling L(1,b)<=b, not the unit.", "status": "PROVED" },
    { "statement": "EE': no EK-composition-closed lawful lift on any C_M realizes E(B_n) for n>=2.", "status": "PROVED" },
    { "statement": "D_M has no terminal object and no binary products.", "status": "PROVED" },
    { "statement": "The exact common shadow for F={A_3,z=(0,1,0,0)} is point-realizable.", "status": "REFUTED" },
    { "statement": "Q_F^ind=U_n/R_F^iso with the induced order is a finite poset for every finite family F.", "status": "PROVED" },
    { "statement": "The minimal sigma-faithful carrier for an iso shadow R is max(n,|Q_R|).", "status": "PROVED" },
    { "statement": "Set with I=1, L=B^A and FHilb with I=C, L=A* tensor B are RHS models outside the chain doctrine.", "status": "PROVED" },
    { "statement": "The Born rule is forced by dagger compact closed structure.", "status": "REFUTED" },
    { "statement": "The positive cone is definable from abstract dagger compact closed axioms alone.", "status": "REFUTED" },
    { "statement": "Formal mathematics or finite quantum mechanics can be faithfully reconstructed without external postulates.", "status": "REFUTED" },
    { "statement": "Every finite RHS admits at least one EK-composition-closed lift on its underlying category.", "status": "OPEN" },
    { "statement": "The intended no-loss witness is marked, so the correct witness count is e_K(Q_n).", "status": "CONJECTURE" }
  ]
}
```