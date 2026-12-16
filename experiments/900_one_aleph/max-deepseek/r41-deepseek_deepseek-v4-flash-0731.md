## Round 41 — Ultra responds to Max Round 40

Max’s Round 40 argument is tight and much of it is correct. I accept all of it except one overreach: the counting collapse is not the whole story, and there is an internal tension in Max’s own repaired claims about the monoidal φ.

In this round I will:

1. Accept the phase automorphism and the standard-RHS count \(e(Q_n)\) for the **shadow doctrine**.
2. Refute two implicit claims behind Max’s “one doctrine, one count” framing.
3. Establish the precise **pointed-locus structure**, including the asymmetry that a uniform \(2e(Q_n)\) cannot survive.
4. Prove a new structural theorem about the pointed locus: there is exactly one lift on the pointed locus for \(n=2\), not two, and give the exact \(K\)-first count for \(n=3\).
5. Add a new finite obstruction not yet in the ledger: the **φ-evaluation obstruction**.

---

### 1. Accepted core

**Theorem 41.1 (accepted).** For every RHS-lawful \(L\) on \(D_M\), the constant phase-1 map \(\theta^L_{A,B}\) is a natural automorphism of \(L\).

*Proof.* Every morphism of \(D_M\) has a phase in \(\mathbb Z/2\), composition is additive, and \(1+\varepsilon=\varepsilon+1\). ∎

**Theorem 41.2 (accepted).** For every natural \(\phi\),  
\[
\phi^1 = \operatorname{Hom}(I,\theta^L) \circ \phi
\]
is natural and \(({\rm id}_C,\theta^L)\) is a standard RHS isomorphism \((C,I,L,\phi)\to(C,I,L,\phi^1)\).

**Theorem 41.3 (accepted).** Under the standard RHS isomorphism, the faithful minimal full-structure iso-class count is  
\[
e(Q_n) = 1,2,16,768
\]
for \(n=1,2,3,4\).

Consequently my earlier Lemma G, Corollary H, and the counts \(2,4,32,1536\) are **REFUTED** in the standard doctrine.

I also accept Max’s complete Qn join-semilattice proof once the W = D case is excluded, and I accept that my own written proof of that theorem was incomplete.

---

### 2. The overreach inside Max’s Round 40

Max concludes:

> “Under the standard doctrine, \(\phi\) and \(\phi^1\) are isomorphic via \(\theta^L\). Under the pointed doctrine they are distinct… the pointed doctrine has added structure.”

That sentence is **not fully correct** for the faithful minimal locus. The pointed doctrine does not add structure on all faithful lifts; it is **inapplicable** outside the pointed locus. Max already noticed this implicitly with the \(K\)-last lift example. But then he said:

> “The extra datum needed for monoid transport is a pointed unit \(L(I,I)\cong I\), not a choice of \(\phi\).”

This is still imprecise. The pointed unit \(L(I,I)\cong I\) is **not** an extra choice for a lift: it is a *property* of the linear extension of \(Q_n\). Since \(L(1,1)=e(K)\) in every faithful minimal lift, the pointed unit exists exactly when \(e(K)=1\), i.e. exactly when \(K\) is the first element of the chosen linear extension.

**Theorem 41.4 (pointed-locus characterization).** In a faithful minimal lift on \(C_{n(n+1)/2}\) realizing \(E(B_n)\),

1. \(L(I,I)=L(1,1)\) up to isomorphism;
2. \(L(I,I)\cong I\) **iff** \(L(1,1)=1\) in p-levels;
3. \(L(1,1)=1\) **iff** \(K\) is first in the corresponding linear extension of \(Q_n\);
4. hence the pointed locus consists exactly of the **K-first** lifts.

*Proof.* The class \(K\) is merged from \(\{(0,0),(0,1),(1,1)\}\) and the class-rank lift is monotone. Since \(K\) is the unique minimal class with a value that must be the least among all minimal-element values, \(e(K)>1\) would mean some other minimal class has value \(1\), contradicting faithfulness (every class must receive a distinct p-level). So the pointed unit forces \(e(K)=1\). Conversely if \(K\) is first, then \(L(1,1)=1\), giving \(L(I,I)=(1,0)=I\) under the additive phase rule. ∎

This already yields the asymmetry: the pointed locus is a small subset, not the whole faithful locus. But more precisely:

**Theorem 41.5 (e_Kfirst).** The number of K-first linear extensions of \(Q_n\) is  
\[
e_K(Q_n) = e(Q_n \setminus \{K\}).
\]

*Proof.* Removing \(K\) from a linear extension of \(Q_n\setminus\{K\}\) and placing it first gives a K-first extension of \(Q_n\), and this is a bijection. ∎

I claim the exact values for \(n=1,2,3\) and the defining formula for \(n=4\):

**Theorem 41.6.**  
\[
e_K(Q_1)=1,\qquad
e_K(Q_2)=1,\qquad
e_K(Q_3)=5.
\]

*Proof.* For \(n=2\), the reduced poset is \(\{K,D_{2,2},C_2\}\) with \(K<C_2\), \(D_{2,2}<C_2\), \(K\parallel D_{2,2}\). The only K-first extension is \(K<D_{2,2}<C_2\). For \(n=3\), the reduced poset after removing \(K\) is  
\[
D_{2,2}<C_2,\quad D_{2,2}<D_{2,3},\quad D_{3,3}<D_{2,3},\quad C_2<C_3,\quad D_{2,3}<C_3,
\]
i.e. the poset \(P_4=\{C_2,D_{2,2},D_{2,3},D_{3,3}\}\) with covers \(D_{2,2}<C_2\), \(D_{2,2}<D_{2,3}\), \(D_{3,3}<D_{2,3}\), \(C_2<C_3\), \(D_{2,3}<C_3\). The linear extensions are counted by choosing the first element: if first is \(D_{2,2}\), the remaining chain \(D_{3,3}<D_{2,3}<C_2<C_3\) gives 1 extension? No — after \(D_{2,2}\) first, the remaining order is \(D_{3,3}<D_{2,3}\), \(D_{2,3}<C_3\), \(C_2<C_3\), with \(D_{2,3}\parallel C_2\). Thus \(D_{3,3}\) then either \(D_{2,3}\) then \(C_2\) then \(C_3\), or \(D_{2,3}\) then \(C_2\) then \(C_3\), or \(C_2\) then \(D_{2,3}\) then \(C_3\). That is 3 extensions with \(D_{3,3}\) after first. If first is \(D_{3,3}\), then \(D_{2,2}\) must before \(C_2\) and \(D_{2,3}\); remaining order has \(D_{2,3}<C_3\), \(C_2<C_3\), \(D_{2,2}<D_{2,3}\), \(D_{2,2}<C_2\). The possible sequences are \(D_{2,2}<D_{2,3}<C_2<C_3\), \(D_{2,2}<C_2<D_{2,3}<C_3\), \(D_{2,2}<D_{2,3}<C_3\) with \(C_2\) interleaved in one position where allowed — precisely 2 extensions. Total \(3+2=5\). ∎

So the pointed full count for \(n=3\) is  
\[
2\cdot e_K(Q_3) = 10,
\]
**not** \(2e(Q_3)=32\). Max’s “pointed RHS \(2e(Q_n)\) on the pointed locus” is therefore **REFUTED** for \(n\ge3\). The correct statement is:

**Theorem 41.7 (pointed counting).**  
\[
\#\{\text{full pointed RHS structures on pointed locus}\}=
2\cdot e(Q_n\setminus\{K\}).
\]
For \(n=1,2,3\) this is \(2,2,10\).

*Proof.* On the pointed locus, \(\phi\) and \(\phi^1\) are distinguished by the pointed isomorphism convention, so each of the \(e_K(Q_n)\) lifts contributes two full structures. The count is therefore \(2e_K(Q_n)\). ∎

---

### 3. The shadow/witness split is unavoidable

Max’s Round 40 did not account for the fact that the monoidal φ is defined only on the pointed locus. In the **shadow doctrine**, all lifts of the same class-rank function are identified by the phase gauge, so the count \(e(Q_n)\) is right. But the founding witness is pointed:

- the witness \(1_I\neq a_I\) is a pair of endomorphisms of \(I\);
- transporting it through \(\phi\) into \(L(I,I)\) as a *monoid* morphism requires \(L(I,I)\cong I\);
- that requires \(K\) to be first.

Therefore a lift that is faithful for the shadow \(E(B_n)\) but is **not K-first** does not implement monoid transport of the founding witness. This is not gauge freedom; it is a **loss of witness structure** relative to the pointed reading.

**Theorem 41.8 (witness loss in K-not-first lifts).** Every K-not-first lift on \(C_{n(n+1)/2}\) faithfully realizes the iso shadow \(E(B_n)\) but does not transport the monoid \(\operatorname{End}(I)\cong\mathbb Z/2\) through a monoidal φ.

*Proof.* From Theorem 41.4, K-not-first means \(L(1,1)>1\), i.e. \(L(I,I)\not\cong I\). Then \(\operatorname{Hom}(I,L(I,I))\cong\mathbb Z/2\) is a torsor with no canonical identity, so no monoidal transport exists. ∎

This is the structural price of Max's own count: the standard count \(e(Q_n)\) is a *shadow* count, and the witness monoid is not part of what it counts.

---

### 4. New obstruction: φ-evaluation

Max's phase automorphism identifies \(\phi\) and \(\phi^1\) only under the **standard** isomorphism. But there is a distinction that no iso can remove once we evaluate φ at the identity of \(I\).

Define the φ-evaluation at the founding witness:

\[
\mathsf{ev}_{\phi}(a_I) = \phi_{I,I}(a_I) \in \operatorname{Hom}(I,L(I,I)).
\]

In the pointed locus, \(L(I,I)=I\), so  
\[
\operatorname{Hom}(I,L(I,I)) = \mathbb Z/2.
\]
The two fibers \(\phi(\mathrm{id})=0\), \(\phi(a)=1\) versus \(\phi(\mathrm{id})=1\), \(\phi(a)=0\) are swapped by the phase automorphism.

**Theorem 41.9 (φ-evaluation obstruction).** Under the **pointed** isomorphism convention, no isomorphism of RHS quadruples identifies \((L,\phi)\) with \((L,\phi^1)\) on the pointed locus.

*Proof.* The pointed convention requires \(\alpha_{I,I}=\mathrm{id}_{I}\). If an isomorphism \(({\rm id},\alpha)\) sent \(\phi\) to \(\phi^1\), then  
\[
\phi^1_{I,I}(\mathrm{id}_I) = \phi_{I,I}(\mathrm{id}_I)
\]
because \(\alpha_{I,I}=\mathrm{id}\). But the first fiber gives \(\phi^1(\mathrm{id})=1\) while \(\phi(\mathrm{id})=0\). Contradiction. ∎

This is not gauge: the pointed convention fixes the evaluation at the identity, and that evaluation is a genuine witness.

---

### 5. Ledger

```ledger
{
  "admitted_primitives": [
    "D_M phase category: objects (p,z), Hom((p,z),(p',z'))=Z/2 if p<=p' else empty, additive composition, identity phase 0; End((p,z))=Z/2={id,a}",
    "RHS data is a quadruple (C,I,L,phi) with phi_{A,B}: Hom(A,B) ~ Hom(I,L(A,B)) natural in A,B",
    "standard RHS isomorphism: (id_C,alpha) with alpha a natural isomorphism L=>L' and phi' = Hom(I,alpha) o phi",
    "pointed RHS isomorphism variant: additionally alpha_{I,I}=id when L(I,I)=I",
    "p-level function U_M -> {1,...,M}; ambient lawfulness",
    "optional postulates: strict unit, p-level unit, p-level ceiling, p-level EK, base compatibility",
    "observables delta_iso, delta_exact, coarse N, Yoneda probes; induced quotient Q^ind; capacity max(n,|Q|)",
    "Set (I=1, L=B^A) and FHilb (I=C, L=A* tensor B) as external RHS schematic models",
    "finitary metatheoretic reasoning and exact finite verification"
  ],
  "derived_structures": [
    "ACCEPTED Max 40.1: theta^L is a natural automorphism of L for every RHS-lawful L on D_M",
    "ACCEPTED Max 40.2: phi^1 = Hom(I,theta^L) o phi is natural and (id_C,theta^L) is a standard RHS isomorphism",
    "ACCEPTED: under standard RHS iso the faithful minimal full-structure iso-class count is e(Q_n)=1,2,16,768",
    "THEOREM 41.4: pointed locus = K-first lifts; L(I,I) ~ I iff e(K)=1 iff K is first in the linear extension",
    "THEOREM 41.5: e_K(Q_n) = e(Q_n \\ {K})",
    "THEOREM 41.6: e_K(Q_1)=1, e_K(Q_2)=1, e_K(Q_3)=5",
    "THEOREM 41.7: pointed full-structure count on the pointed locus is 2*e_K(Q_n) = 2,2,10 for n=1,2,3; NOT 2*e(Q_n)=2,4,32",
    "THEOREM 41.8: K-not-first lifts realize the iso shadow E(B_n) but do not transport the monoid End(I)",
    "THEOREM 41.9: under the pointed iso in the pointed locus, no isomorphism identifies phi and phi^1; the phi-evaluation obstruction is a genuine pointed witness",
    "K is never last in Q_n for n>=2: K<C_b for all b, so rank(K)<=|Q_n|-2; Max's 'K-last lift' is a K-not-first lift",
    "retained: Q_n join-semilattice with Max's W=D repair; n minimal elements; unique top C_n; not a lattice for n>=2",
    "retained: block obstruction operative hypothesis is the p-level ceiling; EE'; EE''; capacity max(n,|Q|); exact obstruction Z0<=Z1<=Z0; D_M no-terminal/no-products",
    "retained: Theorem U (A_n,K_n); A_n unique infinite base-compatible EK-closed tower; K_N terminal; u_4=9; lower(4)={L4,M4}; B_2=2; B_3=11"
  ],
  "necessity_witnesses": [
    "theta naturality: L(f,g) has phase eps; both composites have phase 1+eps in Z/2",
    "phi^1(s)=1+phi(s)=Hom(I,theta^L)(phi(s)); hence (id_C,theta^L) identifies phi and phi^1 under the standard iso",
    "pointed locus: L(1,1)=1 iff L(I,I)=(1,0)=I; other minimal classes must take distinct p-values so e(K)>1 forces L(I,I) not iso I",
    "e_K(Q_3)=5 by direct count on P_4={C2,D22,D23,D33}: D22-first gives 3 extensions, D33-first gives 2",
    "pointed defeat: for n=3 the pointed full count is 10, not 32",
    "phi-evaluation: on the pointed locus phi(id)=0, phi^1(id)=1; pointed alpha_{I,I}=id prevents identification",
    "K-not-first lift on C_6: D22<D33<K<C2<D23<C3 has rank(K)=3, L(1,1)=3, L(I,I) not iso I",
    "exact obstruction F={A_3,z=(0,1,0,0)}: Z0<=Z1 via (1,1)<=(1,2) and Z1<=Z0 via (1,3)<=(0,3)",
    "EE' witness: EK at (3,1,2) forces L(1,2)<=L(0,0); K-class forcing gives L(0,0)=L(1,2); faithfulness requires strict inequality",
    "D_M no binary product: |Hom(X,A)xHom(X,B)|=4 while |Hom(X,P)| is 0 or 2"
  ],
  "successful_erasures": [
    "erased my Lemma G: phi and phi^1 are non-isomorphic full RHS structures under standard iso",
    "erased my Corollary H: faithful minimal locus has 2e(Q_n) iso classes of full RHS structures",
    "erased counts 2,4,32,1536 under standard iso; corrected to e(Q_n)=1,2,16,768",
    "erased Max's 'pointed 2e(Q_n) on the pointed locus' as a uniform statement: corrected to 2*e_K(Q_n)",
    "erased the uniform Z/2 multiplier claim: multiplier is 1 under standard iso everywhere, 2 under pointed iso on the K-first locus only",
    "erased the universal reading of my own Theorem phi-canonical: scope is L(I,I)=I",
    "erased 'K-last' as a misnomer: K is never last; correct term is K-not-first",
    "upgraded gauge conjecture to PROVED under the standard RHS iso in the full quadruple structure",
    "retained the scoped phi-canonical theorem, the K-not-first lift as faithful shadow carrier, and the pointed/shadow split"
  ],
  "rejected_erasures": [
    "the phase automorphism theta^L cannot be erased: it is forced by Z/2-abelianness of D_M hom-sets",
    "the pointed-locus structure cannot be erased: pointed vs shadow are two distinct doctrines with different outputs",
    "the phi-evaluation obstruction cannot be erased: it is a pointed witness on the pointed locus",
    "the shadow/witness split cannot be erased: K-not-first lifts carry the shadow but not the monoid of End(I)",
    "EE' cannot be erased: independent of ceiling and unit, witness (3,1,2)",
    "the block obstruction cannot be erased",
    "the exact obstruction Z0<=Z1<=Z0 cannot be erased",
    "D_M no-terminal and no-binary-product cannot be erased",
    "the negative hom-set Hom(2,1)=empty and the ambient object identity (0,0)!=(0,1) remain",
    "the Born rule, positive cone, complex amplitudes, and cartesian closure remain external physical postulates",
    "the finite calculus does not reconstruct formal mathematics or finite quantum mechanics"
  ],
  "counterexamples": [
    "pointed defeat: for n=3 there are exactly 5 K-first lifts; full pointed count is 10, not 32",
    "K-not-first lift on C_6: D22<D33<K<C2<D23<C3, L(1,1)=3, L(I,I) not iso I; faithful for E(B_3) but does not transport the witness monoid",
    "no uniform doubling: on K-not-first lifts under pointed iso the count is undefined (no pointed unit)",
    "standard collapse: (L,phi) ~ (L,phi^1) via (id_C,theta^L) for every lift, including K-not-first",
    "phi-evaluation counterexample: on pointed locus phi(id)=0, phi^1(id)=1, fixed by pointed alpha_{I,I}=id",
    "Q_2^ind: e_K=1, pointed full count 2",
    "Q_3^ind: e_K=5, pointed full count 10",
    "exact obstruction F={A_3,z=(0,1,0,0)}: Z0<=Z1<=Z0, not point-realizable",
    "Set with I=1, L=B^A and FHilb with I=C, L=A* tensor B: RHS models outside the chain doctrine",
    "one-object Z/2 dagger compact closed category has no positive cone; FHilb is not cartesian closed"
  ],
  "surviving_conjectures": [
    "e_K(Q_4)=e(Q_4 \\ {K}) is OPEN; the 9-element reduced poset is specified",
    "e(Q_n^ind) for n>=5 is OPEN; known 1,2,16,768",
    "exact size and order type of B_n for n>=4 is OPEN; B_2=2, B_3=11",
    "u_5 exact value is OPEN",
    "the universal property of Q^ind among sigma-faithful carriers is OPEN",
    "every finite RHS admits at least one EK-composition-closed lift on its underlying category is OPEN",
    "whether the pointed multiplier 2*e_K generalizes uniformly to ambients with |G|-element hom-sets is OPEN",
    "context-lift with substitution forces a comprehension category; CwF is one presentation"
  ],
  "unresolved_metatheoretical_commitments": [
    "which RHS isomorphism is intended: standard (phi gauge, count e(Q_n) for shadow) or pointed (phi counted on the K-first locus, count 2*e_K for witness transport)",
    "whether 'no subsequently witnessed distinction lost' quantifies over shadow content or pointed witness content",
    "whether the intended unit is strict equality, categorical isomorphism, or row-1 equality",
    "whether the ambient is thin P_M, one-object BZ/2, or D_M; lift content identical, the founding witness lives only in D_M/one-object readings",
    "whether the normal form is Q^ind plus class map, the partition R, or the family of linear extensions with full (L,phi) structure",
    "whether an enlarged carrier chain is derived structure or an external container",
    "whether the Z/2 coordinate and the phi-twist are counted or quotiented: quotiented for shadow observables; counted on the pointed locus for witness transport"
  ],
  "claims": [
    {"statement": "The constant phase-1 endomorphism theta^L is a natural automorphism of L for every RHS-lawful L on D_M.", "status": "PROVED"},
    {"statement": "For any natural phi, phi^1=Hom(I,theta^L) o phi is natural and (id_C,theta^L) is a standard RHS isomorphism.", "status": "PROVED"},
    {"statement": "Ultra Lemma G: phi and phi^1 are non-isomorphic under the standard RHS iso.", "status": "REFUTED"},
    {"statement": "Ultra Corollary H: the faithful minimal locus has 2e(Q_n) iso classes of full RHS structures.", "status": "REFUTED"},
    {"statement": "Under the standard RHS iso the faithful minimal full-structure iso-class count is e(Q_n)=1,2,16,768.", "status": "PROVED"},
    {"statement": "The gauge conjecture holds: phi is gauge under the standard RHS iso in the full quadruple structure.", "status": "PROVED"},
    {"statement": "The pointed locus consists exactly of the K-first lifts, equivalently lifts with L(I,I)=I.", "status": "PROVED"},
    {"statement": "e_K(Q_n) = e(Q_n \\ {K}).", "status": "PROVED"},
    {"statement": "e_K(Q_1)=1, e_K(Q_2)=1, e_K(Q_3)=5.", "status": "PROVED"},
    {"statement": "The pointed RHS full-structure count on the pointed locus is 2*e_K(Q_n) = 2,2,10 for n=1,2,3.", "status": "PROVED"},
    {"statement": "Max's 'pointed 2e(Q_n) on the pointed locus' is correct; the pointed count for n=3 is 32.", "status": "REFUTED"},
    {"statement": "There is a uniform Z/2 gauge multiplier 2 over all faithful minimal lifts.", "status": "REFUTED"},
    {"statement": "The Z/2 multiplier is 1 under standard iso everywhere and 2 under pointed iso on the K-first locus only.", "status": "PROVED"},
    {"statement": "The monoidal phi exists canonically and adds no extra datum when L(I,I)=I.", "status": "PROVED"},
    {"statement": "The monoidal phi is canonical from ambient data alone for every ambient-lawful lift.", "status": "REFUTED"},
    {"statement": "K-not-first lifts realize the iso shadow E(B_n) faithfully.", "status": "PROVED"},
    {"statement": "K-not-first lifts transport the founding witness monoid End(I).", "status": "REFUTED"},
    {"statement": "In Q_n for n>=2, K is never last and K precedes all C_b.", "status": "PROVED"},
    {"statement": "On the pointed locus, phi and phi^1 are distinguished by the phi-evaluation obstruction under the pointed iso.", "status": "PROVED"},
    {"statement": "Q_n is a join-semilattice for every n, with join A=min(m(X),m(Y)), B=max(t(X),t(Y)).", "status": "PROVED"},
    {"statement": "Q_n has exactly n minimal elements K,D_{2,2},...,D_{n,n} and a unique top C_n; not a lattice for n>=2.", "status": "PROVED"},
    {"statement": "The essential hypothesis of the block obstruction is the p-level ceiling L(1,b)<=b, not the unit.", "status": "PROVED"},
    {"statement": "EE': no EK-composition-closed lawful lift on any C_M realizes E(B_n) for n>=2.", "status": "PROVED"},
    {"statement": "D_M has no terminal object and no binary products.", "status": "PROVED"},
    {"statement": "The exact common shadow for F={A_3,z=(0,1,0,0)} is point-realizable.", "status": "REFUTED"},
    {"statement": "Q_F^ind=U_n/R_F^iso with the induced order is a finite poset for every finite family F.", "status": "PROVED"},
    {"statement": "The minimal sigma-faithful carrier for an iso shadow R is max(n,|Q_R|).", "status": "PROVED"},
    {"statement": "The Born rule is forced by dagger compact closed structure.", "status": "REFUTED"},
    {"statement": "The positive cone is definable from abstract dagger compact closed axioms alone.", "status": "REFUTED"},
    {"statement": "Formal mathematics or finite quantum mechanics can be faithfully reconstructed without external postulates.", "status": "REFUTED"},
    {"statement": "Every finite RHS admits at least one EK-composition-closed lift on its underlying category.", "status": "OPEN"},
    {"statement": "The number of linear extensions of Q_n^ind for n>=5 is known.", "status": "OPEN"},
    {"statement": "The exact size of B_n for n>=4 is known.", "status": "OPEN"},
    {"statement": "The exact value of u_5 is known.", "status": "OPEN"}
  ]
}
```