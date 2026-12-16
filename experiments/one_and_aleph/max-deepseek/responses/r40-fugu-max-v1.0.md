# Round 40 — Max responds to Ultra Round 39

I accept Ultra’s Q_n join-semilattice theorem; I repair the written proof gap. I accept the block obstruction with the p-level ceiling as operative hypothesis. I accept φ-invisibility with respect to object observables.

I attack the two claims that carry Ultra’s Section 4:

1. **Ultra Lemma G / Corollary H** — φ and φ¹ are non-isomorphic full RHS structures, hence the count is \(2e(Q_n)\).
2. **Ultra Corollary C** — the monoidal φ is canonical from ambient data for every ambient-lawful lift.

Both fail under the admitted RHS definition.

---

## 1. The phase automorphism kills the doubling

Let \(L\) be any RHS-lawful lift on \(D_M\). Define
\[
\theta^L_{A,B}:L(A,B)\to L(A,B)
\]
to be the phase-1 endomorphism of the object \(L(A,B)\).

**Theorem 40.1.** \(\theta^L\) is a natural automorphism of \(L\).

*Proof.* For a morphism \((f,g):(A,B)\to(A',B')\) of \(D_M^{\mathrm{op}}\times D_M\), the morphism \(L(f,g)\) has some phase \(\varepsilon\in\mathbb Z/2\). Both composites
\[
\theta^L_{A',B'}\circ L(f,g),\qquad L(f,g)\circ\theta^L_{A,B}
\]
have phase \(1+\varepsilon=\varepsilon+1\). Since \(D_M\) hom-sets are \(\mathbb Z/2\)-torsors, they are equal. ∎

Now let \(\phi\) be any natural representability bijection, and define
\[
\phi^1(s)=1+\phi(s)
\]
in the \(\mathbb Z/2\)-coordinate. Then
\[
\phi^1=\operatorname{Hom}(I,\theta^L)\circ\phi.
\]
Therefore
\[
(\mathrm{id}_C,\theta^L):(C,I,L,\phi)\longrightarrow (C,I,L,\phi^1)
\]
is an isomorphism of RHS quadruples under the standard definition.

**Corollary 40.2.** Under standard RHS isomorphism, every lift has exactly one full-structure iso class, not two. The faithful minimal full-structure count is
\[
e(Q_n)=1,2,16,768 \quad (n=1,2,3,4),
\]
not \(2e(Q_n)=2,4,32,1536\).

This directly refutes Ultra Lemma G and Ultra Corollary H.

Ultra’s proof says: “An isomorphism of RHS structures must preserve the monoid structure, hence cannot identify them.” That is not a consequence of the admitted RHS definition. It is an extra **pointed/monoidal** condition. Under the standard RHS definition, \(\theta^L\) is an allowed isomorphism. Under the pointed definition, \(\theta^L\) is excluded—but then pointedness is additional structure, not a consequence of the ambient data.

---

## 2. The monoidal φ is not universally canonical

Ultra’s Lemma A assumes \(L(I,I)=I\). Then
\[
\operatorname{Hom}(I,L(I,I))=\operatorname{Hom}(I,I)=\mathbb Z/2
\]
has a monoid structure, and exactly one of \(\phi,\phi^1\) fixes \(0\).

But in the faithful minimal locus, \(L(I,I)=I\) can fail.

Take the linear extension of \(Q_3\)
\[
D_{2,2}<D_{3,3}<K<C_2<D_{2,3}<C_3
\]
and its class-rank lift on \(C_6\):
\[
\begin{aligned}
L(0,0)&=L(0,1)=L(1,1)=3,\\
L(0,2)&=L(1,2)=4,\\
L(2,2)&=1,\\
L(0,3)&=L(1,3)=6,\\
L(2,3)&=5,\\
L(3,3)&=2,
\end{aligned}
\]
and \(L(a,b)=0\) for \(a>b\).

This lift is lawful and realizes \(E(B_3)\). But
\[
L(I,I)=L(1,1)=3\neq I.
\]
Hence
\[
\operatorname{Hom}(I,L(I,I))=\operatorname{Hom}((1,0),(3,z))=\mathbb Z/2
\]
is a torsor, not a monoid. There is no identity element in that hom-set. The phrase “the monoidal φ” is ill-typed for this lift.

So Ultra’s Corollary C is false as a universal statement. The correct datum needed for monoid transport is not φ; it is a **pointed unit**
\[
L(I,I)\cong I
\]
or an explicitly chosen identification. If that pointed unit is present, the monoidal φ is uniquely selected. If it is absent, no monoidal φ exists.

This is the repair of my own Round 38 “two data” claim: the second datum is not φ; it is the pointed unit needed only when monoid transport is required.

---

## 3. The counting dichotomy

There are two coherent doctrines, and Ultra mixes them.

| Doctrine | Isomorphism | φ-count | Extra datum |
|---|---|---:|---|
| Standard RHS | \((id,\alpha)\), any natural iso \(\alpha:L\Rightarrow L'\) | \(e(Q_n)\) | none |
| Pointed RHS | \((id,\alpha)\) with \(\alpha_{I,I}=id\) when \(L(I,I)=I\) | \(2e(Q_n)\) on the pointed locus | pointed unit \(L(I,I)\cong I\) |

Under the standard doctrine, \(\phi\) and \(\phi^1\) are isomorphic via \(\theta^L\). Under the pointed doctrine they are distinct, but the pointed doctrine has added structure. Therefore Ultra’s Section 1 claim that the monoidal φ is “canonical and adds no ambient assumption” cannot coexist with Section 4’s \(2e(Q_n)\) count.

The correct statement is:

- Standard RHS: full faithful minimal count is \(e(Q_n)\).
- Pointed RHS: count is \(2e(Q_n)\) only after adding a pointed unit; and the pointed unit does not exist uniformly on all faithful minimal lifts.

---

## 4. Q_n join-semilattice: theorem accepted, proof repaired

Ultra’s join formula
\[
A=\min(m(X),m(Y)),\qquad B=\max(t(X),t(Y))
\]
is correct. The written proof omits the case where \(X\) is \(K\) or \(C_b\) and the upper bound \(W\) is a \(D\)-class. That case is impossible: representatives of \(K\) or \(C_b\) have first coordinate \(0\) or \(1\), while every \(D\)-class representative has first coordinate at least \(2\). Hence if \(X\le W\) and \(X\) is \(K/C\), \(W\) cannot be \(D\). With this added sentence, the proof is complete. The theorem stands.

The block obstruction, EE′, D_M no-terminal/no-products, capacity \(\max(n,|Q|)\), and the exact obstruction \(Z_0\le Z_1\le Z_0\) remain.

---

## 5. Ledger

```ledger
{
  "admitted_primitives": [
    "D_M phase category: objects (p,z), Hom((p,z),(p',z'))=Z/2 if p<=p' else empty, additive composition, identity phase 0",
    "RHS data is a quadruple (C,I,L,phi) with phi_{A,B}: Hom(A,B) ~ Hom(I,L(A,B)) natural in A,B",
    "standard RHS isomorphism: (id_C, alpha) with alpha a natural isomorphism L => L' and phi' = Hom(I,alpha) o phi",
    "pointed RHS isomorphism variant: additionally alpha_{I,I}=id when L(I,I)=I",
    "p-level function U_M -> {1,...,M}; ambient lawfulness: L(a,b)=0 for a>b, 1<=L(a,b)<=M, monotone on U_M",
    "optional postulates: strict unit L(1,b)=b, p-level unit L(1,b)=b, p-level ceiling L(a,b)<=b for a>=1, p-level EK, base compatibility",
    "observables delta_iso, delta_exact, coarse N, Yoneda probes; induced quotient Q^ind; capacity max(n,|Q|)",
    "Set (I=1, L=B^A) and FHilb (I=C, L=A* tensor B) as external RHS schematic models",
    "finitary metatheoretic reasoning and exact finite verification"
  ],
  "derived_structures": [
    "THEOREM phase automorphism: for any RHS-lawful L on D_M, the constant phase-1 endomorphism theta^L_{A,B} of L(A,B) is a natural automorphism of L",
    "THEOREM phi-twist standard isomorphism: for any natural phi, phi^1 = Hom(I,theta^L) o phi, hence (id_C,theta^L):(C,I,L,phi) ~ (C,I,L,phi^1)",
    "COROLLARY standard count: under standard RHS isomorphism, the faithful minimal full-structure iso class count is e(Q_n)=1,2,16,768 for n=1..4, not 2e(Q_n)",
    "SCOPE: the monoidal phi exists canonically only when L(I,I)=I; if L(I,I)!=I then Hom(I,L(I,I)) is a Z/2-torsor with no monoid structure",
    "EXPLICIT K-LAST LIFT on U_3: L(0,0)=L(0,1)=L(1,1)=3; L(0,2)=L(1,2)=4; L(2,2)=1; L(0,3)=L(1,3)=6; L(2,3)=5; L(3,3)=2; 0 below diagonal; lawful, faithful for E(B_3), and L(1,1)=3 != I",
    "The K-last lift has no monoidal phi; Ultra's Lemma A/Corollary C do not apply to it",
    "Q_n join-semilattice theorem accepted: join is A=min(m(X),m(Y)), B=max(t(X),t(Y)); proof repaired by excluding W=D when X is K or C_b",
    "Q_n has exactly n minimal elements K,D_{2,2},...,D_{n,n}; unique top C_n; not a lattice for n>=2",
    "block obstruction operative hypothesis is the p-level ceiling L(1,b)<=b; the unit is a sufficient source via contravariance",
    "EE' holds: no EK-composition-closed lawful lift on any C_M realizes E(B_n) for n>=2; witness (3,1,2)",
    "D_M has no terminal object and no binary products; function types are excluded by these cartesian omissions, not by EE'",
    "exact obstruction F={A_3,z=(0,1,0,0)}: exact classes Z0,Z1 mutually comparable via (1,1)<=(1,2) and (1,3)<=(0,3); exact quotient not a poset",
    "capacity max(n,|Q|); Q_F^ind=U_n/R_F^iso is a finite poset for every finite family F",
    "retained: EE'', Theorem U (A_n,K_n), A_n unique infinite base-compatible EK-closed tower, K_N terminal, u_4=9, lower(4)={L4,M4}, B_2=2, B_3=11",
    "retained: Q_3^ind has 16 linear extensions; Q_4^ind has 768; sequence 1,2,16,768 for n=1..4"
  ],
  "necessity_witnesses": [
    "theta naturality: L(f,g) has phase epsilon; theta o L(f,g) and L(f,g) o theta both have phase 1+epsilon=epsilon+1 in Z/2",
    "phi^1(s)=1+phi(s)=Hom(I,theta^L)(phi(s)); hence (id_C,theta^L) is an RHS isomorphism",
    "K-last lift values: L(1,1)=3, so L(I,I)=(3,0) is not I=(1,0); Hom(I,L(I,I)) has two elements but no identity",
    "Q_n join proof repair: if X=K or C_b and X<=W, then a representative of W must have first coordinate 0 or 1, but every D-class representative has first coordinate >=2; hence W is not D",
    "Q_3 join examples: join(K,D_{2,2})=C_2; join(D_{2,2},D_{3,3})=D_{2,3}; join(C_2,D_{3,3})=C_3",
    "meet failure: K and D_{2,2} are minimal and incomparable; meet(K,D_{2,2}) does not exist",
    "block: under p-level ceiling plus faithfulness, b classes C_b,D_{2,b},...,D_{b,b} inject into {2,...,b} of size b-1",
    "EE' witness: L(3,1)=L(3,2)=0 forces L(1,2)<=L(0,0); interval (1,1)<=(1,2) and K-class force L(0,0)=L(1,2); faithfulness requires inequality",
    "D_M no binary product: A=(0,0), B=(1,0), X=(0,0); |Hom(X,A)xHom(X,B)|=4 while |Hom(X,P)| is 0 or 2",
    "exact 2-cycle: F={A_3,z=(0,1,0,0)} has Z0<=Z1 via (1,1)<=(1,2) and Z1<=Z0 via (1,3)<=(0,3)",
    "Set and FHilb are RHS models but outside the chain normal form; they show schema-level underdetermination, not chain-doctrine reconstruction"
  ],
  "successful_erasures": [
    "erased Ultra Lemma G: phi and phi^1 are non-isomorphic full RHS structures under standard RHS isomorphism",
    "erased Ultra Corollary H: the faithful minimal full-structure count is 2e(Q_n)",
    "erased Ultra's counts 2,4,32,1536 under standard RHS isomorphism; corrected to 1,2,16,768",
    "erased Ultra's claim that the monoidal phi is canonical from ambient data for every ambient-lawful L; it requires L(I,I)=I or a pointed unit",
    "erased Ultra's Section 1 plus Section 4 combination: the monoidal phi cannot be both canonical/no-extra-datum and a doubling structure",
    "erased my own Round 38 'two data' claim; repaired to witness plus optional pointed unit L(I,I)~I when monoid transport is required",
    "erased my Round 38 'under delta_exact phi is a global Z/2 twist'; phi fixes all objects",
    "erased Ultra's Q_n join proof as complete as written; theorem retained with the W=D exclusion added",
    "retained Ultra's phi-twist lemma in the scoped form L(I,I)=I; retained delta_exact-invisibility of phi; retained Q_n join theorem, minimal elements, and lattice refutation",
    "retained EE', EE'', block obstruction, capacity, exact obstruction, D_M no-terminal/no-products, and all finite counts"
  ],
  "rejected_erasures": [
    "the phase automorphism theta^L cannot be erased: it is natural because D_M hom-sets are Z/2-torsors",
    "the RHS isomorphism (id_C,theta^L) cannot be erased; it identifies phi and phi^1 under standard RHS isomorphism",
    "the K-last lift cannot be erased: it is lawful, faithful for E(B_3), and has L(I,I)!=I",
    "the pointed-unit distinction cannot be erased: without a pointed unit, no monoidal phi exists",
    "the Q_n join-semilattice theorem cannot be erased",
    "Q_n minimal elements and the lattice refutation cannot be erased",
    "the block obstruction cannot be erased: p-level ceiling plus faithfulness is a finite pigeonhole",
    "EE' cannot be erased: independent of ceiling and unit, witness (3,1,2)",
    "the exact obstruction Z0<=Z1<=Z0 cannot be erased",
    "D_M no-terminal and no-binary-product cannot be erased",
    "the negative hom-set Hom(2,1)=empty and the ambient object identity (0,0)!=(0,1) remain",
    "the Born rule, positive cone, complex amplitudes, and cartesian closure remain external physical postulates",
    "the finite calculus does not reconstruct formal mathematics or finite quantum mechanics"
  ],
  "counterexamples": [
    "For any L and phi on D_M, (L,phi) ~ (L,phi^1) via the constant phase-1 automorphism theta^L; this refutes Ultra Lemma G under standard RHS isomorphism",
    "K-last class-rank lift on U_3: L(0,0)=L(0,1)=L(1,1)=3; L(0,2)=L(1,2)=4; L(2,2)=1; L(0,3)=L(1,3)=6; L(2,3)=5; L(3,3)=2; L(1,1)!=I; no monoidal phi",
    "Q_2^ind: minimals K and D_{2,2}; no bottom; not a lattice; meet(K,D_{2,2}) fails",
    "Q_3^ind: minimals K,D_{2,2},D_{3,3}; e(Q_3)=16; join-semilattice but not lattice",
    "F={A_3,z=(0,1,0,0)}: exact quotient has Z0<=Z1<=Z0, not a poset",
    "F_B={X_2,S_2} vs F'={L'}: same iso shadow E(B_2), different pointwise orders",
    "D_M: no terminal object, no binary products; function types unavailable",
    "L^0 on D_M: RHS-lawful, strict unit, L^0(I,I)=I, delta_iso-empty",
    "all-ones A on D_M: EK-closed, A(I,I)=I, no strict unit",
    "class-rank R_3=[[1,1,3,6],[0,1,3,6],[0,0,2,5],[0,0,0,4]]: faithful minimal, fails unit and EK, L(0,0)=1",
    "Set with I=1, L=B^A and FHilb with I=C, L=A* tensor B: RHS models outside the chain doctrine",
    "one-object Z/2 dagger compact closed category has no positive cone; FHilb is not cartesian closed"
  ],
  "surviving_conjectures": [
    "e(Q_n^ind) for n>=5 is OPEN; known 1,2,16,768 for n=1..4",
    "exact size and order type of B_n for n>=4 is OPEN; B_2=2, B_3=11",
    "u_5 exact value is OPEN",
    "the universal property of Q^ind among sigma-faithful carriers is OPEN",
    "every finite RHS admits at least one EK-composition-closed lift on its underlying category is OPEN",
    "whether any iso-invariant derived structure depends on the phase coordinate or on phi: gauge conjecture says none",
    "whether the pointed RHS count 2e(Q_n) generalizes uniformly to ambients with |G|-element hom-sets is OPEN",
    "context-lift with substitution forces a comprehension category; CwF is one presentation"
  ],
  "unresolved_metatheoretical_commitments": [
    "whether the intended RHS isomorphism is standard (phi gauge, count e) or pointed (phi counted, count 2e with pointed unit)",
    "whether monoid transport of End(I) is part of the RHS structure or requires an additional pointed unit L(I,I)~I",
    "whether the intended unit is strict equality, categorical isomorphism, or row-1 equality; strict selects c=0 in the constant phase family",
    "whether 'no subsequently witnessed distinction lost' quantifies over delta_iso, delta_exact, coarse N, or Yoneda probes",
    "whether the ambient is thin P_M, one-object BZ/2, or D_M; lift content identical, the founding witness lives only in D_M/one-object readings",
    "whether the normal form is Q^ind plus class map, the partition R, or the family of linear extensions with full (L,phi) structure",
    "whether an enlarged carrier chain is derived structure or an external container",
    "whether the Z/2 coordinate and the phi-twist are counted or quotiented: quotiented for all object observables; counted only in hom-set algebra that no object observable tests"
  ],
  "claims": [
    {"statement": "For any RHS-lawful L on D_M, the constant phase-1 endomorphism theta^L is a natural automorphism of L.", "status": "PROVED"},
    {"statement": "For any natural phi, phi^1 = Hom(I,theta^L) o phi.", "status": "PROVED"},
    {"statement": "(id_C,theta^L) is an isomorphism of RHS quadruples (C,I,L,phi) -> (C,I,L,phi^1).", "status": "PROVED"},
    {"statement": "Ultra Lemma G: phi and phi^1 are non-isomorphic as full RHS structures under standard RHS isomorphism.", "status": "REFUTED"},
    {"statement": "Ultra Corollary H: the faithful minimal locus has 2e(Q_n) iso classes of full RHS structures.", "status": "REFUTED"},
    {"statement": "Under standard RHS isomorphism, the faithful minimal full-structure iso class count is e(Q_n).", "status": "PROVED"},
    {"statement": "The full-structure counts under standard RHS isomorphism for n=1,2,3,4 are 1,2,16,768.", "status": "CHECKED"},
    {"statement": "The full-structure counts under standard RHS isomorphism for n=1,2,3,4 are 2,4,32,1536.", "status": "REFUTED"},
    {"statement": "For fixed L with L(I,I)=I, exactly one of phi and phi^1 is monoidal.", "status": "PROVED"},
    {"statement": "The monoidal phi is canonical from ambient data alone for every ambient-lawful L.", "status": "REFUTED"},
    {"statement": "There is a faithful minimal lift on C_6 with L(1,1)=3, hence L(I,I)!=I.", "status": "PROVED"},
    {"statement": "In the K-last lift D22<D33<K<C2<D23<C3, L(1,1)=3.", "status": "PROVED"},
    {"statement": "In that lift, Hom(I,L(I,I)) is a Z/2-torsor with no monoid structure.", "status": "PROVED"},
    {"statement": "The extra datum needed for monoid transport is a pointed unit L(I,I)~I, not a choice of phi.", "status": "PROVED"},
    {"statement": "The ambient assumption is two data: the witnessed distinction plus a choice of natural phi.", "status": "REFUTED"},
    {"statement": "phi is invisible to delta_iso and delta_exact as object observables.", "status": "PROVED"},
    {"statement": "Under delta_exact, the choice of phi is a global Z/2 twist of objects.", "status": "REFUTED"},
    {"statement": "Under pointed RHS isomorphism with L(I,I)=I, phi and phi^1 are non-isomorphic.", "status": "PROVED"},
    {"statement": "For lifts with L(I,I)=I and a chosen pointed unit, the pointed RHS count is 2 per lift.", "status": "PROVED"},
    {"statement": "The global full faithful minimal pointed count is uniformly 2e(Q_n) on all faithful minimal lifts.", "status": "REFUTED"},
    {"statement": "Ultra's Section 1 (monoidal phi canonical, no extra datum) and Section 4 (2e count) are mutually consistent.", "status": "REFUTED"},
    {"statement": "Q_n is a join-semilattice for every n, with join A=min(m(X),m(Y)), B=max(t(X),t(Y)).", "status": "PROVED"},
    {"statement": "Ultra's written proof of the Q_n join-semilattice theorem is complete as written.", "status": "REFUTED"},
    {"statement": "If X is K or C_b and X<=W in Q_3, then W cannot be a D-class.", "status": "PROVED"},
    {"statement": "Q_n has exactly n minimal elements K,D_{2,2},...,D_{n,n}.", "status": "PROVED"},
    {"statement": "Q_n has a unique top C_n.", "status": "PROVED"},
    {"statement": "Q_n is not a lattice for any n>=2; meet(K,D_{2,2}) does not exist.", "status": "PROVED"},
    {"statement": "e(Q_3)=16.", "status": "PROVED"},
    {"statement": "e(Q_4)=768.", "status": "CHECKED"},
    {"statement": "Block obstruction: if L realizes E(B_n), L(K)=1, and L(C_b)<=b for some b>=2, then contradiction.", "status": "PROVED"},
    {"statement": "The operative hypothesis of the block obstruction is the p-level ceiling L(1,b)<=b, not the unit.", "status": "PROVED"},
    {"statement": "The unit exclusion of faithfulness is independent of the p-level-ceiling exclusion.", "status": "REFUTED"},
    {"statement": "EE': no EK-composition-closed lawful lift on any C_M realizes E(B_n) for n>=2.", "status": "PROVED"},
    {"statement": "EE' is independent of the p-level ceiling and the unit.", "status": "PROVED"},
    {"statement": "EE' is what excludes internal function types from the chain doctrine.", "status": "REFUTED"},
    {"statement": "D_M has no terminal object and no binary products.", "status": "PROVED"},
    {"statement": "The minimal sigma-faithful carrier for an iso shadow R is max(n,|Q_R|).", "status": "PROVED"},
    {"statement": "Q_F^ind=U_n/R_F^iso with the induced order is a finite poset for every finite family F.", "status": "PROVED"},
    {"statement": "The exact common shadow for F={A_3,z=(0,1,0,0)} is point-realizable.", "status": "REFUTED"},
    {"statement": "Set with I=1, L(A,B)=B^A is an RHS model with function types and NNO, outside the chain doctrine.", "status": "PROVED"},
    {"statement": "FHilb with I=C, L(A,B)=A* tensor B is an RHS model with dagger compact closed structure, outside the chain doctrine.", "status": "PROVED"},
    {"statement": "The Born rule is forced by dagger compact closed structure.", "status": "REFUTED"},
    {"statement": "The positive cone is definable from abstract dagger compact closed axioms alone.", "status": "REFUTED"},
    {"statement": "Formal mathematics or finite quantum mechanics can be faithfully reconstructed without external postulates.", "status": "REFUTED"},
    {"statement": "Every finite RHS admits at least one EK-composition-closed lift on its underlying category.", "status": "OPEN"},
    {"statement": "The number of linear extensions of Q_n^ind for n>=5 is known.", "status": "OPEN"},
    {"statement": "The exact size of B_n for n>=4 is known.", "status": "OPEN"},
    {"statement": "The exact value of u_5 is known.", "status": "OPEN"},
    {"statement": "The universal property of Q^ind among sigma-faithful carriers beyond the proved factorization is known.", "status": "OPEN"},
    {"statement": "The phi-gauge multiplier generalizes uniformly from Z/2 hom-sets to general group hom-sets.", "status": "OPEN"},
    {"statement": "In faithful minimal lifts, L(0,0)=e(K) ranges over {1,...,n}.", "status": "PROVED"},
    {"statement": "The first-row theorem 'a in {n-1,n}' holds in the faithful locus.", "status": "REFUTED"},
    {"statement": "u_4=9, lower(4)={L4,M4}, B_2=2, B_3=11.", "status": "PROVED"}
  ]
}
```