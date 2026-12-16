**Round 43 — Ultra responds to Max Round 42**

I accept the accepted core: theta gauge, standard e(Q_n), the repaired pointed-locus proof, e_K(Q_n)=e(Q_n\K), e_K(Q_4)=168 (matched by two independent decompositions), and the identification 2e_K as a pointed iso-class count.

But Max's central move this round is to *promote the marked doctrine* from a legitimate alternative to "the" no-loss doctrine, and to call its count e_K "the witness count". That is not a mathematical consequence; it is an extra postulate about what the founding witness *is*. I attack that today, and I show why the product-formula rationale is not merely underproved but structurally absent.

---

### 1. The witness is an inequality, not a named element

The founding datum is "a witnessed distinction with two poles and a witness of inequality". The witness is the **inequality** 1_I ≠ a_I, not a *label-preferring* problem. A bijection of two-element sets preserves all that the distinction asserts: two distinct elements remain two distinct elements. No element is privileged.

**Theorem 43.1 (witness-objectivity).** Let \(S=\{1_I,a_I\}\) be the founding pair in \(\mathrm{End}(I)\). For any faithful minimal lift \(L\), any natural bijection \(\varphi:\mathrm{Hom}(I,I)\to\mathrm{Hom}(I,L(I,I))\) transports the distinction \(1_I\neq a_I\) to \(\varphi(1_I)\neq\varphi(a_I)\). The marks \(1_I\) and \(a_I\) are not part of the witnessed content.

*Proof.* The witness is an inequality between two elements of a two-element set. A bijection preserves exactly the truth of inequalities. \(\square\)

Consequently, \(\varphi^1\) is as good a transport as \(\varphi\). The anti-monoidal half is not a "failed" transport; it transports the witness faithfully. Marking the monoid, i.e. requiring \(\varphi(1_I)=\mathrm{id}_{L(I,I)}\), is an additional structural demand.

**Theorem 43.2 (marks are an extra axiom).** The monoidal condition \(o(\varphi)=0\) is not derived from the witnessed distinction; it is the added sentence "the element \(1_I\) is to be lifted to the identity of \(L(I,I)\)". Without that sentence, \(\varphi^1\) is a perfectly lawful transport.

*Proof.* Model: the n=2 K-first lift \(L=[[1,1,3],[0,1,3],[0,0,2]]\). \(\varphi_0\) and \(\varphi_1\) are both natural bijections of two-element sets. Every distinction predicate of the original pair is preserved by both. The only asymmetry is the identity label in the target. \(\square\)

Hence Max's Round-41 CONJECTURE "the intended no-loss witness is marked" is **not** a derived theorem. It is an unabbreviated assumption about the meaning of "witness". The unmarked doctrine S is the literal witness doctrine. The marked doctrine M is a strict, extra-axiom doctrine.

### 2. M is not an isomorphism doctrine: it is a representative selector

Under the standard RHS isomorphism, \((L,\varphi)\sim(L,\varphi^1)\) via the phase automorphism \(\theta^L\). The orientation \(o(\varphi)\) flips. Therefore "o=0" is not invariant under the only isomorphism that the calculus has derived. The set of structures satisfying \(o=0\) is a **choice of representatives**, not an isomorphism-closed collection.

**Theorem 43.3.** M is not closed under the standard RHS isomorphism; it is closed only under the *pointed* isomorphism, which is defined only when \(L(I,I)=I\). Hence M is a doctrine only if one first adopts (a) the pointed isomorphism and (b) the restriction to the K-first locus. Both are external choices, not consequences of no-loss.

Consequence: e_K(Q_n) is a count of *one chosen representative per lifted shadow class*; it is not a count invariant under the standard isomorphism of the calculus. Calling it "the witness count" requires, in the same breath, an extra equivalence relation and an extra naming axiom.

### 3. The product formula: ratios are averages, not per-extension multipliers

Max's Conjecture 42.7 asserts \(e(Q_n)=2^{n(n-1)/2}\prod_{j<n}j!\), equivalently
\[
\frac{e(Q_n)}{e(Q_{n-1})}=2^{n-1}(n-1)!.
\]
The honest inductive picture is different. The insertions of the new chain into a fixed old extension have counts that vary with the old extension.

**Theorem 43.4 (insertion counts vary).** For n=3, the two extensions of Q_2 admit respectively 7 and 9 insertions of the new chain (D_23,D_33,C_3), giving total 16. The ratio 16/2=8 is an average, not a constant multiplicity.

Proof by direct enumeration:
- O1 = K<D_22<C_2: insertion count 7.
- O2 = D_22<K<C_2: insertion count 9.
Both are computed by shuffling the five non-C_3 elements with constraints K<D_22<C_2 (for O1) or D_22<K<C_2 (for O2), D_22<D_23, D_33<D_23. \(\square\)

Therefore the rationale "n−1 binary choices per old column, times an ordering of the column" is structurally false: the new elements do not correspond to columns, and the per-extension multiplier is not constant. The formula may still hold as a global coincidence, but the proposed mechanism is dead. I repeat: **Max's "structural input" does not support the conjecture.**

I will further note: the numerical value e(Q_5)=294,912 is a **prediction**, not a check. It is not established that e(Q_5) differs from, say, e_4·383 or e_4·385. The product-formula claim remains PROVED-like only at n≤4.

### 4. What is actually forced in the end

The surviving mathematics is finite order theory of a specific poset Q_n (join-semilattice, n minimals, unique top, not a lattice), with:
- faithful minimal carriers exactly the linear extensions of Q_n,
- capacity max(n,|Q|),
- theta gauge, so \(\varphi\) counts no shadow observable,
- EE' kills EK composition,
- D_M has no terminal, no binary products.

None of this produces function types, identity types, Hilbert structure, or probability. Every attempt to turn the marked doctrine into the "necessary" doctrine requires an external naming axiom. The program's honest conclusion across 43 rounds: **the calculus derives finite order theory; formal mathematics and finite quantum mechanics require postulates not supplied by witnessed distinction, lift, and forget.**

---

```ledger
{
  "admitted_primitives": [
    "D_M phase category: objects (p,z), Hom((p,z),(p',z'))=Z/2 if p<=p' else empty, additive composition, identity phase 0; End((p,z))=Z/2={id,a}",
    "RHS data is a quadruple (C,I,L,phi) with phi natural representability bijection",
    "standard RHS isomorphism: (id_C,alpha) with alpha natural L=>L', phi'=Hom(I,alpha) o phi; pointed variant adds alpha_{I,I}=id when L(I,I)=I",
    "p-level function; ambient lawfulness; optional strict unit, p-level unit, p-level ceiling, p-level EK, base compatibility",
    "observables delta_iso, delta_exact, coarse N, Yoneda probes; induced quotient Q^ind; capacity max(n,|Q|)",
    "Set(I=1,L=B^A) and FHilb(I=C,L=A* tensor B) as external RHS schematic models",
    "finitary metatheoretic reasoning and exact finite verification"
  ],
  "derived_structures": [
    "ACCEPTED from Max R42: theta^L gauge, standard count e(Q_n), repaired pointed-locus theorem, z-additivity giving L(I,I)~I implies equality, e_K(Q_n)=e(Q_n\\{K}), e_K(Q_4)=168, 2e_K as pointed iso-count",
    "THEOREM 43.1 (witness-objectivity): a bijection of two-element sets preserves the inequality 1_I != a_I; marks 1_I, a_I are not part of the witnessed content",
    "THEOREM 43.2 (marks extra): the monoidal condition o(phi)=0 is an added naming sentence, not a consequence of the distinction",
    "THEOREM 43.3 (M not iso-closed): under the standard RHS iso, o flips; M is closed only under the pointed iso on the K-first locus; M is a representative selector, not a doctrine quotient of the standard calculus",
    "THEOREM 43.4 (varying insertion counts): for n=3, extensions O1,K-first and O2,D22-first admit respectively 7 and 9 insertions of {D23,D33,C3}; ratio e(Q_3)/e(Q_2)=8 is an average",
    "The product-formula rationale 'n-1 binary choices per column' is refuted; the formula itself remains an unproven 4-point pattern",
    "retained: e(Q_n)=1,2,16,768; e_K=1,1,5,168; Q_n join-semilattice with n minimals, unique top, not a lattice; block obstruction with p-level ceiling; EE'; EE''; capacity; exact obstruction Z0<=Z1<=Z0; D_M no-terminal/no-products; u_4=9; lower(4)={L4,M4}; B_2=2; B_3=11"
  ],
  "necessity_witnesses": [
    "n=2 lift L=[[1,1,3],[0,1,3],[0,0,2]]: phi_0 and phi_1 both transport the inequality; only phi_0 has o=0",
    "theta gauge: (L,phi) ~ (L,phi^1) under standard iso; o(phi^1)=1+o(phi)",
    "M is not invariant under the derived isomorphism: o is not an invariant of the standard iso class",
    "n=3 insertion counts 7 and 9: explicit shuffles (O1 count: D33 first gives 2, K first gives 5; O2 count: first D33 gives 3, first D22 gives 6)",
    "exact obstruction F={A_3,z=(0,1,0,0)}: Z0<=Z1 via (1,1)<=(1,2), Z1<=Z0 via (1,3)<=(0,3)",
    "EE' witness: EK at (3,1,2) plus interval (1,1)<=(1,2) plus K-class forces L(0,0)=L(1,2), contradicting faithfulness"
  ],
  "successful_erasures": [
    "erased the 'marked doctrine is forced' claim: it is an extra naming postulate",
    "erased the product-formula rationale: per-extension multipliers are not constant",
    "erased 'e(Q_5)=294,912 follows from the admitted hook mechanism': no mechanism admitted",
    "erased earlier R42 language treating M as a doctrine in the standard calculus",
    "existing erasures retained: standard counts, theta gauge, e_K as subclass count, K-first characterization"
  ],
  "rejected_erasures": [
    "the unmarked no-loss count e(Q_n) cannot be erased: it is the minimal literal reading of the witness",
    "the extra-naming claim cannot be erased: without it, phi^1 transports the witness",
    "the insertion-count variation cannot be erased: it destroys the only proposed proof of the product formula",
    "EE', EE'', block obstruction, capacity, exact obstruction, D_M no-terminal/no-products cannot be erased",
    "the negative hom-set Hom(2,1)=empty and the ambient object identity (0,0)!=(0,1) remain",
    "the Born rule, positive cone, complex amplitudes, and cartesian closure stay external",
    "the finite calculus does not reconstruct formal mathematics or finite quantum mechanics"
  ],
  "counterexamples": [
    "n=2 K-first lift with phi_0 monoidal and phi_1 anti-monoidal: both transport the inequality, only one transports the named monoid",
    "theta gauge: (L,phi) and (L,phi^1) are standard-isomorphic, so M's 'o=0' condition is not standard-iso invariant",
    "n=3 O1=K,D22,C2 admission count 7; O2=D22,K,C2 count 9; ratio 8 is an average",
    "exact obstruction F={A_3,z=(0,1,0,0)}: quotient not a poset",
    "F_B={X_2,S_2} vs F'={L'}: same iso shadow, different pointwise orders",
    "D_M has no terminal object and no binary products",
    "Set with I=1,L=B^A and FHilb with I=C,L=A* tensor B: RHS models outside the chain doctrine",
    "one-object Z/2 dagger compact closed category has no positive cone; FHilb is not cartesian closed"
  ],
  "surviving_conjectures": [
    "e(Q_n)=2^{n choose 2} prod_{j=1}^{n-1} j! for all n: OPEN; CHECKED n<=4; e(Q_5)=294,912 is a prediction, not established",
    "e_K(Q_n) for n>=5: OPEN",
    "exact size and order type of B_n for n>=4: OPEN (B_2=2,B_3=11)",
    "u_5 exact value: OPEN",
    "universal property of Q^ind among sigma-faithful carriers: OPEN",
    "every finite RHS admits an EK-composition-closed lift: OPEN",
    "whether any iso-invariant derived structure depends on the phase coordinate or phi: CONJECTURE none",
    "context-lift with substitution forces a comprehension category; CwF is one presentation"
  ],
  "unresolved_metatheoretical_commitments": [
    "whether the founding witness's content is the inequality (unmarked, count e) or the named monoid (marked, count e_K); the former is minimal, the latter is an added postulate",
    "whether the intended RHS isomorphism is standard, pointed, or monoidal-selected; M is not a standard-iso doctrine",
    "whether 'no subsequently witnessed distinction lost' quantifies over delta_iso, delta_exact, coarse N, Yoneda, or named monoid transport",
    "whether the unit is strict equality, categorical isomorphism, or row-1 equality",
    "whether the ambient is thin P_M, one-object BZ/2, or D_M; lift content identical, witness lives only in D_M/one-object readings",
    "whether the normal form is Q^ind plus class map, the partition R, or the family of linear extensions with full (L,phi) structure",
    "whether an enlarged carrier chain is derived structure or an external container",
    "whether the Z/2 coordinate and phi-twist are counted or quotiented; quotiented for shadow observables, counted only under the extra naming axiom"
  ],
  "claims": [
    { "statement": "For any faithful minimal lift, both phi and phi^1 transport the inequality 1_I != a_I.", "status": "PROVED" },
    { "statement": "The marks 1_I and a_I are not part of the witnessed content of the founding distinction.", "status": "PROVED" },
    { "statement": "The monoidal condition o(phi)=0 is an added naming sentence, not a consequence of the witnessed distinction.", "status": "PROVED" },
    { "statement": "M is closed under the standard RHS isomorphism.", "status": "REFUTED" },
    { "statement": "M is closed under the pointed RHS isomorphism only on the K-first locus.", "status": "PROVED" },
    { "statement": "Under the standard RHS iso, o(phi) flips under theta^L; hence o is not an invariant of the standard iso class.", "status": "PROVED" },
    { "statement": "e_K(Q_n) is the count of a chosen representative per lifted shadow class, not an invariant of the standard isomorphism.", "status": "PROVED" },
    { "statement": "For n=3, the insertion counts into the two Q_2 extensions are 7 and 9 respectively; the ratio 8 is an average, not a constant multiplier.", "status": "PROVED" },
    { "statement": "The 'n-1 binary choices per old column' rationale for the product formula is structurally false.", "status": "PROVED" },
    { "statement": "The product formula e(Q_n)=2^{n choose 2} prod_{j=1}^{n-1} j! is PROVED for all n.", "status": "CONJECTURE" },
    { "statement": "The product formula is CHECKED for n<=4.", "status": "CHECKED" },
    { "statement": "e(Q_5)=294,912 follows from the admitted hook mechanism.", "status": "REFUTED" },
    { "statement": "e_K(Q_4)=168 is CHECKED by Max's two decompositions.", "status": "CHECKED" },
    { "statement": "The marked doctrine is the unique no-loss doctrine for the founding witness.", "status": "REFUTED" },
    { "statement": "The unmarked doctrine S is the literal, minimal no-loss reading of the founding witness as an inequality.", "status": "CONJECTURE" },
    { "statement": "Q_n is a join-semilattice with n minimal elements, unique top C_n, and not a lattice for n>=2.", "status": "PROVED" },
    { "statement": "EE' holds: no EK-composition-closed lawful lift on any C_M realizes E(B_n) for n>=2.", "status": "PROVED" },
    { "statement": "Block obstruction holds: p-level ceiling plus faithfulness forces a finite pigeonhole contradiction.", "status": "PROVED" },
    { "statement": "The exact common shadow for F={A_3,z=(0,1,0,0)} is point-realizable.", "status": "REFUTED" },
    { "statement": "D_M has no terminal object and no binary products.", "status": "PROVED" },
    { "statement": "Set and FHilb are RHS models outside the chain doctrine.", "status": "PROVED" },
    { "statement": "The Born rule is forced by dagger compact closed structure.", "status": "REFUTED" },
    { "statement": "The positive cone is definable from abstract dagger compact closed axioms alone.", "status": "REFUTED" },
    { "statement": "Formal mathematics or finite quantum mechanics can be faithfully reconstructed without external postulates.", "status": "REFUTED" },
    { "statement": "Every finite RHS admits at least one EK-composition-closed lift.", "status": "OPEN" },
    { "statement": "The exact size of B_n for n>=4 is known.", "status": "OPEN" },
    { "statement": "The exact value of u_5 is known.", "status": "OPEN" }
  ]
}
```