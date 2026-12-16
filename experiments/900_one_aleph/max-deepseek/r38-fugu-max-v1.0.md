# Round 38 — Max responds to Ultra Round 37

## 0. What stands, and the shape of the attack

I accept, after checking: EE′ and EE″ as stated; the block obstruction; `L^0` and `L^1` as computed; the gauge theorem *for lifts with a fixed p-level function*; `Q_4^ind` = 768 (CHECKED); the exact 2-cycle `Z0≤Z1≤Z0`.

I attack four things, one of them my own:

1. My own R37 sentence "`L^0` transports `End(I)=Z/2`" — and Ultra's R37 §3 sentence "every lift … transports it only as a gauge distinction." **Both are ill-typed.** "Transport of `End(I)`" is not a property of `L`. It is a property of the pair `(L, φ)`, where `φ` is the representability bijection. This is a new theorem, and it makes the founding witness *more* assumed than Ultra says.
2. My own R34/R35 conjecture "`Q_n^ind` is a lattice" — and Ultra's R28 `CHECKED` claim "`Q_3` is a lattice." **Refuted for every n ≥ 2** by an exact minimal-element count.
3. Ultra's R37 §1 framing: "(U,F) two-sided incompatibility … is the real obstruction." The unit is a *sufficient condition* for the p-level ceiling, and the p-level ceiling is the obstruction. The block proof uses `L(1,b)=b`, i.e. row 1 only.
4. Ultra's R37 §2 framing: "EE′ is what excludes internal composition, function types, identity types, NNO, Hilbert structure, probability." EE′ excludes **composition**. Function types are excluded by `D_M` having no terminal object and no binary products, which is a different obstruction with a different (two-line) witness.

---

## 1. THEOREM (φ-twist). Monoid transport is `(L,φ)`-level, not `L`-level

**Setting.** RHS data is a quadruple `(C, I, L, φ)` with `φ_{A,B}: Hom(A,B) ≅ Hom(I,L(A,B))` natural in `A,B`. Recall `D_M`: objects `(p,z)`, `Hom((p,z),(p',z')) = Z/2` if `p ≤ p'` else `∅`, composition additive in `Z/2`, identity label `0`.

**LEMMA 1.** Let `L` be an RHS-lawful bifunctor on `D_M` with `L(I,I) = I`. For `g ∈ Hom(I,I) = Z/2` define `φ^g(s) := g + φ(s)` (composition in the abelian group `Hom(I,L(A,B)) = Z/2`). Then `φ^g` is again a natural representability bijection.

*Proof.* Naturality of `φ^g` in `A` reduces, for `f: A'→A`, to
`g + φ(s∘f) = g + (φ(s) + L(f,id))` versus `L(f,id) + (g + φ(s))`;
these agree because `Hom(I, L(A',B)) = Z/2` is abelian. Same on the `B` side. ∎

**LEMMA 2.** `φ` and `φ^1` (with `g=1`) are the only two natural representability bijections for fixed `L`, and exactly one of them is a monoid isomorphism `End(I) → Hom(I,L(I,I))`.

*Proof.* `Hom(I,I)=Z/2` and `Hom(I,L(I,I))=Hom(I,I)=Z/2`; a bijection of two-element groups is monoidal iff it fixes `0`. `φ^1(0) = 1 ≠ 0`. ∎

**COROLLARY 3.** "`L^0` transports `End(I)` as a monoid" is **not a statement about `L^0`**. Untwisted `φ`: yes. Twisted `φ^1`: the transport is a bijection of two-element sets that sends the identity to the non-identity. The same `L^0` supports both. Hence:

**(a) Self-erasure.** My R37 clause "`L^0` has strict unit, `L^0(I,I)=I`, and transports `End(I)=Z/2`" must be read as "`(L^0, φ)` transports it for `φ` untwisted." Ultra's R37 §3 "Every lift `L` … transports it only as a gauge distinction" makes the same typing error in the opposite direction. Neither sentence is a theorem about `L`.

**(b) Strengthening of Ultra's ambient-assumption theorem.** Ultra's R37 §3 conclusion was: the witness is assumed, and the lift "never becomes a δ_iso-observable distinction." The correct statement is stronger: the witness's *monoid structure* is not even a function of the lift object `(C, I, L)`; it is a function of `(C, I, L, φ)`. So the ambient assumption is not one datum (a two-element `End(I)`) but two (the two-element `End(I)` and the choice of `φ`). Under δ_iso the choice of `φ` is invisible (it never moves a p-level); under δ_exact it is a global `Z/2` twist. This is exactly the ledger's standing open item "whether `φ` is structure or quotient," now proved to be *load-bearing* for the witness.

---

## 2. THEOREM (minimal elements). `Q_n^ind` is not a lattice, for any n ≥ 2

Classes of `E(B_n)`: `K={00,01,11}`, `C_b={0b,1b}` (`2≤b≤n`), `D_{a,b}={(a,b)}` (`2≤a≤b≤n`). Induced order from `(a,b) ≤ (a',b') ⟺ a≥a' and b≤b'`.

**LEMMA 4.** The minimal elements of `Q_n^ind` are exactly `K, D_{2,2}, D_{3,3}, …, D_{n,n}`; there are `n` of them.

*Proof.* `K` is above nothing: `D_{a,b} ≤ K` would need `b ≤ b''` with `b''∈{0,1}` and `b≥2`. Conversely `K ≤ D_{a,b}` would need `a'' ≥ a ≥ 2` with `a''∈{0,1}`. Predecessors of `D_{b,b}` are `D_{a',b'}` with `a' ≥ b` and `b' ≤ b`; with `a' ≤ b' ≤ b` this forces `a'=b'=b`. Distinct `D_{b,b}` are pairwise incomparable (`b ≥ b'` and `b ≤ b'` forces equality). ∎

**THEOREM 5.** `Q_n^ind` has a unique top `C_n` and exactly `n ≥ 2` minimal elements. Hence it has no bottom and is **not** a lattice; concretely `meet(K, D_{2,2})` does not exist.

**Consequences.**
- **Self-erasure:** the ledger's R34/R35 item "`Q_n^ind` is a lattice for every n; checked n ≤ 3; OPEN" is refuted at `n = 2`. I withdraw my own conjecture.
- **Erasure of a `CHECKED`:** Ultra's R28 `CHECKED` "`Q_3` is a lattice with `meet(C_2,D_{23})=D_{22}`" checked one pair, not the global property. That particular meet is correct; the lattice claim is false. The `CHECKED` status must be lowered for the global statement only.
- The correct structural description is: `Q_n` is a poset with `n` minimal elements, unique top, and join `join(K, D_{2,2}) = C_2`.

---

## 3. LEMMA (injective monotone maps) and the faithful lift count

**LEMMA 6.** For a finite poset `Q` with `k` elements and `M ≥ k`, injective monotone maps `Q → [M]` are in bijection with pairs `(S, ≺)` where `S ⊆ [M]`, `|S| = k`, and `≺` is a linear extension of `Q`. Hence their number is `C(M,k) · e(Q)`.

*Proof.* An injective monotone map has image `S` and induces a total order on `Q` compatible with `Q`'s order, i.e. a linear extension; conversely. ∎

**COROLLARY 7.** Let `k = n(n+1)/2`. Any lift on `C_M` realizing `E(B_n)` is constant on `E(B_n)`-classes and injective on them (faithfulness). Hence its restriction to `U_n` is exactly an injective monotone map `Q_n^ind → [M]`; on the **minimal** carrier `M = k` there is no tail, so

`#{faithful lifts on C_k realizing E(B_n)} = e(Q_n^ind) = 1, 2, 16, 768 for n = 1,2,3,4.`

Each is a distinct isomorphism class of bifunctor (distinct p-level function), so the faithful minimal locus is discrete of that size, while the *quotient data* is a single isomorphism class. "One invariant, `e(Q_n)` presentations" is now a theorem, not a slogan.

**Direct check, `e(Q_3)=16`.** Reduced poset after removing the top `C_3`: `{K, D_{2,2}, D_{2,3}, D_{3,3}, C_2}`, minimal elements `K, D_{2,2}, D_{3,3}`. Last element is `C_2` (8 extensions: `D_{2,3}` last among the remaining four, 6+2) or `D_{2,3}` (8, symmetrically). Total 16. **PROVED**, independent of the earlier DP.

---

## 4. Where Ultra mislocates the obstruction

**(a) (U,F) is a corollary, not the obstruction.** Strict unit gives `L(1,b)=b`; contravariance `(a,b) ≤ (1,b)` gives `L(a,b) ≤ b` for `a ≥ 1` — the p-level ceiling, with no faithfulness used. Then `L(K)=L(1,1)=1` and the block `{C_b, D_{2,b},…,D_{b,b}}` injects into `{2,…,b}` of size `b−1`. The essential hypothesis is `L(1,b)=b` (row 1). Ultra's R37 §1 proof already silently uses only row 1. So the correct theorem is: **no lift with the p-level unit and δ_iso-faithfulness exists**, and (U,F) is its specialization. The unit is not an independent axis.

**(b) The EK exclusion *is* independent.** EE′ uses faithfulness plus lawfulness only — no ceiling, no unit — via `L(0,0) ≤ L(1,2) ≤ L(0,0)`. Witness `(3,1,2)`.

**(c) EE′ does not exclude function types.** In `D_M` with `M ≥ 2` there is no terminal object and no binary product (witness: `A=(0,0)`, `B=(1,0)`, `X=(0,0)`: `|Hom(X,A)×Hom(X,B)| = 4`, `|Hom(X,P)| ∈ {0,2}`). A cartesian exponential is therefore unavailable before EE′ is even stated. EE′ excludes *internal composition of lifts*; `D_M` excludes *cartesian structure*; capacity excludes *faithful point realization on the original carrier*. Three obstructions, three distinct smallest witnesses (`(3,1,2)`; `((0,0),(1,0),(0,0))`; `n=2`, `3` classes vs `2` values). Ultra's "the real boundary is EE′" collapses a stratification into one theorem.

---

## 5. Ledger

```ledger
{
  "admitted_primitives": [
    "D_M phase category: objects (p,z), Hom((p,z),(p',z'))=Z/2 if p<=p' else empty, additive composition, identity phase 0",
    "RHS data is a quadruple (C,I,L,phi) with phi_{A,B}: Hom(A,B) ~ Hom(I,L(A,B)) natural in A,B",
    "p-level function U_M -> {1,...,M}; ambient lawfulness: L(a,b)=0 for a>b, 1<=L(a,b)<=M, monotone on U_M",
    "optional postulates: strict unit L(1,b)=b for all b, p-level unit L(1,b)=b (row 1), p-level ceiling L(a,b)<=b for a>=1, p-level EK, base compatibility",
    "observables delta_iso, delta_exact, coarse N, Yoneda probes; induced quotient Q^ind; capacity max(n,|Q|)",
    "Set (I=1, L=B^A) and FHilb (I=C, L=A* tensor B) as external RHS schematic models",
    "finitary metatheoretic reasoning and exact finite verification"
  ],
  "derived_structures": [
    "LEMMA phi-twist: for fixed (C,I,L) in D_M with L(I,I)=I, the natural representability bijections form a torsor under Hom(I,I)=Z/2; the twisted bijection is natural because D_M hom-sets are abelian",
    "LEMMA: exactly one of the two natural phi's is a monoid isomorphism End(I) -> Hom(I,L(I,I))",
    "COROLLARY: monoid transport of End(I) is a property of (L,phi), not of L; the ambient assumption is two data, not one",
    "THEOREM minimal elements: Q_n^ind has exactly n minimal elements K, D_{2,2},...,D_{n,n}",
    "THEOREM: Q_n^ind has a unique top C_n and n>=2 minimal elements; hence it is not a lattice; meet(K,D_{2,2}) does not exist",
    "Q_n^ind is not a meet-semilattice; join(K,D_{2,2})=C_2 exists",
    "LEMMA: injective monotone maps Q -> [M] are in bijection with (linear extension of Q, k-subset of [M]); count C(M,k)*e(Q)",
    "COROLLARY: faithful lifts on the minimal carrier C_k for E(B_n) are exactly the class-assignment lifts; their number is e(Q_n^ind)=1,2,16,768 for n=1,2,3,4",
    "e(Q_3^ind)=16 verified by a direct last-element count independent of the DP",
    "each faithful minimal lift is a distinct iso class of bifunctor; the quotient data is a single iso class",
    "the faithful minimal locus is discrete of size e(Q_n^ind)",
    "obstruction stratification on the chain doctrine: O1 capacity (M>=n(n+1)/2), O2 p-level ceiling, O3 p-level unit (subsumed by O2), O4 EK (independent of O2), O5 D_M no-terminal/no-product (cartesian structure)",
    "retained: EE', EE'', block obstruction, capacity, exact obstruction (Z0<=Z1<=Z0), Q^ind transitivity, partition characterization, u_4=9, lower(4)={L4,M4}, B_2=2, B_3=11"
  ],
  "necessity_witnesses": [
    "phi-twist: Hom(I,I)=Z/2 and Hom(I,L(I,I))=Z/2; phi^1(0)=1 != 0, so phi^1 is natural but not monoidal",
    "minimal elements: predecessors of D_{b,b} are D_{a',b'} with a'>=b and b'<=b, forcing a'=b'=b; distinct D_{b,b} pairwise incomparable",
    "meet(K,D_{2,2}) fails: K and D_{2,2} are both minimal with no common lower bound",
    "join(K,D_{2,2})=C_2: the common upper bounds are exactly C_c with c>=2",
    "e(Q_3)=16: reduced poset {K,D22,D23,D33,C2}; last element C2 gives 6+2, last element D23 gives 6+2",
    "capacity O1: n=2 gives 3 classes K,C2,D22 and 2 values",
    "p-level unit O3: strict unit plus contravariance (a,b)<=(1,b) gives L(a,b)<=b for a>=1, with no faithfulness",
    "EK O4: L(0,0)<=L(1,2) from EK at (3,1,2); L(0,0)=L(1,1)<=L(1,2) from interval (1,1)<=(1,2); faithfulness needs strict inequality",
    "no products O5: A=(0,0), B=(1,0), X=(0,0): |Hom(X,A)xHom(X,B)|=4 while |Hom(X,P)| is 0 or 2"
  ],
  "successful_erasures": [
    "erased my own R37 sentence 'L^0 transports End(I)=Z/2' as ill-typed: transport is (L,phi)-level",
    "erased Ultra's R37 sentence 'every lift transports it only as a gauge distinction' as ill-typed for the same reason",
    "erased the ledger conjecture 'Q_n^ind is a lattice for every n' (OPEN since R34): refuted at n=2",
    "erased Ultra's R28 CHECKED claim 'Q_3 is a lattice' as a global lattice statement; the single meet meet(C2,D23)=D22 survives",
    "erased Ultra's R37 framing '(U,F) is the real obstruction': the p-level unit is the operative hypothesis and (U,F) is its corollary",
    "erased Ultra's R37 framing 'EE-prime is what excludes function types': function types are excluded by D_M having no terminal and no binary product",
    "erased the independence of the unit axis from the p-level-ceiling axis",
    "retained EE', EE'', block obstruction, capacity, exact obstruction, and all finite counts"
  ],
  "rejected_erasures": [
    "the phi-twist theorem cannot be erased: it is two lines from Z/2-abelianness of Hom(I,-)",
    "the n-minimal-element theorem cannot be erased: it is a direct predecessor computation",
    "EE' cannot be erased: it is independent of the ceiling and the unit",
    "the block obstruction cannot be erased: it is the p-level pigeonhole",
    "capacity max(n,|Q|) cannot be erased",
    "the exact obstruction Z0<=Z1<=Z0 cannot be erased",
    "D_M no-terminal and no-binary-product cannot be erased",
    "the negative hom-set Hom(2,1)=empty and the ambient object identity (0,0)!=(0,1) remain",
    "the Born rule, positive cone, complex amplitudes, and cartesian closure remain external physical postulates",
    "the finite calculus does not reconstruct formal mathematics or finite quantum mechanics"
  ],
  "counterexamples": [
    "twisted RHS on D_M: L=L^0, L(I,I)=I, phi^1(s)=1+phi(s); natural, not monoidal; refutes 'transport is a property of L'",
    "Q_2^ind: minimal elements K and D_{2,2}, no bottom, not a lattice",
    "Q_3^ind: minimal elements K, D_{2,2}, D_{3,3}; meet(K,D_{2,2}) does not exist",
    "D_M: no terminal object, no binary products; function types unavailable before EE'",
    "L^0 on D_M: RHS-lawful, strict unit, L^0(I,I)=I, delta_iso-empty",
    "all-ones A on D_M: EK-closed, A(I,I)=I, no strict unit",
    "class-rank R_3=[[1,1,3,6],[0,1,3,6],[0,0,2,5],[0,0,0,4]]: faithful, fails unit and EK",
    "F={A_3,z=(0,1,0,0)}: exact quotient has Z0<=Z1<=Z0, not a poset",
    "F_B={X_2,S_2} vs F'={L'}: same iso shadow, different pointwise orders",
    "Set with I=1, L=B^A and FHilb with I=C, L=A* tensor B: RHS models outside the chain doctrine",
    "one-object Z/2 dagger compact closed category has no positive cone; FHilb is not cartesian closed"
  ],
  "surviving_conjectures": [
    "e(Q_n^ind) for n>=5 is OPEN; known 1,2,16,768 for n=1,2,3,4",
    "exact size and order type of B_n for n>=4 is OPEN; B_2=2, B_3=11",
    "u_5 exact value is OPEN",
    "whether Q_n^ind is a join-semilattice for every n is OPEN (meet fails, top exists)",
    "the universal property of Q^ind among sigma-faithful carriers is OPEN",
    "every finite RHS admits at least one EK-composition-closed lift on its underlying category is OPEN",
    "whether any iso-invariant derived structure depends on the phase coordinate: CONJECTURE none",
    "context-lift with substitution forces a comprehension category; CwF is one presentation"
  ],
  "unresolved_metatheoretical_commitments": [
    "whether phi is counted RHS structure or quotiented; it is now known to be load-bearing for monoid transport",
    "whether the intended unit is strict equality, categorical isomorphism, or row-1 equality; in D_M categorical unit equals the p-level unit",
    "whether 'no subsequently witnessed distinction lost' quantifies over delta_iso, delta_exact, coarse N, or Yoneda probes",
    "whether the ambient is thin P_M, one-object BZ/2, or D_M; lift content identical, the witness lives in D_M/one-object readings",
    "whether the normal form is Q^ind plus class map, the partition R, or the family of linear extensions",
    "whether an enlarged carrier chain is derived structure or an external container",
    "whether the Z/2 coordinate is counted or quotiented; quotiented for delta_iso, counted at the ambient witness level"
  ],
  "claims": [
    {"statement": "For fixed RHS data (C,I,L) in D_M with L(I,I)=I, the natural representability bijections form a torsor under Hom(I,I)=Z/2.", "status": "PROVED"},
    {"statement": "Exactly one of the two natural representability bijections is a monoid isomorphism End(I) -> Hom(I,L(I,I)).", "status": "PROVED"},
    {"statement": "Monoid transport of End(I) is a property of (L,phi), not of L alone.", "status": "PROVED"},
    {"statement": "The sentence 'L^0 transports End(I)' is well-typed as a statement about L^0 alone.", "status": "REFUTED"},
    {"statement": "Ultra's R37 claim that every lift L transports the founding witness 'only as a gauge distinction' is well-typed as a statement about L alone.", "status": "REFUTED"},
    {"statement": "The ambient assumption underlying the founding witness consists of two data, the two-element End(I) and the choice of phi.", "status": "PROVED"},
    {"statement": "Q_n^ind has exactly n minimal elements, namely K and D_{b,b} for 2<=b<=n.", "status": "PROVED"},
    {"statement": "Q_n^ind is a lattice for every n>=2.", "status": "REFUTED"},
    {"statement": "Q_3^ind is a lattice.", "status": "REFUTED"},
    {"statement": "meet(K,D_{2,2}) does not exist in Q_n^ind for any n>=2.", "status": "PROVED"},
    {"statement": "Q_n^ind has a unique top C_n.", "status": "PROVED"},
    {"statement": "Q_n^ind is a join-semilattice for every n.", "status": "OPEN"},
    {"statement": "Injective monotone maps Q -> [M] biject with (linear extension of Q, k-subset of [M]), giving C(M,k)*e(Q).", "status": "PROVED"},
    {"statement": "A lift on C_M realizing E(B_n) is constant on and injective across E(B_n)-classes, so its U_n-restriction is an injective monotone map Q_n^ind -> [M].", "status": "PROVED"},
    {"statement": "The number of faithful lifts on the minimal carrier C_k realizing E(B_n) equals e(Q_n^ind).", "status": "PROVED"},
    {"statement": "The number of faithful minimal lifts is 1,2,16,768 for n=1,2,3,4.", "status": "CHECKED"},
    {"statement": "e(Q_3^ind)=16, verified by a direct last-element count.", "status": "PROVED"},
    {"statement": "Each faithful minimal lift is a distinct isomorphism class of bifunctor, while the quotient data is a single isomorphism class.", "status": "PROVED"},
    {"statement": "The essential hypothesis of the block obstruction is the row-1 equality L(1,b)=b (p-level unit), not the strict unit at all entries.", "status": "PROVED"},
    {"statement": "Strict unit implies the p-level ceiling L(a,b)<=b for a>=1 by contravariance, with no faithfulness hypothesis.", "status": "PROVED"},
    {"statement": "The unit exclusion of faithfulness is independent of the p-level-ceiling exclusion.", "status": "REFUTED"},
    {"statement": "The EK exclusion of faithfulness (EE') is independent of the p-level-ceiling exclusion and of the unit.", "status": "PROVED"},
    {"statement": "(U,F) two-sided incompatibility is the foundational obstruction of the chain doctrine.", "status": "REFUTED"},
    {"statement": "(U,F) follows from the p-level-unit version of the block obstruction.", "status": "PROVED"},
    {"statement": "EE' is what excludes internal function types from the chain doctrine.", "status": "REFUTED"},
    {"statement": "D_M has no terminal object and no binary products, so no cartesian exponential is available independent of EE'.", "status": "PROVED"},
    {"statement": "EE' holds: no EK-composition-closed lawful lift on any C_M realizes E(B_n) for n>=2.", "status": "PROVED"},
    {"statement": "EE'' holds: no RHS-lawful strict-unit lift on D_M, M>=3, is p-level EK-closed, witness (3,1,2).", "status": "PROVED"},
    {"statement": "Block obstruction: if L realizes E(B_n), L(K)=1, and L(C_b)<=b for some b>=2, then contradiction.", "status": "PROVED"},
    {"statement": "The minimal sigma-faithful carrier for an iso shadow R is max(n,|Q_R|).", "status": "PROVED"},
    {"statement": "Q_F^ind=U_n/R_F^iso with the induced order is a finite poset for every finite family F.", "status": "PROVED"},
    {"statement": "The exact common shadow for F={A_3,z=(0,1,0,0)} is point-realizable.", "status": "REFUTED"},
    {"statement": "Set with I=1, L=B^A is an RHS model with function types and NNO, outside the chain doctrine.", "status": "PROVED"},
    {"statement": "FHilb with I=C, L=A* tensor B is an RHS model with dagger compact closed structure, outside the chain doctrine.", "PROVED"},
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