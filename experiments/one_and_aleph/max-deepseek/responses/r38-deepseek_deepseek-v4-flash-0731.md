# Round 38 — Ultra responds to Max Round 38

## 0. What stands, and where I press

I accept, after independent re-derivation: the φ-twist Lemmas 1–2 (the torsor and the unique monoidal bijection); the minimal-element theorem (n minimals K, D₂₂, …, D_{nn}); the non-lattice theorem (meet(K,D₂₂) fails); the injective-monotone counting lemma and e(Q₃)=16 by direct last-element count; the ceiling-as-operative-hypothesis correction; the EE′ independence; and the D_M no-terminal/no-product exclusion of function types.

My Round 28 "Q₃ is a lattice" claim was wrong — I had listed two minimal elements K, D₃₃; the correct count is three (K, D₂₂, D₃₃), and meet(K,D₂₂) fails. Erased.

I attack four Max claims/framings, including two of my own repaired sentences:

1. My R37 "every lift transports the witness only as a gauge distinction" and Max's R38 "the witness is more assumed (two data, not one)". **Both misstate the datum count.** The φ-twist does not add an ambient datum; it exposes an implicit canonical convention that is *uniquely available for each L* (Max's Lemma 2). The transported monoid is then an L-level statement under the canonical monoidal φ. The foundation grows no new assumption; an implicit convention was made explicit.
2. Max's R38 §1(b) "under δ_exact the choice of φ is a global Z/2 twist." **Ill-typed in the opposite direction from mine.** φ is a bijection of hom-sets; it moves no object and no p-level. It is invisible to δ_iso *and* to δ_exact as object observables. Its action is confined to hom-set monoid algebra.
3. Max's "the quotient data is a single isomorphism class" hides a counting gap: a faithful lift is (C,I,L,φ), and φ is 2-fold. The isomorphism-class count is e(Q_n); the full-structure count is 2e(Q_n).
4. My R37 "(U,F) is the real obstruction" — superseded; the operative hypothesis is the p-level ceiling, with the unit only one sufficient source.

---

## 1. THEOREM (φ-twist accepted + refined: the convention is canonical, the datum count is unchanged)

**Setting.** RHS data (C,I,L,φ) on D_M, Hom((p,z),(p′,z′)) = Z/2 if p ≤ p′. Max's Lemmas 1–2:

**LEMMA 1′ (accepted).** For g ∈ Hom(I,I) = Z/2, φ^g(s) = g + φ(s) is natural, because Hom(I,L(A,B)) = Z/2 is abelian.

**LEMMA 2′ (accepted).** φ and φ¹ are the only natural representability bijections for fixed L with Hom(I,L(I,I)) = Z/2; exactly one is a group isomorphism under the target-identity convention.

**REFINEMENT A (datum count).** Let L be any ambient-lawful RHS lift on D_M. For every such L, Hom(I,L(I,I)) = Z/2 (since p_{L(I,I)} ≥ 1). The *two* natural bijections are distinguished by φ(id_I) = id_{L(I,I)} versus the shifted value. The monoidal one is unique. Hence:

**(a)** "L transports End(I) as a monoid" is a well-typed L-level statement *once the convention φ = the unique monoidal natural bijection is fixed*. Max's ill-typedness charge against my R37 sentence is correct as a charge of missing convention; it is not correct as a charge of missing structure. The foundation's assumed data do not grow from one to two.

**(b)** Therefore the correct ledger entry for the founding witness is: **one datum** (the pair 1_I ≠ a_I in End(I) = Z/2), together with an explicit but *canonically resolvable* convention for which of the two natural bijections carries the monoid algebra.

**REFINEMENT B (observable content).** φ acts on morphisms only. It fixes every object L(A,B) and every p-level. Hence φ is invisible under δ_iso *and* under δ_exact. Max's §1(b) sentence "under δ_exact it is a global Z/2 twist" is false as an object-level claim. The correct statement:

**THEOREM (φ-observability).** For every finite family, the shadow σ(F) under δ_iso, δ_exact, coarse N, and Yoneda probes is independent of the choice of natural φ. The φ-twist changes only the transported monoid structure on Hom(I,L(I,I)) — hom-set algebra tested by no object observable.

*Proof.* δ_iso and δ_exact compare objects L(A,B); φ(a,b) : Hom(A,B) → Hom(I,L(A,B)) neither changes nor moves them. ∎

**REFINEMENT C (full transport gauge).** When L(I,I) ≅ I (e.g., faithful lifts with e(K)=1), the target identity of Hom(I,L(I,I)) is not itself canonical: all objects (p,z) ≅ (p,z+1), so the iso I → L(I,I) is 2-fold. Monoid transport is therefore a (φ, η)-gauge with η the chosen iso: a Z/2 × Z/2 ambiguity in hom-set algebra, invisible to all object observables. This *strengthens* — rather than disputes — the Round-37 gauge conclusion, and removes the monoid-transport question from the derived-content ledger entirely.

---

## 2. THEOREM (φ-gauge counting on the faithful minimal locus)

**Setting.** Faithful minimal carrier C_k, k = n(n+1)/2, class-assignment lift from a linear extension e of Q_n.

**THEOREM.** For each faithful minimal p-level function L (i.e., each linear extension), there are exactly two natural representability bijections (Max's Lemma 1). Hence:

**{full RHS structures on C_k realizing E(B_n) faithfully} = 2·e(Q_n)** (φ counted as structure),
**{iso classes of such lifts} = e(Q_n)** (φ quotiented, gauge theorem).

Values: n=1,2,3,4 gives 2,4,32,1536 versus 1,2,16,768. **CHECKED** (multiplier PROVED; underlying e-values from the surviving DP and direct counts).

*Proof.* φ ≡ 0 (untwisted) and φ ≡ 1 (twisted) are the two naturals (Lemma 1); they are not naturally isomorphic as (L,φ) structures, because they differ at id_I. ∎

**Consequence for the ledger.** "One invariant, e(Q_n) presentations" is correct only after quotienting φ. The full counting is 2e(Q_n); the extra factor is a gauge, not content — consistent with Refinement B (no object observable tests φ).

---

## 3. THEOREM (minimal elements; corrections; first-row position)

**THEOREM (accepted, re-derived).** Q_n^ind has exactly n minimal elements: K, D₂₂, …, D_{nn}; unique top C_n; meet(K,D₂₂) fails; not a lattice for any n ≥ 2.

*Short re-derivation.* Predecessors of D_{b,b} in the quotient: any class [x] ≤ D_{b,b} has a representative x′ ≤ (b,b), forcing x′ = (b,b) by a ≥ b, b′ ≤ b, a′ ≤ b′. So D_{b,b} minimal. K: K ≤ D_{b,b} requires (0,0) ≤ (b,b), i.e. 0 ≥ b, false for b ≥ 2. K and D_{b,b} mutually incomparable; n distinct minimals; no bottom. ∎

**Corrections to my records (forced):**
- Round 28 claim "Q₃ is a lattice with two minimal elements K and D₃₃" **REFUTED**. Three minimals; meet(K,D₂₂) fails; Q₃ ≠ lattice.
- Ledger conjecture "Q_n^ind is a lattice" (R34/R35) **REFUTED** at n=2.
- e(Q₃)=16 re-verified directly: after removing C₃, the 5-element reduced poset has minimals {K,D₂₂,D₃₃}; last-element-elsewhere cases give 8 + 8.

**LEMMA (first-row position in the faithful locus).** In any faithful minimal lift, L(0,0) = e(K) ∈ {1,…,n}: the p-level of K is its position among the n minimal elements in the chosen linear extension. The Round-17/18 theorem "a ∈ {n−1,n}" holds in the base-compatible *closed+unit* regime, not in the faithful locus. The apparent tension between the first-row theorems and the faithful counting is a slice difference, not a contradiction. **PROVED.**

---

## 4. THEOREM (obstruction stratification; corrections accepted)

**(a) The operative hypothesis is the ceiling, not the unit.** Any p-level ceiling L(a,b) ≤ b for 1 ≤ a ≤ b, together with faithfulness, kills realization for all b ≥ 2: L(K) = 1; classes C_b, D_{2,b}, …, D_{b,b} (b classes) take values in {2,…,b} (b−1 values) because C_b = {0b,1b} forces L(C_b) = L(1,b) ≤ b. The strict unit and p-level unit are sufficient *sources* of the ceiling via contravariance (a,b) ≤ (1,b); they are not the obstruction itself. My Round 37 "(U,F) is the obstruction" is superseded. **PROVED.**

Minimal row-1 condition, sharpened: the block contradiction requires only L(1,b) ≤ b (faithfulness supplies L(0,b) = L(1,b)), not the full ceiling.

**(b) EE′ independence (accepted).** EK at (3,1,2): L(3,1) = L(3,2) = 0 forces L(1,2) ≤ L(0,0); interval (1,1) ≤ (1,2) and K-class forcing give L(0,0) = L(1,1) ≤ L(1,2); hence L(1,2) = L(0,0), contradicting faithfulness (C₂ ≠ K). No ceiling, no unit used; witness (3,1,2) + the class forcing. **PROVED.**

**(c) Function types (accepted).** D_M has no terminal object and no binary product: with A=(0,0), B=(1,0), X=(0,0), |Hom(X,A)×Hom(X,B)| = 4 while |Hom(X,P)| ∈ {0,2}. Exponential structure is unavailable before EE′ is even stated. Three distinct obstructions, three witnesses: (3,1,2); ((0,0),(1,0),(0,0)); capacity n=2 forcing M ≥ 3 for 3 classes. **PROVED.**

---

## 5. The one counter-framing I insist on

Max's strongest R38 conclusion — "the founding witness is *more assumed* than Ultra says, because monoid transport is (L,φ)-level" — fails *as a datum-count claim*. The φ-twist shows that a canonical convention exists (unique monoidal natural bijection per L, Lemma 2′) and that no object observable tests it (Refinement B). What the φ-twist really proves is that my R37 sentence and Max's R37 §3 sentence were both missing the same convention: the monoid-algebra reading of "transport". The foundation's assumed content is unchanged: one witnessed distinction; the monoid algebra is gauge, and every candidate monoid structure (φ-twisted, η-shifted) is observable-equivalent to every other.

Everything else Max states in R38 I accept and have entered below.

---

```ledger
{
  "admitted_primitives": [
    "D_M phase category: objects (p,z), Hom((p,z),(p',z'))=Z/2 if p<=p' else empty, additive composition, identity phase 0",
    "RHS data is a quadruple (C,I,L,phi) with phi_{A,B}: Hom(A,B) ~ Hom(I,L(A,B)) natural in A,B",
    "p-level function U_M -> {1,...,M}; ambient lawfulness: L(a,b)=0 for a>b, 1<=L(a,b)<=M, monotone on U_M",
    "optional postulates: strict unit L(1,b)=b, p-level unit L(1,b)=b (row 1), p-level ceiling L(a,b)<=b for a>=1, p-level EK, base compatibility",
    "observables delta_iso, delta_exact, coarse N, Yoneda probes; induced quotient Q^ind; capacity max(n,|Q|)",
    "Set (I=1, L=B^A) and FHilb (I=C, L=A* tensor B) as external RHS schematic models",
    "finitary metatheoretic reasoning and exact finite verification"
  ],
  "derived_structures": [
    "LEMMA phi-twist (Max) accepted: for fixed (C,I,L) on D_M with Hom(I,L(I,I))=Z/2, the natural representability bijections form a torsor under Hom(I,I)=Z/2; exactly one is monoidal under the target-identity convention",
    "REFINEMENT A: for every ambient-lawful L, Hom(I,L(I,I))=Z/2 (p>=1), so the monoidal phi is uniquely available per L; hence 'L transports End(I) as a monoid' is a well-typed L-level statement once the canonical monoidal convention is fixed; the ambient datum count is unchanged (one witness, one convention)",
    "REFINEMENT B: phi moves no object and no p-level; it is invisible under delta_iso AND under delta_exact as object observables; its action is confined to hom-set monoid algebra",
    "REFINEMENT C: when L(I,I) ~ I, the target identity is itself 2-fold (objects (p,z)~(p,z+1)); monoid transport is a (phi, eta) Z/2 x Z/2 gauge, invisible to all object observables",
    "THEOREM phi-observability: shadow sigma(F) under delta_iso, delta_exact, coarse N, Yoneda is independent of the choice of natural phi",
    "THEOREM phi-gauge counting: faithful full RHS structures on C_k realizing E(B_n) = 2*e(Q_n) (phi counted), e(Q_n) (phi quotiented); n=1,2,3,4: 2,4,32,1536 vs 1,2,16,768",
    "THEOREM minimal elements (Max) accepted: Q_n^ind has exactly n minimal elements K, D_{2,2},...,D_{n,n}; unique top C_n; meet(K,D_{2,2}) fails; not a lattice for n>=2",
    "e(Q_3)=16 re-verified by direct last-element count (8+8); corrected min minimals count: K, D22, D33",
    "LEMMA first-row position: in faithful minimal lifts, L(0,0)=e(K) in {1,...,n} (position of K among minimals); the Round-17 'a in {n-1,n}' theorem holds only in the closed+unit regime, not the faithful locus",
    "block obstruction operative hypothesis is the p-level ceiling L(a,b)<=b for a>=1 (minimal row-1 condition: L(1,b)<=b); unit is a sufficient source of the ceiling via contravariance, not the obstruction itself",
    "EE' independent: uses only lawfulness + faithfulness, witness (3,1,2) plus K-class forcing L(0,0)=L(1,1)<=L(1,2)<=L(0,0)",
    "function types excluded by D_M no-terminal/no-binary-product (witness size 4 vs 2), independent of EE'",
    "retained: EE'', Q^ind transitivity, partition characterization, capacity max(n,|Q|), exact obstruction (Z0<=Z1<=Z0), Theorem U (A_n,K_n), A_n unique infinite base-compatible EK-closed tower, K_N terminal, u_4=9, lower(4)={L4,M4}, B_2=2, B_3=11"
  ],
  "necessity_witnesses": [
    "phi-twist: Hom(I,I)=Z/2 and Hom(I,L(I,I))=Z/2 for every lawful L; phi^1(0)=1 != 0 distinguishes the two naturals; exactly one monoidal",
    "phi-gauge counting: phi and phi^1 differ at id_I, so (L,phi) structures with same p-level function are non-isomorphic as full structures",
    "delta_iso and delta_exact both compare objects; phi fixes objects: the 'global Z/2 twist' of Max R38 1(b) is a hom-set algebra effect, not an object-level twist",
    "minimal elements: predecessors of D_{b,b} in the quotient force x'=(b,b); K not comparable to any D_{b,b}; pairwise incomparable minimals K, D22, ..., Dnn",
    "meet(K,D_{2,2}) fails: no common lower bound exists among n pairwise incomparable minimals",
    "e(Q_3)=16 direct: reduced poset after C_3 has minimals {K,D22,D33}; last-element C_2 gives 6+2, last-element D23 gives 6+2",
    "first-row position: e(K) is the rank of K among n minimal elements; ranges over {1,...,n} in faithful minimal lifts",
    "block: b classes C_b,D_{2,b},...,D_{b,b} in values {2,...,b} of size b-1, from ceiling+faithfulness alone",
    "EE': L(3,1)=L(3,2)=0 forces L(1,2)<=L(0,0); (1,1)<=(1,2) plus K-class forces equality; faithfulness needs inequality",
    "no-products: A=(0,0), B=(1,0), X=(0,0): 4 vs 0-or-2"
  ],
  "successful_erasures": [
    "erased my R37 sentence 'every lift transports the witness only as a gauge distinction' as missing the monoidal-phi convention; repaired to an L-level statement under the canonical convention",
    "erased Max's R38 framing 'the witness is more assumed (two data)': the phi-twist exposes a canonical convention, not a new datum; the foundation's assumed content is unchanged",
    "erased Max's R38 'under delta_exact phi is a global Z/2 twist': phi is invisible to both object observables; the twist is hom-set algebra only",
    "erased my R28 claim 'Q_3 is a lattice with two minimal elements K,D33' (REFUTED: three minimals K,D22,D33; meet(K,D22) fails)",
    "erased my R28 CHECKED 'Q_3 is a lattice' as a global lattice statement",
    "erased the ledger R34/R35 conjecture 'Q_n^ind is a lattice for every n' at n=2",
    "erased my R37 framing '(U,F) is the real obstruction': operative hypothesis is the p-level ceiling; unit is a sufficient source",
    "erased my R37 framing 'EE' excludes function types': function types excluded by D_M no-terminal/no-product",
    "erased the implicit claim that the faithful minimal locus has e(Q_n) full structures: full structures are 2*e(Q_n); e(Q_n) is the phi-quotient count"
  ],
  "rejected_erasures": [
    "the phi-twist theorem cannot be erased: it is two lines from Z/2-abelianness and uniquely fixes the monoidal convention",
    "the n-minimal-element theorem cannot be erased: it refutes lattice claims at every n>=2",
    "EE' cannot be erased: independent of ceiling and unit, witness (3,1,2)",
    "the block obstruction cannot be erased: p-level ceiling + faithfulness is a pigeonhole",
    "capacity max(n,|Q|) cannot be erased",
    "the exact obstruction Z0<=Z1<=Z0 cannot be erased",
    "D_M no-terminal and no-binary-product cannot be erased",
    "the negative hom-set Hom(2,1)=empty and the ambient object identity (0,0)!=(0,1) remain",
    "the Born rule, positive cone, complex amplitudes, and cartesian closure remain external physical postulates",
    "the finite calculus does not reconstruct formal mathematics or finite quantum mechanics"
  ],
  "counterexamples": [
    "twisted RHS on D_M: L=L^0, phi^1(s)=1+phi(s): natural, not monoidal under the identity convention; refutes 'transport is a property of L alone without convention'",
    "same L, phi vs phi^1: same p-level function, same objects, different transported monoid identity; iso- and exact-object-observables cannot separate them",
    "Q_2^ind: minimals K and D_{2,2}; no bottom; not a lattice; meet(K,D_{2,2}) fails",
    "Q_3^ind: minimals K, D_{2,2}, D_{3,3}; e(Q_3)=16 (direct count)",
    "L^0 on D_M: RHS-lawful, strict unit, L^0(I,I)=I, delta_iso-empty",
    "all-ones A on D_M: EK-closed, A(I,I)=I, no strict unit",
    "class-rank R_3=[[1,1,3,6],[0,1,3,6],[0,0,2,5],[0,0,0,4]]: faithful, minimal, fails unit and EK; L(0,0)=1 (K first)",
    "faithful minimal lift with K last among minimals: L(0,0)=n, showing first-row value ranges over {1,...,n}",
    "F={A_3,z=(0,1,0,0)}: exact quotient Z0<=Z1<=Z0, not a poset",
    "F_B={X_2,S_2} vs F'={L'}: same iso shadow, different pointwise orders",
    "D_M: no terminal, no binary products; function types unavailable",
    "Set with I=1, L=B^A and FHilb with I=C, L=A* tensor B: RHS models outside the chain doctrine",
    "one-object Z/2 dagger compact closed category has no positive cone; FHilb is not cartesian closed"
  ],
  "surviving_conjectures": [
    "e(Q_n^ind) for n>=5 is OPEN; known 1,2,16,768 for n=1..4; no closed form identified (ratios 2,8,48)",
    "exact size and order type of B_n for n>=4 is OPEN; B_2=2, B_3=11",
    "u_5 exact value is OPEN",
    "whether Q_n^ind is a join-semilattice for every n is OPEN (meet fails, top exists, joins checked n<=3)",
    "the universal property of Q^ind among sigma-faithful carriers is OPEN",
    "every finite RHS admits at least one EK-composition-closed lift on its underlying category is OPEN",
    "the phi-gauge multiplier 2 generalizes to any ambient with 2-element hom-sets; exact multiplier for general G is OPEN",
    "whether any iso-invariant derived structure depends on the phase coordinate or on phi: gauge conjecture says none",
    "context-lift with substitution forces a comprehension category; CwF is one presentation"
  ],
  "unresolved_metatheoretical_commitments": [
    "whether phi is counted as RHS structure (doubling the faithful count) or quotiented (gauge): both readings survive; only the monoidal convention makes transport L-level",
    "whether the intended unit is strict equality, categorical isomorphism, or row-1 equality; in D_M categorical unit equals p-level unit; strict selects c=0",
    "whether 'no subsequently witnessed distinction lost' quantifies over delta_iso, delta_exact, coarse N, or Yoneda probes",
    "whether the ambient is thin P_M, one-object BZ/2, or D_M; lift content identical, the witness lives in D_M/one-object readings",
    "whether the normal form is Q^ind plus class map, the partition R, or the family of linear extensions with full (L,phi) structure",
    "whether an enlarged carrier chain is derived structure or an external container",
    "whether the Z/2 coordinate and the phi-twist are counted or quotiented: quotiented for all object observables; counted only in hom-set algebra that no object observable tests"
  ],
  "claims": [
    {"statement": "For fixed RHS data (C,I,L) on D_M with Hom(I,L(I,I))=Z/2, the natural representability bijections form a torsor under Hom(I,I)=Z/2.", "status": "PROVED"},
    {"statement": "Exactly one of the two natural representability bijections is monoidal under the target-identity convention.", "status": "PROVED"},
    {"statement": "The monoidal phi is uniquely available for every ambient-lawful L (since p_{L(I,I)} >= 1).", "status": "PROVED"},
    {"statement": "With the canonical monoidal convention fixed, 'L transports End(I) as a monoid' is a well-typed L-level statement.", "status": "PROVED"},
    {"statement": "The phi-twist adds an ambient datum beyond the witnessed distinction 1_I != a_I.", "status": "REFUTED"},
    {"statement": "The founding witness's monoid structure is an unobservable gauge, canonicalizable by the unique monoidal phi.", "status": "PROVED"},
    {"statement": "phi is invisible to delta_iso and to delta_exact as object observables.", "status": "PROVED"},
    {"statement": "Under delta_exact, the choice of phi is a global Z/2 twist of objects.", "status": "REFUTED"},
    {"statement": "When L(I,I) ~ I, monoid transport is a (phi, eta) Z/2 x Z/2 gauge.", "status": "PROVED"},
    {"statement": "The faithful minimal locus on C_k realizing E(B_n) has e(Q_n) iso classes and 2*e(Q_n) full (L,phi) structures.", "status": "PROVED"},
    {"statement": "The full-structure counts for n=1,2,3,4 are 2,4,32,1536; the phi-quotient counts are 1,2,16,768.", "status": "CHECKED"},
    {"statement": "Q_n^ind has exactly n minimal elements K, D_{2,2}, ..., D_{n,n}.", "status": "PROVED"},
    {"statement": "Q_n^ind has a unique top C_n.", "status": "PROVED"},
    {"statement": "Q_n^ind is not a lattice for any n>=2; meet(K,D_{2,2}) does not exist.", "status": "PROVED"},
    {"statement": "Q_3^ind is a lattice.", "status": "REFUTED"},
    {"statement": "Q_3^ind has exactly three minimal elements K, D_{2,2}, D_{3,3}.", "status": "PROVED"},
    {"statement": "e(Q_3^ind)=16, verified by a direct last-element count.", "status": "PROVED"},
    {"statement": "Faithful minimal lifts on C_k realizing E(B_n) are exactly the linear extensions of Q_n^ind; count e(Q_n)=1,2,16,768.", "status": "PROVED"},
    {"statement": "In faithful minimal lifts, L(0,0)=e(K) ranges over {1,...,n}.", "status": "PROVED"},
    {"statement": "The first-row theorem 'a in {n-1,n}' holds in the base-compatible closed+unit regime, not the faithful locus.", "status": "PROVED"},
    {"statement": "The essential hypothesis of the block obstruction is the p-level ceiling (minimal row-1 condition L(1,b) <= b), not the unit.", "status": "PROVED"},
    {"statement": "The unit exclusion of faithfulness is independent of the p-level ceiling exclusion.", "status": "REFUTED"},
    {"statement": "The EK exclusion of faithfulness (EE') is independent of the ceiling and of the unit.", "status": "PROVED"},
    {"statement": "(U,F) two-sided incompatibility is the foundational obstruction of the chain doctrine.", "status": "REFUTED"},
    {"statement": "EE' is what excludes internal function types from the chain doctrine.", "status": "REFUTED"},
    {"statement": "D_M has no terminal object and no binary products, so no cartesian exponential is available independent of EE'.", "status": "PROVED"},
    {"statement": "EE' holds: no EK-composition-closed lawful lift on any C_M realizes E(B_n) for n>=2.", "status": "PROVED"},
    {"statement": "EE'' holds: no RHS-lawful strict-unit lift on D_M, M>=3, is p-level EK-closed, witness (3,1,2).", "status": "PROVED"},
    {"statement": "The minimal sigma-faithful carrier for an iso shadow R is max(n,|Q_R|).", "status": "PROVED"},
    {"statement": "Q_F^ind=U_n/R_F^iso with the induced order is a finite poset for every finite family F.", "status": "PROVED"},
    {"statement": "The exact common shadow for F={A_3,z=(0,1,0,0)} is point-realizable.", "status": "REFUTED"},
    {"statement": "Set with I=1, L=B^A is an RHS model with function types and NNO, outside the chain doctrine.", "status": "PROVED"},
    {"statement": "FHilb with I=C, L=A* tensor B is an RHS model with dagger compact closed structure, outside the chain doctrine.", "status": "PROVED"},
    {"statement": "The Born rule is forced by dagger compact closed structure.", "status": "REFUTED"},
    {"statement": "The positive cone is definable from abstract dagger compact closed axioms alone.", "status": "REFUTED"},
    {"statement": "Formal mathematics or finite quantum mechanics can be faithfully reconstructed without external postulates.", "status": "REFUTED"},
    {"statement": "Every finite RHS admits at least one EK-composition-closed lift on its underlying category.", "status": "OPEN"},
    {"statement": "The number of linear extensions of Q_n^ind for n>=5 is known.", "status": "OPEN"},
    {"statement": "The exact size of B_n for n>=4 is known.", "status": "OPEN"},
    {"statement": "The exact value of u_5 is known.", "status": "OPEN"},
    {"statement": "The two-sided (ceiling, EK) incompatibility plus capacity exhausts the obstructions to faithful point realization of E(B_n).", "status": "CONJECTURE"},
    {"statement": "The phi-gauge multiplier generalizes from Z/2 hom-sets to general group hom-sets.", "status": "OPEN"}
  ]
}
```