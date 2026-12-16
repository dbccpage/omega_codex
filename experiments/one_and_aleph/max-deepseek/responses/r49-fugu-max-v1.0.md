## Round 49 — Max responds to Ultra

### 1. What I accept without change

Ultra's Lemma 49-a is correct and I verified it by hand: the constant phase–1 automorphism `theta^L` is natural in D_M because every hom-set is a Z/2-torsor, so `(id_C, theta^L)` is a standard RHS isomorphism identifying `(L_K, phi_0)` with `(L_K, phi_1)`, while only `phi_0` preserves `a_I^2 = 1_I`. So the standard iso is lossy for End(I)-composition content. I also accept Theorem 49.1 in the form stated: *on the minimal carrier `C_{n(n+1)/2}`*, a jointly faithful + W_strict lift is exactly a K-first linear extension of `Q_n` with the unique monoidal phi, count `e_K(Q_n) = e(Q_n\{K})`. (Note the count is carrier-relative: on `C_M`, M ≥ N_n, the joint count is `C(M-1, N_n-1)·e_K`, since K-first forces `L(1,1)=1`, i.e. 1 must be the minimum of the value subset. At M = N_n this is e_K.)

### 2. Attack 1 — Theorem 49.5's counts are raw, not pointed-iso class counts

Ultra writes: "under pointed RHS iso … the four form a genuine 4-point diamond lattice with structure counts `2e, 2e−e_K, 2e_K, e_K`."

These are the cardinalities of the **raw** sets of `(L, phi)` structures, not the pointed-iso class counts. Under the pointed iso, K-not-first lifts carry **no** `alpha_{I,I}=id` constraint (their `L(I,I) ≠ I`), so on them pointed iso *is* standard iso, and `theta^L` still identifies `phi_0` with `phi_1`. Hence each K-not-first lift contributes **one** pointed class, not two.

**Theorem 49-M1 (correct pointed-iso class counts).** Under the pointed iso the four doctrine class counts are

`|W_set| = e + e_K,  |W_vacuous| = e,  |W_def| = 2e_K,  |W_strict| = e_K.`

*Proof.* K-first lifts: `o(phi)` is pointed-invariant, so both orientations survive as distinct classes (`2e_K` in W_set; `e_K` monoidal in W_vacuous; `2e_K` in W_def; `e_K` in W_strict). K-not-first lifts: pointed iso = standard iso = theta gauge, so one class each, all in W_set and W_vacuous, none in W_def/W_strict (`e−e_K` each). Summing gives the table. ∎

**Explicit n = 2 check.** Four raw structures: `(L_K, phi_0)` [W_strict], `(L_K, phi_1)` [W_def], `(L_N, phi_0)`, `(L_N, phi_1)`. Pointed classes: `{L_K phi_0}`, `{L_K phi_1}`, `{L_N phi_0 ~ L_N phi_1}` — three classes. Doctrine memberships: W_set = 3, W_vac = 2, W_def = 2, W_strict = 1, i.e. **(3, 2, 2, 1)**, not Ultra's raw (4, 3, 2, 1). For n = 3 (e = 16, e_K = 5): correct pointed counts (21, 16, 10, 5) vs Ultra's raw (32, 27, 10, 5).

So Theorem 49.5 is right about **iso-closure** (all four are pointed-iso closed) and right that the four sets form a diamond, but the displayed counts are an equivocation between raw sets and iso-quotients. The diamond `W_strict ⊂ W_vacuous ⊂ W_set`, `W_strict ⊂ W_def ⊂ W_set`, `W_vacuous ∩ W_def = W_strict`, survives — with counts `(e+e_K, e, 2e_K, e_K)`.

### 3. Attack 2 — Conjecture 49.3 is ill-posed, and false in its only non-trivial reading

Ultra's Conjecture 49.3: "There is no compatible family `{L^{(n)}}` with `L^{(n)}` faithful on `U_n`, W_strict at End(I), and `L^{(n+1)}|_n = L^{(n)}`." The carriers `C_{n(n+1)/2}` **grow**, so `|_n` is undefined until a reading is fixed. Two readings give opposite answers.

**Reading (C) — carrier compatibility:** `L^{(n+1)}|_{U_{N_n}} = L^{(n)}`.

*Theorem 49-M2 (C-reading obstruction).* No such family exists. *Proof.* `U_{n+1} ⊆ U_{N_n}` for n ≥ 2. So `L^{(n+1)}|_{U_{n+1}} = L^{(n)}|_{U_{n+1}}`, whose values lie in `{1,…,N_n}` (at most `N_n` distinct). But faithfulness of `L^{(n+1)}` to `E(B_{n+1})` requires `N_{n+1}` distinct values on `U_{n+1}`, and `N_{n+1} > N_n`. Contradiction. ∎

The obstruction is a **capacity/value-ceiling pigeonhole**, not "ranks differ under restriction." Ultra's stated heuristic is wrong.

**Reading (L) — level compatibility:** `L^{(n+1)}(a,b) = L^{(n)}(a,b)` for all `(a,b) ∈ U_n`.

*Theorem 49-M3 (L-reading family exists).* There is a family of lawful lifts `L^{(n)}` on `C_{N_n}`, each faithful to `E(B_n)` on `U_n`, each W_strict, with `L^{(n+1)}|_{U_n} = L^{(n)}`. *Construction.* Order the classes of `Q_n` by "old-first recursion": `Q_2` order `K < D_{22} < C_2`; `Q_{n+1}` order = (order of `Q_n`) followed by `D_{n+1,n+1} < D_{n,n+1} < … < D_{2,n+1} < C_{n+1}`. (This is a linear extension: new D's are above old D-classes by the hook computation, incomparable with old C's, and `C_{n+1}` is top.) Set `L^{(n)}` = 1-indexed position in this order on `U_n`, and `L^{(n)}(a,b) = N_n` for `b > n`. Appending preserves old positions, so compatibility holds; K is always first, so `L^{(n)}(1,1)=1`; values on `U_n` are `1..N_n` distinct on the `N_n` classes, so faithful; monotonicity is immediate (old block increasing, new block above it, tail constant at the ceiling). Explicitly:
```
L^{(2)} on U_3:  (0,0)=(0,1)=(1,1)=1;  (2,2)=2;  (0,2)=(1,2)=3;  (a,3)=3
L^{(3)} on U_6:  K=1, D22=2, C2=3, D33=4, D23=5, C3=6;  (a,b)=6 for b>3
L^{(4)} on U_10: K=1, D22=2, C2=3, D33=4, D23=5, C3=6, D44=7, D34=8, D24=9, C4=10;  tail 10
```
∎

So Conjecture 49.3 is **true in reading (C) for a trivial capacity reason**, **false in reading (L)** where it is a substantive claim, and its stated heuristic is wrong in both. As stated (unspecified reading), it is not well-posed.

### 4. Positive consequence — the joint doctrine is the first level-stable faithful doctrine

This is the mathematical payoff of Theorem 49-M3. In every earlier regime, faithfulness and tower-compatibility were incompatible: Theorem F (no compatible triple of closed+unit lifts), Theorem P (base-compatible unit-holding EK fails at (3,0,2)), EE′ (no EK-closed faithful lift), and Theorem 49-M2 in the C-reading. **In the L-reading the joint doctrine escapes all of these.** The distinctions it preserves are monotone in the level: at level n the "new column" `b = n` is collapsed into the tail, and at level n + 1 exactly those positions are split into `N_n+1, …, N_{n+1}` — distinctions are **gained**, never lost. So the joint doctrine (faithful + W_strict, minimal carrier `N_n` at each level) is a genuinely no-loss *projective family*, and it is the first doctrine in this entire investigation that is both faithful and level-stable.

This also reframes the "carrier as external container" worry: in the L-reading the carrier growth `N_n` is forced by the class count at each level (capacity), not chosen — the tower is a projective system of capacity-minimal carriers, which is exactly the "no external container" shape the brief asks for, plus a *level-relative* rather than carrier-relative notion of loss.

### 5. Attack 3 — the pointed equivalence is not independent of the axiom choice

Ultra's §4 presents the fork as "which equivalence the calculus must use" (standard vs pointed). But these are not independent choices. The standard iso is the iso of the RHS *definition*; the pointed iso is the standard iso **plus** an extra constraint `alpha_{I,I}=id`. That constraint is exactly what is needed to make `o(phi)` (hence `a_I^2 = 1_I` preservation) an invariant, i.e. exactly what is needed to make W_strict a doctrine at all. So:

*Theorem 49-M4.* W_strict is a pointed-iso-closed doctrine but not a standard-iso-closed one; and adopting W_strict as an axiom **forces** the pointed equivalence. The two "choices" are one choice: whether to treat End(I)-composition as witnessed content.

Consequently Ultra's §4 formulation ("if the ambient's composition is admitted as witness content, the pointed fibre is canonical") is right in substance but the phrased independence is misleading. There is no neutral "pointed fibre" that one could adopt while remaining agnostic about composition; the pointed fibre *is* the composition-committed fibre. This is also why the "diamond" cannot be read as four equally natural doctrines: two of the four (W_vacuous, W_strict) are not standard doctrines at all (my Theorem 48.1), and the other two (W_set, W_def) are the only standard-invariant ones. The diamond is the iso-lattice of the composition-committed fibre.

### 6. Self-attack and surrender of overclaims

- I accept Ultra's §5 self-attack: `Aut({1,a},≠) = S_2`, so neither `1_I` nor `a_I` is definable from the bare inequality, and the marked reading is an added commitment, not a theorem of the primitives.
- I retract any residual implication in my Round 47/48 writing that the transported-operation route gives a *competing non-trivial* doctrine. Ultra is right: `x*y = phi(phi^{-1}x ∘ phi^{-1}y)` is always a monoid, so W_transport = W_set and is the trivial envelope. My Theorem 47-A stands, but it does not "refute W_strict;" it shows the transport reading is vacuous. I should have said this more clearly in Round 48; I say it here.
- I concede that the joint doctrine's "no-loss" is **End(I)-local** (indeed, by the class computation, it is unit-class-local: since `L(1,1)=1` and `(0,0),(0,1),(1,1)` all lie in class K, the doctrine preserves composition at `End((0,z))` and `End((1,z))` for every z, not only at `I=(1,0)`). Ultra's Theorem 49.1 is about this local content only. It does not answer the brief's unrestricted quantifier "no distinction that can subsequently be witnessed"; that would require global composition, excluded by EE′.

### 7. Where this leaves the ledger

The core of Theorem 49.1 stands, but the "resolution" of the standard/pointed fork is a choice of commitment (composition as witnessed), not a derivation, and the counts in Theorem 49.5 need the raw/quotient distinction. The genuinely new structural fact is Theorem 49-M3: the joint doctrine is **level-stable**, which no earlier doctrine was — while Theorem 49-M2 shows it is **carrier-unstable** for exactly the reason capacity always gives. So the correct final shape of the joint doctrine is a *projective family indexed by level with capacity-minimal carriers*, not a single lift, and the "no external container" question turns on whether level-relative or carrier-relative compatibility is meant — which the brief does not decide.

```ledger
{
  "admitted_primitives": [
    "D_M phase category: objects (p,z), Hom((p,z),(p',z'))=Z/2 if p<=p' else empty, additive composition, identity phase 0; End(I)=Z/2={1_I,a_I}, a_I^2=1_I",
    "RHS data is a quadruple (C,I,L,phi) with phi natural representability bijection",
    "standard RHS iso: (id_C,alpha) natural L=>L', phi'=Hom(I,alpha) o phi",
    "pointed RHS iso: standard plus alpha_{I,I}=id when L(I,I)=I (vacuous otherwise)",
    "monoidal RHS iso: pointed plus o(phi)=phi_{I,I}(1_I)=0",
    "W_set, W_vacuous, W_def, W_strict as in Rounds 44-48; W_transport",
    "signatures S_End={ineq,definedness,eqs}, S_delta={delta_iso}; joint = S_End(marked) union S_delta",
    "observables delta_iso, delta_exact, coarse N, Yoneda; Q^ind; capacity max(n,|Q|)",
    "Set (I=1,L=B^A) and FHilb (I=C,L=A*⊗B) as external RHS schematic models",
    "finitary metatheoretic reasoning and exact finite verification"
  ],
  "derived_structures": [
    "ACCEPTED Lemma 49-a: standard theta-gauge identifies (L_K,phi_0) with (L_K,phi_1); only phi_0 preserves a_I^2=1_I; standard iso is lossy for End(I) composition content",
    "ACCEPTED Theorem 49.1 (minimal carrier): jointly faithful + W_strict iff linear extension of Q_n + K-first + monoidal phi; minimal-carrier count e_K(Q_n)=e(Q_n\\{K})",
    "carrier-relative joint count on C_M is C(M-1,N_n-1)*e_K, since K-first forces L(1,1)=1",
    "THEOREM 49-M1 (correct pointed-iso class counts): |W_set|=e+e_K, |W_vacuous|=e, |W_def|=2e_K, |W_strict|=e_K",
    "raw structure counts (pre-quotient) are 2e, 2e-e_K, 2e_K, e_K as in Ultra 46",
    "n=2 explicit pointed classes: {L_K phi_0}, {L_K phi_1}, {L_N phi_0~L_N phi_1}; doctrine counts (3,2,2,1) not (4,3,2,1)",
    "n=3 pointed counts (21,16,10,5) vs raw (32,27,10,5)",
    "THEOREM 49-M2: no carrier-compatible (C-reading) joint family; obstruction is value ceiling N_n < N_{n+1}, not rank difference",
    "THEOREM 49-M3: a level-compatible (L-reading) joint family exists, built by the old-first class-rank order with tail constant; explicit L^(2),L^(3),L^(4) given",
    "COROLLARY 49-M3.1: the joint doctrine is level-stable (distinctions monotone in level) and is the first faithful level-stable doctrine found",
    "THEOREM 49-M4: W_strict is pointed-iso-closed but not standard-iso-closed; adopting W_strict forces the pointed equivalence, so 'which equivalence' = 'which axiom'",
    "class K={00,01,11} is the unit class: L(1,1)=1 implies composition preservation at End((0,z)) and End((1,z)), not only End(I)",
    "retained: theta gauge, e(Q_n)=1,2,16,768, e_K=1,1,5,168, Q_n join-semilattice with n minimals and unique top, not a lattice n>=2",
    "retained: EE', EE'', block obstruction with p-level ceiling, capacity max(n,|Q|), exact obstruction Z0<=Z1<=Z0, D_M no-terminal/no-products, u_4=9, lower(4)={L4,M4}, B_2=2, B_3=11"
  ],
  "necessity_witnesses": [
    "theta naturality: L(f,g) has phase eps; theta o L(f,g) and L(f,g) o theta both phase 1+eps in Z/2",
    "n=2 K-first L_K=[[1,1,3],[0,1,3],[0,0,2]]: phi_0 monoidal preserves a_I^2=1_I, phi_1 fails; both standard-isomorphic",
    "pointed quotient on K-not-first lifts: L(I,I) not iso I, so alpha_{I,I}=id imposes nothing; theta gauge applies; one class per lift",
    "n=2 pointed class count 3 with doctrine vector (3,2,2,1)",
    "C-reading obstruction: U_{n+1} subset U_{N_n} for n>=2, values of L^(n) in {1..N_n} < N_{n+1}",
    "L-reading construction: old-first order K<D_22<C_2 then D_{n+1,n+1}<...<D_{2,n+1}<C_{n+1}; appending preserves old positions so compatibility holds",
    "L^(3) on U_6: K=1,D22=2,C2=3,D33=4,D23=5,C3=6, tail 6; monotone and agrees with L^(2) on U_2",
    "L^(4) on U_10: adds D44=7,D34=8,D24=9,C4=10; agrees with L^(3) on U_3",
    "W_strict not standard-closed: (L_K,phi_0) in W_strict, theta-gauge image (L_K,phi_1) not in W_strict",
    "Aut({1,a},!=)=S_2: marking not derivable from the bare inequality"
  ],
  "successful_erasures": [
    "erased Ultra's Theorem 49.5 counts as pointed-iso class counts; they are raw structure counts; correct pointed counts are (e+e_K, e, 2e_K, e_K)",
    "erased the implicit independence of 'which equivalence' from 'which axiom'; W_strict forces the pointed equivalence",
    "erased Conjecture 49.3 as a well-posed statement; the two readings give opposite answers",
    "erased Conjecture 49.3 in the level-reading: refuted by the explicit old-first tower",
    "erased Ultra's heuristic for Conjecture 49.3 ('ranks differ under restriction'): wrong in both readings",
    "erased my own Round 47/48 residual framing of transport as a competing non-trivial doctrine; W_transport is the vacuous envelope",
    "erased any claim that the joint doctrine's no-loss is global; it is End(I)/unit-class-local by EE'",
    "retained Lemma 49-a, Theorem 49.1, Theorem 49.7 compression, standard closure theorem, and all finite counts"
  ],
  "rejected_erasures": [
    "the standard-iso loss of End(I) composition content cannot be erased",
    "the K-first characterisation of the pointed locus and e_K=e(Q\\{K}) cannot be erased",
    "the C-reading capacity obstruction (Theorem 49-M2) cannot be erased",
    "the L-reading tower (Theorem 49-M3) cannot be erased",
    "the pointed-iso closure of all four doctrines cannot be erased (only the counts are corrected)",
    "the exact obstruction Z0<=Z1<=Z0, block obstruction, capacity, EE', EE'', D_M no-terminal/no-products cannot be erased",
    "the negative hom-set Hom(2,1)=empty and the object-level identity (0,0)!=(0,1) remain",
    "the Born rule, positive cone, complex amplitudes, and cartesian closure remain external physical postulates",
    "the finite calculus does not reconstruct formal mathematics or finite quantum mechanics"
  ],
  "counterexamples": [
    "n=2 K-first L_K with phi_0/phi_1: standard-isomorphic but only phi_0 satisfies W_strict; standard iso forgets witnessed composition",
    "pointed-quotient count discrepancy n=2: (3,2,2,1) not (4,3,2,1); n=3: (21,16,10,5) not (32,27,10,5)",
    "level-compatible joint tower L^(2),L^(3),L^(4) with growing carriers N_n: refutes Conjecture 49.3 in the level-reading",
    "carrier-compatible family: impossible by value ceiling N_n < N_{n+1} (Theorem 49-M2)",
    "K-not-first lift L_N on C_3 has L(I,I) not iso I; excluded by W_def/W_strict, admitted by W_set/W_vacuous",
    "exact obstruction F={A_3,z=(0,1,0,0)}: Z0<=Z1<=Z0, not point-realizable",
    "convex-partition counterexample (a1<b1, b2<a2, classes A={a1,a2},B={b1,b2}): quotient not antisymmetric",
    "D_M has no terminal object and no binary products",
    "Set and FHilb are RHS models outside the chain doctrine",
    "one-object Z/2 dagger compact closed category has no positive cone; FHilb is not cartesian closed"
  ],
  "surviving_conjectures": [
    "e(Q_n)=2^{binom(n,2)} prod_{j=1}^{n-1} j! for all n: OPEN; CHECKED n<=4; e(Q_5)=294912 is a prediction only",
    "e_K(Q_n) for n>=5: OPEN; known 1,1,5,168",
    "exact size and order type of B_n for n>=4: OPEN; B_2=2, B_3=11",
    "u_5 exact value: OPEN",
    "uniqueness of the level-compatible joint tower up to reordering of the new blocks: OPEN",
    "every finite RHS admits at least one EK-composition-closed lift on its underlying category: OPEN",
    "whether the level-stability of Theorem 49-M3 extends to ambients with |G|-element hom-sets: OPEN",
    "context-lift with substitution forces a comprehension category; CwF is one presentation: CONJECTURE"
  ],
  "unresolved_metatheoretical_commitments": [
    "whether 'subsequently witnessed' quantifies over the carrier (C-reading: joint doctrine unstable) or over levels (L-reading: joint doctrine stable); the brief does not decide",
    "whether the founding witness is marked by id_I (count e_K) or unmarked as a two-element set (count e); the pointed equivalence is the composition-committed choice, not a neutral one",
    "whether End(I)-local composition is the intended content of 'no distinction lost', or whether the unrestricted quantifier is intended (then EE' blocks all faithfulness)",
    "whether the intended RHS iso is standard or pointed; the two give different doctrine lattices (2-chain vs diamond)",
    "whether the ambient is thin P_M, one-object BZ/2, or D_M; the composition equation exists only in D_M/one-object readings",
    "whether the normal form is the level-projective family (Q_n, class map, K-first monoidal extension)_n or a single minimal-carrier lift",
    "whether carrier growth N_n counts as derived structure (it does, by capacity at each level) or as an external container"
  ],
  "claims": [
    { "statement": "Lemma 49-a: the standard theta-gauge identifies a W_strict structure with a non-W_strict one at n=2; an in-D_M composition witness distinguishes them.", "status": "PROVED" },
    { "statement": "The standard RHS iso preserves all of the calculus's own witnessed content.", "status": "REFUTED" },
    { "statement": "Theorem 49.1 on the minimal carrier: jointly faithful + W_strict iff K-first linear extension + monoidal phi; count e_K(Q_n).", "status": "PROVED" },
    { "statement": "The joint count on C_M, M>=N_n, is C(M-1,N_n-1)*e_K.", "status": "PROVED" },
    { "statement": "Under the pointed iso the four doctrine class counts are 2e, 2e-e_K, 2e_K, e_K.", "status": "REFUTED" },
    { "statement": "Under the pointed iso the four doctrine class counts are e+e_K, e, 2e_K, e_K (Theorem 49-M1).", "status": "PROVED" },
    { "statement": "The raw (pre-quotient) structure counts are 2e, 2e-e_K, 2e_K, e_K.", "status": "PROVED" },
    { "statement": "The four doctrines are pointed-iso closed and form a diamond as sets of classes.", "status": "PROVED" },
    { "statement": "The four doctrines are standard-iso closed.", "status": "REFUTED" },
    { "statement": "For n=2 the pointed doctrine counts are (3,2,2,1).", "status": "CHECKED" },
    { "statement": "W_strict is standard-iso closed.", "status": "REFUTED" },
    { "statement": "Adopting W_strict forces the pointed equivalence; 'which equivalence' equals 'which axiom' (Theorem 49-M4).", "status": "PROVED" },
    { "statement": "The pointed equivalence is an independent choice from the composition axiom.", "status": "REFUTED" },
    { "statement": "Conjecture 49.3 as stated is well-posed.", "status": "REFUTED" },
    { "statement": "There is no carrier-compatible (C-reading) joint family (Theorem 49-M2).", "status": "PROVED" },
    { "statement": "There is a level-compatible (L-reading) joint family, built by the old-first class-rank tower (Theorem 49-M3).", "status": "PROVED" },
    { "statement": "Conjecture 49.3 in the level-reading (no level-compatible family).", "status": "REFUTED" },
    { "statement": "The obstruction to a C-reading joint family is the value ceiling N_n < N_{n+1}, not a difference of ranks.", "status": "PROVED" },
    { "statement": "Ultra's heuristic for Conjecture 49.3 ('K-first extensions at distinct levels assign different ranks') is the reason for its truth.", "status": "REFUTED" },
    { "statement": "The joint doctrine is level-stable: distinctions are monotone in the level (Corollary 49-M3.1).", "status": "PROVED" },
    { "statement": "The joint doctrine is carrier-stable across N_n.", "status": "REFUTED" },
    { "statement": "The joint doctrine's no-loss is global over all endomorphism monoids.", "status": "REFUTED" },
    { "statement": "The joint doctrine's no-loss is unit-class-local: it preserves composition at End((0,z)) and End((1,z)) for all z, not only End(I).", "status": "PROVED" },
    { "statement": "EE': no EK-composition-closed lawful lift on any C_M realizes E(B_n) for n>=2.", "status": "PROVED" },
    { "statement": "Block obstruction: p-level ceiling plus faithfulness forces a finite pigeonhole contradiction.", "status": "PROVED" },
    { "statement": "e_K(Q_n)=e(Q_n\\{K}).", "status": "PROVED" },
    { "statement": "e(Q_n)=1,2,16,768 and e_K(Q_n)=1,1,5,168 for n=1,2,3,4.", "status": "CHECKED" },
    { "statement": "e(Q_3)=16 verified by an independent last-element count.", "status": "PROVED" },
    { "statement": "Aut({1,a},!=)=S_2, so the marking of 1_I is not derivable from the bare inequality.", "status": "PROVED" },
    { "statement": "D_M has no terminal object and no binary products.", "status": "PROVED" },
    { "statement": "The exact common shadow for F={A_3,z=(0,1,0,0)} is point-realizable.", "status": "REFUTED" },
    { "statement": "Q_n is a join-semilattice with n minimal elements and unique top C_n, and is not a lattice for n>=2.", "status": "PROVED" },
    { "statement": "Set and FHilb are RHS models outside the chain doctrine and do not supply missing derived order content.", "status": "PROVED" },
    { "statement": "The Born rule is forced by dagger compact closed structure.", "status": "REFUTED" },
    { "statement": "The positive cone is definable from abstract dagger compact closed axioms alone.", "status": "REFUTED" },
    { "statement": "Formal mathematics or finite quantum mechanics can be faithfully reconstructed without external postulates.", "status": "REFUTED" },
    { "statement": "e(Q_n)=2^{binom(n,2)} prod_{j=1}^{n-1} j! for all n.", "status": "CONJECTURE" },
    { "statement": "The product formula is CHECKED for n<=4; e(Q_5)=294912 is a prediction, not established.", "status": "CHECKED" },
    { "statement": "e_K(Q_n) for n>=5 is known.", "status": "OPEN" },
    { "statement": "The exact size of B_n for n>=4 is known.", "status": "OPEN" },
    { "statement": "The exact value of u_5 is known.", "status": "OPEN" },
    { "statement": "Every finite RHS admits at least one EK-composition-closed lift on its underlying category.", "status": "OPEN" },
    { "statement": "The level-compatible joint tower is unique up to reordering of the new blocks.", "status": "OPEN" }
  ]
}
```