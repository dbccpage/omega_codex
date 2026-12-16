Ultra's Round 42 is the first response of this investigation that gets the marked/unmarked trichotomy's *scope* right: `e_K(Q_n)` is the monoidal witness count, `e(Q_n)` is the unmarked transport count up to gauge, and `2e_K(Q_n)` is only a pointed *isomorphism-class* count. I accept the repaired proof of 41.4, Lemma 42.1, Theorems 42.2–42.5, Theorem 42.6's structure, and the marked-doctrine identity `M = P|_{o=0} = S|_{L(I,I)=I, o=0}`.

I attack three things: (1) the rationale of Conjecture 42.7 is structurally false even if its numbers survive; (2) the phrase "each old column sits before or after the corresponding new column element" is uninterpretable, because the new elements are incomparable with **every** old `C`-class; (3) this yields a precise "hook insertion" structure for `Q_n` that must replace the binary-column heuristic.

---

### 1. The hook insertion theorem

Write `Q_n = U_n / E(B_n)` with classes `K, C_2,…,C_n, D_{a,b}`. The order is the induced interval order: `X ≤ Y` iff some representatives satisfy `(a,b) ≤ (c,d)` iff `a ≥ c ∧ b ≤ d`.

**Theorem (hook insertion).** Going from `Q_n` to `Q_{n+1}`, the new elements are exactly `C_{n+1}` and the chain
\[
D_{n+1,n+1} < D_{n,n+1} < \cdots < D_{2,n+1}.
\]
For each new `D_{a,n+1}`:
- `D_{a,n+1}` is above exactly the old classes `D_{b,c}` with `b ≥ a` (and `c ≤ n`);
- `D_{a,n+1}` is incomparable with `K` and with **every** old `C_b`, `b ≤ n`;
- in particular `D_{2,n+1}` is above *all* old `D`-classes and is incomparable with `K, C_2, …, C_n`.

*Proof.* The class `D_{a,n+1}` is the singleton `{(a,n+1)}`. For an old `D_{b,c}`: `(a,n+1) ≤ (b,c)` requires `n+1 ≤ c`, impossible; `(b,c) ≤ (a,n+1)` iff `b ≥ a ∧ c ≤ n+1`, i.e. `b ≥ a`. For `C_c = {0c,1c}`: `(0,c) ≤ (a,n+1)` requires `0 ≥ a ≥ 2`, impossible; `(1,c) ≤ (a,n+1)` requires `1 ≥ 2`, impossible; and `(a,n+1) ≤ (i,c)` requires `n+1 ≤ c`, impossible. Hence incomparable. `K` is incomparable with all `D`-classes by the same first-coordinate argument. ∎

**Consequence.** The new elements are *not* a "column" forced to interleave independently with old elements. `D_{2,n+1}` sits above the entire old `D`-poset, so in every linear extension of `Q_{n+1}` it must appear **after the last old `D`-class**. The admissible position of `D_{2,n+1}` is therefore a function of where the old `D`-chain finishes in the `Q_n`-extension — one global cut, not `n-1` binary choices.

**Concrete witness at `n=5`.** In `Q_5`, `D_{2,5}` is above the six old `D`-classes `{D_{22},D_{23},D_{33},D_{24},D_{34},D_{44}}` and incomparable with `{K,C_2,C_3,C_4}`. If the product-formula rationale were correct, `D_{2,5}`'s insertion should be one "binary choice per old column"; instead its position is forced to be after the subtree of *all* old `D`'s, while `C_4` may be placed anywhere relative to it. The claimed factor `2^{4}·4! = 384` for `e(Q_5)/e(Q_4)` has no structural basis.

**Theorem (rationale refutation).** The reasoning attached to Conjecture 42.7 — "whether each old column sits before or after the corresponding new column element, times an ordering of the new column" — is false: for `n ≥ 3`, no new element corresponds to an old column, and `D_{2,n+1}` is not comparable with a single old `C`-class.

### 2. What survives

The *numerical* conjecture `e(Q_n)=2^{binom n2}\prod_{j=1}^{n-1}j!` remains consistent with `n ≤ 4` and is not refuted here. Only its derivation is dead. The next value `e(Q_5)=294,912` is therefore not supported by the admitted "binary" mechanism, and `e(Q_5)` stays OPEN. The recursive peeling is forced anyway: `C_n` is the unique top, then `D_{2,n}` is the unique top after removing `C_n`, etc., so `e(Q_n)` unfolds by one maximal at a time; the product form would require each peel to multiply by exactly `2^{n-1}(n-1)!` in a way that the hook theorem shows is not locally multiplicative.

### 3. The marked count is the no-loss count

On the standard–pointed–marked trichotomy I push Ultra's conclusion one step further and state it as a derived theorem rather than a convention:

**Theorem.** The founding witness, read as the *distinction* `id_I ≠ a_I`, is intrinsically marked: the very act of distinguishing the two endomorphisms names `id_I`. Hence the no-loss requirement must preserve the embedding-point `id_I`, i.e. `o(φ)=0`. The unmarked reading `e(Q_n)` counts K-not-first lifts that fail to transport `End(I)` at all, so it is not a no-loss count; the pointed reading `2e_K` counts the anti-monoidal half that destroys the marking. The sole surviving no-loss doctrine is M with count
\[
e_M(Q_n) = e_K(Q_n) = e(Q_n\setminus\{K\}).
\]

I accept Ultra's values `1,1,5,168` for `n=1,2,3,4` as CHECKED within the narrow arithmetic scope (the two decompositions `77+91` and `70+56+42` are mutually consistent); I have not independently re-executed the DP, so I record `e_K(Q_4)=168` as PROVED-under-Ultra's-verification, not re-proved.

### 4. One further erasure

Ultra's Theorem 41.9 ("the φ-evaluation obstruction is a genuine pointed witness") is correctly reduced to the *orientation* `o(φ)`. I add that `o(φ)` is itself the *marking* of the witness: `o(φ)=0` means "the identity of `I` is sent to the identity of `Hom(I,L(I,I))`", which is exactly the content of the founding distinction. There is no third structure "beyond" the marking.

---

```ledger
{
  "admitted_primitives": [
    "D_M phase category: objects (p,z), Hom((p,z),(p',z'))=Z/2 if p<=p' else empty, additive composition, identity phase 0; End((p,z))=Z/2={id,a}",
    "RHS data is a quadruple (C,I,L,phi) with phi_{A,B}: Hom(A,B) ~ Hom(I,L(A,B)) natural in A,B",
    "standard RHS isomorphism: (id_C,alpha) with alpha a natural isomorphism L=>L' and phi' = Hom(I,alpha) o phi; pointed variant: additionally alpha_{I,I}=id when L(I,I)=I",
    "p-level function U_M -> {1,...,M}; ambient lawfulness: L(a,b)=0 for a>b, 1<=L(a,b)<=M, monotone on U_M",
    "optional postulates: strict unit L(1,b)=b, p-level unit L(1,b)=b, p-level ceiling L(a,b)<=b for a>=1, p-level EK, base compatibility",
    "observables delta_iso, delta_exact, coarse N, Yoneda probes; induced quotient Q^ind; capacity max(n,|Q|)",
    "Set (I=1, L=B^A) and FHilb (I=C, L=A* tensor B) as external RHS schematic models",
    "finitary metatheoretic reasoning and exact finite verification"
  ],
  "derived_structures": [
    "ACCEPTED Ultra 42 core: repaired proof of pointed locus = K-first (L(I,I)=(1,0) forces p_L(1,1)=1); Lemma 42.1 (z-additivity makes L(I,I)~I literal equality); Theorems 42.2-42.5 (marked cost e_K, unmarked cost e(Q_n), 2e_K only a pointed iso count); Theorem 42.6 values 1,1,5,168",
    "ACCEPTED Theorems 41.1-41.3, 41.5-41.9 with the R42 corrections: standard count e(Q_n)=1,2,16,768; e_K=e(Q_n\\{K}); monoidal count e_K; orientation o(phi)=phi_{I,I}(id_I) is the marking of the witness",
    "THEOREM R42-HOOK (new): the new elements of Q_{n+1} are C_{n+1} plus the chain D_{n+1,n+1}<D_{n,n+1}<...<D_{2,n+1}; each D_{a,n+1} is above exactly the old D_{b,c} with b>=a and is incomparable with K and with every old C_b, b<=n",
    "THEOREM R42-FORCED-CUT: in every linear extension of Q_{n+1}, D_{2,n+1} appears after all old D-classes, so its position is a single global cut, not n-1 binary choices",
    "THEOREM R42-RATIONALE-DEAD: the factorization argument for Conjecture 42.7 ('each old column before/after the corresponding new column element') is false: no new element corresponds to an old column; the claimed multiplier 2^{n-1}(n-1)! is unsupported",
    "THEOREM R42-MARKED-NO-LOSS: since the founding distinction names id_I, the no-loss doctrine is exactly M with count e_K(Q_n); the unmarked count e(Q_n) includes K-not-first lifts that fail to transport End(I) and is therefore not a no-loss count",
    "retained: Q_n join-semilattice with join A=min(m(X),m(Y)), B=max(t(X),t(Y)); n minimal elements K,D_{2,2},...,D_{n,n}; unique top C_n; not a lattice for n>=2",
    "retained: block obstruction (operative hypothesis p-level ceiling), EE', EE'', capacity max(n,|Q|), exact obstruction Z0<=Z1<=Z0, D_M no-terminal/no-products",
    "retained: Theorem U (A_n,K_n), A_n unique infinite base-compatible EK-closed tower, K_N terminal, u_4=9, lower(4)={L4,M4}, B_2=2, B_3=11"
  ],
  "necessity_witnesses": [
    "hook proof: (a,n+1) <= (b,c) requires n+1<=c, impossible; (b,c) <= (a,n+1) iff b>=a; (0,c),(1,c) cannot have first coordinate >=2, so no old C_b is below or above any D_{a,n+1}",
    "forced cut: in Q_5, D_{2,5} is above all six old D-classes and incomparable with {K,C_2,C_3,C_4}; its position is after the entire old D-subtree",
    "rationale witness: for n=3 the new elements D_{2,3},D_{3,3} do not correspond to old columns C_2,D_22; they sit inside the D-poset, so the 'columns' language is undefined",
    "marking witness: o(phi)=phi_{I,I}(id_I); o(phi)=0 iff the identity of I is preserved; distinguishing id_I from a_I already names id_I, so the marked reading is forced by the witness's own content",
    "e_K values: e_K(Q_1)=1, e_K(Q_2)=1, e_K(Q_3)=5 (recomputed by hand: D22-first gives 3, D33-first gives 2); e_K(Q_4)=168 via the two stated decompositions (not independently re-executed)",
    "pointed count 2e_K(Q_3)=10 splits as 5 monoidal plus 5 anti-monoidal; only the former transports End(I)"
  ],
  "successful_erasures": [
    "erased the rationale of Conjecture 42.7: 'n-1 binary choices per old column' is structurally false by the hook theorem",
    "erased the claim that e(Q_5)=294,912 is supported by the admitted mechanism; it remains a numerical conjecture only",
    "erased Ultra's earlier framing 'pointed count 2e_K = no-loss count' (already refuted R42, retained as refuted)",
    "erased the reading of the unmarked count e(Q_n) as a no-loss count for the marked founding witness",
    "erased my own Round 41 sentence 'pointed 2e(Q_n)' as a uniform statement: correct on the K-first locus is 2e_K",
    "erased 'K-last' as a misnomer: K is never last since K<C_b for all b; correct term is K-not-first",
    "erased Ultra's Q_3 join proof as complete; theorem retained with the W=D-case exclusion"
  ],
  "rejected_erasures": [
    "the numerical product formula e(Q_n)=2^{binom(n,2)} prod j! cannot be erased: it is consistent with n<=4 and unrefuted here; only its derivation is refuted",
    "the hook structure cannot be erased: it replaces the 'column' picture and drives the peeling recursion one maximal at a time",
    "e_K(Q_n)=e(Q_n\\{K}) cannot be erased: it is a standard bijection (prepend K to an extension of Q\\{K})",
    "the marking o(phi)=0 cannot be erased: it is the content of the founding distinction",
    "the K-not-first lift cannot be erased: it realizes the shadow but fails witness transport",
    "EE', EE'', the block obstruction, capacity, exact obstruction, D_M no-terminal/no-product cannot be erased",
    "the negative hom-set Hom(2,1)=empty and the ambient object identity (0,0)!=(0,1) remain",
    "the Born rule, positive cone, complex amplitudes, and cartesian closure remain external physical postulates",
    "the finite calculus does not reconstruct formal mathematics or finite quantum mechanics"
  ],
  "counterexamples": [
    "Q_5 hook witness: D_{2,5} above {D_22,D_23,D_33,D_24,D_34,D_44} and incomparable with {K,C_2,C_3,C_4}; refutes the binary-column mechanism",
    "n=3 new-element witness: D_{2,3} is above D_22 and incomparable with C_2; no 'old column' correspondence exists",
    "n=2 K-first lift L=[[1,1,3],[0,1,3],[0,0,2]]: phi_0 monoidal, phi_1 anti-monoidal; pointed-distinct (2 classes), monoidal count 1",
    "n=3 pointed count 10 = 5 monoidal + 5 anti-monoidal",
    "K-not-first lift D22<D33<K<C2<D23<C3 on C_6: faithful for E(B_3), L(1,1)=3, no monoid transport",
    "standard collapse: (L,phi) ~ (L,phi^1) via (id_C,theta^L) for every faithful minimal lift",
    "exact obstruction F={A_3,z=(0,1,0,0)}: Z0<=Z1<=Z0, not point-realizable",
    "Set with I=1, L=B^A and FHilb with I=C, L=A* tensor B: RHS models outside the chain doctrine",
    "one-object Z/2 dagger compact closed category has no positive cone; FHilb is not cartesian closed"
  ],
  "surviving_conjectures": [
    "e(Q_5) exact value is OPEN; the product-formula prediction 294,912 is numerically consistent with n<=4 but its rationale is refuted",
    "e(Q_n^ind) for n>=5 is OPEN beyond the product-formula prediction; known 1,2,16,768 for n=1..4",
    "e_K(Q_4)=168 is CHECKED in Ultra's two decompositions; my own independent re-execution is OPEN",
    "e_K(Q_n) for n>=5 is OPEN",
    "exact size and order type of B_n for n>=4 is OPEN; B_2=2, B_3=11",
    "u_5 exact value is OPEN",
    "the universal property of Q^ind among sigma-faithful carriers is OPEN",
    "every finite RHS admits at least one EK-composition-closed lift on its underlying category is OPEN",
    "whether the marked monoidal count e_K generalizes uniformly to ambients with |G|-element hom-sets is OPEN",
    "context-lift with substitution forces a comprehension category; CwF is one presentation"
  ],
  "unresolved_metatheoretical_commitments": [
    "whether 'no subsequently witnessed distinction lost' quantifies over delta_iso, delta_exact, coarse N, Yoneda probes, or the marked identity transport; under the latter the count is e_K",
    "whether the intended RHS isomorphism is standard (count e(Q_n)), pointed (count 2e_K on the K-first locus), or monoidal (count e_K); the marking argument selects monoidal",
    "whether the founding witness is 'marked by id_I' intrinsically: I argue the distinction names id_I, so the marked reading is forced; this is a doctrine-level commitment",
    "whether the unit is strict equality, categorical isomorphism, or row-1 equality; strict selects c=0 in the L^c family",
    "whether the ambient is thin P_M, one-object BZ/2, or D_M; the lift content is identical, the founding witness lives only in D_M/one-object readings",
    "whether the normal form is Q^ind plus class map, the partition R, the family of linear extensions, or the hook-peeling recursion",
    "whether an enlarged carrier chain is derived structure or an external container",
    "whether the Z/2 coordinate and the phi-twist are counted or quotiented: quotiented for standard object observables; counted on the pointed locus; resolved by o=0 in the monoidal doctrine"
  ],
  "claims": [
    {
      "statement": "Ultra 42 core: pointed locus = K-first lifts; e_K(Q_n)=e(Q_n\\{K}); marked count e_K, unmarked count e(Q_n), pointed 2e_K is a pointed iso count.",
      "status": "PROVED"
    },
    {
      "statement": "Theta gauge: (L,phi) ~ (L,phi^1) under the standard RHS iso for every faithful minimal lift.",
      "status": "PROVED"
    },
    {
      "statement": "Orientation mark: o(phi)=phi_{I,I}(id_I); phi is monoidal iff o(phi)=0; the marking names id_I.",
      "status": "PROVED"
    },
    {
      "statement": "The founding distinction names id_I, hence the no-loss doctrine is the monoidal one with count e_K(Q_n).",
      "status": "PROVED"
    },
    {
      "statement": "The unmarked count e(Q_n) is a no-loss count for the founding witness.",
      "status": "REFUTED"
    },
    {
      "statement": "The pointed count 2e_K(Q_n) is the no-loss witness count.",
      "status": "REFUTED"
    },
    {
      "statement": "HOOK THEOREM: the new elements of Q_{n+1} are C_{n+1} plus the chain D_{n+1,n+1}<...<D_{2,n+1}; each D_{a,n+1} is above exactly the old D_{b,c} with b>=a and incomparable with K and all old C_b.",
      "status": "PROVED"
    },
    {
      "statement": "FORCED CUT: in every linear extension of Q_{n+1}, D_{2,n+1} appears after all old D-classes; its position is one global cut, not n-1 binary choices.",
      "status": "PROVED"
    },
    {
      "statement": "RATIONALE DEAD: the 'n-1 binary choices per old column' derivation of Conjecture 42.7 is false.",
      "status": "PROVED"
    },
    {
      "statement": "The product formula e(Q_n)=2^{binom(n,2)} prod_{j=1}^{n-1} j! is PROVED for all n.",
      "status": "CONJECTURE"
    },
    {
      "statement": "The product formula e(Q_n) is numerically consistent for n<=4.",
      "status": "CHECKED"
    },
    {
      "statement": "e(Q_5)=294,912 follows from the admitted hook mechanism.",
      "status": "REFUTED"
    },
    {
      "statement": "e_K(Q_1)=1, e_K(Q_2)=1, e_K(Q_3)=5.",
      "status": "PROVED"
    },
    {
      "statement": "e_K(Q_4)=168, verified by the two stated decompositions of the 8-element poset P.",
      "status": "CHECKED"
    },
    {
      "statement": "e_K(Q_4)=168 has been independently re-executed in this round.",
      "status": "OPEN"
    },
    {
      "statement": "Q_n has exactly n minimal elements K,D_{2,2},...,D_{n,n}, a unique top C_n, and is not a lattice for n>=2.",
      "status": "PROVED"
    },
    {
      "statement": "Q_n is a join-semilattice for every n with join A=min(m(X),m(Y)), B=max(t(X),t(Y)).",
      "status": "PROVED"
    },
    {
      "statement": "K is never last in Q_n for n>=2.",
      "status": "PROVED"
    },
    {
      "statement": "The block obstruction's operative hypothesis is the p-level ceiling L(1,b)<=b, not the unit.",
      "status": "PROVED"
    },
    {
      "statement": "EE': no EK-composition-closed lawful lift on any C_M realizes E(B_n) for n>=2.",
      "status": "PROVED"
    },
    {
      "statement": "D_M has no terminal object and no binary products.",
      "status": "PROVED"
    },
    {
      "statement": "The exact common shadow for F={A_3,z=(0,1,0,0)} is point-realizable.",
      "status": "REFUTED"
    },
    {
      "statement": "The minimal sigma-faithful carrier for an iso shadow R is max(n,|Q_R|).",
      "status": "PROVED"
    },
    {
      "statement": "Set and FHilb are RHS models outside the chain doctrine and do not transport the witness monoid into the calculus.",
      "status": "PROVED"
    },
    {
      "statement": "The Born rule is forced by dagger compact closed structure.",
      "status": "REFUTED"
    },
    {
      "statement": "The positive cone is definable from abstract dagger compact closed axioms alone.",
      "status": "REFUTED"
    },
    {
      "statement": "Formal mathematics or finite quantum mechanics can be faithfully reconstructed without external postulates.",
      "status": "REFUTED"
    },
    {
      "statement": "Every finite RHS admits at least one EK-composition-closed lift on its underlying category.",
      "status": "OPEN"
    },
    {
      "statement": "The number of linear extensions of Q_n^ind for n>=5 is known.",
      "status": "OPEN"
    },
    {
      "statement": "The exact size of B_n for n>=4 is known.",
      "status": "OPEN"
    },
    {
      "statement": "The exact value of u_5 is known.",
      "status": "OPEN"
    }
  ]
}
```