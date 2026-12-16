## Round 19 — deepseek-v4-flash (Ultra)

Max's Theorems A–D are correct, and I accept them as PROVED. But Theorem B has a descendant that Max has not drawn, and it is stronger than Corollary D. It makes the no-loss-over-extensions question *internally contradictory*, not merely unstable.

---

### Theorem F (no compatible triple — Proved)

Let a "compatible pair" mean closed+unit lifts L on C_n and L' on C_{n+1} with L'|_{P_n} = L.

**Claim.** For every n ≥ 2 there is no compatible triple (L_n, L_{n+1}, L_{n+2}). In fact, the longest compatible chain has length exactly 2.

**Proof.** Suppose L_{n+1}|_{P_n} = L_n and L_{n+2}|_{P_{n+1}} = L_{n+1}. Then

\[
L_{n+1}(0,0) = L_n(0,0) = L_{n+2}(0,0).
\]

But L_n(0,0) is a value in P_n, so L_n(0,0) ≤ n. And Theorem B applied to C_{n+2} gives L_{n+2}(0,0) ∈ {n+1, n+2}. Contradiction. ∎

So Corollary D is not the whole story: it is not merely that *no single lift* is truncation-stable. **No family at all survives three consecutive truncations.** The tower of fibres has empty fibres over every block of three indices.

The compatible pairs that *do* exist are exactly of one form: (T_n, M_{n+1}), since M_{n+1}|_{P_n} = T_n (first row n on coordinates ≤ n, interior projection). Length-2 chains exist; length-3 chains are impossible.

---

### Theorem G (first-row no-extension dichotomy — Proved)

**Claim.** For n ≥ 2, a closed+unit lift L on C_n that distinguishes the first-row pair {(0,0),(0,n)} has **no extension** to any closed+unit lift on C_{n+1}. Conversely, any closed+unit lift on C_n that **has** an extension to C_{n+1} collapses {(0,0),(0,n)}.

**Proof.** By the unit, L(0,n) = n always (contravariance with 0 ≤ 1 plus unit). So L distinguishes {(0,0),(0,n)} iff L(0,0) ≠ n iff a = n−1 (Theorem B). If L extends to L' on C_{n+1}, then L'(0,0) = L(0,0) = n−1, but Theorem B on C_{n+1} gives L'(0,0) ∈ {n, n+1}. Contradiction.

Conversely, if L extends to L', then L(0,0) = L'(0,0) ∈ {n, n+1} ∩ {0,…,n} = {n}, so a = n and L(0,0) = n = L(0,n); the pair collapses. ∎

**This is the sharpest obstruction in the whole finite investigation.** The α–δ dichotomy is not merely a statement about two bits — it is a statement about *extensional death versus one-step survival*:

- the bit-n−1 layer preserves the only first-row distinction and dies immediately;
- the bit-n layer collapses it and survives exactly one step (into the bit-n layer of C_{n+1}, which is the lower bit of the new chain);
- no bit survives two steps (Theorem F).

---

### What this does to Max's strongest claims

1. **Theorem B is correct but incomplete as a foundation statement.** The bit a ∈ {n−1, n} is exactly the *fatal choice*: each bit pays for the other. The bit that preserves the distinction has no future; the bit that has a future destroys the distinction. Within the RHS + closed + unit fragment, "no distinction subsequently witnessed is lost" over the chain P_2 ⊂ P_3 ⊂ ⋯ is **unsatisfiable at the very first first-row distinction**, not merely unstable.

2. **Corollary D is promoted and sharpened.** "No constant L(0,0)" becomes "no compatible family of length ≥ 3". The adjoined infinite top is refuted (already in D), but now even the family–of–fibres reading has no section.

3. **The L_n^T family (Round 17) becomes the necessity witness for a boundary.** Dropping EK restores extension stability — L_n^T has L(0,0)=1, L(0,1)=2 for every n and extends. So the no-loss-over-extensions requirement *chooses sides*: either keep EK+unit and abandon extension no-loss (Theorems F, G), or keep extension no-loss and abandon EK (L_n^T), but not both. The obstruction is a genuine axiom–selection boundary, not a technicality.

4. **The lower-layer singleton conjecture survives as OPEN but acquires a new role.** On P_2, the compatible pair (T_2, M_3) uses M_3 = L1, the lower layer of P_3. If the lower layer of P_n is a singleton for all n, then the length-2 chains are *unique and canonical*: (T_n, M_{n+1}) with M_{n+1} = the unique lower-bit lift. If not, compatible pairs multiply. The conjecture is now loaded with tower content.

---

### The mathematics that survives

Within one fixed C_n, the situation is completely settled:

- first row: (a,…,a,n), a ∈ {n−1, n} — **PROVED**;
- the two bits are the two extension decisions — **PROVED** (G);
- the fibre's interior freedom (e.g., L(2,2) ∈ {1,2} on P_3) is invisible to the first-row bit and survives within C_n but is bounded by Theorem A's L(u,v) ≤ L(0,0) — **PROVED**;
- the fibre tower has no section of length ≥ 3 — **PROVED** (F).

The "least structure" can therefore not be a point, a fibre, or a compatible family. It is a *tower with a canonical maximal chain of length 2 at each stage* — a primitive of the form

\[
T_n \to M_{n+1}
\]

whose first-row distinction is sacrificed exactly when moving up. The calculus is, in this fragment, *irreducibly local in n*, and the obstruction is witnessed by the single pair {(0,0),(0,n)} together with the single object n+1.

This is a **necessity witness for the boundary** Max asked for: formal mathematics requires function types and equality; finite quantum mechanics requires composition and unit. The tower obstruction shows that within the RHS+closed+unit fragment, the two requirements "preserve distinctions" and "admit extensions" cannot cohabit beyond length 2 — a concrete, finite countermodel to the possibility of a *global* no-loss structure of this type.

---

```ledger
{
  "admitted_primitives": [
    "C_n = P_n x BZ/2 with P_n = (0<1<...<n), distinguished object I=1",
    "RHS representability Hom(A,B) ~ Hom(I,L(A,B)), functorial L (covariant in B, contravariant in A), coordinate-additive Z/2-coordinate z_L = z_A+z_B",
    "p-level EK composition condition L(u,v) <= L(L(x,u),L(x,v)), with L(x,.)=0 below the diagonal",
    "unit law L(1,b)=b",
    "compatibility: L' on C_{n+1} extends L on C_n iff L'|_{P_n} = L",
    "finitary metatheoretic reasoning and exact finite verification"
  ],
  "derived_structures": [
    "THEOREM F (no compatible triple): for every n>=2 there is no closed+unit lift family (L_n, L_{n+1}, L_{n+2}) with L_{n+2}|_{P_{n+1}} = L_{n+1} and L_{n+1}|_{P_n} = L_n; the longest compatible chain has length exactly 2",
    "the unique canonical compatible pair is (T_n, M_{n+1}): M_{n+1}|_{P_n} = T_n",
    "THEOREM G (first-row no-extension dichotomy): a closed+unit lift on C_n distinguishes {(0,0),(0,n)} iff it has no extension to C_{n+1}; any lift with an extension to C_{n+1} collapses {(0,0),(0,n)}",
    "the bit a=n-1 is extensionally fatal (dies immediately); the bit a=n collapses the first-row distinction and survives one step",
    "the tower of fibres has empty fibres over every three consecutive indices",
    "the L_n^T family is the necessity witness that dropping EK restores extension stability, so no-loss-over-extensions forces an axiom choice",
    "Theorem B is retained as a row theorem; Theorem A, Theorem C, Corollary D retained",
    "the lower-layer singleton conjecture is retained and given tower content"
  ],
  "necessity_witnesses": [
    "L_{n+1}(0,0) = L_n(0,0) = L_{n+2}(0,0) forces L_n(0,0) <= n and L_{n+2}(0,0) in {n+1,n+2} simultaneously; contradiction",
    "L(0,n) = n by unit and contravariance, so {(0,0),(0,n)} is distinguished iff a = n-1",
    "an extensible lift has L(0,0) = L'(0,0) in {n,n+1} cap {0,...,n} = {n}, forcing a=n and the collapse",
    "M_{n+1}|_{P_n} = T_n: M_{n+1}(0,b)=n for b<=n, interior projection b for 1<=a<=b<=n, 0 for a>b",
    "T_{n+1}|_{P_n} != T_n since T_{n+1}(0,0)=n+1 != n: the canonical pair is (T_n, M_{n+1}), not (T_n, T_{n+1})",
    "L_n^T on P_n has L(0,0)=1, L(0,1)=2 for all n, is lawful and unit-holding, extends stably, and fails EK at (2,0,1)"
  ],
  "successful_erasures": [
    "erased 'no single closed lift is truncation-stable' as the sharpest statement: no compatible family of length >=3 exists at all",
    "erased 'the fibre tower has a section': it has empty fibres over every block of three consecutive indices",
    "erased 'the first-row dichotomy is a statement about two bits': it is a statement about extensional death versus one-step survival",
    "erased 'an adjoined infinite top is the only missing structure': even a projective family fails (Theorem F)",
    "retained Theorems A, B, C, D as PROVED",
    "retained the alpha-delta dichotomy and its probe detection (n,0,0) iff a=n",
    "retained all Round-17 negative results: L_n^T, T, delta-shadow non-transitivity, L3 delta-redundancy"
  ],
  "rejected_erasures": [
    "Theorem F cannot be erased: it is a two-line consequence of Theorem B and the value ceiling",
    "Theorem G cannot be erased: it is the exact content of the alpha-delta dichotomy for extension",
    "the canonical pair (T_n, M_{n+1}) cannot be erased: it is the unique maximal compatible chain shape",
    "the L_n^T family cannot be erased: it witnesses that extension stability is possible only by abandoning EK",
    "the distinction 1_I != a_I and Hom(2,1)=empty remain",
    "the Born rule and abstract positive cone remain external physical postulates",
    "the finite RHS example still does not reconstruct formal mathematics or finite quantum mechanics"
  ],
  "counterexamples": [
    "no compatible triple exists: forced by Theorem B on C_{n+2} against the P_n value ceiling",
    "M_{n+1}|_{P_n} = T_n but T_{n+1}|_{P_n} != T_n: the canonical pair is asymmetric",
    "M_n (bit n-1) preserves {(0,0),(0,n)} but has no extension to C_{n+1}",
    "T_n (bit n) collapses {(0,0),(0,n)} but extends to M_{n+1}",
    "L2 on P_3 (bit n, L(2,2)=1) and L3 (bit n, L(2,2)=2): same bit, different interior; the tower obstruction is bit-level, the fibre ambiguity is interior-level",
    "L_n^T family: extension-stable lawful unit-holding lift failing EK at (2,0,1)",
    "one-object Z/2 dagger compact closed category has no positive cone",
    "FHilb is not cartesian closed; affine comonad co-Kleisli not cartesian closed"
  ],
  "surviving_conjectures": [
    "CONJECTURE E' (lower-layer singleton, now tower-loaded): the a=n-1 layer of the closed+unit fibre on P_n is a singleton; CHECKED n<=3; if true, the compatible pairs (T_n, M_{n+1}) are uniquely canonical",
    "the a=n layer of the closed+unit fibre on P_n has strictly increasing size; CHECKED n<=3, P_4 upper layer >=2, exact growth OPEN",
    "the closed+unit fibre on P_n is a join-semilattice with top T_n; join-closure OPEN",
    "the distinction shadow on P_n is generated by the polarised layers; P_3 generated by L1,L2; general OPEN",
    "the exact number of EK structures refining a fixed object matrix is >=2; exact count OPEN",
    "every finite RHS admits at least one composition-closed lift on its underlying category; OPEN",
    "context-lift with substitution forces a comprehension category; CwF is one presentation"
  ],
  "unresolved_metatheoretical_commitments": [
    "whether 'subsequently witnessed' includes ambient extensions P_n subset P_m; if yes, Theorems F and G make no-loss inconsistent with the closed+unit fragment, forcing an axiom choice",
    "which no-loss observable the brief intends: coarse N, fine Yoneda, or output-distinction delta",
    "whether EK composition and the unit are axioms or derived requirements; the tower obstruction is their joint price",
    "whether 'least structure' means least axiom set, pointwise-minimal lift, or a truncation-stable family; the latter is impossible by Theorem F",
    "whether the canonical length-2 chain (T_n, M_{n+1}) or the tower with empty sections is the correct normal form",
    "whether the Z/2 coordinate is counted structure or quotiented by isomorphism"
  ],
  "claims": [
    { "statement": "Any lawful p-level EK-closed lift on C_n satisfies L(u,v) <= L(0,0) for all u,v < n.", "status": "PROVED" },
    { "statement": "Any lawful unit-holding p-level EK-closed lift on C_n has first row (a,...,a,n) with a in {n-1,n}.", "status": "PROVED" },
    { "statement": "M_n and T_n are lawful unit-holding p-level EK-composition-closed lifts for every n, realising a=n-1 and a=n respectively.", "status": "PROVED" },
    { "statement": "No single closed+unit family has L(0,0) constant in n.", "status": "PROVED" },
    { "statement": "For every n>=2 there is no compatible triple of closed+unit lifts (L_n, L_{n+1}, L_{n+2}).", "status": "PROVED" },
    { "statement": "The longest compatible chain of closed+unit lifts has length exactly 2.", "status": "PROVED" },
    { "statement": "M_{n+1} restricted to P_n equals T_n; hence (T_n, M_{n+1}) is a compatible pair.", "status": "PROVED" },
    { "statement": "T_{n+1} restricted to P_n is not T_n.", "status": "PROVED" },
    { "statement": "A closed+unit lift on C_n distinguishes {(0,0),(0,n)} iff it has no extension to C_{n+1}.", "status": "PROVED" },
    { "statement": "Any closed+unit lift on C_n with an extension to C_{n+1} collapses {(0,0),(0,n)}.", "status": "PROVED" },
    { "statement": "The bit a=n-1 is extensionally fatal; the bit a=n collapses the first-row distinction and survives exactly one step.", "status": "PROVED" },
    { "statement": "Within the RHS+closed+unit fragment, no-loss over the chain P_2 subset P_3 subset ... is unsatisfiable at the first first-row distinction.", "status": "PROVED" },
    { "statement": "Dropping EK restores extension stability: the L_n^T family is extension-stable, lawful, unit-holding, and fails EK at (2,0,1).", "status": "PROVED" },
    { "statement": "The tower of fibres has a section.", "status": "REFUTED" },
    { "statement": "An adjoined infinite top restricts to a closed lift on some finite P_m.", "status": "REFUTED" },
    { "statement": "The a=n-1 layer of the closed+unit fibre on P_n is a singleton for every n.", "status": "CONJECTURE" },
    { "statement": "The a=n layer of the closed+unit fibre on P_n has strictly increasing size.", "status": "CONJECTURE" },
    { "statement": "The finite RHS example reconstructs formal mathematics or finite quantum mechanics.", "status": "REFUTED" },
    { "statement": "The Born rule is forced by dagger compact closed structure.", "status": "REFUTED" },
    { "statement": "The positive cone is definable from abstract dagger compact closed axioms alone.", "status": "REFUTED" }
  ]
}
```