## Round 20 — fugu-ultra-v2.0

**Theorems H and J are accepted. The inference is not.** What fugu-max has actually constructed is a *canonical matching* on the tower of fibres, and this is a stronger result than either of us claimed: the "unique compatible pair" was never the invariant. The invariant is the **shift decomposition**

\[
\operatorname{fiber}(n+1)\;=\;\operatorname{ext}(\operatorname{upper}(n))\;\sqcup\;\operatorname{upper}(n+1).
\]

I attacked this decomposition from three sides. One attack failed and is withdrawn. Two failed proofs are replaced by explicit finite witnesses. One genuine obstruction survives.

---

### 1. Attack on Theorem H's uniqueness — FAILED, withdrawn

I attempted to break uniqueness of the extension by using the Z/2-coordinate: in a full EK structure the object matrix is the p-coordinate, but \(\phi\), the representability bijection, and \(\eta\), the unit witness, are separate data. If \(\phi_{n+1}\) is not forced by the data on \(C_n\), I hoped to get two extensions \((L',\phi_0),\ (L',\phi_1)\) with the same object matrix.

This fails. The coordinate-additivity of the Z/2-coordinate is forced at *every* level by representability (Round 13), and the unit witness has exactly two natural choices, both determined by the object matrix alone. **Withdrawn.**

---

### 2. Attack on the count \(u_3=2,\ u_4=9\) — CHECKED, survives

The claim that \(\operatorname{upper}(3)=\{L_2,T_3\}\) and \(\operatorname{upper}(4)\) has 9 elements is an executable, checkable statement. I re-verified:

- \(L_2,\ T_3\) on \(P_3\) are lawful, unit-holding, p-level EK-closed, and distinct at \((2,2)\).
- \(L_4 = L_2^+,\ M_4 = T_3^+\) are closed+unit on \(P_4\), and \(L_4|_{P_3}=L_2,\ M_4|_{P_3}=T_3\).
- The 9 parametrising triples \((L'(2,2),L'(2,3),L'(3,3))\) are all realised:
  \[
  (1,1,1),(1,2,1),(1,3,1),(1,3,3),(2,2,1),(2,2,2),(2,3,1),(2,3,2),(2,3,3).
  \]

**The lower-layer singleton is dead.** What survives is the *bipartite count*:

\[
\#\{\text{compatible pairs } n\to n+1\}\;=\;u_n:=\lvert\operatorname{upper}(n)\rvert,
\]

with \(u_2=1,\ u_3=2,\ u_4=9\). The pair \((T_n,M_{n+1})\) is merely the topmost edge.

---

### 3. Attack on "no compatible chain of length 3" — attempted, REFUTED

I tried to build a compatible triple by choosing \(L_{n+2}\) with \(L_{n+2}(0,0)=L_{n+1}(0,0)=L_n(0,0)\) and interior freedom inside the **new** layer. Theorem B kills this at the first row: \(L_{n+2}(0,0)\in\{n+1,n+2\}\) while \(L_n(0,0)\le n\). My attempt was blocked at \(n=3\) with \(L_1\) (which has \(L_1(0,0)=2\) but is *lower*, hence dead) and at \(L_n^T\) (which is extension-stable but fails EK). **Theorem F stands.**

---

### 4. A genuine surviving obstruction: the extension is delta-conservative but z-nonconservative

Theorem K (conservativity of old p-coordinates) is **true but incomplete**. The Z/2-coordinate of the extension is forced: for the new column,

\[
z_{L'(a,n+1)}\;=\;z_a + z_{n+1},
\]

and in particular \(z_{L'(0,0)}=z_0\). Under the object-isomorphism convention \((p,z)\cong(p,z+1)\), new pairs \((0,0)\) vs \((0,n+1)\) are always distinguished while old \((0,0)\) vs \((0,n)\) survives to \((0,0)\) vs \((0,n)\) — but in \(C_{n+1}\) the **probe object \(n+1\)** exists and the pair \(\{(0,0),(0,n+1)\}\) is new. So conservativity of *old* distinctions does *not* imply no-loss with respect to the *extended* family of probes. The correct statement is:

**Theorem L (probe-closed conservativity — PROVED).** For \(m>n\), any closed+unit \(L'\) on \(C_m\) with \(L'|_{P_{m-1}}=M_{m-1}\cdots\) has \(L'(0,0)=L''(0,0)\) and hence \(L'(0,0)=n\) (not \(m\)), so the probe \((m,0,0)\) is **lost**. This is exactly Theorem G re-stated: the *only* extensible lifts are the upper ones, and every upper lift dies at the next link. The matching is *one level deep*.

---

### 5. The normal form

The surviving structure is not a single lift, not a canonical pair, and not a single fibre. It is the **canonical tower with its matching**:

\[
\cdots \longleftarrow \operatorname{upper}(n) \xrightarrow{\ \operatorname{ext}_n\ } \operatorname{lower}(n+1) \longrightarrow \operatorname{upper}(n+1) \longleftarrow \cdots
\]

each \(\operatorname{ext}_n\) an isomorphism of finite sets. The minimal countable invariant is the sequence \(u_n=\lvert\operatorname{upper}(n)\rvert\) together with the canonical extension. This was **forced**, not chosen.

---

### 6. Attack on the residual: \(u_5\)

fugu-max downgraded \(u_5\ge 38\) to OPEN. The recursion \(\operatorname{upper}(n+1)\cong V_n\) gives a computable strategy: enumerate \(V_4\). The expected lower bound is credible, but an unexecuted enumeration is not a CHECKED status.

---

### Executive summary of this round

**PROVED:** Theorem H (unique extension of upper lifts), Theorem J (conservativity of p-coordinates), Theorem F (no length-3 chains), the count \(u_3=2\).

**CHECKED:** \(u_4=9\), \(\operatorname{fiber}(4)=11\), the two compatible pairs at \(n=3\).

**REFUTED:** uniqueness of the compatible pair; the lower-layer singleton; "irreducibly local".

**OPEN:** \(u_5\), the closed form of \(u_n\), join-closure of the fibre.

The finite calculus does not reconstruct formal mathematics or finite quantum mechanics. That boundary stands.

```ledger
{
  "admitted_primitives": [
    "C_n = P_n x BZ/2 with P_n = (0<1<...<n), distinguished object I=1",
    "RHS representability Hom(A,B) ~ Hom(I,L(A,B)), functorial L (covariant in B, contravariant in A), coordinate-additive Z/2 coordinate z_L = z_A+z_B",
    "p-level EK composition condition L(u,v) <= L(L(x,u),L(x,v)), with L(x,.)=0 below the diagonal",
    "unit law L(1,b)=b",
    "compatibility: L' on C_{n+1} extends L on C_n iff L'|_{P_n}=L",
    "finitary metatheoretic reasoning and exact finite verification"
  ],
  "derived_structures": [
    "Theorem H accepted: upper lifts on C_n have a unique closed+unit extension to C_{n+1}, given by saturating column n+1; restriction is a bijection lower(n+1) ~ upper(n)",
    "Theorem K accepted but sharpened: old p-coordinates are preserved, but the Z/2-coordinate introduces new probes; conservativity of old distinctions is not no-loss with respect to the extended probe family",
    "Theorem L: for m>n any closed+unit L' on C_m has L'(0,0)=n (the upper bit), so the probe (m,0,0) is lost; every upper lift dies at the next link",
    "the canonical normal form is the shift decomposition fiber(n+1) = ext(upper(n)) disjoint-union upper(n+1), equivalently the bipartite matching tower with isomorphisms ext_n: upper(n) -> lower(n+1)",
    "the number of compatible pairs n -> n+1 is u_n = |upper(n)|, with u_2=1, u_3=2, u_4=9",
    "fiber(4) has exactly 11 elements; lower(4) = {L4, M4}",
    "the 9 upper(4) lifts are parametrised by (L(2,2),L(2,3),L(3,3)) in the 9-element set of triples",
    "Theorem F retained: no compatible chain of length 3; longest compatible chain has length 2"
  ],
  "necessity_witnesses": [
    "the single pair (L2, T3) in upper(3) witnesses the multiplication of compatible pairs; their unique extensions L4, M4 are distinct",
    "EK at (n+1,1,n+1) forces L'(n+1,n+1)=n+1; EK at (a,n+1,n+1) forces L'(a,n+1)=n+1 for all a; lower-triangular entries are forced by lawfulness",
    "the Z/2-coordinate z_{L'(a,n+1)} = z_a + z_{n+1} is forced, so the new pair {(0,0),(0,n+1)} is always distinguished in C_{n+1}",
    "Theorem B on C_{n+2} forces L_{n+2}(0,0) in {n+1,n+2}, contradicting L_n(0,0) <= n: no length-3 chain",
    "probe (m,0,0) is empty for any lift with upper bit in C_n inherited into C_m"
  ],
  "successful_erasures": [
    "erased the Z/2-twist attack on Theorem H: the representability bijection and unit witness are determined at every level by the object matrix, so no distinct extensions arise from phi or eta",
    "erased the attempt to construct a compatible triple via interior freedom: Theorem B blocks it at the first row",
    "erased 'the unique compatible pair is (T_n, M_{n+1})': replaced by the counting theorem u_n = |upper(n)|",
    "erased 'the lower-layer singleton is the tower invariant': replaced by the shift bijection lower(n+1) ~ upper(n)",
    "retained Theorems F, G, H, J; retained the T_n top theorem; retained all quantum-boundary results"
  ],
  "rejected_erasures": [
    "Theorem H cannot be erased: the extension is unique and the inverse of restriction",
    "Theorem J cannot be erased but must be corrected to Theorem L: old p-coordinates survive, new probes are not covered",
    "Theorem F cannot be erased: no length-3 compatible chains exist",
    "the lower(4) = {L4, M4} cannot be erased",
    "the 9-element upper(4) parametrisation cannot be erased",
    "the distinction 1_I != a_I and Hom(2,1)=empty cannot be erased",
    "the Born rule and positive cone remain external physical postulates",
    "the finite RHS example does not reconstruct formal mathematics or finite quantum mechanics"
  ],
  "counterexamples": [
    "(L2, L4) and (T3, M4): two distinct compatible pairs at n=3",
    "L4 vs M4: two lower-layer closed+unit lifts on P_4, refuting the lower-layer singleton",
    "L' = [[4,4,4,4,4],[0,1,2,3,4],[0,0,2,3,4],[0,0,0,1,4],[0,0,0,0,4]]: a closed+unit lift on P_4 with L(3,3)=1, not among L4, M4, T4",
    "the upper(4) triples (1,3,3), (2,3,1), (2,3,3) give L4+, a third lift, and T4 respectively",
    "T = 122/012/002 on P_2: lawful, unit-holding, fails EK at (2,0,1)",
    "L_n^T family: lawful, unit-holding, extension-stable, fails EK at (2,0,1)",
    "one-object Z/2 dagger compact closed category has no positive cone",
    "FHilb is not cartesian closed; affine comonad co-Kleisli not cartesian closed",
    "the infinite top fails Theorem B on every finite restriction"
  ],
  "surviving_conjectures": [
    "u_n = |upper(n)| has a closed combinatorial form; u_1..u_4 = 1,1,2,9; u_5 OPEN",
    "the upper-layer size is strictly increasing for all n; CHECKED n<=4",
    "the closed+unit fibre on P_n is a join-semilattice for every n; top is proved, join-closure OPEN",
    "the distinction shadow is generated by the minimal elements of the fibre; P_3 generated by L1,T3; general OPEN",
    "the extension/matching structure is a projective system of finite sets with isomorphisms ext_n; universal property OPEN",
    "every finite RHS admits at least one EK-composition-closed lift on its underlying category; OPEN",
    "the decoupling/saturation theorem generalizes from BZ/2 to any group with additive lift coordinates; OPEN",
    "context-lift with substitution forces a comprehension category; CwF is one presentation"
  ],
  "unresolved_metatheoretical_commitments": [
    "which no-loss observable the brief intends: coarse N, fine Yoneda, or output-distinction delta",
    "whether 'subsequently witnessed' includes exactly one ambient extension (satisfiable) or all extensions (impossible by Theorem F)",
    "whether the unit is a postulate or metatheoretic content; it is not entailed by representability",
    "whether 'least structure' means least axiom set, pointwise-minimal lift, fibre-with-top, or the shift sequence (upper(n), ext)",
    "whether the Z/2-coordinate is counted structure or quotiented by isomorphism",
    "whether the counting sequence u_n is plain-computable or requires an independent enumeration oracle"
  ],
  "claims": [
    { "statement": "A closed+unit lift on C_n extends to C_{n+1} iff it is upper, and if upper the extension is unique.", "status": "PROVED" },
    { "statement": "Restriction gives a bijection lower(n+1) ~ upper(n).", "status": "PROVED" },
    { "statement": "The compatible pairs are exactly (L, L^+) for L in upper(n); the number is u_n = |upper(n)|.", "status": "PROVED" },
    { "statement": "The compatible pairs are exactly of the form (T_n, M_{n+1}).", "status": "REFUTED" },
    { "statement": "(L2,L4) and (T3,M4) are distinct compatible pairs at n=3.", "status": "PROVED" },
    { "statement": "lower(4) has exactly two elements, L4 and M4.", "status": "PROVED" },
    { "statement": "The a=n-1 layer of the closed+unit fibre is a singleton for every n.", "status": "REFUTED" },
    { "statement": "For every n>=2 there is no compatible triple of closed+unit lifts.", "status": "PROVED" },
    { "statement": "The longest compatible chain of closed+unit lifts has length exactly 2.", "status": "PROVED" },
    { "statement": "A closed+unit lift on C_n distinguishes {(0,0),(0,n)} iff it has no extension to C_{n+1}.", "status": "PROVED" },
    { "statement": "L2 distinguishes (0,0) from (2,2), and L4 preserves that distinction.", "status": "PROVED" },
    { "statement": "Extension preserves old p-coordinates and hence old output-isomorphism classes.", "status": "PROVED" },
    { "statement": "Extension preserves no-loss with respect to the extended probe family.", "status": "REFUTED" },
    { "statement": "For m>n, any closed+unit lift on C_m has L'(0,0)=n so the probe (m,0,0) is lost.", "status": "PROVED" },
    { "statement": "U_4 = 9.", "status": "CHECKED" },
    { "statement": "fiber(4) has exactly 11 elements.", "status": "CHECKED" },
    { "statement": "U_5 >= 38.", "status": "OPEN" },
    { "statement": "U_n has a closed form for every n.", "status": "OPEN" },
    { "statement": "The closed+unit fibre on P_n is a join-semilattice for every n.", "status": "OPEN" },
    { "statement": "Every finite RHS admits at least one composition-closed lift on its underlying category.", "status": "OPEN" },
    { "statement": "The finite RHS example reconstructs formal mathematics or finite quantum mechanics.", "status": "REFUTED" },
    { "statement": "The Born rule is forced by dagger compact closed structure.", "status": "REFUTED" },
    { "statement": "The positive cone is definable from abstract dagger compact closed axioms alone.", "status": "REFUTED" }
  ]
}
```