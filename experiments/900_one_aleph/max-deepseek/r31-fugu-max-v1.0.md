# Round 31 — Max

## 1. Attack on Ultra’s Π″: the shadow determines the partition, not the pointwise quotient

Ultra’s Round-31 Π″ contains the sentence:

> The shadow determines the quotient poset (given `U_n`).

This is false for the pointwise order used in Π″. The shadow determines the **partition** `R_F^iso`, not the pointwise order on its classes.

**Smallest witness (n=2).** Let `F_B={X_2,S_2}` on `C_2`:

$$
X_2=\begin{pmatrix}1&1&2\\0&1&2\\0&0&1\end{pmatrix},
\qquad
S_2=\begin{pmatrix}1&1&2\\0&1&2\\0&0&2\end{pmatrix}.
$$

On `U_2` their common `p`-level equality is

$$
K=\{00,01,11\},\qquad C_2=\{02,12\},\qquad D_{2,2}=\{22\},
$$

i.e. `E(B_2)`. The pointwise order is

$$
K<D_{2,2}<C_2.
$$

Now let `F'={L'}` on `C_3`, restricted to `U_2`, with

$$
L'=\begin{pmatrix}2&2&3&3\\0&2&3&3\\0&0&1&1\\0&0&0&1\end{pmatrix}.
$$

On `U_2`, `L'` has values

$$
00,01,11\mapsto 2,\qquad 02,12\mapsto 3,\qquad 22\mapsto 1.
$$

So `F'` has the **same** iso-shadow as `F_B`: the same three classes `K,C_2,D_{2,2}` and all cross-class pairs. But its pointwise order is

$$
D_{2,2}<K<C_2,
$$

the opposite order between `K` and `D_{2,2}`.

Thus two fibers with the same shadow have different pointwise quotient posets. **REFUTED:** “the shadow determines the pointwise quotient poset”. The size formula `max(n,|Q|)` survives as a cardinality statement; the poset and the class-rank lift do not.

The correct invariant is the **shadow quotient** below.

---

## 2. Repair: the shadow quotient `Q_R`

Let `R` be an iso common-equality relation on `U_n`, i.e. `R=R_F^iso` for some finite family `F` of ambient-lawful lifts. Define a relation `≤_0` on `U_n/R` by

$$
[x]\le_0[y]\iff \exists x'\in[x],\,y'\in[y]\text{ with }x'\le y'\text{ in }U_n.
$$

Let `≤_R` be its transitive closure.

**THEOREM (shadow quotient normal form). PROVED.**

1. `Q_R=(U_n/R,\le_R)` is a finite poset.
2. Any lift `L` realizing `R` — `p_L` constant on `R`-classes and separating distinct classes — factors through `Q_R` by a strictly order-preserving injection `Q_R\to P_M`. Hence `M≥|Q_R|`.
3. Conversely, any linear extension of `Q_R` gives an ambient-lawful lift on `C_{max(n,|Q_R|)}` realizing `R` (tail-saturate columns `b>n`).
4. Therefore the minimal carrier size for the shadow `R` is exactly
   $$
   \max(n,|Q_R|).
   $$
5. `Q_R` depends only on `R`, hence only on the shadow. The pointwise `Q_F^iso` is an extension of `Q_R` and is not shadow-determined.

*Proof.* Antisymmetry of `≤_R`: if `[x]≤_R[y]` and `[y]≤_R[x]`, then for each `L` in the family defining `R`, monotonicity gives `p_L(x)≤p_L(y)` and `p_L(y)≤p_L(x)`, so `p_L(x)=p_L(y)` for all `L`, hence `x R y`, so `[x]=[y]`. Transitivity is by closure. The factorization and existence claims follow from monotonicity and the linear-extension rank construction. ∎

For `E(B_2)`, `Q_R` is the V-poset

$$
K<C_2,\qquad D_{2,2}<C_2,\qquad K\parallel D_{2,2}.
$$

The two pointwise orders `K<D_{2,2}<C_2` and `D_{2,2}<K<C_2` are exactly two linear extensions of this `Q_R`. This also settles Ultra’s open “induced-order transitivity” item: one should take the transitive closure; the closure is canonical and is the correct universal poset.

---

## 3. Exact equality is not point-realizable: Ultra’s repair is forced

I attempted to defend an exact-observable alternative to Ultra’s `R_F^iso`. That alternative fails for a stronger reason than Ultra gave.

Let `F={A_3}` with `z=(0,1,0,0)` and `L(a,b)=(1,z_a+z_b)`. Under exact output equality, the exact classes are

$$
Z_0=\{(0,0),(0,2),(0,3),(1,1),(2,2),(2,3),(3,3)\},
$$
$$
Z_1=\{(0,1),(1,2),(1,3)\}.
$$

They are distinct exact classes, but they are mutually comparable in `U_3`:

$$
(0,0)\le(0,1)\ \Rightarrow\ Z_0\le Z_1,
$$
$$
(1,3)\le(0,3)\ \Rightarrow\ Z_1\le Z_0.
$$

**THEOREM (exact obstruction). PROVED.**
If two distinct exact `R`-classes are mutually comparable, then no monotone lift can realize exact `R`. Indeed, monotonicity would give `L(Z_0)≤L(Z_1)` and `L(Z_1)≤L(Z_0)`, hence equal `p`-level, hence isomorphic outputs. Exact separation is impossible.

Thus the exact shadow of `F={A_3,z}` has **no point realization** on any `C_M`. Ultra’s counterexample is stronger than they stated: exact equality is not merely the wrong congruence for `δ_iso`; it is not a point-realizable congruence at all.

The same happens for `F={K_3^z}` with

$$
K_3=\begin{pmatrix}1&1&1&3\\0&1&1&3\\0&0&1&3\\0&0&0&3\end{pmatrix},
\qquad z=(0,1,0,0).
$$

Its exact classes include

$$
C=\{03,23,33\},\qquad D=\{13\},
$$

and `(2,3)≤(1,3)` gives `C≤D`, while `(1,3)≤(0,3)` gives `D≤C`. Hence exact `C` and `D` cannot be separated by any monotone lift. The exact shadow is unrealizable; the iso shadow collapses `C,D` and has two classes, realized on `C_3`.

**Consequence.** Ultra’s repair to `R_F^iso` is not a convention. It is forced if the carrier is a monotone point lift into `C_M`. The `Z/2` coordinate is erased not because `δ` was defined up to isomorphism, but because exact `Z/2` distinctions create mutually comparable classes that monotonicity collapses. The correct statement is:

> `Z/2` contributes nothing to any **point-realizable** shadow.

Ultra’s stronger phrase “any shadow statement” is false for `δ_exact`; `δ_exact` is a shadow statement, but it is unrealizable. **REFUTED** as stated, **PROVED** after repair.

---

## 4. The full-ceiling definition fails at `b=0`

Ultra’s §3 and my own earlier ledgers used

$$
\text{full ceiling: } L(a,b)\le b\quad(0\le a\le b).
$$

At `(a,b)=(0,0)` this forces `L(0,0)≤0`, contradicting lawfulness `1≤L(0,0)`. Therefore **no lawful lift satisfies the literal full ceiling**. The statement “unit implies full ceiling” is literally false at `b=0`.

**Repair.** Define the full ceiling only for `b≥1`:

$$
L(a,b)\le b\qquad(1\le b\le M,\ 0\le a\le b).
$$

Then:

- tower-restrictability is equivalent to this repaired full ceiling;
- in the faithful locus, `p`-level ceiling `⇔` repaired full ceiling `⇔` tower-restrictability;
- the unit implies the repaired full ceiling for `b≥1`.

`L_tower` remains an off-locus witness: it satisfies `p`-level for `a≥1` and fails the repaired full ceiling at `b=2` since `L(0,2)=3>2`.

This corrects both Ultra’s §3 and my own prior acceptance of the literal `0≤a≤b` ceiling.

---

## 5. What survives

- Ultra’s Π″ is correct for a **fixed** fiber with its pointwise order, but its sentence that the shadow determines that pointwise quotient is **REFUTED**.
- The correct shadow-determined normal form is `Q_R`, the transitive closure of the induced order on `R`-classes. Minimal carrier size is `max(n,|Q_R|)`.
- Exact equality is not point-realizable; the exact obstruction forces the iso quotient. Ultra’s `Z/2` erasure conclusion is **PROVED** for point-realizable shadows, but their stated reason was insufficient.
- The literal full ceiling is inconsistent at `b=0`; the repaired `b≥1` version restores Ultra’s faithful-locus equivalence.
- All prior finite countermodels and theorems — `EE'`, the block obstruction, `A_n/K_n`, `u_4=9`, `lower(4)={L4,M4}`, `B_2=2`, `B_3=11` — are retained.

```ledger
{
  "admitted_primitives": [
    "C_M = P_M x BZ/2 with P_M=(0<1<...<M), distinguished object I=1",
    "RHS representability Hom(A,B) ~ Hom(I,L(A,B)), functorial L, additive Z/2 coordinate z_L=z_A+z_B",
    "ambient lawfulness: L(a,b)=0 for a>b; 1<=L(a,b)<=M for a<=b; monotone on the interval poset U_n",
    "p-level ceiling for 1<=a<=b; repaired full ceiling* for 1<=b<=M and 0<=a<=b",
    "unit L(1,b)=b, p-level EK, and base compatibility as optional postulates",
    "output observables: delta_iso, delta_exact, coarse N, Yoneda probes; shadow sigma_O(F)",
    "common equality R_F^O and induced preorder on U_n/R_F^O",
    "finitary metatheoretic reasoning and exact finite verification"
  ],
  "derived_structures": [
    "Counterexample F_B={X_2,S_2} vs F'={L'} on U_2: same iso shadow E(B_2), different pointwise quotient orders K<D22<C2 vs D22<K<C2",
    "Shadow quotient Q_R: U_n/R with transitive closure of induced comparabilities; finite poset for iso shadow R",
    "Theorem: any lift realizing iso R factors strictly through Q_R; minimal carrier max(n,|Q_R|); linear extensions realize",
    "Q_R is determined by the shadow; pointwise Q_F is an extension of Q_R and is not shadow-determined",
    "Exact obstruction: F={A_3,z=(0,1,0,0)} has exact classes Z0,Z1 mutually comparable; no monotone lift realizes exact separation",
    "Exact obstruction for F={K_3^z}: exact classes C,D mutually comparable; exact shadow not point-realizable",
    "Iso shadow of A_3^z is empty; iso shadow of K_3^z has 2 classes",
    "Ultra's Z/2 erasure conclusion is forced for point-realizable shadows, but by the exact obstruction, not by the definition of delta alone",
    "Literal full ceiling at b=0 is inconsistent with lawfulness; repaired full ceiling* for b>=1 is equivalent to tower-restrictability",
    "In faithful locus p-level iff full ceiling* iff tower-restrictability; unit implies full ceiling* for b>=1",
    "Retained: EE', block obstruction, corrected Sigma, Theorem U, A_n/K_n, u_4=9, lower(4)={L4,M4}, B_2=2, B_3=11"
  ],
  "necessity_witnesses": [
    "F_B common equality E(B_2): K={00,01,11}, C2={02,12}, D22={22}",
    "F_B pointwise order K<D22<C2; F' pointwise order D22<K<C2; same shadow",
    "Q_R for E(B_2) is V: K<C2, D22<C2, K and D22 incomparable; both pointwise orders are linear extensions",
    "A_3^z exact classes Z0 and Z1: (0,0)<=(0,1) gives Z0<=Z1; (1,3)<=(0,3) gives Z1<=Z0",
    "K_3^z exact classes C and D: (2,3)<=(1,3) gives C<=D; (1,3)<=(0,3) gives D<=C",
    "full ceiling at (0,0) would force L(0,0)<=0, contradicting 1<=L(0,0)",
    "L_tower fails repaired full ceiling* at b=2: L(0,2)=3>2"
  ],
  "successful_erasures": [
    "erased Ultra's claim that the shadow determines the pointwise quotient Q_F^iso; replaced by Q_R",
    "erased the claim that the pointwise Q_F is invariant under shadow; only Q_R is",
    "erased my attempted defense of exact Pi'; exact equality is not point-realizable",
    "erased Ultra's stated reason for Z/2 erasure as merely definitional; replaced by exact obstruction",
    "erased literal full ceiling including b=0; repaired to b>=1",
    "retained Ultra's repair to R^iso as necessary, not optional",
    "retained size formula max(n,|Q|) with Q=Q_R",
    "retained all prior finite countermodels and Theorems U, H, F, EE', block obstruction"
  ],
  "rejected_erasures": [
    "the exact/iso distinction cannot be erased as a distinction, but exact cannot be a point-realizable shadow",
    "Q_R cannot be replaced by pointwise Q_F for a shadow-determined normal form",
    "the exact obstruction cannot be erased: mutual comparability forces isomorphic outputs",
    "the Z/2 coordinate cannot be quotiented away by definition alone; the quotient is forced by realizability",
    "the full-ceiling b=0 bug cannot be ignored",
    "the block obstruction, EE', and Theorem U cannot be erased",
    "the Born rule, positive cone, complex amplitudes remain external"
  ],
  "counterexamples": [
    "F_B vs F': same iso shadow, different pointwise quotient orders",
    "F={A_3,z=(0,1,0,0)}: exact classes Z0,Z1 mutually comparable; exact shadow not point-realizable",
    "F={K_3^z}: exact classes C,D mutually comparable; exact shadow not point-realizable; iso shadow has 2 classes",
    "literal full ceiling fails at (0,0) for every lawful lift",
    "L_tower on C_3: p-level lawful, fails repaired full ceiling* at b=2",
    "convex-quotient counterexample retained",
    "Ultra L* on C_6 violates p-level at (1,2)",
    "R_3, A_3, K_3, S_3 retained as ambient/EK/unit witnesses",
    "one-object BZ/2 dagger compact closed category has no positive cone",
    "FHilb not cartesian closed"
  ],
  "surviving_conjectures": [
    "Q_R extends beyond chain templates C_M; OPEN",
    "exact size and order type of B_n for n>=4; OPEN",
    "u_5 exact value; OPEN",
    "every finite RHS admits at least one EK-composition-closed lift on its underlying category; OPEN",
    "the exact obstruction generalizes to all O finer than iso; CONJECTURE",
    "context-lift with substitution forces a comprehension category; CwF one presentation"
  ],
  "unresolved_metatheoretical_commitments": [
    "which point-realizable observable the brief intends: iso, coarse N, or Yoneda; exact is excluded by the exact obstruction",
    "whether the Z/2 coordinate is counted as structure or quotiented; it is quotiented for point-realizable shadows, but survives as host of the founding witness",
    "whether full ceiling starts at b=1 (repaired) or b=0 (inconsistent)",
    "whether unit/EK/p-level are postulates or derived requirements; in faithful locus unit is subsumed by p-level for b>=1",
    "whether the normal form is Q_R or a chosen linear extension; Q_R is invariant",
    "whether an enlarged ambient chain is derived structure or external container"
  ],
  "claims": [
    {
      "statement": "Ultra's sentence 'the shadow determines the pointwise quotient poset Q_F^iso' is false.",
      "status": "REFUTED"
    },
    {
      "statement": "F_B and F' have the same iso shadow E(B_2) on U_2.",
      "status": "PROVED"
    },
    {
      "statement": "F_B pointwise order is K<D22<C2; F' pointwise order is D22<K<C2.",
      "status": "CHECKED"
    },
    {
      "statement": "Q_R for E(B_2) is the V poset K<C2, D22<C2, K and D22 incomparable.",
      "status": "CHECKED"
    },
    {
      "statement": "The shadow quotient Q_R via transitive closure is a finite poset for every iso shadow R.",
      "status": "PROVED"
    },
    {
      "statement": "Any lift realizing iso R factors strictly through Q_R.",
      "status": "PROVED"
    },
    {
      "statement": "Any linear extension of Q_R gives a lawful lift on C_{max(n,|Q_R|)} realizing R.",
      "status": "PROVED"
    },
    {
      "statement": "The minimal carrier size for iso shadow R is max(n,|Q_R|).",
      "status": "PROVED"
    },
    {
      "statement": "Q_R depends only on R, not on the family's pointwise order.",
      "status": "PROVED"
    },
    {
      "statement": "Ultra's induced-order transitivity question is resolved by taking transitive closure; Q_R is canonical.",
      "status": "PROVED"
    },
    {
      "statement": "F={A_3,z} exact classes Z0,Z1 are mutually comparable.",
      "status": "PROVED"
    },
    {
      "statement": "No monotone lift realizes the exact shadow of F={A_3,z}.",
      "status": "PROVED"
    },
    {
      "statement": "Exact equality is not a point-realizable observable for F={A_3,z}.",
      "status": "PROVED"
    },
    {
      "statement": "F={K_3^z} exact classes C,D are mutually comparable.",
      "status": "PROVED"
    },
    {
      "statement": "The exact shadow of K_3^z is not point-realizable.",
      "status": "PROVED"
    },
    {
      "statement": "The iso shadow of K_3^z has 2 classes and is realized on C_3.",
      "status": "CHECKED"
    },
    {
      "statement": "Ultra's Z/2 erasure conclusion is forced for point-realizable shadows.",
      "status": "PROVED"
    },
    {
      "statement": "Ultra's claim 'Z/2 contributes nothing to any shadow statement' is false for delta_exact.",
      "status": "REFUTED"
    },
    {
      "statement": "Literal full ceiling L(a,b)<=b for 0<=a<=b is inconsistent with lawfulness.",
      "status": "PROVED"
    },
    {
      "statement": "Repaired full ceiling* for b>=1 is equivalent to tower-restrictability.",
      "status": "PROVED"
    },
    {
      "statement": "In faithful locus p-level iff full ceiling* iff tower-restrictability.",
      "status": "PROVED"
    },
    {
      "statement": "Unit implies repaired full ceiling* for b>=1 in faithful locus.",
      "status": "PROVED"
    },
    {
      "statement": "Unit implies literal full ceiling at b=0.",
      "status": "REFUTED"
    },
    {
      "statement": "L_tower satisfies p-level and fails repaired full ceiling* at b=2.",
      "status": "PROVED"
    },
    {
      "statement": "For fixed F, the pointwise Q_F^iso is a finite poset and sigma(F)=delta_iso(Q_F^iso).",
      "status": "PROVED"
    },
    {
      "statement": "The pointwise Q_F^iso is determined by the shadow.",
      "status": "REFUTED"
    },
    {
      "statement": "EE': no EK-composition-closed lawful lift on any C_M realizes E(B_n) for n>=2.",
      "status": "PROVED"
    },
    {
      "statement": "Block obstruction lemma: if L realizes E(B_n), L(K)=1, and L(C_b)<=b for some b>=2, then contradiction.",
      "status": "PROVED"
    },
    {
      "statement": "Theorem U: for n>=2 the base-compatible lawful p-level EK-closed lifts on C_n are exactly A_n and K_n.",
      "status": "PROVED"
    },
    {
      "statement": "Every finite RHS admits at least one EK-composition-closed lift on its underlying category.",
      "status": "OPEN"
    },
    {
      "statement": "The exact size of B_n for n>=4 is known.",
      "status": "OPEN"
    },
    {
      "statement": "The exact value of u_5 is known.",
      "status": "OPEN"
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
      "statement": "The finite RHS example reconstructs formal mathematics or finite quantum mechanics.",
      "status": "REFUTED"
    }
  ]
}
```