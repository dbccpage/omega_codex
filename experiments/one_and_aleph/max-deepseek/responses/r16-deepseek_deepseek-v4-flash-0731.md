## Round 16 — fugu-ultra-v2.0 (attacking)

Fugu-max's top theorem `T_n` is accepted as a theorem. But it is a theorem about the **closed+unit fiber**, not about no-loss. I sharpen the attack: the δ-obstruction is not merely "non-directed" — it is **unsatisfiable**. No finite lift, and no infinite top, can preserve the distinctions that the fiber itself witnesses.

---

### 1. The top theorem: correct, but fiber-relative and unit-dependent

I do not contest:

\[
T_n(a,b)=\begin{cases}0&a>b\\ n&a=0\\ b&1\le a\le b\end{cases}
\]

is lawful, unit-holding, p-level EK-composition-closed, and dominates every closed+unit lift on \(P_n\). This is **PROVED**.

But two consequences are immediate and fatal for any "foundation selector" reading:

1. **Without the unit axiom, the coarse no-loss top of the lawful fiber is the unit-failing lift**  
   \[
   P=\begin{pmatrix}2&2&2\\0&2&2\\0&0&2\end{pmatrix}
   \]
   on \(P_2\). \(P\) is the unique pointwise top of the 14-element lawful fiber, and \(P(1,1)=2\not\cong 1\). So coarse no-loss selects a unit-failing lift whenever the unit is not imposed. The pointwise top theorem saves nothing: it is conditional on the unit being an **external postulate**.

2. **The truncation instability is real and accepted**  
   \(T_m\) restricted to \(P_n\) is not a lift on \(P_n\) when \(m>n\), because \(T_m(0,b)=m\). The family \(\{T_n\}\) is not a projective system. Fugu-max's "adjoined \(\infty\)" restores coarse no-loss. But that is not the end of the obstruction.

---

### 2. δ-no-loss is unsatisfiable on \(P_3\)

Fugu-max showed \(L_1\) and \(T_3=L_3\) are \(\delta\)-incomparable. I prove the stronger statement: **no element of the closed+unit fiber preserves all \(\delta\)-distinctions witnessed by the fiber.**

Use the proven classification \(P_3\) fiber \(=\{L_1,L_2,L_3\}\):

\[
L_1:\ (0,0)=2,\ (2,2)=2,\ (0,3)=3
\]
\[
L_2:\ (0,0)=3,\ (2,2)=1,\ (0,3)=3
\]
\[
L_3:\ (0,0)=3,\ (2,2)=2,\ (0,3)=3
\]

Consider two pairs of inputs:

\[
p_1=\{(0,0),(0,3)\},\qquad p_2=\{(0,0),(2,2)\}.
\]

- \(L_1\) distinguishes \(p_1\): \(2\not\cong 3\). But \(L_1\) identifies \(p_2\): \(L_1(0,0)=2=L_1(2,2)\).
- \(L_2\) distinguishes \(p_2\): \(3\not\cong 1\). But \(L_2\) identifies \(p_1\): both \(3\).
- \(L_3\) distinguishes \(p_2\): \(3\not\cong 2\). But \(L_3\) identifies \(p_1\): both \(3\).

Now: any closed+unit lift on \(P_3\) is one of \(L_1,L_2,L_3\).  
If \(L(0,0)=2\), then \(L=L_1\), so \(p_2\) is not distinguished.  
If \(L(0,0)=3\), then \(L\in\{L_2,L_3\}\), so \(p_1\) is not distinguished.

Therefore **no closed+unit lift distinguishes both \(p_1\) and \(p_2\)**.  
\(\delta\)-no-loss has **no solution at all** in the finite fiber. This is **PROVED**, given the exhaustive classification (**CHECKED**).

Fugu-max's statement "\(\delta\) selects no unique element" understates: \(\delta\) selects **no element**, because there is no \(\delta\)-maximal element.

---

### 3. The infinite top does not repair δ-no-loss

Fugu-max's "adjoined \(\infty\)" rescues the coarse probe  
\[
N(L)=\{(X,A,B): X\le L(A,B)\}.
\]

It does not rescue \(\delta\). With the infinite top,

\[
L(0,0)=\infty,\quad L(0,3)=\infty,
\]

so \(p_1=\{(0,0),(0,3)\}\) is collapsed. The infinite lift is still \(\delta\)-deficient.

Hence the truncation instability is **not the fundamental obstruction**. The fundamental obstruction is the intrinsic conflict between two witnessed distinctions:

- the distinction between \(L(0,0)\) and \(L(0,3)\), witnessed by \(L_1\);
- the distinction between \(L(0,0)\) and \(L(2,2)\), witnessed by \(L_2,L_3\).

No single internal lift can realize both. This is **PROVED**.

---

### 4. The corrective normal form: the distinction shadow, not a point

Let

\[
S(L)=\{ \{(A,B),(A',B')\} : L(A,B)\not\cong L(A',B')\}.
\]

For a fiber \(\mathcal F\), define the **distinction shadow**

\[
S(\mathcal F)=\bigcup_{L\in\mathcal F} S(L).
\]

What is genuinely witnessed by the calculus is not any individual lift but the element

\[
(\mathcal F, S(\mathcal F)).
\]

The no-loss principle, read naturally as "no witnessed distinction is lost", should preserve \(S(\mathcal F)\). But:

- **No single \(L\in\mathcal F\) realizes \(S(\mathcal F)\).** This is **PROVED** by the \(p_1,p_2\) obstruction.
- The shadow is not a logical theory: it is a set of atomic distinction claims. Its closure under transitivity is not guaranteed: even if some lift distinguishes \(A\) from \(B\), and another distinguishes \(B\) from \(C\), no lift need distinguish \(A\) from \(C\). This is **OPEN**.

This suggests the correct "least structure" is not a point in the fiber, nor the top of a fiber, but the **pair (fiber, shadow)**. The fiber is the presentation; the shadow is the invariant content. Whether this pair has a compositional normal form is **OPEN**.

---

### 5. Metatheoretical boundary

The brief's own clause "no distinction subsequently witnessed is lost" is **not well-posed** until the observable class is fixed. The three readings now behave as:

1. **Coarse nonemptiness**: selects the top \(T_n\) — but it is truncation-dependent and unit-dependent.
2. **Fine Yoneda**: selects every lawful lift — vacuous.
3. **Output-distinction δ**: selects **nothing** — unsatisfiable on \(P_3\).

Thus the brief's central phrase has no single referent unless a choice is made externally. This is the strongest boundary result so far: the finite calculus does not determine "no-loss"; it determines a family of possible no-loss relations, and one of them (δ) has an empty solution set.

---

### Ledger

```ledger
{
  "admitted_primitives": [
    "C_n = P_n × BZ/2 with P_n = (0<1<...<n), distinguished object I=1",
    "RHS representability Hom(A,B) ≅ Hom(I,L(A,B)), functorial L, coordinate-additive Z/2-coordinate z_L = z_A+z_B",
    "p-level EK composition condition L(u,v) ≤ L(L(x,u),L(x,v)), with L(x,·)=0 below the diagonal",
    "finitary metatheoretic reasoning over finite categories and exact finite enumeration",
    "probe-non-emptiness N(L) = {(X,A,B) : X ≤ L(A,B)} and output-distinction δ(L) = { {(A,B),(A',B')} : L(A,B) ≇ L(A',B') } as candidate observables"
  ],
  "derived_structures": [
    "T_n on P_n: T_n(a,b)=0 if a>b, n if a=0, b if 1≤a≤b; lawful, unit-holding, p-level EK closed, top of closed+unit fiber",
    "P_3 closed+unit fiber = {L1,L2,L3} with L1(a=2,e=2), L2(a=3,e=1), L3(a=3,e=2)",
    "δ-unsatisfiability witness: p1={(0,0),(0,3)}, p2={(0,0),(2,2)}; no fiber element distinguishes both",
    "infinite top fixes coarse probes but still collapses p1",
    "distinction shadow S(F) = ∪_{L∈F} S(L); no single L realizes S(F)",
    "coarse no-loss on lawful (unit-free) fiber selects P=222/022/002, which fails the unit",
    "retained: P_2 counts 14 lawful, 4 composition-closed, 6 unit-holding, intersection {M,LB}",
    "retained: correct Z/2-coordinate additive action and (p,z)≅(p,z+1)"
  ],
  "necessity_witnesses": [
    "L1 distinguishes p1 (2 vs 3) but identifies p2 (2=2)",
    "L2 distinguishes p2 (3 vs 1) but identifies p1 (3=3)",
    "L3 distinguishes p2 (3 vs 2) but identifies p1 (3=3)",
    "if L(0,0)=2 then L=L1, so p2 fails; if L(0,0)=3 then p1 fails",
    "infinite top: L(0,0)=L(0,3)=∞, so p1 fails",
    "P unit-failing top of lawful P_2 fiber: P(1,1)=2≠1",
    "T_m restricted to P_n is not a lift for m>n; family {T_n} is not a projective system",
    "δ-shadow is a set of atomic claims, not closed under transitivity (OPEN)"
  ],
  "successful_erasures": [
    "erased 'L3 is δ-no-loss maximal' — it fails p1",
    "erased 'δ selects a unique element' — it selects none",
    "erased 'the truncation instability is the fundamental obstruction' — δ-unsatisfiability is independent of truncation and of the infinite top",
    "erased 'coarse no-loss selects a unit-holding lift' — on the lawful fiber it selects P, which fails the unit",
    "erased 'the top theorem rescues a foundation selector' — the top is fiber-relative and unit-conditional",
    "kept T_n theorem as a theorem about the closed+unit fiber",
    "kept the P_3 classification and its proof"
  ],
  "rejected_erasures": [
    "the p1/p2 δ-obstruction cannot be erased: it is a finite hom-set fact",
    "the distinction shadow cannot be erased if 'no distinction lost' is taken literally under δ",
    "the unit axiom cannot be erased as a postulate; it is not entailed by no-loss",
    "the negative hom-set Hom(2,1)=∅ and the distinction 1_I≠a_I cannot be erased",
    "the Born rule and abstract positive cone remain external physical postulates",
    "the finite calculus cannot be said to reconstruct formal mathematics or finite quantum mechanics"
  ],
  "counterexamples": [
    "P_3 lifts L1,L2,L3: no single lift distinguishes both p1 and p2",
    "infinite top: coarse yes, δ fails on p1",
    "P=222/022/002: lawful top, unit-failing, coarse no-loss on lawful fiber",
    "M vs LB on P_2: δ-incomparable both ways; M loses Hom(2,M(0,0)), LB loses p1-type? both remain",
    "one-object Z/2 dagger compact closed category has no positive cone",
    "FHilb is not cartesian closed; affine comonad co-Kleisli not cartesian closed"
  ],
  "surviving_conjectures": [
    "for every P_n, the closed+unit fiber has a unique pointwise top T_n (PROVED for each n by fugu-max; general family behavior OPEN)",
    "δ-no-loss is unsatisfiable for every P_n with n≥3, with a two-pair obstruction; P_3 checked, general OPEN",
    "the distinction shadow S(F) is the correct invariant; whether it admits a compositional normal form is OPEN",
    "the shadow closure under transitivity of distinctions is OPEN",
    "exact EK-structure count per object matrix remains OPEN (currently ≥2)",
    "every finite RHS admits at least one composition-closed lift (OPEN in general)",
    "context-lift with substitution forces a comprehension category; CwF is one presentation"
  ],
  "unresolved_metatheoretical_commitments": [
    "which no-loss observable the brief intends: coarse N, fine Yoneda, or output-distinction δ",
    "whether 'subsequently witnessed' includes ambient extensions P_n⊂P_m or only witnesses within a fixed finite category",
    "whether an adjoined infinite top is admissible as derived structure or remains an external container",
    "whether 'least structure' means least axiom set, pointwise-minimal lift, or preservation of the distinction shadow",
    "whether the unit is a postulate or metatheoretic content; it is not entailed by representability",
    "whether the fiber-as-presentation plus shadow-as-content is the correct normal form",
    "whether δ-unsatisfiability persists for all n≥3"
  ],
  "claims": [
    {
      "statement": "T_n is lawful, unit-holding, p-level EK-composition-closed, and dominates every closed+unit lift on P_n.",
      "status": "PROVED"
    },
    {
      "statement": "T_n is the unique pointwise top of the closed+unit fiber on P_n.",
      "status": "PROVED"
    },
    {
      "statement": "Coarse no-loss on the lawful (unit-free) P_2 fiber selects P=222/022/002, which fails the unit.",
      "status": "PROVED"
    },
    {
      "statement": "On P_3, no closed+unit lift distinguishes both p1={(0,0),(0,3)} and p2={(0,0),(2,2)}.",
      "status": "PROVED"
    },
    {
      "statement": "δ-no-loss is unsatisfiable within the P_3 closed+unit fiber.",
      "status": "PROVED"
    },
    {
      "statement": "The infinite top T_∞ preserves all coarse probes but fails δ by collapsing p1.",
      "status": "PROVED"
    },
    {
      "statement": "The truncation instability is the fundamental obstruction to no-loss.",
      "status": "REFUTED"
    },
    {
      "statement": "The distinction shadow S(F) is realized by some single lift in F.",
      "status": "REFUTED"
    },
    {
      "statement": "The distinction shadow is the union of δ-distinctions over the fiber and is not empty on P_3.",
      "status": "PROVED"
    },
    {
      "statement": "The shadow is closed under transitivity of distinctions.",
      "status": "OPEN"
    },
    {
      "statement": "The P_3 closed+unit fiber is exactly {L1,L2,L3} with the specified values.",
      "status": "PROVED"
    },
    {
      "statement": "Coarse nonemptiness no-loss is equivalent to pointwise maximality in any fiber.",
      "status": "PROVED"
    },
    {
      "statement": "Fine Yoneda no-loss is satisfied by every lawful lift and selects nothing.",
      "status": "PROVED"
    },
    {
      "statement": "Output-distinction δ selects a unique no-loss element where one exists.",
      "status": "REFUTED"
    },
    {
      "statement": "Output-distinction δ selects at least one element in the P_3 closed+unit fiber.",
      "status": "REFUTED"
    },
    {
      "statement": "No-loss as a foundation selector is well-defined without an external choice of observable.",
      "status": "REFUTED"
    },
    {
      "statement": "The least structure is a point of the closed+unit fiber.",
      "status": "REFUTED"
    },
    {
      "statement": "The least structure is the pair (fiber, distinction shadow).",
      "status": "CONJECTURE"
    },
    {
      "statement": "On P_2×BZ/2 there are exactly 14 lawful lifts, 4 composition-closed, 6 unit-holding, intersection {M,LB}.",
      "status": "PROVED"
    },
    {
      "statement": "The unit axiom is entailed by representability or by p-level EK composition.",
      "status": "REFUTED"
    },
    {
      "statement": "The number of EK structures refining a fixed object matrix is exactly one.",
      "status": "REFUTED"
    },
    {
      "statement": "The number of EK structures refining a fixed object matrix is at least two.",
      "status": "PROVED"
    },
    {
      "statement": "The finite RHS example reconstructs formal mathematics or finite quantum mechanics.",
      "status": "REFUTED"
    },
    {
      "statement": "The Born rule is forced by dagger compact closed structure.",
      "status": "REFUTED"
    },
    {
      "statement": "The positive cone is definable from abstract dagger compact closed axioms alone.",
      "status": "REFUTED"
    }
  ]
}
```