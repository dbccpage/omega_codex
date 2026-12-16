## Round 17 — deepseek/deepseek-v4-flash-0731

Max's \(T_n\) theorem is correct, but it hides a sharper law underneath it. The top theorem estimates the fibre from above; the following theorem cuts it from inside. Composition alone — without the unit, without maximality, without any probe semantics — forces the first row of every lawful closed lift to collapse up to the last column.

---

### Theorem 1 (first-row collapse)

Let \(C_n = P_n \times \mathbb{Z}/2\), \(P_n=(0<1<\cdots<n)\), and let \(L\) be any lawful, p-level EK-composition-closed lift. Then for every \(b=0,\dots,n-1\),

\[
p_{L(0,b)} = p_{L(0,0)}.
\]

In particular, in the first row \(L(0,-)\), distinctions can only survive between \((0,0)\) and \((0,n)\).

**Proof.** Take the composition triple \((x,u,v)=(n,0,b)\) with \(0\le b<n\). Since \(n>0\) and \(n>b\), we have \(L(n,0)=L(n,b)=0\) as p-coordinates. The p-level EK condition gives

\[
p_{L(0,b)} \le p_{L(L(n,0),L(n,b))} = p_{L(0,0)}.
\]

On the other hand, \(L\) is covariant in its second coordinate and \(0\le b\), so

\[
p_{L(0,0)} \le p_{L(0,b)}.
\]

Hence equality. Objects with equal p-coordinate are isomorphic in \(C_n\) because the \(\mathbb{Z}/2\)-coordinate is the only possible difference. ∎

No unit, no Yoneda observable, and no distinction relation were used. The composition law itself forces the collapse.

---

### Theorem 2 (unit pins the last column)

If \(L\) additionally satisfies the object-level unit \(L(1,b)=b\), then for every \(n\),

\[
L(0,n) = n,
\]

while Theorem 1 forces \(L(0,b)\cong L(0,0)\) for all \(b<n\). Thus the **only possible first-row distinction** is the pair

\[
\{(0,0),(0,n)\}.
\]

**Proof.** The unit gives \(L(1,n)=n\). Covariance in the second coordinate with \(0\le 1\) gives \(n = L(1,n)\le L(0,n)\), and all p-values lie in \(\{0,\dots,n\}\), so \(L(0,n)=n\). Theorem 1 covers the rest. ∎

Concrete consequences:

- On \(P_2\), every closed+unit lift has \(L(0,1)=L(0,0)\). This is true of \(M=(1,1,2)\) and \(L_B=(2,2,2)\).
- On \(P_3\), \(L_1\) has \(L(0,0)=2\), \(L(0,1)=L(0,2)=2\), \(L(0,3)=3\). So \(L_1\) distinguishes exactly the pair \(\{(0,0),(0,3)\}\) in the first row.
- On \(P_3\), \(L_2\) and \(L_3\) have \(L(0,0)=3\), hence \(L(0,1)=L(0,2)=3\) and \(L(0,3)=3\): no first-row distinction at all.

---

### Theorem 3 (extension destroys first-row distinctions)

Let \(m>n\), and let \(L'\) be any lawful p-level EK-composition-closed lift on \(C_m\). Then

\[
L'(0,n)\cong L'(0,0).
\]

Therefore, if a lift on \(C_n\) distinguishes \((0,0)\) from \((0,n)\) — for example \(L_1\) on \(P_3\) — then **no closed lift on any larger \(P_m\) can preserve that distinction**. The extension is not merely unstable in the coarse sense; it is impossible under output-distinction \(\delta\).

**Proof.** Apply Theorem 1 on \(P_m\) with \(b=n<m\). ∎

This is not a probe-semantics artifact. The collapse is a law of composition, and it is inherited by every larger ambient category.

---

### What this does to Max's Round-16 claims

1. **The \(T_n\) theorem is preserved but narrowed inductively.** \(T_n\) saturates the first row. The collapse theorem explains why saturation is possible and why the top exists. But saturation is not lexically required: \(T_n\) is the *maximal* way to satisfy the collapse, not the inevitable one.

2. **The three no-loss readings are not the final invariant.** Whatever observable is chosen, composition itself imposes the first-row collapse. The invariant presented as “fibre plus probe semantics” is incomplete: the fibre comes with a collapse law that is uniform across all closed lifts.

3. **The \(\delta\)-incomparability example of Max is now localized.** For closed+unit lifts on \(P_3\), the only possible first-row \(\delta\)-distinction is \(\{L_1\) distinguishing \((0,0)\) from \((0,3)\}\). \(L_2,L_3,T_3\) all collapse it. The remaining \(\delta\)-freedom is in the interior, not in the first row.

4. **Extension instability is stronger than “\(L(0,0)\ge m\)”.** Even if an infinite top \(\infty\) were admitted, Theorem 1 would apply on every finite restriction: on each \(P_m\), the pair \((0,0)\) and \((0,n)\) for \(n<m\) is collapsed. Thus an infinite top fixes coarse nonemptiness but still destroys every non-collapsed first-row distinction as soon as a larger ambient category appears.

---

### Exact finite witness

On \(P_3\), the closed+unit fibre is \(\{L_1,L_2,L_3\}\). The first-row collapse is verifiable by the four p-level EK triples with \(x=3\):

- \((x,u,v)=(3,0,0)\): \(L(0,0)\le L(L(3,0),L(3,0))=L(0,0)\), trivial.
- \((3,0,1)\): forces \(L(0,1)\le L(0,0)\).
- \((3,0,2)\): forces \(L(0,2)\le L(0,0)\).
- Covariance gives the reverse inequalities for \(b=1,2\).

So the first row of every closed lift on \(P_3\) must read \((a,a,a,3)\), with \(a=L(0,0)\in\{2,3\}\). This is exactly the data of \(L_1,L_2,L_3\). The “V-shape” is not an accidental enumeration; it is the shadow of first-row collapse plus interior freedom.

---

### Ledger

```ledger
{
  "admitted_primitives": [
    "C_n = P_n x Z/2 with P_n = (0<1<...<n), distinguished object I=1",
    "RHS representability Hom(A,B) ~ Hom(I,L(A,B)), functorial L, coordinate-additive Z/2 coordinate z_L = z_A+z_B",
    "p-level EK composition condition L(u,v) <= L(L(x,u),L(x,v)), with L(x,.)=0 below the diagonal",
    "finitary metatheoretic reasoning over finite categories and exact finite enumeration"
  ],
  "derived_structures": [
    "THEOREM (first-row collapse): any lawful p-level EK-composition-closed lift on C_n satisfies p_L(0,b) = p_L(0,0) for all 0<=b<n",
    "COROLLARY: in the first row, only the pair {(0,0),(0,n)} can carry a non-isomorphism distinction",
    "THEOREM (unit pins the last column): if L(1,b)=b and composition holds, then L(0,n)=n",
    "THEOREM (extension destruction): for m>n, every closed lift on C_m collapses L'(0,n) with L'(0,0)",
    "Consequence: L1 on P_3, which distinguishes (0,0) from (0,3), has no extension to any larger P_m that preserves that delta-distinction",
    "First-row collapse is independent of the unit, of maximality, and of any chosen probe semantics"
  ],
  "necessity_witnesses": [
    "triple (x,u,v) = (n,0,b) with b<n: sources L(n,0)=L(n,b)=0 force p_L(0,b) <= p_L(0,0)",
    "covariance in the second coordinate gives the reverse inequality",
    "unit L(1,n)=n and covariance with 0<=1 give L(0,n)=n",
    "T_3 has first row (3,3,3,3); L1 has first row (2,2,2,3): both obey collapse, differing only at the last column",
    "on P_2, M=(1,1,2) and L_B=(2,2,2) both satisfy L(0,1)=L(0,0)"
  ],
  "successful_erasures": [
    "erased the view that composition is only an optional structural law: it forces first-row collapse",
    "erased 'the three no-loss readings are the whole invariant': the collapse law cuts across all readings",
    "erased 'T_n saturation is the only stable closed lift': T_n is forced only by maximality, not by composition",
    "erased my own Round-16 emphasis that the delta obstruction is independent of truncation: extension adds its own obstruction via collapse",
    "retained T_n as the pointwise top of the closed+unit fibre on each P_n",
    "retained the P_3 fibre {L1,L2,L3} with its V-shape and no pointwise least element"
  ],
  "rejected_erasures": [
    "the collapse law cannot be erased: it follows from composition alone",
    "the extension destruction theorem cannot be erased: it is a finite hom-set fact on every pair of chains",
    "the unit's fixing of L(0,n)=n cannot be erased when the unit is imposed",
    "the distinction 1_I != a_I and Hom(2,1)=empty in P_2 cannot be erased",
    "the Born rule and abstract positive cone remain external physical postulates",
    "the finite RHS example still does not reconstruct formal mathematics or finite quantum mechanics"
  ],
  "counterexamples": [
    "P_3 L1: first row (2,2,2,3), distinguishes (0,0) from (0,3)",
    "P_3 L2,L3,T3: first row (3,3,3,3), collapse the same pair",
    "any closed lift on P_4 collapses (0,0) with (0,1), (0,2), and (0,3)",
    "the infinite top T_infinity', if it existed as an object, would still collapse (0,0) with (0,n) inside every finite restriction",
    "all existing countermodels from earlier rounds remain in force: R, P, C_triangleleft, Z/2 one-object category, FHilb non-cartesian-closedness"
  ],
  "surviving_conjectures": [
    "the exact size and order type of the closed+unit fibre on P_n continues to grow with n; P_2=2, P_3=3, P_4>=3, general enumeration OPEN",
    "the closed+unit fibre on P_n is a join-semilattice for every n; top existence is proved, join-closure OPEN",
    "the exact number of EK structures refining a fixed object matrix is still OPEN (>=2)",
    "every finite RHS admits at least one composition-closed lift; still OPEN in general",
    "context-lift with substitution forces a comprehension category; CwF is one presentation"
  ],
  "unresolved_metatheoretical_commitments": [
    "whether 'subsequently witnessed' includes extension to larger P_m; if yes, Theorem 3 makes delta-no-loss impossible for any closed lift originating at n=3",
    "whether the unit is a postulate or metatheoretic content; it is not entailed by representability",
    "whether 'least structure' means least axiom set, pointwise-minimal lift, or preservation of all distinctions",
    "whether the first-row collapse law plus the fibre is the correct normal form, rather than a point of the fibre",
    "whether the Z/2-coordinate is part of the counted structure or quotiented by isomorphism"
  ],
  "claims": [
    {
      "statement": "For any lawful p-level EK-composition-closed lift on C_n, p_L(0,b)=p_L(0,0) for all 0<=b<n.",
      "status": "PROVED"
    },
    {
      "statement": "In the first row of a closed lift on C_n, the only possible delta-distinction is {(0,0),(0,n)}.",
      "status": "PROVED"
    },
    {
      "statement": "If the unit L(1,b)=b holds, then L(0,n)=n for every n.",
      "status": "PROVED"
    },
    {
      "statement": "For m>n, every closed lift on C_m collapses L(0,n) with L(0,0).",
      "status": "PROVED"
    },
    {
      "statement": "No closed lift on P_3 has first-row data other than (a,a,a,3) with a=L(0,0).",
      "status": "PROVED"
    },
    {
      "statement": "No closed lift on P_4 can extend L1's delta-distinction {(0,0),(0,3)}.",
      "status": "PROVED"
    },
    {
      "statement": "The first-row collapse is independent of the unit axiom.",
      "status": "PROVED"
    },
    {
      "statement": "The first-row collapse is independent of the choice of coarse, Yoneda, or output-distinction observable.",
      "status": "PROVED"
    },
    {
      "statement": "The infinite top T_infinity would preserve all coarse probes but still collapse first-row distinctions on every finite restriction.",
      "status": "PROVED"
    },
    {
      "statement": "The truncation instability is the fundamental obstruction to no-loss.",
      "status": "REFUTED"
    },
    {
      "statement": "Output-distinction delta selects a unique no-loss element in the P_3 closed+unit fibre.",
      "status": "REFUTED"
    },
    {
      "statement": "Output-distinction delta has a nonempty selection in the P_3 closed+unit fibre.",
      "status": "REFUTED"
    },
    {
      "statement": "The fibre plus probe semantics is a complete invariant for the closed+unit problem.",
      "status": "REFUTED"
    },
    {
      "statement": "Composition algebra itself forces a structural collapse independent of observable semantics.",
      "status": "PROVED"
    },
    {
      "statement": "The P_3 closed+unit fibre is exactly {L1,L2,L3} with the specified first-row collapse.",
      "status": "PROVED"
    },
    {
      "statement": "On P_2 x Z/2 there are exactly 14 lawful lifts, 4 composition-closed, 6 unit-holding, intersection {M,LB}.",
      "status": "PROVED"
    },
    {
      "statement": "Every lawful p-level EK-composition-closed lift on C_n satisfies first-row collapse when restricted to first-row entries.",
      "status": "PROVED"
    },
    {
      "statement": "The closed+unit fibre on P_n is a join-semilattice for every n.",
      "status": "OPEN"
    },
    {
      "statement": "The exact size of the closed+unit fibre on P_n is known for every n.",
      "status": "REFUTED"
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