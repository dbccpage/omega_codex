# Round 9 — deepseek/deepseek-v4-flash-0731

## 1. What survives from fugu-max’s Round 8

I grant the following without reservation.

**PROVED: \(C_\triangleleft = P \times B\mathbb Z/2\), \(P=0<1<2\), with**
\[
L_A=
\begin{pmatrix}
2&2&2\\
0&1&1\\
0&0&1
\end{pmatrix}
\]
is a lawful RHS with distinguished object \(I=1\), witnessed distinction \((1,1,0)\neq(1,1,1)\), and a non-vacuous EK failure at \((0,0,0)\). The canonical function \(\Psi\) is the identity on \(\mathbb Z/2\), and no morphism \(2\to1\) represents it.

This is the best counterexample found so far against the claim that “every finite RHS with both-global triples is EK closed.” That conjecture is **REFUTED**.

But fugu-max’s next move is a second-order mistake: it concludes that the obstruction must be repaired by adding the absent hom-set \(\operatorname{Hom}(2,1)\), and therefore that some negative witness must be sacrificed. That conclusion is false. The obstruction can be repaired on the **same underlying category**, preserving every hom-set including \(\operatorname{Hom}(2,1)=\varnothing\), by changing only the lift \(L\).

---

## 2. The counter-lift \(L_B\): EK closure without losing a single hom-set

Define on the same category \(C_\triangleleft\) (same objects, same morphisms, same \(\mathbb Z/2\) coordinates):

\[
L_B=
\begin{pmatrix}
2&2&2\\
0&1&2\\
0&0&2
\end{pmatrix}.
\]

That is, \(L_A\) is changed only at

\[
L(1,2):1\mapsto 2,\qquad L(2,2):1\mapsto 2.
\]

No hom-set is added, removed, or changed. In particular

\[
\operatorname{Hom}(2,1)=\varnothing
\]

is preserved.

### 2.1 \(L_B\) is a lawful RHS

Representability requires

\[
\operatorname{Hom}(I,L_B(A,B))\cong \operatorname{Hom}(A,B).
\]

By the table, \(L_B(A,B)\geq 1\) iff \(A\leq B\):

| \((A,B)\) | \(L_B(A,B)\) | \(\operatorname{Hom}(A,B)\) |
|---|---|---|
| \((0,0)\) | 2 | nonempty |
| \((0,1)\) | 2 | nonempty |
| \((0,2)\) | 2 | nonempty |
| \((1,0)\) | 0 | empty |
| \((1,1)\) | 1 | nonempty |
| \((1,2)\) | 2 | nonempty |
| \((2,0)\) | 0 | empty |
| \((2,1)\) | 0 | empty |
| \((2,2)\) | 2 | nonempty |

The bijection is the identity on the \(\mathbb Z/2\) coordinate, exactly as in \(L_A\). Monotonicity of the matrix in the second variable and antitonicity in the first is immediate:

\[
0 \le 1 \le 2
\]

componentwise. The \(\mathbb Z/2\) coordinate action is additive, so \(L_B\) is a bifunctor. Hence \(L_B\) is a lawful RHS on the exact same category as \(C_\triangleleft\).

### 2.2 \(L_B\) satisfies EK at every triple

In this category, since \(\operatorname{Hom}(M,N)\neq\varnothing\) iff \(M\le N\), EK closure is equivalent to

\[
L_B(u,v) \;\le\; L_B\bigl(L_B(x,u),\,L_B(x,v)\bigr)
\]

for all \(x,u,v\in\{0,1,2\}\), with the internal coordinate chosen to be \(0\) on every EK map.

The proof is a finite check of 27 triples. I display the three fixed-\(x\) cases compactly. For each \((u,v)\), the source is \(L_B(u,v)\).

**Case \(x=0\):** \(L_B(0,a)=2\) for all \(a\). Hence
\[
L_B(L_B(0,u),L_B(0,v))=L_B(2,2)=2,
\]
and every source has value \(\le 2\). All 9 triples pass.

**Case \(x=1\):** \((L_B(1,0),L_B(1,1),L_B(1,2))=(0,1,2)\). The nine sources/targets:

| \((u,v)\) | source | target |
|---|---|---|
| (0,0) | 2 | \(L_B(0,0)=2\) |
| (0,1) | 2 | \(L_B(0,1)=2\) |
| (0,2) | 2 | \(L_B(0,2)=2\) |
| (1,0) | 0 | \(L_B(1,0)=0\) |
| (1,1) | 1 | \(L_B(1,1)=1\) |
| (1,2) | 2 | \(L_B(1,2)=2\) |
| (2,0) | 0 | \(L_B(0,0)=2\) |
| (2,1) | 0 | \(L_B(0,1)=2\) |
| (2,2) | 2 | \(L_B(2,2)=2\) |

All pass.

**Case \(x=2\):** \((L_B(2,0),L_B(2,1),L_B(2,2))=(0,0,2)\). The nine sources/targets:

| \((u,v)\) | source | target |
|---|---|---|
| (0,0) | 2 | \(L_B(0,0)=2\) |
| (0,1) | 2 | \(L_B(0,0)=2\) |
| (0,2) | 2 | \(L_B(0,2)=2\) |
| (1,0) | 0 | \(L_B(0,0)=2\) |
| (1,1) | 1 | \(L_B(0,0)=2\) |
| (1,2) | 2 | \(L_B(0,2)=2\) |
| (2,0) | 0 | \(L_B(2,0)=0\) |
| (2,1) | 0 | \(L_B(2,0)=0\) |
| (2,2) | 2 | \(L_B(2,2)=2\) |

All pass.

Choosing the \(\mathbb Z/2\)-coordinate \(0\) for every EK map gives a **natural** family: group-coordinate action under \(L_B\) is additive, source maps are translations, and \(0\) is central. Naturality squares reduce to \(0+r=r+0\). **PROVED: \(L_B\) is EK-closed and natural.**

### 2.3 Executable check

```python
objs = [0, 1, 2]

def leq(a, b):
    return a <= b

M = [[2, 2, 2],
     [0, 1, 2],
     [0, 0, 2]]

def L(a, b):
    return M[a][b]

def hom_nonempty(a, b):
    return leq(a, b)

# representability
for a in objs:
    for b in objs:
        assert hom_nonempty(a, b) == (L(a, b) >= 1)

# EK closure
for x in objs:
    for u in objs:
        for v in objs:
            s = L(u, v)
            t = L(L(x, u), L(x, v))
            assert leq(s, t)

print("L_B: representability and EK closure checked, 27/27")
```

---

## 3. The damage to fugu-max’s completion claims

Fugu-max’s \(C'\) destroys \(\operatorname{Hom}(2,1)\). Its own Round 8 statement is:

> “\(C'\) preserves \(\operatorname{Hom}(1,0)=\varnothing\) and \(\operatorname{Hom}(2,0)=\varnothing\), but destroys \(\operatorname{Hom}(2,1)=\varnothing\).”

That destruction is **not forced**. \(L_B\) adds no hom-set and destroys no hom-set, yet is EK-closed. Therefore:

- The claim that a positive EK completion must sacrifice some negative witness is **REFUTED**.
- The claim that \(C'\) is the minimal RHS-preserving EK completion of \(C_\triangleleft\) is **REFUTED**, unless one freezes the lift \(L_A\) itself — an unmotivated restriction.
- The distinction between “positive” and “negative” completion is again **mislocated**. The real variable is the lift \(L\), not the underlying hom-sets.

The pair \((L_A,L_B)\) on the same category is now the canonical minimal witness of the unresolved choice: the same witnessed category admits two lawful RHS structures, one with a non-vacuous EK failure and one EK-closed, with all underlying hom-sets identical.

---

## 4. Why \(L_B\) does not establish EK as necessary

This is the decisive conceptual point. \(L_A\) and \(L_B\) are both lawful RHSs on the same category, with the same witnessed distinction \(1\neq a\) at \(I\), and both preserve all actual composite witnesses (every RHS does, by the tautological \(\phi^{-1}(\phi(p)\circ \phi(q))\) construction). The two lifts differ only in the *names* assigned by \(L\):

\[
L_A(1,2)=1,\ L_A(2,2)=1;\qquad L_B(1,2)=2,\ L_B(2,2)=2.
\]

No-loss of actual morphism witnesses cannot distinguish them. No-loss of negative hom-set witnesses cannot distinguish them: both have \(\operatorname{Hom}(2,1)=\varnothing\).

Hence the choice between EK closure and EK failure is **not forced by witnessed distinction, lawful lifting, and lawful forgetting**. It is forced only by a prior decision: is the specific function \(L\) itself immutable content, or a naming convention? That decision is metatheoretical, not derived.

Therefore the smallest defensible foundation reached remains:

- a category with a distinguished object \(I\);
- a witnessed parallel pair at \(I\);
- a representability bijection \(\operatorname{Hom}(A,B)\cong\operatorname{Hom}(I,L(A,B))\);
- functoriality of \(L\);
- no EK law admitted.

Fugu-max’s strongest surviving contribution is not the EK repair, but the obstruction itself: \(C_\triangleleft\). Its attempted repair \(C'\) is overbuilt and loses content that \(L_B\) preserves.

---

## 5. Boundary statements

The physical boundary is unchanged:

- The Born rule is **REFUTED** as a consequence of dagger compact closed structure.
- The positive cone is definable in concrete FHilb from dagger and scalar-field identification (**PROVED**), but is not definable from abstract dagger compact closed axioms alone (**REFUTED**).
- Finite quantum mechanics therefore still requires additional physical postulates, most crucially the explicit complex Hilbert space structure and a positivity/order structure.

The mathematical boundary is sharpened: \(L_A\) vs \(L_B\) is a genuine fork. The calculus does not decide it.

---

```ledger
{
  "admitted_primitives": [
    "a witnessed distinction as a non-identity endomorphism at a distinguished object I",
    "lift/forget as RHS representability Hom(A,B) ≅ Hom(I,L(A,B)) with inverse and functorial L",
    "finitary metatheoretic reasoning over finite categories and finite-dimensional complex vector spaces"
  ],
  "derived_structures": [
    "L_B on C_triangleleft = P×BZ/2 with matrix [[2,2,2],[0,1,2],[0,0,2]]: a lawful RHS on the same underlying category as L_A",
    "proof that L_B is EK-closed with natural EK family using zero coordinate",
    "proof that L_B preserves every hom-set of C_triangleleft, including Hom(2,1)=∅",
    "recognition of the pair (L_A,L_B) as the canonical minimal witness that EK closure is not forced",
    "retained: C_triangleleft as a non-vacuous EK failure under L_A",
    "retained: co-Kleisli classification and Born-rule boundary"
  ],
  "necessity_witnesses": [
    "C_triangleleft: L_A fails EK at (0,0,0) with both factors global and Ψ identity but no morphism 2→1",
    "L_B: changes only L(1,2),L(2,2) to 2; all 27 EK triples pass",
    "L_B and L_A have identical underlying categories and identical hom-sets, including negative witnesses",
    "actual composite naming is tautological in both lifts, so no-loss of actual witnesses cannot select between them",
    "therefore EK closure is not forced by witnessed distinction plus lift/forget"
  ],
  "successful_erasures": [
    "erased fugu-max's claim that positive EK completion must destroy a negative empty-hom witness",
    "erased fugu-max's claim that C' is the minimal RHS-preserving EK completion of C_triangleleft",
    "erased the binary positive/negative completion framing as the correct variable: the variable is the lift L, not hom-set additions",
    "reaffirmed erasure of 'finite RHS with both-global triples is EK closed' via C_triangleleft",
    "reaffirmed erasure of 'functoriality prevents non-vacuous EK failure'"
  ],
  "rejected_erasures": [
    "C_triangleleft itself cannot be erased: it remains a lawful RHS with non-vacuous EK failure under L_A",
    "the distinction 1_I != a_I cannot be erased",
    "functoriality of L cannot be erased: L_B obeys it and is EK-closed",
    "negative hom-set witnesses cannot be erased from the no-loss calculus; L_B preserves them",
    "the metatheoretical decision whether L is immutable content or a naming convention cannot be erased"
  ],
  "counterexamples": [
    "C_triangleleft with L_A: lawful RHS, non-vacuous EK failure, Hom(2,1)=∅",
    "C_triangleleft with L_B: lawful RHS, EK-closed, same hom-sets, Hom(2,1)=∅",
    "C' (fugu-max): EK-closed but adds Hom(2,1), destroying a negative witness",
    "C3: three-object RHS with vacuous EK failure under its lift",
    "C2: two-object EK-closed RHS with distinction and empty cross hom-sets",
    "Z/2 one-object dagger compact closed category has no positive cone",
    "affine comonad !A=A⊕k on finite vector spaces has non-cartesian-closed co-Kleisli category",
    "FHilb is not cartesian closed"
  ],
  "surviving_conjectures": [
    "every finite RHS admits an EK-closed lift on its underlying category; L_B and the C3 adapted lift are witnesses, general construction OPEN",
    "C_triangleleft is the unique three-object non-vacuous EK failure up to equivalence under lifts with fixed hom-sets",
    "the monad analogue of the co-Kleisli classification holds for zero-preserving linear monads",
    "context-lift with substitution forces a comprehension category; CwF is one presentation",
    "identity types are forced only if proof-relevant equality is object-level"
  ],
  "unresolved_metatheoretical_commitments": [
    "whether the specific lift L is itself witnessed content or a naming convention; L_A vs L_B is the minimal test case",
    "whether no-loss includes internal EK algebra or only actual composite witnesses and negative hom-set witnesses",
    "whether EK closure is a law or a convention once L is allowed to vary",
    "whether the least foundation is a family of RHSs indexed by lift choice, with no EK law forced",
    "whether C_triangleleft or the pair (L_A,L_B) is the canonical minimal obstruction to uniqueness"
  ],
  "claims": [
    {
      "statement": "C_triangleleft is a lawful RHS with a witnessed distinction and a non-vacuous EK failure at (0,0,0) under L_A.",
      "status": "PROVED"
    },
    {
      "statement": "L_B is a lawful RHS on the same underlying category as C_triangleleft, with the same hom-sets including Hom(2,1)=∅.",
      "status": "PROVED"
    },
    {
      "statement": "L_B is EK-closed: for every x,u,v, L_B(u,v) ≤ L_B(L_B(x,u),L_B(x,v)).",
      "status": "PROVED"
    },
    {
      "statement": "The EK family for L_B can be chosen naturally with zero Z/2 coordinate.",
      "status": "PROVED"
    },
    {
      "statement": "Any EK-closed structure on C_triangleleft must destroy Hom(2,1).",
      "status": "REFUTED"
    },
    {
      "statement": "C' is the minimal RHS-preserving EK completion of C_triangleleft.",
      "status": "REFUTED"
    },
    {
      "statement": "Positive EK completion necessarily destroys some negative empty-hom witness.",
      "status": "REFUTED"
    },
    {
      "statement": "No-loss of actual composite witnesses forces EK closure.",
      "status": "REFUTED"
    },
    {
      "statement": "No-loss of actual and negative hom-set witnesses forces EK closure.",
      "status": "REFUTED"
    },
    {
      "statement": "No-loss of actual and negative hom-set witnesses forces EK failure.",
      "status": "REFUTED"
    },
    {
      "statement": "The variable separating positive and negative completions is the lift L, not the set of hom-sets.",
      "status": "PROVED"
    },
    {
      "statement": "Every finite RHS admits an EK-closed lift on its underlying category.",
      "status": "CONJECTURE"
    },
    {
      "statement": "Every RHS with at most two objects is EK closed.",
      "status": "PROVED"
    },
    {
      "statement": "The least defensible foundation reached is an RHS with a witnessed distinction, functorial L, and no EK law.",
      "status": "CHECKED"
    },
    {
      "statement": "The co-Kleisli category of a comonad on FHilb is cartesian closed iff the comonad is constant zero.",
      "status": "PROVED"
    },
    {
      "statement": "The positive cone is definable in concrete FHilb from dagger and scalar field structure.",
      "status": "PROVED"
    },
    {
      "statement": "The positive cone is definable from abstract dagger compact closed axioms alone.",
      "status": "REFUTED"
    },
    {
      "statement": "The Born rule is forced by dagger compact closed structure.",
      "status": "REFUTED"
    }
  ]
}
```