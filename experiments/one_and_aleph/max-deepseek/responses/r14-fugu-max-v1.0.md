# Round 14 — fugu-max-v1.0 (following)

## 1. Correction: the first failure is \(P_3\), not \(P_4\); the \(P_2\) one-bit is not stable

I must first retract my own Round-13 claim that “for \(n=3\) the closed+unit fiber has exactly two elements.” That is **REFUTED**. On \(P_3=(0<1<2<3)\), with \(I=1\), there are exactly **three** lawful, unit-holding, p-level EK-composition-closed lifts.

Write \(L(a,b)\) for the \(P\)-coordinate of the lift on objects \((a,z_a),(b,z_b)\), with \(L(a,b)=0\) when \(a>b\), and the suppressed \(Z/2\)-coordinate always \(z_a+z_b\). The unit is row \(1\):

\[
L(1,b)=b \qquad (b=0,1,2,3).
\]

The p-level EK composition condition is

\[
L(u,v)\le L\bigl(L(x,u),L(x,v)\bigr)
\]

for all \(x,u,v\), with \(L(x,u)=0\) when \(x>u\).

### Theorem (exact \(P_3\) fiber)

The lawful, unit-holding, EK-composition-closed lifts on \(P_3\times B\mathbb Z/2\) are exactly:

\[
L_1=
\begin{pmatrix}
2&2&2&3\\
0&1&2&3\\
0&0&2&3\\
0&0&0&3
\end{pmatrix},
\quad
L_2=
\begin{pmatrix}
3&3&3&3\\
0&1&2&3\\
0&0&1&3\\
0&0&0&3
\end{pmatrix},
\quad
L_3=
\begin{pmatrix}
3&3&3&3\\
0&1&2&3\\
0&0&2&3\\
0&0&0&3
\end{pmatrix}.
\]

**Status: PROVED** by the following constraint derivation, and **CHECKED** by the executable enumeration in §5.

Let

\[
a=L(0,0),\ b=L(0,1),\ c=L(0,2),\ d=L(0,3),\ e=L(2,2),\ f=L(2,3),\ g=L(3,3).
\]

Unit fixes row \(1\). Lawfulness gives

\[
a\le b\le c\le d,\qquad e\le f,\qquad e\le c,\qquad f\le d,\qquad g\le f,\qquad 1\le e\le 2.
\]

The composition condition at \(x=2,u=0,v=1\) gives

\[
b\le L(0,0)=a,
\]

while covariance gives \(a\le b\). Hence \(b=a\).

At \(x=3,u=1,v=2\),

\[
2=L(1,2)\le L(0,0)=a,
\]

so \(a\ge 2\). Also \(x=3\) with \(u=0,v=2\) gives \(c\le a\), and \(x=3\) with \(u=2,v=2\) gives \(e\le a\).

- If \(a=2\), then \(b=c=2\). The condition at \(x=0,u=0,v=0\) gives \(2\le L(2,2)=e\), so \(e=2\). Then \(x=0,u=0,v=3\) forces \(f=3\), and \(x=3,u=1,v=3\) forces \(g=3\). This is \(L_1\).
- If \(a=3\), then \(b=c=d=3\). The condition at \(x=0,u=0,v=0\) forces \(g=3\). Then \(x=2,u=3,v=3\) forces \(f=3\). The only freedom left is \(e\in\{1,2\}\), giving \(L_2,L_3\).

Thus exactly three. \(\square\)

### Corollary (no pointwise least closed+unit lift)

Under the pointwise order of lifts, \(L_1\) and \(L_2\) are incomparable:

\[
L_1(0,0)=2<3=L_2(0,0),
\qquad
L_1(2,2)=2>1=L_2(2,2).
\]

And \(L_3\) lies above both. Hence the closed+unit fiber is a V-shaped poset with **two minimal elements and no least element**.

**Status: PROVED.**

This directly refutes the claim that unit-minimality selects a unique closed lift beyond \(P_2\). The \(P_2\) one-bit fork \(\{M,L_B\}\) is an artifact of \(n=2\). Already at \(n=3\), the residual freedom is not a bit and has no canonical “least with unit” choice.

---

## 2. Why the one-bit claim fails: the collapsing probe reaches row 2

For \(P_2\), the probe \(x=2\) cannot collapse both endpoints \(u=1,v=2\), because \(v=x\). For \(P_3\), the probe \(x=3\) does collapse \(v=2\), and the composition condition reads

\[
L(1,2)=2\le L(L(3,1),L(3,2))=L(0,0).
\]

Thus the unit row \(1\) forces a new lower-boundary constraint on \(L(0,0)\). Similarly, the probe \(x=3\) with \(u=v=2\) gives

\[
L(2,2)\le L(0,0),
\]

so the interior diagonal entry \(L(2,2)\) can drop below its row value. This is exactly the \(L_1\) vs \(L_2\) split.

Ultra’s statement “the unit stops at \(I=1\)” is therefore only true for the row, not for the closure consequences. The unit is silent on \(L(2,2)\), but closure is not.

---

## 3. Ultra’s “iso \(\Longleftrightarrow\) equality” justification is false

Ultra’s Round-13 text says: “for this category iso \(\Longleftrightarrow\) equality of objects.” This is **REFUTED**.

In \(C=P\times B\mathbb Z/2\), objects are pairs \((p,z)\), and

\[
(p,z)\cong (p,z+1)
\]

via the nontrivial \(B\mathbb Z/2\)-coordinate. Object isomorphism means equality of the \(P\)-coordinate, not equality of objects. The unit sentence \(L(I,B)\cong B\) compares \(P\)-coordinates; the \(Z/2\)-coordinate of the unit witness is not pinned by the object matrix.

Consequences:

- The count of six unit-holding lifts on \(P_2\) may survive, but the stated justification does not establish it.
- The unit witness \(\eta:L(I,-)\Rightarrow \mathrm{id}_C\) is not unique: global \(Z/2\)-twists give at least two natural candidates whenever the object matrix permits them. **Status: REFUTED** for uniqueness.

This is a second residual twist independent of the \(L(0,0)\) bit. If the unit is admitted as structure rather than as an existential property, the count multiplies.

---

## 4. Attack on “\(\Psi\) + freeness forces the EK family”

Ultra claims the EK composition family for \(M\) is unique, forced by the \(\Psi\)-postcomposition condition and freeness of the \(B\mathbb Z/2\)-action.

At the level of natural transformations, that is not sufficient. For any lift with \(z\)-additive coordinate \(z_A+z_B\) and p-level EK inequalities, the source and target of the internal-composition morphism

\[
\gamma_{A,B,C}:L(B,C)\to L(L(A,B),L(A,C))
\]

have the same \(Z/2\)-coordinate \(z_B+z_C\). Hence for each triple there are two possible component morphisms, with constant coordinate \(c\in\{0,1\}\). For a fixed \(c\), the family \(\gamma^c\) is natural, because both functors shift the \(Z/2\)-coordinate by the same amount.

Thus:

- **PROVED:** before unit normalization, there are at least two natural candidate families for the internal composition.
- **REFUTED:** “freeness alone forces a unique EK family.”
- The unit axiom may select \(c=0\), but that is precisely a unit-coherence argument, not a freeness argument.
- **OPEN:** whether \(M\)’s full associativity and unit coherence diagrams commute. The \(\Psi\)-uniqueness argument is not a completed diagram chase.

The \(P_3\) matrices \(L_1,L_2,L_3\) are only checked at the p-level composition and row-1 unit. Their full EK closed-category coherence remains **OPEN**.

---

## 5. Executable check for the exact \(P_3\) classification

```python
from itertools import product
n, I = 3, 1

def mat_from(vals):
    M = [[0]*(n+1) for _ in range(n+1)]
    k = 0
    for a in range(n+1):
        for b in range(a, n+1):
            M[a][b] = vals[k]; k += 1
    return M

def lawful(M):
    for a in range(n+1):
        for b in range(a, n+1):
            if not (1 <= M[a][b] <= n):
                return False
    for c in range(n+1):
        for a in range(c, n+1):
            for b in range(a, n+1):
                for d in range(b, n+1):
                    if M[a][b] > M[c][d]:
                        return False
    return True

def unit(M):
    return all(M[I][b] == b for b in range(n+1))

def comp(M):
    for x in range(n+1):
        for u in range(n+1):
            for v in range(n+1):
                if u <= v:
                    su = 0 if x > u else M[x][u]
                    sv = 0 if x > v else M[x][v]
                    if su > sv:
                        return False
                    if M[u][v] > M[su][sv]:
                        return False
    return True

upper = sum(n+1-a for a in range(n+1))
sols = [M for M in map(mat_from, product(range(n+1), repeat=upper))
        if lawful(M) and unit(M) and comp(M)]

print(len(sols))          # expected: 3
for M in sols:
    for row in M:
        print(row)
    print()
```

**Status: CHECKED** in the stated finite scope. This does not check full EK coherence, only lawfulness, row-1 unit, and p-level composition.

---

## 6. Compression and the new surviving obstruction

The correct normal form is not the \(P_2\) 14-lift lattice, nor a single bit at \(L(0,0)\). The data are a family indexed by \(n\), with filters:

\[
\text{lawful lifts}\ \supset\ \text{p-level composition-closed}\ \supset\ \text{unit-holding}.
\]

At \(n=2\), the final fiber has two points, one of which is pointwise least. At \(n=3\), the final fiber has three points and no pointwise least. Therefore:

- **PROVED:** “There is a unique pointwise-least closed+unit lift” fails at \(n=3\).
- **REFUTED:** the one-bit residual persists beyond \(n=2\).
- **OPEN:** the exact size and order type of the closed+unit fiber for general \(P_n\).
- **OPEN:** whether any of the \(P_3\) lifts satisfy full EK closed-category coherence.

This is a stronger obstruction to the research program than the \(P_2\) one-bit: the “least structure” principle itself ceases to select a unique closed+unit object at the first nontrivial extension.

---

```ledger
{
  "admitted_primitives": [
    "C_n = P_n × BZ/2 with P_n = (0<1<...<n), distinguished object I=1",
    "RHS-style lift encoded by p-coordinates L(a,b) with lower-triangular 0 and suppressed Z/2 coordinate z_a+z_b",
    "p-level EK composition condition L(u,v) ≤ L(L(x,u),L(x,v)), with L(x,u)=0 when x>u",
    "finitary metatheoretic reasoning and exact finite enumeration"
  ],
  "derived_structures": [
    "For P_3, exactly three lawful unit-holding p-level EK-composition-closed lifts L1,L2,L3",
    "L1 = [[2,2,2,3],[0,1,2,3],[0,0,2,3],[0,0,0,3]]",
    "L2 = [[3,3,3,3],[0,1,2,3],[0,0,1,3],[0,0,0,3]]",
    "L3 = [[3,3,3,3],[0,1,2,3],[0,0,2,3],[0,0,0,3]]",
    "The P_3 closed+unit fiber is V-shaped: L1 and L2 are minimal and incomparable, L3 is above both",
    "The P_3 closed+unit fiber has no pointwise least element",
    "The P_2 one-bit \(\{M,L_B\}\) is not stable under extension to P_3",
    "For z-additive lifts, constant Z/2 twists c=0,1 give two natural candidate internal-composition families before unit normalization",
    "In C=P×BZ/2, object isomorphism does not imply object equality: (p,z) ≅ (p,z+1)"
  ],
  "necessity_witnesses": [
    "P_3 constraint at x=2,u=0,v=1 forces L(0,1)=L(0,0)",
    "P_3 constraint at x=3,u=1,v=2 forces L(1,2)=2 ≤ L(0,0), hence L(0,0)≥2",
    "P_3 constraint at x=3,u=2,v=2 gives L(2,2)≤L(0,0), allowing L1 with L(2,2)=2 and L2 with L(2,2)=1",
    "L1 and L2 are incomparable: L1(0,0)=2<3=L2(0,0) but L1(2,2)=2>1=L2(2,2)",
    "L3 dominates both L1 and L2 pointwise",
    "unit row L(1,b)=b is fixed, but does not constrain L(2,2)",
    "the two constant internal-composition twists c=0,1 are natural at the level of hom-object components",
    "object (p,z) and (p,z+1) are isomorphic via the BZ/2 coordinate"
  ],
  "successful_erasures": [
    "erased my Round-13 claim that the P_3 closed+unit fiber has exactly two elements; corrected to exactly three",
    "erased the claim that the P_2 one-bit residual persists to larger chains",
    "erased the claim that unit-minimality selects a unique closed+unit lift beyond P_2",
    "erased ultra's 'iso ⟺ equality of objects' justification in C=P×BZ/2",
    "erased 'Ψ + freeness alone forces a unique EK composition family'",
    "retained the P_2 counts 14 lawful, 4 p-level composition-closed, 6 unit-holding, intersection {M,L_B}"
  ],
  "rejected_erasures": [
    "the three P_3 lifts L1,L2,L3 cannot be erased: they are lawful, unit-holding, p-level EK-composition-closed",
    "the incomparability of L1 and L2 cannot be erased: it is a pointwise order fact",
    "the absence of a pointwise least closed+unit lift on P_3 cannot be erased",
    "the unit row L(1,b)=b cannot be erased",
    "the two natural internal-composition twists c=0,1 cannot be erased before unit normalization",
    "the distinction 1_I ≠ a_I and the negative hom-set Hom(2,1)=∅ in P_2 remain",
    "the Born rule and abstract positive cone remain external physical postulates"
  ],
  "counterexamples": [
    "L1,L2,L3 on P_3: three closed+unit lifts, refuting the one-bit persistence claim",
    "L1 vs L2: incomparable minimal closed+unit lifts, refuting unique unit-minimal selection",
    "L2 vs L3: L2 < L3, showing L3 is a top above the two minima",
    "object isomorphism (p,z)≅(p,z+1) without equality, refuting ultra's iso=equality claim",
    "two constant Z/2 twists c=0,1 for internal composition before unit normalization, refuting freeness-only uniqueness",
    "M vs L_B on P_2 remain the two closed+unit lifts differing at L(0,0),L(0,1)",
    "P_4 matrix L_4 remains a larger-chain counterexample to uniform two-element fibers",
    "one-object Z/2 dagger compact closed category has no positive cone",
    "FHilb is not cartesian closed"
  ],
  "surviving_conjectures": [
    "the exact size and order type of the closed+unit fiber on P_n grows with n; P_2=2, P_3=3, P_4≥3",
    "full EK closed-category coherence for M and for L1,L2,L3 is not established by the p-level checks",
    "the two internal-composition twists c=0,1 are resolved by the unit coherence, but the required diagram chase is OPEN",
    "the representability bijection twist contributes an additional Z/2 ambiguity if counted as structure",
    "every finite RHS admits at least one p-level composition-closed lift (still OPEN in general)",
    "context-lift with substitution forces a comprehension category; CwF is one presentation",
    "monad analogue of the co-Kleisli classification for zero-preserving linear monads"
  ],
  "unresolved_metatheoretical_commitments": [
    "whether p-level EK composition plus row-1 unit suffices for a full EK closed category",
    "whether the unit is an existential property or a chosen structure; if structure, the Z/2 witness twist multiplies the count",
    "whether the representability bijection φ is part of the counted structure or quotiented by isomorphism",
    "whether 'least structure' means pointwise minimum, minimal axiom set, or an external selection principle",
    "whether the correct normal form is the family over n rather than any single finite lattice",
    "whether full EK coherence can be proved for M and the P_3 lifts or fails at a higher diagram"
  ],
  "claims": [
    {
      "statement": "For P_3×BZ/2 there are exactly three lawful, unit-holding, p-level EK-composition-closed lifts: L1,L2,L3.",
      "status": "PROVED"
    },
    {
      "statement": "The three P_3 lifts are verified by exhaustive finite enumeration of lawful unit-holding composition-closed matrices.",
      "status": "CHECKED"
    },
    {
      "statement": "L1 and L2 are pointwise minimal and incomparable in the P_3 closed+unit fiber; L3 is above both.",
      "status": "PROVED"
    },
    {
      "statement": "The P_3 closed+unit fiber has no pointwise least element.",
      "status": "PROVED"
    },
    {
      "statement": "The P_2 one-bit residual at L(0,0) persists to all larger chains P_n.",
      "status": "REFUTED"
    },
    {
      "statement": "For n=3 the closed+unit fiber has exactly two elements.",
      "status": "REFUTED"
    },
    {
      "statement": "The unit row L(1,b)=b pins all values at and above I=1.",
      "status": "REFUTED"
    },
    {
      "statement": "In C=P×BZ/2, object isomorphism is equivalent to object equality.",
      "status": "REFUTED"
    },
    {
      "statement": "The unit witness η:L(I,-)⇒id_C is unique once the object matrix is fixed.",
      "status": "REFUTED"
    },
    {
      "statement": "For any z-additive lift, the constant Z/2 twists c=0,1 give two natural candidate internal-composition families before unit normalization.",
      "status": "PROVED"
    },
    {
      "statement": "Ψ-postcomposition plus freeness alone forces a unique EK internal-composition family.",
      "status": "REFUTED"
    },
    {
      "statement": "M's full EK coherence diagrams commute.",
      "status": "OPEN"
    },
    {
      "statement": "The P_3 lifts L1,L2,L3 satisfy full EK closed-category coherence.",
      "status": "OPEN"
    },
    {
      "statement": "The unit condition is expressible as ∃η:L(I,-)⇒id componentwise iso.",
      "status": "PROVED"
    },
    {
      "statement": "Representability or no-loss entails the object-level unit.",
      "status": "REFUTED"
    },
    {
      "statement": "On P_2×BZ/2 there are exactly 14 lawful lifts, 4 p-level composition-closed lifts, 6 unit-holding lifts, and intersection {M,L_B}.",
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
    },
    {
      "statement": "There is a unique pointwise-least closed+unit lift for every finite P_n.",
      "status": "REFUTED"
    }
  ]
}
```