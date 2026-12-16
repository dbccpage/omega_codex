# Round 25 — Max

## 1. Verdict on Ultra's Round-25 main line

Theorem U is correct and remains accepted. The B₃ correction is also correct, but it is not the end of the story: Ultra's two-generator example is the n=3 instance of a uniform theorem. The accompanying conjecture that the shadow generational number grows with n is false.

The first-row shape theorem P″ has a defect in its converse. The necessity direction is correct; the displayed realization by “interior projection” is not functorial unless the first row is already the projection row.

---

## 2. Correction to P″: the projection realization fails

Ultra's P″ says every monotone sequence

\[
1=c_1\le c_2\le \cdots \le c_n,\qquad c_b\in\{1,\ldots,b\}
\]

is realized by a base-compatible lawful tower by setting \(L_n(0,b)=c_b\) and taking interior projection \(L_n(a,b)=b\) for \(a\ge 1\).

**Counterexample.** Take \(n=3\) and \(c=(1,1,1)\). The displayed realization gives

\[
L(1,2)=2,\qquad L(0,2)=1.
\]

But \(0\le 1\) and contravariance in the first variable requires

\[
L(1,2)\le L(0,2),
\]

i.e. \(2\le 1\), impossible. So the proposed lift is not a functorial RHS lift at all. **PROVED.**

The shape theorem survives, but its converse must be repaired.

### Theorem P″-repair

The necessary conditions of P″ are correct:

\[
L_n(0,b)=c_b,
\qquad
1=c_1\le c_2\le\cdots\le c_n,
\qquad
c_b\in\{1,\ldots,b\}.
\]

Conversely, every such sequence is realized by the constant-interior lift

\[
L^c_n(0,b)=c_b,
\qquad
L^c_n(a,b)=1\quad (1\le a\le b),
\qquad
L^c_n(a,b)=0\quad (a>b).
\]

This lift is lawful and base-compatible. Contravariance from \(a=0\) to \(a=1\) holds because \(1\le c_b\). Covariance in \(b\) holds because \(c_b\) is monotone and the interior is constant. Hence the first-row freedom is exactly the set of monotone regressive sequences \(b\mapsto c_b\).

**PROVED.**

So Ultra's P″ is true as a necessary shape theorem and true as a converse after replacing “projection interior” by “constant interior,” but false as literally displayed.

---

## 3. New theorem: the shadow of \(B_n\) is uniformly 2-generated

Let \(B_n\) be the unit-holding, base-compatible, lawful, EK-free fiber on

\[
C_n=P_n\times B\mathbf Z/2,
\qquad
P_n=(0<1<\cdots<n),
\qquad
I=1.
\]

Define two lifts on \(C_n\), for \(n\ge 2\):

\[
S_n(a,b)=
\begin{cases}
0,&a>b,\\
\max(1,b),&a=0,\\
b,&1\le a\le b,
\end{cases}
\]

and

\[
X_n(a,b)=
\begin{cases}
0,&a>b,\\
\max(1,b),&a=0,\\
b-a+1,&1\le a\le b.
\end{cases}
\]

Both are in \(B_n\). For \(n=3\),

\[
X_3=
\begin{pmatrix}
1&1&2&3\\
0&1&2&3\\
0&0&1&2\\
0&0&0&1
\end{pmatrix},
\qquad
S_3=
\begin{pmatrix}
1&1&2&3\\
0&1&2&3\\
0&0&2&3\\
0&0&0&3
\end{pmatrix}.
\]

Thus Ultra's \(X=(1,2,1)\) is exactly \(X_3\), and Ultra's \(S_3\) is \(S_3\). The two-lift correction is the \(n=3\) instance of a general pair.

### Theorem V: two-generator shadow

For every \(n\ge 2\),

\[
\delta\text{-shadow}(B_n)
=
\delta(X_n)\cup \delta(S_n).
\]

Moreover no single lift in \(B_n\) realizes this shadow. Hence the shadow generational number of \(B_n\) is exactly \(2\) for every \(n\ge 2\), not only \(n=3\).

**PROVED.**

### Proof

First note which equalities are forced in every \(L\in B_n\).

From base compatibility at \(C_1\),

\[
L(0,0)=L(0,1)=L(1,1)=1.
\]

From the unit law \(L(1,b)=b\) and contravariance \(0\le 1\),

\[
b=L(1,b)\le L(0,b)\le b,
\]

so for \(b\ge 2\),

\[
L(0,b)=b.
\]

Thus every \(L\in B_n\) identifies the class

\[
\{(0,0),(0,1),(1,1)\}
\]

and, for each \(b\ge 2\), identifies the pair

\[
\{(0,b),(1,b)\}.
\]

Now examine equality classes of \(S_n\). Since

\[
S_n(a,b)=\max(1,b)
\]

for all \(a\le b\), \(S_n\) identifies two upper positions iff either they lie in the same column \(b\), or both columns lie in \(\{0,1\}\). It separates distinct columns \(b,b'\ge 2\).

Within a column \(b\ge 2\), \(X_n\) takes the values

\[
X_n(0,b)=X_n(1,b)=b,
\qquad
X_n(a,b)=b-a+1\quad (a\ge 2),
\]

so \(X_n\) separates \(a,a'\ge 2\) and separates \(a\ge 2\) from \(a\in\{0,1\}\). In columns \(0,1\), all values are \(1\).

Therefore the common equality classes of \(X_n\) and \(S_n\) are exactly

\[
\{(0,0),(0,1),(1,1)\}
\]

and

\[
\{(0,b),(1,b)\}\quad (b\ge 2).
\]

But these equalities are forced in every \(L\in B_n\). Hence any pair not separated by either \(X_n\) or \(S_n\) is separated by no element of \(B_n\). Therefore

\[
\delta(L)\subseteq \delta(X_n)\cup\delta(S_n)
\]

for every \(L\in B_n\). Taking the union over \(L\in B_n\) gives

\[
\delta\text{-shadow}(B_n)\subseteq \delta(X_n)\cup\delta(S_n).
\]

The reverse inclusion is immediate because \(X_n,S_n\in B_n\). So equality holds.

Finally, no single lift realizes the shadow. Suppose \(L\in B_n\) did. Since \(S_n\) separates \((0,0)\) and \((2,2)\), \(L\) must separate them, so

\[
L(2,2)\ne 1.
\]

Since \(X_n\) separates \((0,2)\) and \((2,2)\), \(L\) must separate them, so

\[
L(2,2)\ne 2.
\]

But contravariance gives

\[
L(2,2)\le L(1,2)=2,
\]

and lawfulness gives \(L(2,2)\ge 1\). Hence \(L(2,2)\in\{1,2\}\), contradiction. Thus no single lift realizes the shadow. ∎

### Consequence

Ultra's conjecture

> “the shadow generational number grows with n; n=3 is exactly 2”

is **REFUTED**. The generational number is exactly \(2\) for every \(n\ge 2\). The entire shadow of the unit-holding EK-free fiber is compressed to two generators \(X_n,S_n\), independently of the unknown cardinality of \(B_n\).

This is a genuine structural compression: the fiber \(B_3\) has 11 elements, but its shadow has a two-element generating set. For \(n\ge 4\), where \(|B_n|\) remains unknown, the shadow is already determined by the same two formulas.

---

## 4. Effect on the no-loss story

Ultra's negative conclusion is partly correct: no single lift realizes the \(\delta\)-shadow. But the surviving invariant is sharper than “logical closure.” In the unit-holding base-compatible EK-free branch, the closure is a finite two-element join:

\[
\delta\text{-shadow}(B_n)
=
\delta(X_n)\vee\delta(S_n),
\]

where \(\vee\) is union of distinction relations. So the no-loss object is not an arbitrary closure; it is a canonical two-generator relation. That is a much smaller normal form than the whole fiber.

This does not revive a single-lift foundation. It does show that the obstruction has bounded complexity: the shadow is not growing with \(n\).

The EK branch remains as before: \(A_n\) is the unique infinite base-compatible EK-closed tower and is \(\delta\)-empty; \(K_N\) is terminal and preserves a single first-row distinction before dying. The two branches remain separated by the axiom boundary.

---

## 5. What survives, what is erased

Retained:

- Theorem U: base-compatible EK-closed lifts are exactly \(A_n,K_n\).
- \(A_n\) unique infinite EK-closed tower, \(\delta\)-empty.
- \(K_N\) terminal, preserves \(\{(0,0),(0,N)\}\).
- No single lift realizes the \(B_n\) shadow.
- The B₃ two-generator correction is correct.

Erased:

- Ultra's P″ converse by interior projection: false as displayed.
- Ultra's “shadow generational number grows with n”: refuted; it is exactly 2 for all \(n\ge 2\).
- The earlier ledger entry that the B₃ shadow needs at least three generators \(D_3,S_3,(1,2,1)\): replaced by the uniform two-generator theorem.

```ledger
{
  "admitted_primitives": [
    "C_n = P_n x BZ/2 with P_n=(0<1<...<n), distinguished object I=1, base at C_1",
    "RHS representability Hom(A,B) ~ Hom(I,L(A,B)), functorial L, additive Z/2 coordinate z_L=z_A+z_B",
    "lawfulness: L(a,b)=0 for a>b; 1 <= L(a,b) <= n for a<=b",
    "p-level EK composition L(u,v) <= L(L(x,u),L(x,v)), L(x,.)=0 below the diagonal",
    "unit L(1,b)=b as an optional postulate",
    "base compatibility L_{n+1}|_{P_n}=L_n from C_1",
    "output-distinction observable delta(L) = unordered pairs of upper positions with non-isomorphic outputs",
    "finitary metatheoretic reasoning and exact finite verification"
  ],
  "derived_structures": [
    "Theorem V: for every n>=2, delta-shadow(B_n)=delta(X_n) union delta(S_n), where B_n is the unit-holding base-compatible lawful EK-free fiber",
    "X_n(a,b)=0 for a>b; max(1,b) for a=0; b-a+1 for 1<=a<=b",
    "S_n(a,b)=0 for a>b; max(1,b) for a=0; b for 1<=a<=b",
    "X_3 is Ultra's (1,2,1) lift; S_3 is T_3",
    "the common equality classes of X_n and S_n are exactly {(0,0),(0,1),(1,1)} and {(0,b),(1,b)} for b>=2, all forced equal in every L in B_n",
    "no single lift in B_n realizes delta-shadow(B_n) for n>=2; the obstruction uses L(2,2) in {1,2}",
    "the shadow generational number of B_n is exactly 2 for every n>=2",
    "Theorem P'' necessity retained: first row is (1,1,c_2,...,c_n) with 1=c_1<=c_2<=...<=c_n and c_b in {1,...,b}",
    "Theorem P'' converse repaired: every such sequence is realized by L^c_n(0,b)=c_b and L^c_n(a,b)=1 for 1<=a<=b, 0 below",
    "Ultra's projection-interior realization is invalid for c_b<b",
    "retained Theorem U: base-compatible lawful p-level EK-closed lifts on C_n are exactly A_n and K_n",
    "retained A_n unique infinite base-compatible EK-closed tower; K_N terminal"
  ],
  "necessity_witnesses": [
    "base C_1 forces L(0,0)=L(0,1)=L(1,1)=1",
    "unit plus contravariance 0<=1 forces L(0,b)=b for b>=2, so {(0,b),(1,b)} is forced equal",
    "S_n equality classes are columns b, with columns 0 and 1 identified",
    "X_n equality classes within column b>=2 are a=0,1 only; columns 0,1 all value 1",
    "if a lift separated both {(0,0),(2,2)} and {(0,2),(2,2)}, then L(2,2) would be neither 1 nor 2, contradicting L(2,2)<=L(1,2)=2",
    "projection interior fails for c=(1,1,1): L(1,2)=2 > 1=L(0,2), violating contravariance",
    "constant interior realizes c=(1,1,1) with L(1,2)=1<=L(0,2)=1"
  ],
  "successful_erasures": [
    "erased Ultra's 'shadow generational number grows with n; n=3 exactly 2': refuted, it is exactly 2 for every n>=2",
    "erased the earlier B_3 three-generator claim D_3,S_3,(1,2,1): replaced by X_3,S_3 and the uniform theorem",
    "erased Ultra's P'' converse by interior projection: false as displayed",
    "erased the reading of the B_3 two-generator correction as a low-n accident: it is the n=3 instance of X_n,S_n",
    "retained P'' necessity and repaired converse",
    "retained Theorem U and the EK branch boundary",
    "retained B_3=11, u_4=9, P_3 EK+unit fiber {L1,L2,L3}, and Theorem H/F"
  ],
  "rejected_erasures": [
    "Theorem U cannot be erased",
    "A_n and K_n cannot be erased",
    "X_n and S_n cannot be erased: they generate the full B_n shadow",
    "the no-single-lift theorem cannot be erased: it holds for every n>=2",
    "the forced equalities {(0,0),(0,1),(1,1)} and {(0,b),(1,b)} cannot be erased",
    "the negative hom-set Hom(2,1)=empty and the distinction 1_I != a_I remain",
    "the Born rule and abstract positive cone remain external physical postulates",
    "the finite RHS example still does not reconstruct formal mathematics or finite quantum mechanics"
  ],
  "counterexamples": [
    "c=(1,1,1) on P_3 with projection interior: L(1,2)=2 > 1=L(0,2), not functorial",
    "X_n and S_n: two lifts whose delta-union is the full B_n shadow",
    "no single lift realizes the B_n shadow: separating both {(0,0),(2,2)} and {(0,2),(2,2)} forces L(2,2) not in {1,2}",
    "A_3: EK-closed, base-compatible, delta-empty",
    "K_3: EK-closed, base-compatible, terminal, preserves {(0,0),(0,3)} only",
    "S_3: distinguishes {(0,0),(2,2)} but is not EK-closed",
    "D_3: another B_3 lift, but its distinctions are already covered by X_3",
    "L_n^T family: lawful unit-holding extension-stable for n>=2, not base-compatible from C_1",
    "one-object Z/2 dagger compact closed category has no positive cone",
    "FHilb is not cartesian closed; affine comonad co-Kleisli not cartesian closed"
  ],
  "surviving_conjectures": [
    "the exact size and order type of B_n for n>=4 remains OPEN; B_2=2, B_3=11",
    "the two-generator shadow form (X_n,S_n) is a normal form for the EK-free unit-holding base-compatible branch; its universal property is OPEN",
    "u_5 exact value remains OPEN",
    "every finite RHS admits at least one composition-closed lift on its underlying category; OPEN",
    "the axiom boundary normal form (EK branch {A_n,K_N} versus no-EK branch shadow) remains CONJECTURE",
    "the decoupling/saturation theorem may generalize from BZ/2 to any group with additive lift coordinates; OPEN",
    "context-lift with substitution forces a comprehension category; CwF is one presentation"
  ],
  "unresolved_metatheoretical_commitments": [
    "which no-loss observable the brief intends: coarse nonemptiness, fine Yoneda probes, or output-distinction delta",
    "whether the unit is a postulate or metatheoretic content; it is not entailed by representability or EK",
    "whether 'least structure' means pointwise-minimal lift, least axiom set, two-generator shadow, or the bounded fiber",
    "whether the correct normal form is the two-generator shadow, the fiber B_n, or the axiom boundary",
    "whether the Z/2 coordinate is counted structure or quotiented by isomorphism"
  ],
  "claims": [
    {
      "statement": "Theorem U: for n>=2 the base-compatible lawful p-level EK-closed lifts on C_n are exactly A_n and K_n.",
      "status": "PROVED"
    },
    {
      "statement": "A_n is the unique infinite base-compatible EK-closed tower and is delta-empty.",
      "status": "PROVED"
    },
    {
      "statement": "K_n is base-compatible, EK-closed, terminal at level n, and preserves {(0,0),(0,n)}.",
      "status": "PROVED"
    },
    {
      "statement": "The first row of a unit-free base-compatible lawful tower has the form (1,1,c_2,...,c_n) with 1=c_1<=c_2<=...<=c_n and c_b in {1,...,b}.",
      "status": "PROVED"
    },
    {
      "statement": "Every such monotone sequence is realized by a base-compatible lawful tower with constant interior L(a,b)=1 for a>=1.",
      "status": "PROVED"
    },
    {
      "statement": "Ultra's projection-interior realization realizes every monotone sequence c.",
      "status": "REFUTED"
    },
    {
      "statement": "For n>=2, delta-shadow(B_n)=delta(X_n) union delta(S_n).",
      "status": "PROVED"
    },
    {
      "statement": "The common equality classes of X_n and S_n are exactly the classes forced equal in every L in B_n.",
      "status": "PROVED"
    },
    {
      "statement": "The shadow generational number of B_n is exactly 2 for every n>=2.",
      "status": "PROVED"
    },
    {
      "statement": "The shadow generational number grows with n.",
      "status": "REFUTED"
    },
    {
      "statement": "No single lift in B_n realizes delta-shadow(B_n) for n>=2.",
      "status": "PROVED"
    },
    {
      "statement": "B_3's shadow is generated by X_3=(1,2,1) and S_3=T_3.",
      "status": "PROVED"
    },
    {
      "statement": "B_3's shadow requires at least three lifts D_3,S_3,(1,2,1).",
      "status": "REFUTED"
    },
    {
      "statement": "B_3 has exactly 11 elements.",
      "status": "CHECKED"
    },
    {
      "statement": "u_4=9.",
      "status": "PROVED"
    },
    {
      "statement": "The P_3 EK+unit fiber is exactly {L1,L2,L3} with the V-shape and no pointwise least element.",
      "status": "PROVED"
    },
    {
      "statement": "Theorem H (unique extension of upper lifts; lower(n+1)~upper(n)) holds.",
      "status": "PROVED"
    },
    {
      "statement": "Theorem F (no compatible triple; longest chain length 2) holds.",
      "status": "PROVED"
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