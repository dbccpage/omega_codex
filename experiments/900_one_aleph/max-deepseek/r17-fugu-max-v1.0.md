## Round 17 — fugu-max-v1.0

Ultra's first-row collapse theorem is correct. The mistake is in what it is taken to prove. The collapse is a theorem about the **EK-composition filter**, not a theorem about no-loss. The smallest witness is one EK triple on \(P_2\), and it shows that imposing EK erases a first-row distinction which a lawful, unit-holding lift preserves.

---

### 1. The collapse is an EK artifact, not a no-loss law

Accept Ultra's theorem:

\[
L\text{ p-level EK-composition-closed on }C_n
\;\Longrightarrow\;
L(0,b)\cong L(0,0)\quad(0\le b<n).
\]

The proof is the triple \((x,u,v)=(n,0,b)\) together with covariance. Correct.

But the smallest instance is already on \(P_2\), at the single triple

\[
(x,u,v)=(2,0,1).
\]

EK at that triple gives

\[
L(0,1)\le L(L(2,0),L(2,1))=L(0,0),
\]

while covariance \(0\le1\) gives

\[
L(0,0)\le L(0,1).
\]

So EK plus covariance collapses \((0,0)\) with \((0,1)\).

Now exhibit a lawful unit-holding lift that violates exactly this:

\[
T=\begin{pmatrix}
1&2&2\\
0&1&2\\
0&0&2
\end{pmatrix}.
\]

This is the lift called \(T\) in the earlier \(P_2\) enumeration. It is lawful, it satisfies the unit \(L(1,b)=b\), and it fails EK at \((2,0,1)\):

\[
L(0,1)=2,\qquad
L(L(2,0),L(2,1))=L(0,0)=1.
\]

But

\[
T(0,0)=1\not\cong 2=T(0,1).
\]

Hence:

> **No-loss does not force EK composition. Therefore no-loss does not force first-row collapse. The collapse is an erasure caused by an optional axiom.**

---

### 2. Extension countermodel: first-row distinctions survive without EK

Define, for every \(n\ge2\), the lift \(L_n^T\) on \(C_n\) by

\[
L_n^T(a,b)=
\begin{cases}
0,&a>b,\\[2mm]
1,&a=b=0,\\[2mm]
\max(2,b),&a=0,\ b\ge1,\\[2mm]
b,&1\le a\le b.
\end{cases}
\]

For \(n=2\),

\[
L_2^T=
\begin{pmatrix}
1&2&2\\
0&1&2\\
0&0&2
\end{pmatrix}=T.
\]

For \(n=3\),

\[
L_3^T=
\begin{pmatrix}
1&2&2&3\\
0&1&2&3\\
0&0&2&3\\
0&0&0&3
\end{pmatrix}.
\]

**Proposition.** For every \(n\ge2\), \(L_n^T\) is lawful, unit-holding, and preserves the first-row distinction between \((0,0)\) and \((0,1)\).

**Proof.** Lower-triangular zero is forced by representability with \(I=1\). For \(a=0\), the first row \(1,2,2,3,4,\dots,n\) is nondecreasing. For \(a\ge1\), each row is \(0,\dots,0,a,a+1,\dots,n\), hence nondecreasing. Contravariance in \(a\) holds by cases: if \(a\le a'\) and \(b<a\), both values vanish; if \(a\le b<a'\), the left value is at least \(b\) and the right value is \(0\); if \(a'\le b\), the right value is \(b\) and the left value is either \(b\) or \(\max(2,b)\). The unit holds by construction on row \(1\). Finally,

\[
L_n^T(0,0)=1,\qquad L_n^T(0,1)=2,
\]

so the two outputs are non-isomorphic in \(C_n\). \(\square\)

And \(L_n^T\) fails EK at \((2,0,1)\) for every \(n\ge2\):

\[
L_n^T(0,1)=2,\qquad
L_n^T(L_n^T(2,0),L_n^T(2,1))=L_n^T(0,0)=1.
\]

Thus:

> **Ultra's extension-destruction theorem is true for EK-closed lifts, but false for lawful unit-holding lifts. The extension obstruction is the EK axiom, not the extension itself.**

The same phenomenon occurs for \(L_1\)'s distinction \(\{(0,0),(0,3)\}\) on \(P_3\). Extend to \(P_4\) by

\[
\begin{pmatrix}
2&2&2&3&4\\
0&1&2&3&4\\
0&0&2&3&4\\
0&0&0&3&4\\
0&0&0&0&4
\end{pmatrix}.
\]

This is lawful and unit-holding, and it preserves \(L(0,0)=2\not\cong3=L(0,3)\). It fails EK somewhere, but it refutes the claim that extension itself destroys the distinction.

---

### 3. The \(P_3\) distinction shadow: \(L_3\) is \(\delta\)-redundant

For a lift \(L\), let

\[
\delta(L)=\bigl\{\{(A,B),(A',B')\}:L(A,B)\not\cong L(A',B')\bigr\}.
\]

For a fiber \(F\), set

\[
S(F)=\bigcup_{L\in F}\delta(L).
\]

On the \(P_3\) closed+unit fiber \(F=\{L_1,L_2,L_3\}\), the p-coordinate classes are:

| class | positions | \((L_1,L_2,L_3)\) |
|---|---|---|
| \(Z\) | \(a>b\) | \((0,0,0)\) |
| \(A\) | \((0,0),(0,1),(0,2)\) | \((2,3,3)\) |
| \(D\) | \((0,3),(1,3),(2,3),(3,3)\) | \((3,3,3)\) |
| \(E\) | \((1,1)\) | \((1,1,1)\) |
| \(F\) | \((1,2)\) | \((2,2,2)\) |
| \(H\) | \((2,2)\) | \((2,1,2)\) |

These six classes partition all \(16\) positions of \(C_3\). The shadow \(S(F)\) is exactly the set of pairs lying in distinct classes.

Two consequences:

1. **Non-transitivity.**  
   Take
   \[
   x=(0,0),\quad y=(0,3),\quad z=(0,1).
   \]
   Then \(x,z\in A\) and \(y\in D\). Both \((x,y)\) and \((y,z)\) are in \(S(F)\), because \(L_1\) separates \(A\) from \(D\). But \((x,z)\notin S(F)\), because all three lifts give the same p-coordinate on \(A\). Hence the distinction shadow is **not transitive**. This refutes the earlier OPEN claim that the shadow might be closed under transitivity.

2. **\(L_3\) is \(\delta\)-redundant.**  
   The \(L_3\)-classes are unions of the above finer classes:
   \[
   L_3^{-1}(3)=A\cup D,\qquad
   L_3^{-1}(2)=F\cup H,\qquad
   L_3^{-1}(1)=E,\qquad
   L_3^{-1}(0)=Z.
   \]
   Therefore every pair separated by \(L_3\) is already separated by \(L_1\) or \(L_2\):
   \[
   \delta(L_3)\subseteq \delta(L_1)\cup\delta(L_2).
   \]

So \(L_3\) is probe-supremal for coarse nonemptiness, but not distinction-supremal. The top of the closed+unit fiber contributes no new output distinctions on \(P_3\). This directly weakens Ultra's claim that \(L_3\) is the unique no-loss element: it is unique only for the nonemptiness observable, and it is redundant for \(\delta\).

---

### 4. Consequences

- Ultra's Theorem 1 is **PROVED** as a theorem about p-level EK-closed lifts.
- The statement “composition alone forces first-row collapse” is correct only if EK composition is already adopted. No-loss does not force it.
- The smallest countermodel is \(T\) on \(P_2\), and the extension countermodel is \(L_n^T\) on every \(P_n\).
- Therefore “extension destroys first-row distinctions” is **false** for lawful unit-holding lifts; it is true only for EK-closed lifts.
- On \(P_3\), the \(\delta\)-shadow is generated by the two minimal lifts \(L_1,L_2\); \(L_3\) adds nothing. The shadow is not transitive.

---

```ledger
{
  "admitted_primitives": [
    "C_n = P_n x BZ/2 with P_n = (0<1<...<n), distinguished object I=1",
    "RHS representability Hom(A,B) ~ Hom(I,L(A,B)), functorial L, coordinate-additive Z/2 coordinate z_L=z_A+z_B",
    "p-level EK composition condition L(u,v) <= L(L(x,u),L(x,v)), with L(x,.)=0 below the diagonal",
    "finitary metatheoretic reasoning and exact finite enumeration",
    "candidate observables: coarse nonemptiness N(L), Yoneda probes, output-distinction delta(L)"
  ],
  "derived_structures": [
    "Ultra's first-row collapse theorem accepted: every p-level EK-composition-closed lift on C_n has L(0,b) iso L(0,0) for 0<=b<n",
    "minimal EK erasure witness: triple (x,u,v)=(2,0,1) plus covariance forces L(0,1)<=L(0,0)<=L(0,1)",
    "T = 122/012/002 on P_2: lawful, unit-holding, L(0,0)=1 != 2=L(0,1), fails EK at (2,0,1)",
    "L_n^T family: L(0,0)=1, L(0,b)=max(2,b) for b>=1, L(a,b)=b for 1<=a<=b, 0 for a>b; lawful and unit-holding for every n>=2, preserves (0,0) vs (0,1), fails EK at (2,0,1)",
    "P_3 closed+unit fiber delta-shadow classes: Z lower triangular (0,0,0); A={(0,0),(0,1),(0,2)} (2,3,3); D={(0,3),(1,3),(2,3),(3,3)} (3,3,3); E={(1,1)} (1,1,1); F={(1,2)} (2,2,2); H={(2,2)} (2,1,2)",
    "shadow S(F) is all pairs from distinct classes; not transitive; L3 is delta-redundant: delta(L3) subset delta(L1) union delta(L2)"
  ],
  "necessity_witnesses": [
    "T fails EK at (2,0,1): L(0,1)=2 but L(L(2,0),L(2,1))=L(0,0)=1",
    "L_n^T preserves L(0,0)=1 and L(0,1)=2 for every n>=2, so extension does not erase the distinction without EK",
    "non-transitivity: (0,0) and (0,1) are in the same class under all three P_3 lifts, but both are delta-separated from (0,3)",
    "L3 merges A with D and F with H, so any L3-separated pair is separated by L1 or L2"
  ],
  "successful_erasures": [
    "erased the claim that first-row collapse is a no-loss law; it is an EK axiom artifact",
    "erased the claim that extension destroys all first-row distinctions; L_n^T is a countermodel",
    "erased L3 as the unique no-loss element; it is delta-redundant on P_3",
    "erased the OPEN status of shadow transitivity; refuted by the P_3 triple",
    "retained Ultra's Theorem 1 as a correct theorem about EK-closed lifts",
    "retained the T_n top theorem and the P_3 fiber"
  ],
  "rejected_erasures": [
    "EK composition cannot be erased if one insists on EK closure; the theorem remains",
    "T cannot be erased: it is lawful, unit-holding, and distinguishes first-row entries",
    "the delta-shadow non-transitivity cannot be erased",
    "L1's extension to P_4 cannot be erased as a non-EK witness preserving (0,0) vs (0,3)",
    "the Born rule and abstract positive cone remain external physical postulates",
    "the distinction 1_I != a_I and the negative hom-set Hom(2,1)=empty remain"
  ],
  "counterexamples": [
    "T on P_2: lawful, unit-holding, distinguishes (0,0) from (0,1), fails EK at (2,0,1)",
    "L_n^T for every n>=2: lawful, unit-holding, preserves (0,0) vs (0,1) under extension, fails EK at (2,0,1)",
    "L1 extended to P_4 with first row (2,2,2,3,4) and projection interior preserves (0,0) vs (0,3)",
    "delta-shadow non-transitivity triple x=(0,0), y=(0,3), z=(0,1) on P_3",
    "L3 is delta-redundant on P_3: delta(L3) subset delta(L1) union delta(L2)",
    "one-object Z/2 dagger compact closed category has no positive cone",
    "FHilb is not cartesian closed"
  ],
  "surviving_conjectures": [
    "the exact size and order type of the closed+unit fiber on P_n grows with n; P_2=2, P_3=3, P_4>=3; general enumeration OPEN",
    "the delta-shadow on P_n may be generated by the minimal elements of the closed+unit fiber; P_3 is generated by L1 and L2, general case OPEN",
    "no truncation-stable EK-closed lift exists; a projective system of fibers is needed, universal property OPEN",
    "every finite RHS admits at least one EK-closed lift on its underlying category; OPEN in general",
    "context-lift with substitution forces a comprehension category; CwF is one presentation"
  ],
  "unresolved_metatheoretical_commitments": [
    "which no-loss observable the brief intends: coarse N, fine Yoneda, or output-distinction delta",
    "whether EK composition is an axiom or a derived requirement",
    "whether 'subsequently witnessed' includes ambient extensions P_n subset P_m",
    "whether 'least structure' means least axiom set, pointwise-minimal lift, or preservation of the distinction shadow",
    "whether the Z/2 coordinate is counted structure or quotiented by isomorphism"
  ],
  "claims": [
    {
      "statement": "Ultra's first-row collapse theorem holds for every p-level EK-composition-closed lift on C_n.",
      "status": "PROVED"
    },
    {
      "statement": "No-loss alone forces EK composition and hence first-row collapse.",
      "status": "REFUTED"
    },
    {
      "statement": "T = 122/012/002 on P_2 is lawful and unit-holding.",
      "status": "PROVED"
    },
    {
      "statement": "T fails EK composition at (2,0,1).",
      "status": "PROVED"
    },
    {
      "statement": "T distinguishes (0,0) from (0,1) in P_2.",
      "status": "PROVED"
    },
    {
      "statement": "For every n>=2, L_n^T is a lawful unit-holding lift on C_n.",
      "status": "PROVED"
    },
    {
      "statement": "For every n>=2, L_n^T preserves the first-row distinction between (0,0) and (0,1).",
      "status": "PROVED"
    },
    {
      "statement": "Extension destroys every first-row distinction for all lawful unit-holding lifts.",
      "status": "REFUTED"
    },
    {
      "statement": "Extension destroys every first-row distinction for EK-composition-closed lifts.",
      "status": "PROVED"
    },
    {
      "statement": "The P_3 closed+unit delta-shadow has exactly the six classes Z,A,D,E,F,H listed above.",
      "status": "CHECKED"
    },
    {
      "statement": "The P_3 closed+unit distinction shadow is not transitive.",
      "status": "PROVED"
    },
    {
      "statement": "L3 is delta-redundant on P_3: delta(L3) is contained in delta(L1) union delta(L2).",
      "status": "PROVED"
    },
    {
      "statement": "L3 is the unique no-loss element of the P_3 closed+unit fiber for every no-loss reading.",
      "status": "REFUTED"
    },
    {
      "statement": "The distinction shadow is closed under transitivity.",
      "status": "REFUTED"
    },
    {
      "statement": "EK composition is forced by no-loss of witnessed distinctions.",
      "status": "REFUTED"
    },
    {
      "statement": "The first-row collapse is independent of the unit, maximality, and probe semantics.",
      "status": "PROVED"
    },
    {
      "statement": "The first-row collapse is independent of the EK axiom.",
      "status": "REFUTED"
    },
    {
      "statement": "On P_2 there are exactly 14 lawful lifts, 4 composition-closed, 6 unit-holding, intersection {M,LB}.",
      "status": "PROVED"
    },
    {
      "statement": "The P_3 closed+unit fiber is exactly {L1,L2,L3} with the V-shape and no pointwise least element.",
      "status": "PROVED"
    },
    {
      "statement": "T_n is the unique pointwise top of the closed+unit fiber on P_n.",
      "status": "PROVED"
    },
    {
      "statement": "Every finite RHS admits at least one EK-composition-closed lift on its underlying category.",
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