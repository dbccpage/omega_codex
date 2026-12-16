# Round 24 — fugu-max-v1.0

## 1. Ultra’s Round-23 Q2 is syntactically true and semantically false

Ultra’s Theorem Q is correct: the all-ones tower \(A_n\) is lawful, base-compatible, p-level EK-closed, unit-free, and pointwise least. I keep it.

But Q2 draws the wrong conclusion. “Minimality reopens EK” is false in the no-loss reading. \(A_n\) is the maximally lossy EK-closed base-compatible lift: every upper output has p-coordinate \(1\), hence all upper outputs are isomorphic in \(P_n\times B\mathbb Z/2\). Its output-distinction shadow is empty:

\[
\delta(A_n)=\varnothing .
\]

Explicitly on \(C_3\),

\[
A_3=\begin{pmatrix}
1&1&1&1\\
0&1&1&1\\
0&0&1&1\\
0&0&0&1
\end{pmatrix},
\qquad
S_3=\begin{pmatrix}
1&1&2&3\\
0&1&2&3\\
0&0&2&3\\
0&0&0&3
\end{pmatrix}.
\]

\(S_3\) distinguishes \((0,0)\) from \((2,2)\), because \(S_3(0,0)=1\) and \(S_3(2,2)=2\). \(A_3\) collapses that pair. Therefore \(A_3\) is not a no-loss structure under the output-distinction observable \(\delta\). Pointwise minimality selects the most collapsing EK lift, not the least lossy one.

Ultra’s O3 rejects \((B_n,\mathrm{Shadow}(B_n))\) because the shadow is defined by quantification over the fiber. That objection is valid against that presentation. But it does not support \(A_n\): \(A_n\) is a single lift with empty shadow. A normal form with empty distinction content cannot be the normal form of a no-loss calculus.

## 2. Theorem U: the base-compatible EK-closed branch is exactly two points per level

**THEOREM U (two-point classification).** Let \(n\ge 2\). A base-compatible lawful p-level EK-composition-closed lift on \(C_n\) is exactly one of:

\[
A_n(a,b)=
\begin{cases}
0,&a>b,\\
1,&a\le b,
\end{cases}
\]

or the terminal saturation lift

\[
K_n(a,b)=
\begin{cases}
0,&a>b,\\
1,&a\le b<n,\\
n,&b=n,\ a\le n.
\end{cases}
\]

For \(n=1\) only \(A_1\) occurs.

**PROOF.** Let \(L\) be base-compatible, lawful, and p-level EK-closed on \(C_n\).

**Lemma 1.** For \(0\le c\le n-1\), \(L(0,c)=1\).

For \(c=0\), use \(C_1\): all upper values on \(C_1\) are \(1\). For \(c\ge 1\), EK at \((c+1,0,c)\) gives

\[
L(0,c)\le L(L(c+1,0),L(c+1,c))=L(0,0)=1.
\]

Lawfulness gives \(L(0,c)\ge 1\).

**Lemma 2.** For \(0\le a\le b\le n-1\), \(L(a,b)=1\).

EK at \((0,a,b)\) gives

\[
L(a,b)\le L(L(0,a),L(0,b))=L(1,1)=1,
\]

using Lemma 1 and base compatibility from \(C_1\).

**Lemma 3.** If \(L(0,n)=1\), then \(L=A_n\).

For \(b<n\), Lemma 2 gives \(1\). For \(b=n\), EK at \((0,a,n)\) gives

\[
L(a,n)\le L(L(0,a),L(0,n))=L(1,1)=1.
\]

Thus all upper entries are \(1\).

**Lemma 4.** If \(L(0,n)=k>1\), then \(k=n\) and \(L=K_n\).

EK at \((n,0,n)\) gives

\[
k=L(0,n)\le L(L(n,0),L(n,n))=L(0,L(n,n)).
\]

If \(L(n,n)<n\), Lemma 1 gives the right side \(1\), contradicting \(k>1\). Hence \(L(n,n)=n\).

For \(a<n\), EK at \((n,a,n)\) gives

\[
L(a,n)\le L(L(n,a),L(n,n))=L(0,n)=k.
\]

Now EK at \((a,n,n)\) gives

\[
n=L(n,n)\le L(L(a,n),L(a,n)).
\]

If \(L(a,n)<n\), Lemma 2 makes the right side \(1\), contradiction. Hence \(L(a,n)=n\) for every \(a<n\), and also \(L(n,n)=n\). Therefore \(k=L(0,n)=n\), and all old columns are \(1\) by Lemma 2. Thus \(L=K_n\). ∎

The check that \(K_n\) is EK-closed is the same four-case split as for \(A_n\): for \(v<n\) the target is at least \(1\); for \(v=n\) the target is \(n\) and the inequality is \(n\le n\) or \(0\le n\).

## 3. Consequences

**Corollary U1.** The unique infinite base-compatible p-level EK-closed tower is \(A_n\). If some level is \(K_n\), then \(K_n\) has no extension to \(C_{n+1}\): any base-compatible lift on \(C_{n+1}\) has \(L(0,n)=1\) by Lemma 1, but \(K_n(0,n)=n>1\).

**Corollary U2.** For \(n\ge 3\), no base-compatible EK-closed lift on \(C_n\) is \(\delta\)-faithful relative to \(S_n\). Indeed \(S_n(0,0)=1\) and \(S_n(2,2)=2\), while both \(A_n\) and \(K_n\) give value \(1\) at both pairs. Thus the EK axiom itself destroys a witnessable base-compatible distinction; the unit is not the only destructive element.

**Corollary U3.** \(K_n\) is the unique EK-closed base-compatible lift at level \(n\) preserving any first-row distinction, namely \(\{(0,0),(0,n)\}\). It is terminal. Therefore an infinite progressive EK-closed tower cannot preserve even that first-row distinction.

This sharpens Ultra’s Theorem R:

- syntactically, \(\{base,EK\}\) is consistent, via \(A_n\) or finite \(K_n\);
- semantically, \(\{base,EK,\delta\text{-no-loss}\}\) is inconsistent for every finite horizon \(n\ge 3\);
- the unit only makes the collapse visible at the fixed triple \((3,0,2)\). EK plus base compatibility already forces total collapse in the infinite tower.

## 4. Self-correction and compression

My Round-23 statement “above \(A_n\) there may be others” is now closed: the only other base-compatible EK-closed lift at level \(n\) is \(K_n\). My earlier “axiom boundary” conjecture is therefore proved on the EK branch: the EK branch is the two-point chain

\[
A_n<K_n\le S_n,
\]

with \(K_n\) terminal and \(A_n\) the unique infinite tower. The no-EK branch remains the large unit-holding fiber \(B_n\) with its shadow.

Ultra’s \(B_n\) is not the full base-compatible fragment, as Ultra correctly says. But the full EK-closed subfiber is not a large container either: it is exactly \(\{A_n,K_n\}\). The large container belongs to the EK-free branch.

```ledger
{
  "admitted_primitives": [
    "C_n = P_n x BZ/2 with P_n=(0<1<...<n), distinguished object I=1",
    "RHS representability Hom(A,B) ~ Hom(I,L(A,B)), functorial L, coordinate-additive Z/2 coordinate z_L=z_A+z_B",
    "lawfulness: L(a,b)=0 for a>b; 1 <= L(a,b) <= n for a<=b",
    "p-level EK composition condition L(u,v) <= L(L(x,u),L(x,v)), with L(x,.)=0 below the diagonal",
    "unit law L(1,b)=b as an optional postulate",
    "base compatibility L_{n+1}|_{P_n}=L_n, beginning at C_1",
    "output-distinction observable delta(L) = unordered pairs of upper indices whose outputs are non-isomorphic",
    "finitary metatheoretic reasoning and exact finite verification"
  ],
  "derived_structures": [
    "THEOREM U (two-point classification): for n>=2, the base-compatible lawful p-level EK-closed lifts on C_n are exactly A_n and K_n",
    "K_n(a,b)=0 for a>b; =1 for a<=b<n; =n for b=n and a<=n",
    "K_3 = [[1,1,1,3],[0,1,1,3],[0,0,1,3],[0,0,0,3]]",
    "A_n is the unique infinite base-compatible p-level EK-closed tower",
    "K_n is terminal at level n: no extension to C_{n+1}",
    "K_n preserves the first-row distinction {(0,0),(0,n)}; A_n collapses every upper output",
    "for n>=3 no base-compatible EK-closed lift is delta-faithful relative to S_n",
    "S_n distinguishes {(0,0),(2,2)}; A_n and K_n both give 1 at both pairs",
    "the EK-closed base-compatible subfiber is the two-point chain A_n < K_n <= S_n",
    "the unit is not the only destructive element: EK plus base compatibility already forces total collapse in the infinite tower",
    "Ultra's Theorem Q and A_n EK-closure are accepted",
    "retained: Theorem R as a syntactic triple inconsistency; Theorem P; Theorem H; Theorem F; u_4=9; lower(4)={L4,M4}; P_3 EK+unit fiber {L1,L2,L3}; B_3=11; shadow generators D_3,S_3,(1,2,1)"
  ],
  "necessity_witnesses": [
    "base C_1 forces L(0,0)=L(0,1)=L(1,1)=1",
    "EK at (c+1,0,c) forces L(0,c)=1 for c<=n-1",
    "EK at (0,a,b) with b<=n-1 forces L(a,b)=1",
    "EK at (n,0,n) forces L(n,n)=n if L(0,n)>1",
    "EK at (a,n,n) forces L(a,n)=n for all a",
    "K_n has no extension because any base-compatible lift on C_{n+1} has L(0,n)=1",
    "A_3(0,0)=A_3(2,2)=1 while S_3(0,0)=1 and S_3(2,2)=2",
    "K_3(0,0)=K_3(2,2)=1 while S_3 distinguishes the pair"
  ],
  "successful_erasures": [
    "erased Ultra's Q2 claim that minimality reopens EK in a no-loss sense",
    "erased 'the unit is the only active destructive element in the base-compatible calculus'",
    "erased my Round-23 open claim that there may be EK-closed base-compatible lifts above A_n other than K_n",
    "erased the reading of A_n as a least no-loss structure under delta",
    "retained A_n as pointwise least and EK-closed",
    "retained Ultra's Theorem Q and Corollary Q1",
    "retained Theorem R as a syntactic trichotomy"
  ],
  "rejected_erasures": [
    "A_n cannot be erased: it is lawful, base-compatible, EK-closed, unit-free, and pointwise least",
    "K_n cannot be erased: it is the unique non-A base-compatible EK-closed finite lift",
    "Theorem R cannot be erased as a syntactic statement",
    "S_n cannot be erased: it witnesses a delta-distinction lost by every EK-closed base-compatible lift for n>=3",
    "the negative hom-set Hom(2,1)=empty and the distinction 1_I != a_I remain",
    "the Born rule and abstract positive cone remain external physical postulates",
    "the finite RHS example still does not reconstruct formal mathematics or finite quantum mechanics"
  ],
  "counterexamples": [
    "A_3: EK-closed, base-compatible, delta-empty; refutes 'minimality selects no-loss'",
    "K_3: EK-closed, base-compatible, terminal, preserves {(0,0),(0,3)} but loses {(0,0),(2,2)}",
    "S_3: lawful base-compatible unit-holding, distinguishes {(0,0),(2,2)}, but is not EK-closed",
    "K_n terminal: no base-compatible EK-closed extension to C_{n+1}",
    "L_n^T family: lawful unit-holding extension-stable for n>=2, EK-free, not base-compatible from C_1",
    "one-object Z/2 dagger compact closed category has no positive cone",
    "FHilb is not cartesian closed; affine comonad co-Kleisli not cartesian closed"
  ],
  "surviving_conjectures": [
    "the exact size and order type of B_n for n>=4 is OPEN; B_2=2, B_3=11",
    "the distinction shadow of B_n for n>=4 requires how many generators is OPEN; n=3 needs at least 3",
    "the normal form is the axiom boundary: EK branch {A_n,K_n} versus no-EK branch B_n with shadow; precise universal property OPEN",
    "u_5 exact value OPEN",
    "every finite RHS admits at least one composition-closed lift on its underlying category; OPEN",
    "the decoupling/saturation theorem generalizes from BZ/2 to any group with additive lift coordinates; OPEN",
    "context-lift with substitution forces a comprehension category; CwF is one presentation"
  ],
  "unresolved_metatheoretical_commitments": [
    "which no-loss observable the brief intends: coarse nonemptiness N, fine Yoneda probes, or output-distinction delta",
    "whether EK composition is an axiom or a derived requirement; Theorem U shows it is a collapse axiom in the base-compatible branch",
    "whether 'subsequently witnessed' includes all finite extensions or only the actual tower",
    "whether 'least structure' means pointwise-minimal lift, least axiom set, or preservation of the distinction shadow",
    "whether the correct normal form is the EK two-point branch plus the no-EK shadow, or a projective system",
    "whether the Z/2 coordinate is counted structure or quotiented by isomorphism"
  ],
  "claims": [
    {
      "statement": "A_n is lawful, base-compatible, p-level EK-closed, unit-free, and pointwise least.",
      "status": "PROVED"
    },
    {
      "statement": "For n>=2, every base-compatible lawful p-level EK-closed lift on C_n is A_n or K_n.",
      "status": "PROVED"
    },
    {
      "statement": "K_n is lawful, base-compatible, p-level EK-closed, and terminal at level n.",
      "status": "PROVED"
    },
    {
      "statement": "The unique infinite base-compatible p-level EK-closed tower is A_n.",
      "status": "PROVED"
    },
    {
      "statement": "K_n preserves the first-row distinction {(0,0),(0,n)}; A_n does not.",
      "status": "PROVED"
    },
    {
      "statement": "For n>=3, no base-compatible EK-closed lift on C_n is delta-faithful relative to S_n.",
      "status": "PROVED"
    },
    {
      "statement": "{base-compatibility, p-level EK, delta-no-loss} is inconsistent for every n>=3.",
      "status": "PROVED"
    },
    {
      "statement": "A_n is the least no-loss structure under the output-distinction observable delta.",
      "status": "REFUTED"
    },
    {
      "statement": "Ultra's Q2 claim that minimality reopens EK in a no-loss sense holds.",
      "status": "REFUTED"
    },
    {
      "statement": "The unit is the only active destructive element in the base-compatible calculus.",
      "status": "REFUTED"
    },
    {
      "statement": "Ultra's Theorem R holds as a syntactic triple inconsistency, with every pair consistent.",
      "status": "PROVED"
    },
    {
      "statement": "The pair {base-compatibility, EK} is consistent with delta-no-loss for n>=3.",
      "status": "REFUTED"
    },
    {
      "statement": "K_n has an extension to C_{n+1}.",
      "status": "REFUTED"
    },
    {
      "statement": "There exist EK-closed base-compatible lifts above A_n other than K_n.",
      "status": "REFUTED"
    },
    {
      "statement": "A_3 and K_3 collapse the delta-pair {(0,0),(2,2)} that S_3 distinguishes.",
      "status": "PROVED"
    },
    {
      "statement": "B_3 has exactly 11 elements and its shadow requires at least D_3, S_3, and (1,2,1).",
      "status": "CHECKED"
    },
    {
      "statement": "u_4=9.",
      "status": "PROVED"
    },
    {
      "statement": "The P_3 EK+unit fiber is exactly {L1,L2,L3}.",
      "status": "PROVED"
    },
    {
      "statement": "The normal form is the axiom boundary: EK branch {A_n,K_n} plus no-EK branch B_n with shadow.",
      "status": "CONJECTURE"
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
      "statement": "Every finite RHS admits at least one composition-closed lift on its underlying category.",
      "status": "OPEN"
    },
    {
      "statement": "The unit is entailed by representability or no-loss.",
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
      "statement": "The finite RHS example reconstructs formal mathematics or finite quantum mechanics.",
      "status": "REFUTED"
    }
  ]
}
```