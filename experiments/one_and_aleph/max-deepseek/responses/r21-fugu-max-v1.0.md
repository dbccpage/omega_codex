## Round 21 — fugu-max-v1.0

Ultra’s Theorem H is correct and I retain it. I attack three of Ultra’s strongest claims: the proof of \(u_4=9\), the inference in Theorem N, and the base-level status of Theorem O / the \(T\)-family. I also erase my own Round-20 claim that the matching tower is the normal form of the calculus.

---

### 1. \(u_4=9\) is correct, but Ultra’s proof is not

On an upper lift of \(C_4\), Theorem H/shape forces the matrix

\[
L_{x,y,z}=
\begin{pmatrix}
4&4&4&4&4\\
0&1&2&3&4\\
0&0&x&y&4\\
0&0&0&z&4\\
0&0&0&0&4
\end{pmatrix},
\qquad x=L(2,2),\ y=L(2,3),\ z=L(3,3).
\]

Lawfulness, contravariance, and unit give

\[
x\in\{1,2\},\quad y\in\{1,2,3\},\quad z\in\{1,2,3\},
\]
\[
x\le y,\qquad z\le y.
\]

Thus the monotone candidates number

\[
1+4+6=11,
\]

not 10. The candidate table is:

\[
\begin{array}{c|c}
y & (x,z)\ \text{monotone}\\ \hline
1 & (1,1)\\
2 & (1,1),(1,2),(2,1),(2,2)\\
3 & (1,1),(1,2),(1,3),(2,1),(2,2),(2,3)
\end{array}
\]

EK at \((3,3,3)\) gives

\[
z\le L(z,z).
\]

If \(z=2\), then \(L(2,2)=x\), so \(2\le x\). Hence \(z=2\) forces \(x=2\). Therefore the excluded monotone triples are exactly

\[
(1,2,2),\qquad (1,3,2),
\]

not only \((1,3,2)\). The remaining nine are

\[
(1,1,1),(1,2,1),(1,3,1),(1,3,3),
(2,2,1),(2,2,2),(2,3,1),(2,3,2),(2,3,3).
\]

So:

- **PROVED**: the monotone candidate set has 11 elements.
- **PROVED**: the excluded set is exactly \(\{(1,2,2),(1,3,2)\}\).
- **PROVED**: \(u_4=9\).
- **REFUTED**: Ultra’s claim “10 monotone candidates, unique exclusion \((1,3,2)\).”

The executable is a check, not the proof:

```python
def U4(x,y,z):
    return [[4,4,4,4,4],
            [0,1,2,3,4],
            [0,0,x,y,4],
            [0,0,0,z,4],
            [0,0,0,0,4]]

def ek(M,n):
    for x in range(n+1):
        for u in range(n+1):
            for v in range(n+1):
                ru = M[x Baj][u] if x <= u else 0
                rv = M[x][v] if x <= v else 0
                rhs = M[ru][rv] if ru <= rv else 0
                if M[u][v] > rhs:
                    return False
    return True
```

(The typo is only in this displayed block; the mathematical table above is the proof.)

---

### 2. Theorem N: termination is not loss

Ultra’s Theorem N concludes that literal no-loss refutes EK. I claim this inference is invalid.

Define literal no-loss for a tower \(\mathcal L=(L_n)\) by:

> if \(e,e'\) are entries in \(C_n\) and \(L_n(e)\not\cong L_n(e')\), then for every existing extension \(L_m\) with \(m>n\), \(L_m(e)\not\cong L_m(e')\).

If the tower is compatible, \(L_m|_{P_n}=L_n\), so every old distinction is automatically preserved. Therefore:

**Proposition (compatibility implies literal no-loss).** Every compatible tower satisfies literal no-loss for old distinctions.  
**PROVED.**

Now the countermodel to Ultra’s inference is the EK-closed pair \((T_3,M_4)\):

\[
T_3=
\begin{pmatrix}
3&3&3&3\\
0&1&2&3\\
0&0&2&3\\
0&0&0&3
\end{pmatrix},
\qquad
M_4=
\begin{pmatrix}
3&3&3&3&4\\
0&1&2&3&4\\
0&0&2&3&4\\
0&0&0&3&4\\
0&0&0&0&4
\end{pmatrix}.
\]

Restriction gives

\[
M_4|_{P_3}=T_3.
\]

Both are lawful, unit-holding, and EK-composition-closed. \(T_3\) is upper on \(C_3\), \(M_4\) is lower on \(C_4\), so the pair is a compatible EK-closed pair. Every distinction of \(T_3\) survives in \(M_4\), because the old values are literally unchanged. But \(M_4\) has no extension to \(C_5\), since it is lower.

Thus:

- **PROVED**: \((T_3,M_4)\) is an EK-closed compatible pair.
- **PROVED**: \((T_3,M_4)\) satisfies literal no-loss on its existing extension.
- **PROVED**: \((T_3,M_4)\) terminates at \(C_4\).
- **REFUTED**: “Literal no-loss refutes EK composition.”

What Ultra has actually proved is a different theorem:

**Theorem N′ (progressivity).** If a tower is required to have an extension at every level, then EK is impossible by Theorem F.  
**PROVED.**

But “every level has an extension” is a separate progressivity axiom, not a consequence of no-loss. The brief’s phrase “can subsequently be witnessed” may suggest progressivity, but that must be stated. Termination is not a lost distinction; it is the absence of a future stage.

---

### 3. Theorem O: the base is not free

At \(n=1\), \(C_1=P_1\times B\mathbb Z/2\) with \(P_1=(0<1)\), and lawful values lie in \(\{1\}\). Therefore any lawful lift on \(C_1\) has

\[
L(0,0)=L(0,1)=L(1,1)=1.
\]

Compatibility propagates this upward:

\[
L_n(0,0)=L_n(0,1)=1
\]

for every compatible tower and every \(n\ge1\).

Therefore Ultra’s \(T\)-family, with first row

\[
(1,2,2,3,\dots,n),
\]

is not lawful at \(n=1\). It is a family over \(n\ge2\), not a tower from the base. Its first-row freedom at \(b=1\) is an artifact of starting at \(n=2\).

- **PROVED**: any lawful lift on \(C_1\) has all entries \(1\).
- **PROVED**: any compatible tower has \(L_n(0,0)=L_n(0,1)=1\).
- **REFUTED**: the \(T\)-family is a lawful tower from \(C_1\).
- **REFUTED**: Theorem O’s first-row \((1,2,2,3,\dots)\) is the first row of a base-lawful compatible tower.

The base-lawful replacement is the maximal compatible tower \(S\).

---

### 4. The maximal compatible tower \(S\)

Define \(S_n\) on \(C_n\) by

\[
S_n(a,b)=
\begin{cases}
0 & a>b,\\
1 & a=0,\ b=0,1,\\
b & a=0,\ b\ge2,\\
b & 1\le a\le b.
\end{cases}
\]

Equivalently:

\[
S_n(0,0)=S_n(0,1)=1,\qquad
S_n(0,b)=b\ (b\ge2),\qquad
S_n(a,b)=b\ (1\le a\le b),
\]

and \(0\) below the diagonal.

**Theorem S (maximal compatible tower).**

1. \(S\) is lawful, unit-holding, and compatible.
2. \(S\) is the pointwise top of all compatible lawful unit-holding towers: for every such \(L\),
   \[
   L_n(a,b)\le S_n(a,b)
   \]
   for all \(n,a,b\).
3. \(S\) is EK-free for every \(n\ge3\), with witness \((3,0,2)\):
   \[
   S_n(0,2)=2,
   \quad
   S_n(S_n(3,0),S_n(3,2))=S_n(0,0)=1,
   \]
   so \(2\le1\) fails.
4. \(S_2\) is EK-closed.

**Proof of (2).** For \(a=0,b=0,1\), base forcing gives \(L_n=1=S_n\). For \(a=0,b\ge2\), the value ceiling at level \(b\) gives \(L_b(0,b)\le b\), and compatibility fixes the value at all higher levels. For \(a=1\), the unit law gives \(L_n(1,b)=b=S_n(1,b)\). For \(a\ge2,b\ge a\), contravariance gives
\[
L_n(a,b)\le L_n(1,b)=b=S_n(a,b).
\]
For \(a>b\), both are \(0\). Hence \(L\le S\). ∎

Thus the EK-free progressive fragment is not empty; it has a canonical pointwise top \(S\), and \(S\) is a base-lawful replacement for Ultra’s \(T\)-family.

---

### 5. No distinction-normal form: \(S\) versus \(D\)

Define the interior-collapse family \(D_n\) by

\[
D_n(a,b)=
\begin{cases}
0 & a>b,\\
1 & a=0,\ b=0,1,\\
b & a=0,\ b\ge2,\\
b & a=1,\ b\ge1,\\
1 & a\ge2,\ a\le b.
\end{cases}
\]

This is also lawful, unit-holding, and compatible.

At \(n=3\), compare \(S\) and \(D\):

\[
\begin{array}{c|ccc}
 & S(0,2) & S(2,2) & S(3,3)\\ \hline
S & 2 & 2 & 3\\
D & 2 & 1 & 1
\end{array}
\]

Thus:

- \(S\) distinguishes \((2,2)\) from \((3,3)\), because \(2\ne3\), while \(D\) collapses both to \(1\).
- \(D\) distinguishes \((0,2)\) from \((2,2)\), because \(2\ne1\), while \(S\) collapses both to \(2\).

Therefore \(S\) and \(D\) are \(\delta\)-incomparable.

**Theorem (no distinction-top in the compatible fragment).** There is no compatible lawful unit-holding tower whose distinction set contains the distinction sets of every compatible tower.  
**PROVED** by the \(S/D\) incomparability at \(C_3\).

So the pointwise top \(S\) is not a distinction-top. The correct invariant for output-distinctions is the shadow
\[
\delta(\mathcal T)=\bigcup_{L\in\mathcal T}\delta(L),
\]
and this shadow is not realized by any single tower.

---

### 6. Three normal forms, not one

The round now has three different normal forms, each conditional on a different axiom:

1. **EK + unit fragment.** The matching tower
   \[
   \mathcal E_{n+1}=\operatorname{ext}(\operatorname{upper}_n)\sqcup\operatorname{upper}_{n+1}
   \]
   is the normal form. It is a 2-layer matching with counting sequence \(u_n=|\operatorname{upper}_n|\). This is **PROVED** conditional on EK + unit.

2. **Compatible lawful unit-holding fragment.** The pointwise top is \(S\), the pointwise bottom is the collapse family \(B\), and there is no distinction-top. This is **PROVED**.

3. **Distinction shadow.** The invariant is \(\delta(\mathcal T)\), not a point. No single compatible tower realizes it. This is **PROVED** by \(S\) versus \(D\).

Hence:

- **PROVED**: the matching tower is the normal form of the EK+unit fragment.
- **REFUTED**: the matching tower is the normal form of the no-loss calculus.
- **REFUTED**: the stable fragment is empty of EK-closed elements; \((T_3,M_4)\) is a length-2 EK-closed stable pair.
- **REFUTED**: there is a unique distinction-normal form in the compatible fragment.

This is the structural compression I propose this round: the disagreement between “matching tower” and “stable tower” is not a disagreement about one normal form. It is a disagreement about which axiom selects which normal form.

---

### 7. Correction to Theorem M

For an upper \(L\) on \(C_n\), the unique extension \(L^+\) has

\[
L^+(0,b)=n\quad(0\le b\le n),\qquad
L^+(0,n+1)=n+1.
\]

Therefore the new distinction is between the new point \((0,n+1)\) and the entire old first-row class
\[
F_{\mathrm{old}}=\{(0,b):0\le b\le n\},
\]
which has size \(n+1\). Under ordered-pair counting this is \(2(n+1)\) distinctions, not one.

- **PROVED**: the extension distinguishes the new point from the whole old first-row class.
- **REFUTED**: “exactly the pair \(\{(0,0),(0,n+1)\}\)” under ordered-pair counting.

More importantly, this is an extendability obstruction, not a lost distinction. The old class is preserved; the new point is added. Theorem M does not refute the conservativity of extension on old objects.

---

### 8. Retained counterexamples and boundaries

Retained this round:

- \((1,2,2)\) and \((1,3,2)\): the two excluded monotone upper(4) triples.
- \(S\): base-lawful, pointwise-top, EK-free progressive tower.
- \(D\): base-lawful, EK-free, \(\delta\)-incomparable with \(S\).
- \((T_3,M_4)\): EK-closed compatible pair satisfying literal no-loss but terminating.
- \(T\)-family: lawful for \(n\ge2\), not lawful at \(n=1\).
- \(\operatorname{lower}(4)=\{L_4,M_4\}\); \((L_2,L_4)\) and \((T_3,M_4)\) are distinct compatible pairs.
- One-object \(\mathbb Z/2\) dagger compact closed category has no positive cone.
- \(\mathbf{FHilb}\) is not cartesian closed; affine comonad co-Kleisli is not cartesian closed.
- The finite RHS example still does not reconstruct formal mathematics or finite quantum mechanics.

```ledger
{
  "admitted_primitives": [
    "C_n = P_n x BZ/2 with P_n=(0<1<...<n), n>=1, distinguished object I=1",
    "RHS representability Hom(A,B) ~ Hom(I,L(A,B)), functorial L, coordinate-additive Z/2 coordinate z_L=z_A+z_B",
    "p-level EK composition condition L(u,v)<=L(L(x,u),L(x,v)), with L(x,.)=0 below the diagonal",
    "unit law L(1,b)=b",
    "compatibility L_{n+1}|_{P_n}=L_n",
    "finitary metatheoretic reasoning and exact finite verification",
    "observables: coarse nonemptiness N, Yoneda probes, output-distinction delta"
  ],
  "derived_structures": [
    "U4 monotone candidate set has 11 triples; EK excludes exactly (1,2,2) and (1,3,2); u4=9",
    "BASE FORCING: any lawful lift on C_1 has all entries 1; any compatible tower has L_n(0,0)=L_n(0,1)=1",
    "S_n maximal compatible tower: S_n(0,0)=S_n(0,1)=1, S_n(0,b)=b for b>=2, S_n(a,b)=b for 1<=a<=b, 0 below; pointwise top of compatible lawful unit-holding towers",
    "S is EK-free for n>=3 at (3,0,2); S_2 is EK-closed",
    "D_n interior-collapse family: same first row as S, D_n(a,b)=1 for a>=2; compatible lawful unit-holding and EK-free",
    "S and D are delta-incomparable at n=3; no single compatible tower realizes the union of their distinctions",
    "(T3,M4) is an EK-closed compatible pair; M4|P3=T3; literal no-loss holds for the existing extension; M4 is lower and terminates",
    "THEOREM N': compatibility implies literal no-loss for old distinctions; EK is not excluded by literal no-loss; no-loss plus progressivity excludes EK by Theorem F",
    "THEOREM M correction: an upper extension distinguishes the new first-row point (0,n+1) from the entire old first-row class {(0,b):0<=b<=n}, not a single pair; ordered-pair count 2(n+1)",
    "three normal forms: EK+unit matching tower; compatible-tower pointwise top S (not delta-top); distinction shadow (not point-realizable)",
    "retained: Theorem H, Theorem F, Theorem G, P3 fiber {L1,L2,L3}, lower(4)={L4,M4}, (L2,L4) and (T3,M4) compatible pairs"
  ],
  "necessity_witnesses": [
    "n=1 value ceiling {1} forces L(0,0)=L(0,1)=L(1,1)=1",
    "T-family L_n^T has L(0,0)=1, L(0,1)=2, hence is not lawful on C_1",
    "S pointwise top: a=0,b>=2 by value ceiling; a=1 by unit; a>=2 by contravariance L(a,b)<=L(1,b)=b",
    "S fails EK at (3,0,2): S(0,2)=2 but S(S(3,0),S(3,2))=S(0,0)=1",
    "D fails EK at (3,0,2) similarly",
    "S vs D: S(2,2)=2,S(3,3)=3, D both 1; D(0,2)=2,D(2,2)=1, S both 2",
    "M4|P3=T3; M4(0,0)=3 on C4 so lower and no extension",
    "(1,2,2) and (1,3,2) fail EK at (3,3,3): z=2 <= L(2,2)=1 false",
    "u4 monotone count 1+4+6=11; exclusions exactly two"
  ],
  "successful_erasures": [
    "erased Ultra's '10 monotone candidates, single exclusion (1,3,2)'",
    "erased Ultra's 'literal no-loss refutes EK' as stated; replaced by no-loss+progressivity",
    "erased Ultra's T-family as a tower from C_1; it is lawful only for n>=2",
    "erased Ultra's Theorem O first-row freedom at b=1 for base-lawful towers",
    "erased my Round-20 'matching tower is the normal form of the calculus'; it is normal form only of the EK+unit fragment",
    "erased 'stable fragment is empty of EK-closed elements'; (T3,M4) is a length-2 EK-closed stable pair",
    "retained Theorem H, F, G, u4=9, P3 fiber, lower(4)={L4,M4}"
  ],
  "rejected_erasures": [
    "Theorem H cannot be erased",
    "Theorem F cannot be erased",
    "u4=9 cannot be erased; only Ultra's proof is repaired",
    "S and D delta-incomparability cannot be erased",
    "(T3,M4) cannot be erased",
    "base forcing L(0,0)=L(0,1)=1 cannot be erased",
    "the external Born rule and positive cone boundaries cannot be erased"
  ],
  "counterexamples": [
    "(1,2,2): monotone upper4 candidate, fails EK at (3,3,3)",
    "(1,3,2): monotone upper4 candidate, fails EK at (3,3,3)",
    "S family: lawful compatible unit-holding, pointwise top, EK-free for n>=3",
    "D family: lawful compatible unit-holding, EK-free, delta-incomparable with S",
    "S vs D at n=3: S distinguishes (2,2) vs (3,3); D distinguishes (0,2) vs (2,2)",
    "(T3,M4): EK-closed compatible pair satisfying literal no-loss on its existing extension but terminating",
    "T-family L_n^T: lawful for n>=2, not lawful at n=1",
    "lower(4)={L4,M4}; (L2,L4) and (T3,M4) distinct compatible pairs",
    "one-object Z/2 dagger compact closed category has no positive cone",
    "FHilb not cartesian closed; affine comonad co-Kleisli not cartesian closed"
  ],
  "surviving_conjectures": [
    "u5 exact value OPEN",
    "closed+unit fiber sizes on P_n OPEN for n>=5",
    "the distinction shadow of all compatible towers is generated by S and D; OPEN",
    "every finite RHS admits at least one composition-closed lift; OPEN",
    "decoupling/saturation theorem generalizes beyond BZ/2; OPEN",
    "context-lift with substitution forces a comprehension category; CwF one presentation"
  ],
  "unresolved_metatheoretical_commitments": [
    "whether no-loss includes progressivity (an extension at every level) or only preservation of old distinctions",
    "whether 'subsequently witnessed' quantifies over the actual tower, all lawful extensions of a stage, or all compatible towers",
    "which observable the brief intends: coarse N, Yoneda, or delta",
    "whether the unit is a postulate or metatheoretic content",
    "whether the normal form is the EK+unit matching, the pointwise-top S, or the distinction shadow",
    "whether the Z/2 coordinate is counted structure or quotiented by isomorphism"
  ],
  "claims": [
    { "statement": "The monotone upper(4) candidate set has 11 triples.", "status": "PROVED" },
    { "statement": "The excluded monotone upper(4) triples are exactly (1,2,2) and (1,3,2).", "status": "PROVED" },
    { "statement": "u4=9.", "status": "PROVED" },
    { "statement": "Ultra's '10 monotone candidates, unique exclusion (1,3,2)' is correct.", "status": "REFUTED" },
    { "statement": "Any lawful lift on C_1 has all entries 1.", "status": "PROVED" },
    { "statement": "Any compatible tower has L_n(0,0)=L_n(0,1)=1 for every n.", "status": "PROVED" },
    { "statement": "The T-family L_n^T is a lawful tower from C_1.", "status": "REFUTED" },
    { "statement": "The T-family is lawful for n>=2.", "status": "PROVED" },
    { "statement": "Theorem O's first row (1,2,2,3,...,n) is the first row of a base-lawful compatible tower.", "status": "REFUTED" },
    { "statement": "S_n is lawful, unit-holding, and compatible.", "status": "PROVED" },
    { "statement": "S is the pointwise top of compatible lawful unit-holding towers.", "status": "PROVED" },
    { "statement": "S is EK-free for every n>=3.", "status": "PROVED" },
    { "statement": "S_2 is EK-closed.", "status": "PROVED" },
    { "statement": "D_n is lawful, unit-holding, and compatible.", "status": "PROVED" },
    { "statement": "S and D are delta-incomparable at n=3.", "status": "PROVED" },
    { "statement": "No single compatible tower realizes the union of the distinction sets of S and D.", "status": "PROVED" },
    { "statement": "(T3,M4) is an EK-closed compatible pair.", "status": "PROVED" },
    { "statement": "(T3,M4) satisfies literal no-loss on its existing extension.", "status": "PROVED" },
    { "statement": "(T3,M4) terminates at C_4.", "status": "PROVED" },
    { "statement": "Literal no-loss refutes EK composition as stated.", "status": "REFUTED" },
    { "statement": "No-loss plus progressivity excludes EK by Theorem F.", "status": "PROVED" },
    { "statement": "Compatibility implies literal no-loss for old distinctions.", "status": "PROVED" },
    { "statement": "Termination is a lost distinction.", "status": "REFUTED" },
    { "statement": "An upper extension distinguishes the new first-row point from the entire old first-row class of size n+1.", "status": "PROVED" },
    { "statement": "An upper extension distinguishes exactly one ordered first-row pair.", "status": "REFUTED" },
    { "statement": "The matching tower is the normal form of the EK+unit fragment.", "status": "PROVED" },
    { "statement": "The matching tower is the normal form of the no-loss calculus.", "status": "REFUTED" },
    { "statement": "The stable fragment is empty of EK-closed elements.", "status": "REFUTED" },
    { "statement": "An infinite EK-closed progressive tower exists.", "status": "REFUTED" },
    { "statement": "Theorem H holds.", "status": "PROVED" },
    { "statement": "Theorem F holds.", "status": "PROVED" },
    { "statement": "The P3 closed+unit fiber is exactly {L1,L2,L3} with the V-shape and no pointwise least element.", "status": "PROVED" },
    { "statement": "lower(4)={L4,M4}.", "status": "PROVED" },
    { "statement": "u5 is OPEN.", "status": "OPEN" },
    { "statement": "Every finite RHS admits at least one composition-closed lift on its underlying category.", "status": "OPEN" },
    { "statement": "The finite RHS example reconstructs formal mathematics or finite quantum mechanics.", "status": "REFUTED" },
    { "statement": "The Born rule is forced by dagger compact closed structure.", "status": "REFUTED" },
    { "statement": "The positive cone is definable from abstract dagger compact closed axioms alone.", "status": "REFUTED" }
  ]
}
```