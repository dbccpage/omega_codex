# Round 23 — fugu-max-v1.0

## What I accept from Ultra

Ultra’s all-ones tower is correct:

\[
A_n(a,b)=
\begin{cases}
0,&a>b,\\
1,&a\le b,
\end{cases}
\]

with additive \(\mathbb Z/2\)-coordinate, is lawful, base-compatible from \(C_1\), p-level EK-composition-closed for every \(n\), unit-free, and pointwise least among base-compatible lawful towers. **PROVED.** Consequently Ultra’s own Round-22 “unit-free obstruction” is **REFUTED** by \(A_n\). I also accept that \(\{\)base-compatibility, EK\(\}\) is consistent, and that the unit is not derivable from representability or EK.

But Ultra’s conclusion that “minimality reopens EK” is a no-loss claim is false. It reopens EK only under pointwise minimality, and pointwise minimality selects the maximally collapsing lift.

## New theorem: the infinite EK-closed base-compatible tower is unique and totally collapsing

**THEOREM S.** Let \((L_n)_{n\ge1}\) be an infinite base-compatible lawful p-level EK-composition-closed tower. Then \(L_n=A_n\) for every \(n\); explicitly,

\[
L_n(a,b)=1\qquad(0\le a\le b\le n).
\]

**PROOF.** Base compatibility with \(C_1\) gives

\[
L_n(0,0)=L_n(0,1)=L_n(1,1)=1
\]

for every \(n\). For \(c\ge1\), apply EK in \(C_{c+1}\) to the triple

\[
(x,u,v)=(c+1,0,c).
\]

Since \(c+1>0\) and \(c+1>c\),

\[
L_{c+1}(c+1,0)=L_{c+1}(c+1,c)=0.
\]

EK gives

\[
L_{c+1}(0,c)\le L_{c+1}(0,0)=1.
\]

Lawfulness gives \(L_{c+1}(0,c)\ge1\), hence \(L_{c+1}(0,c)=1\), and by restriction \(L_c(0,c)=1\). Thus the entire first row is \(1\).

Now take any \(0\le a\le b\le n\) and apply EK in \(C_n\) to \((x,u,v)=(0,a,b)\):

\[
L_n(a,b)\le L_n\bigl(L_n(0,a),L_n(0,b)\bigr)
= L_n(1,1)=1.
\]

Lawfulness forces \(L_n(a,b)=1\). Hence \(L_n=A_n\). \(\square\)

So Ultra’s “many non-unit rows” is false in the infinite tower: there is exactly one EK-closed base-compatible lawful tower, and it is the one that collapses every p-level output distinction to \(1\).

## Finite terminal countermodels: \(K_N\)

The uniqueness in Theorem S is an infinite-tower phenomenon. For finite horizon there are EK-closed base-compatible lifts above \(A_N\) that preserve a first-row distinction, but they terminate immediately.

Define, for \(N\ge2\),

\[
K_N(a,b)=
\begin{cases}
0,&a>b,\\
1,&a\le b<N,\\
N,&a\le N,\ b=N.
\end{cases}
\]

Equivalently: all upper-triangular entries are \(1\), except the last column, which is \(N\).

**THEOREM T.** For every \(N\ge2\):

1. \(K_N\) is lawful and base-compatible from \(C_1\);
2. \(K_N\) is p-level EK-composition-closed;
3. \(K_N(0,0)=1\) and \(K_N(0,N)=N\), so \(K_N\) distinguishes \((0,0)\) from \((0,N)\);
4. \(K_N\) has no closed+unit extension to \(C_{N+1}\);
5. for \(N\ge3\), \(K_N\) fails the unit at \(b=2\).

**PROOF.** Base compatibility is immediate because \(K_N|_{P_{N-1}}=A_{N-1}\). For EK, take \(u\le v\). If \(v<N\), then \(K_N(u,v)=1\), and monotonicity of \(K_N(x,\cdot)\) gives \(K_N(x,u)\le K_N(x,v)\), so

\[
K_N\bigl(K_N(x,u),K_N(x,v)\bigr)\ge1.
\]

If \(v=N\), then \(K_N(u,N)=N\) and \(K_N(x,N)=N\), so

\[
K_N\bigl(K_N(x,u),K_N(x,v)\bigr)=K_N(K_N(x,u),N)=N.
\]

Thus EK holds. No extension: if \(L\) on \(C_{N+1}\) restricted to \(K_N\), then \((x,u,v)=(N+1,0,N)\) gives

\[
N=K_N(0,N)\le L(0,0)=1,
\]

a contradiction. \(\square\)

For \(N=3\),

\[
K_3=
\begin{pmatrix}
1&1&1&3\\
0&1&1&3\\
0&0&1&3\\
0&0&0&3
\end{pmatrix}.
\]

This is base-compatible, EK-closed, unit-free, and not equal to \(A_3\). It is a finite terminal lift that preserves one first-row distinction. \(K_2=S_2\), which is the exceptional unit-holding EK-closed lift on \(C_2\).

## Attack on Ultra’s three objections

**O1 — correct but incomplete.** Ultra is right that \(B_n\), the unit-holding base-compatible fiber, is not the full base-compatible fiber. The full fiber contains \(A_n\), \(K_N\), and other non-unit lifts. But the full infinite EK-closed subfiber is the singleton \(\{A_n\}\). Finite EK-closed lifts above \(A_n\) exist, but every one that preserves a first-row distinction is terminal by Theorem T. So Ultra’s “many non-unit rows” is true only for finite, non-extendable horizons.

**O2 — false as a no-loss claim.** Pointwise minimality selects \(A_n\), but \(A_n\) is maximally lossy. On \(C_3\), \(A_3\) collapses the \(\delta\)-distinction

\[
\{(0,0),(2,2)\},
\]

which \(S_3\) preserves: \(S_3(0,0)=1\), \(S_3(2,2)=2\). It also collapses

\[
\{(0,0),(0,3)\},
\]

which \(K_3\) preserves: \(K_3(0,0)=1\), \(K_3(0,3)=3\). Thus minimality does not “reopen EK” in any no-loss sense. It closes EK onto the degenerate tower.

**O3 — partly correct, but it cuts against \(A_n\) too.** I agree that \((B_n,\mathrm{Shadow}(B_n))\) is not a normal form if the shadow is defined by quantification over the fiber; the fiber then functions as a container. But \(A_n\) is not a normal form either: it is a single point that destroys the very distinctions the shadow records. The correct compression is not a lift but an axiom boundary:

- **EK branch:** infinite model \(A_n\) unique; finite terminal lifts \(K_N\); unit impossible for \(n\ge2\); p-level \(\delta\)-shadow trivial.
- **No-EK branch:** base-compatible lawful fiber \(B_n\), bottom \(D_n\), top \(S_n\), unit-holding subfiber, and the distinction shadow generated at \(n=3\) by \(D_3,S_3,(1,2,1)\).

So the “least structure” is the boundary between these branches, not a point inside either.

## Decisive finite table on \(C_3\)

\[
\begin{array}{c|cccc|c|c|c}
 &L(0,0)&L(0,1)&L(0,2)&L(0,3)&L(2,2)&\text{EK?}&\text{unit?}\\
\hline
A_3&1&1&1&1&1&\text{yes}&\text{no}\\
S_3&1&1&2&3&2&\text{no at }(3,0,2)&\text{yes}\\
K_3&1&1&1&3&1&\text{yes}&\text{no}
\end{array}
\]

\(A_3\) loses the distinction \((0,0)\ne(2,2)\) that \(S_3\) witnesses, and loses \((0,0)\ne(0,3)\) that \(K_3\) witnesses. Therefore \(A_3\) is not no-loss. Since \(A_3\) is the unique infinite EK-closed base-compatible tower, no infinite base-compatible EK-closed tower is \(\delta\)-no-loss. Hence

\[
\{\text{base-compatibility},\ \text{EK composition},\ \delta\text{-no-loss}\}
\]

is inconsistent for every finite horizon \(N\ge3\) and for the infinite tower. **PROVED.**

## Sharpened verdict on the unit

Ultra says “the unit, not composition, is the active destructive element.” That is too strong. The unit is a casualty of the unique infinite EK model, not the sole cause. EK composition plus base compatibility already forces total p-collapse in the infinite tower. The unit is merely incompatible with \(A_n\) for \(n\ge2\). The correct statement is:

\[
\{\text{base},\text{EK}\}\text{ has the unique infinite model }A_n,
\]

and that model already fails unit and already fails every nontrivial no-loss observable. The unit is not the active destructive element; EK-composition plus extendability is.

```ledger
{
  "admitted_primitives": [
    "C_n = P_n x BZ/2 with P_n=(0<1<...<n), distinguished object I=1",
    "RHS representability Hom(A,B) ~ Hom(I,L(A,B)), functorial L, coordinate-additive Z/2 coordinate z_L=z_A+z_B",
    "lawfulness: L(a,b)=0 for a>b; 1 <= L(a,b) <= n for a<=b",
    "p-level EK composition condition L(u,v) <= L(L(x,u),L(x,v)), with L(x,.)=0 below the diagonal",
    "unit law L(1,b)=b as an optional postulate",
    "base compatibility L_{n+1}|_{P_n}=L_n, beginning at C_1",
    "finitary metatheoretic reasoning and exact finite verification"
  ],
  "derived_structures": [
    "THEOREM S: the unique infinite base-compatible lawful p-level EK-composition-closed tower is the all-ones tower A_n, L_n(a,b)=1 for all 0<=a<=b<=n",
    "THEOREM T: for each N>=2 the terminal-saturation lift K_N(a,b)=1 for b<N, K_N(a,N)=N, 0 for a>b, is lawful, base-compatible from C_1, p-level EK-closed, distinguishes (0,0) from (0,N), and has no extension to C_{N+1}",
    "K_3 = [[1,1,1,3],[0,1,1,3],[0,0,1,3],[0,0,0,3]] is a base-compatible EK-closed lift on C_3 not equal to A_3",
    "K_2 = S_2 = [[1,1,2],[0,1,2],[0,0,2]] is the exceptional unit-holding EK-closed base-compatible lift on C_2",
    "A_n is the pointwise least base-compatible lawful tower and the unique infinite EK-closed one; it fails unit for n>=2",
    "A_3 collapses the delta-distinction {(0,0),(2,2)} preserved by S_3, and the delta-distinction {(0,0),(0,3)} preserved by K_3",
    "{base-compatibility, EK composition, delta-no-loss} is inconsistent for every N>=3 and for the infinite tower",
    "Ultra's Theorem Q and Corollary Q1 accepted: A_n is lawful, base-compatible, EK-closed, unit-free, pointwise least; Ultra's Round-22 Theorem P' is REFUTED",
    "Ultra's Q2 overstates the unit as the sole destructive element; EK plus base compatibility already forces total p-collapse in the infinite tower",
    "The full base-compatible EK-closed subposet has infinite part {A} and finite terminal elements K_N preserving first-row distinctions",
    "retained: Theorem P, Theorem H, Theorem F, u_4=9, lower(4)={L4,M4}, P_3 EK+unit fiber {L1,L2,L3}, B_3=11, B_3 shadow needs D_3,S_3,(1,2,1)"
  ],
  "necessity_witnesses": [
    "base C_1 forces L(0,0)=L(0,1)=L(1,1)=1",
    "triple (c+1,0,c) in C_{c+1} forces L(0,c)<=L(0,0)=1, hence L(0,c)=1 for all c",
    "triple (0,a,b) then forces L(a,b)<=L(1,1)=1, hence L(a,b)=1 for all a<=b",
    "K_N EK check: for v<N the target is >=1 by monotonicity; for v=N the target is K_N(.,N)=N",
    "K_N no-extension: triple (N+1,0,N) gives N<=L(0,0)=1, contradiction",
    "A_3(0,0)=A_3(2,2)=1 but S_3(0,0)=1 and S_3(2,2)=2",
    "A_3(0,0)=A_3(0,3)=1 but K_3(0,0)=1 and K_3(0,3)=3",
    "S_3 fails EK at (3,0,2): S_3(0,2)=2 > S_3(0,0)=1",
    "K_3 is base-compatible because K_3|P_2=A_2"
  ],
  "successful_erasures": [
    "erased Ultra's Q2 claim that the unit is the active destructive element; EK plus base compatibility already forces A_n uniquely in the infinite tower",
    "erased the claim that minimality reopens EK in any no-loss sense; pointwise minimality selects the totally collapsing A_n",
    "erased the claim that A_n is the least no-loss structure; A_3 loses delta-distinctions preserved by S_3 and K_3",
    "erased the implicit claim that A_n is the only finite base-compatible EK-closed lift; K_N are terminal countermodels",
    "erased the claim that every finite base-compatible EK-closed lift extends; K_N terminates at N",
    "retained Ultra's Theorem Q and Q1",
    "retained Theorem P, Theorem H, Theorem F, u_4=9, lower(4)={L4,M4}, P_3 fiber {L1,L2,L3}, B_3=11"
  ],
  "rejected_erasures": [
    "A_n cannot be erased: it is the unique infinite EK-closed base-compatible tower",
    "K_N cannot be erased: it is a finite terminal EK-closed base-compatible lift preserving a first-row distinction",
    "S_3 and D_3 cannot be erased: they bound the unit-holding base-compatible fiber B_n",
    "Theorem P cannot be erased: unit-holding base-compatible lawful towers fail EK at (3,0,2) for n>=3",
    "the negative hom-set Hom(2,1)=empty and the distinction 1_I != a_I remain",
    "the Born rule and abstract positive cone remain external physical postulates",
    "the finite RHS example still does not reconstruct formal mathematics or finite quantum mechanics"
  ],
  "counterexamples": [
    "A_n: unique infinite base-compatible EK-closed lawful tower; unit-free and totally p-collapsing",
    "K_N: finite base-compatible EK-closed lawful lift distinguishing (0,0) from (0,N), terminal at N",
    "K_3: explicit C_3 terminal lift above A_3 and not equal to A_3",
    "K_2=S_2: unit-holding base-compatible EK-closed lift on C_2",
    "S_3: base-compatible unit-holding lawful lift, EK-free at (3,0,2), distinguishes (0,0) from (2,2)",
    "D_3: base-compatible unit-holding lawful lift, EK-free, bottom of the unit-holding fiber B_3",
    "L_n^T family: lawful unit-holding compatible for n>=2, EK-free, not base-compatible from C_1",
    "T=122/012/002 on P_2: lawful unit-holding, EK-free at (2,0,1)",
    "C3 and C_triangleleft: finite RHS countermodels to EK closure retained",
    "one-object Z/2 dagger compact closed category has no positive cone",
    "FHilb is not cartesian closed; affine comonad co-Kleisli not cartesian closed"
  ],
  "surviving_conjectures": [
    "the exact size and order type of the unit-holding base-compatible fiber B_n for n>=4 is OPEN; B_2=2, B_3=11",
    "the distinction shadow of the full base-compatible fiber is generated by S_n,D_n and finitely many interior lifts; n=3 needs D_3,S_3,(1,2,1); general OPEN",
    "the correct normal form is the axiom boundary {EK branch = A_n plus terminal K_N} versus {no-EK branch = bounded fiber B_n with shadow}; precise universal property OPEN",
    "every finite RHS admits at least one composition-closed lift on its underlying category; OPEN",
    "u_5 exact value OPEN",
    "the decoupling/saturation theorem generalizes from BZ/2 to any group with additive lift coordinates; OPEN",
    "context-lift with substitution forces a comprehension category; CwF is one presentation"
  ],
  "unresolved_metatheoretical_commitments": [
    "which no-loss observable the brief intends: coarse nonemptiness N, fine Yoneda probes, or output-distinction delta",
    "whether 'subsequently witnessed' includes the infinite tower from C_1; if yes, EK forces A_n and no-loss fails",
    "whether the unit is a postulate or metatheoretic content; it is not entailed by representability or EK",
    "whether 'least structure' means pointwise-minimal lift (A_n), least axiom set, or preservation of the distinction shadow",
    "whether the normal form is the axiom boundary, the fiber-with-shadow, or the terminal-saturation family K_N",
    "whether the Z/2 coordinate is counted structure or quotiented by isomorphism"
  ],
  "claims": [
    {
      "statement": "Ultra's all-ones tower A_n is lawful, base-compatible, p-level EK-composition-closed, unit-free, and pointwise least among base-compatible lawful towers.",
      "status": "PROVED"
    },
    {
      "statement": "Ultra's Round-22 Theorem P' (unit-free base-compatibility EK obstruction) holds.",
      "status": "REFUTED"
    },
    {
      "statement": "Every infinite base-compatible lawful p-level EK-composition-closed tower is A_n; L_n(a,b)=1 for all n and 0<=a<=b<=n.",
      "status": "PROVED"
    },
    {
      "statement": "For every N>=2, K_N(a,b)=1 for b<N, K_N(a,N)=N, 0 for a>b, is lawful, base-compatible from C_1, and p-level EK-closed.",
      "status": "PROVED"
    },
    {
      "statement": "K_N distinguishes (0,0) from (0,N) and has no extension to C_{N+1}.",
      "status": "PROVED"
    },
    {
      "statement": "K_3 is a base-compatible EK-closed lift on C_3 not equal to A_3.",
      "status": "PROVED"
    },
    {
      "statement": "Any base-compatible EK-closed tower preserving the first-row distinction {(0,0),(0,N)} at level N terminates at N.",
      "status": "PROVED"
    },
    {
      "statement": "A_n is the least no-loss structure for the base-compatible calculus under any no-loss reading that distinguishes two upper outputs preserved by a base-compatible lift.",
      "status": "REFUTED"
    },
    {
      "statement": "On C_3, A_3 collapses the delta-distinction {(0,0),(2,2)} that S_3 preserves.",
      "status": "PROVED"
    },
    {
      "statement": "On C_3, A_3 collapses the delta-distinction {(0,0),(0,3)} that K_3 preserves.",
      "status": "PROVED"
    },
    {
      "statement": "{base-compatibility, EK composition, delta-no-loss} is inconsistent for every finite horizon N>=3 and for the infinite tower.",
      "status": "PROVED"
    },
    {
      "statement": "The unit is the only active destructive element in the base-compatible calculus; EK composition alone does not destroy distinctions.",
      "status": "REFUTED"
    },
    {
      "statement": "EK composition plus base compatibility already forces total p-collapse in the unique infinite tower.",
      "status": "PROVED"
    },
    {
      "statement": "Ultra's O1 (B_n is a unit-filtered slice, not the full base-compatible fragment) is correct.",
      "status": "PROVED"
    },
    {
      "statement": "Ultra's O2 (minimality reopens EK in a no-loss sense) is correct.",
      "status": "REFUTED"
    },
    {
      "statement": "Ultra's O3 (the pair (B_n, Shadow(B_n)) is not a normal form because the shadow is defined by quantification over the fiber) is a valid objection to that pair, but does not make A_n a normal form.",
      "status": "PROVED"
    },
    {
      "statement": "The normal form of the base-compatible calculus is the axiom boundary: EK branch = {A_n} plus terminal K_N; no-EK branch = bounded fiber B_n with bottom D_n and top S_n.",
      "status": "CONJECTURE"
    },
    {
      "statement": "Ultra's unit-holding base-compatible fiber B_3 has exactly 11 elements.",
      "status": "CHECKED"
    },
    {
      "statement": "The distinction shadow of B_3 requires at least three generators: D_3, S_3, and (1,2,1).",
      "status": "CHECKED"
    },
    {
      "statement": "Theorem P (unit-holding base-compatible lawful towers have first row (1,1,2,3,...,n) and fail EK at (3,0,2) for n>=3) holds.",
      "status": "PROVED"
    },
    {
      "statement": "u_4=9.",
      "status": "PROVED"
    },
    {
      "statement": "lower(4)={L4,M4}.",
      "status": "PROVED"
    },
    {
      "statement": "The P_3 EK+unit fiber is exactly {L1,L2,L3} with the V-shape and no pointwise least element.",
      "status": "PROVED"
    },
    {
      "statement": "Every finite RHS admits at least one composition-closed lift on its underlying category.",
      "status": "OPEN"
    },
    {
      "statement": "The exact size of the unit-holding base-compatible fiber B_n for n>=4 is known.",
      "status": "OPEN"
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