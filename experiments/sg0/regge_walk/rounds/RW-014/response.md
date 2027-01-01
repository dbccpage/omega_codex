Let \(x=(12,0,18,0,30,0)\) on edge order \((a_1,b_1,a_2,b_2,a_3,b_3)\), and let \(U(u,v,w)=(u,u,v,v,w,w)\). For a face \(c=(u,v,w)\), write
\[
E_0(c)=x\cdot U(c)=12u+18v+30w.
\]
If an occurrence with coefficient \(q\) on axis \(i\) is reversed, then:

- reversing \(a_i\): \(D_i=-2q\), \(E=E_0-2q\,x_i\);
- reversing \(b_i\): \(D_i=+2q\), \(E=E_0\), since the \(b_i\)-cochain value is \(0\).

Here \(x_1=12,x_2=18,x_3=30\). Sums of breaks are additive in both \(D\) and \(E\).

## 1. Five one-occurrence breaks

### (a) Total \(D=0\), subset-minimal

Take four copies of \(c_5=(1,0,-1)\), each with its \(b_1\)-occurrence reversed, and one copy of \(c_2=(4,-1,-3)\) with its \(a_1\)-occurrence reversed.

- Each \(c_5\) break: \(D=(2,0,0)\), \(E=-18\).
- The \(c_2\) break: \(D=(-8,0,0)\), \(E=-156\).

Totals:
\[
D=(0,0,0),\qquad E=4(-18)-156=-228,\qquad h=\gcd(0,0,0)=0.
\]
The five scalar axis-1 contributions are \((2,2,2,2,-8)\). A subset with only \(+2\)'s cannot sum to zero; a subset containing \(-8\) sums to zero only when it contains all four \(+2\)'s. Hence no nonempty proper subset has total \(D=0\).

The potential orbit is the singleton
\[
-228+0\mathbb Z=\{-228\}.
\]

### (b) Nonzero total \(D\), total gcd distinct from every proper subset gcd

Take five copies of \(c_2=(4,-1,-3)\), each with its \(b_1\)-occurrence reversed.

Each break has
\[
D=(8,0,0),\qquad E=-60.
\]
Thus
\[
D=(40,0,0),\qquad E=-300,\qquad h=40.
\]
For every nonempty proper subset of size \(k\in\{1,2,3,4\}\), the subset-sum gcd is \(8k\in\{8,16,24,32\}\), and every subset-generator gcd is \(8\). The total \(h=40\) differs from all of these.

The potential orbit is
\[
-300+40\mathbb Z.
\]

### Reduced cosets modulo the requested moduli

Modulo \(m\), the orbit \(E+h\mathbb Z\) is summarized by \(E\bmod\gcd(h,m)\), with \(m/\gcd(h,m)\) residues. For \(h=0\), \(\gcd(0,m)=m\), so it is a singleton.

\[
\begin{array}{c|c|c}
m & \text{(a) residue mod }m & \text{(b) }g=\gcd(40,m),\ E\bmod g;\ \#\text{residues}\\
\hline
2  &0  &2,0;1\\
3  &0  &1,0;3\\
4  &0  &4,0;1\\
5  &2  &5,0;1\\
6  &0  &2,0;3\\
8  &4  &8,4;1\\
9  &6  &1,0;9\\
10 &2  &10,0;1\\
12 &0  &4,0;3\\
16 &12 &8,4;2\\
18 &6  &2,0;9\\
24 &12 &8,4;3\\
30 &12 &10,0;3\\
36 &24 &4,0;9\\
40 &12 &40,20;1
\end{array}
\]

## 2. Simultaneous reversal on two axes

Use \(c_1=(2,-1,-1)\) and reverse the \(a_1\)- and \(a_2\)-occurrences simultaneously. The original closed boundary is
\[
B_0=U(c_1)=(2,2,-1,-1,-1,-1),\qquad E_0=-24.
\]
The simultaneous break gives
\[
B_{12}=(-2,2,1,-1,-1,-1),
\]
hence
\[
D=(-4,2,0),\qquad E=-36,\qquad h=2.
\]
The two single breaks are:

- reverse \(a_1\): \(B_1=(-2,2,-1,-1,-1,-1)\), \(D_1=(-4,0,0)\), \(E_1=-72\);
- reverse \(a_2\): \(B_2=(2,2,1,-1,-1,-1)\), \(D_2=(0,2,0)\), \(E_2=12\).

Then
\[
D_1+D_2=(-4,2,0)=D,\qquad E_1+E_2=-60,
\]
whereas \(E=-36\). The discrepancy is exactly the closed-face baseline:
\[
B_1+B_2=B_0+B_{12},\qquad E_1+E_2=E_0+E=-24+(-36)=-60.
\]
Thus:

- boundary corrections add without any extra intermediate boundary;
- adding the two full single-break chains double-counts the closed baseline \(B_0\), contributing the spurious \(-24\) in evaluation;
- adding only the two correction deltas gives \((-48)+(36)=-12\), and \(E_0-12=-36\), with no double-counting.

## 3. Repeated simultaneous subdivision of the broken value-12 and value-18 edges

Use the simultaneous break of §2. The broken \(a_1\)-coefficient is \(-2\), and the broken \(a_2\)-coefficient is \(+1\). Under the already selected cycle-functional subdivision normalization, each broken occurrence propagates over the entire subdivided path.

Let \(a_1\) be replaced by an \(N_1\)-segment path and \(a_2\) by an \(N_2\)-segment path, with integral cochain lifts
\[
\alpha=(\alpha_1,\dots,\alpha_{N_1}),\quad \sum_r\alpha_r=12,
\]
\[
\beta=(\beta_1,\dots,\beta_{N_2}),\quad \sum_s\beta_s=18.
\]
The chain coefficients are \(-2\) on every \(a_1\)-segment and \(+1\) on every \(a_2\)-segment. Every internal boundary coefficient is therefore zero, and
\[
D=(-4,2,0)
\]
is unchanged. Evaluation is independent of the lift:
\[
E=(-2)\sum_r\alpha_r+(+1)\sum_s\beta_s-(1)(30)
=-24+18-30=-36.
\]
Consequently \(h=2\) and the orbit \(-36+2\mathbb Z\) are unchanged. Modulo any even \(m\), the invariant is \(0\bmod 2\) with \(m/2\) residues; modulo odd \(m\) the orbit is all of \(\mathbb Z/m\mathbb Z\).

The intermediate pathwise partial sums are arbitrary:
\[
\phi_0=0,\qquad \phi_r=\sum_{t=1}^r\alpha_t,\qquad \phi_{N_1}=12,
\]
and similarly \(\psi_s\) with \(\psi_{N_2}=18\). Every tuple \((\phi_1,\dots,\phi_{N_1-1})\in\mathbb Z^{N_1-1}\) determines an integral lift. These are pathwise transport partial sums, not a globally defined vertex potential, because the original cochain has nonzero cycle evaluations.

Under two successive six-way subdivisions, \(N_1=N_2=36\). The first equal division gives \(12/6=2\) and \(18/6=3\); a second equal sixth division would require \(2/6\) and \(3/6\), which are not integral. Integral lifts nevertheless exist. For example,
\[
\alpha=(7,5,0,\dots,0),\qquad \beta=(8,7,3,0,\dots,0)
\]
have sums \(12,18\) and contain values not divisible by \(6\), while still preserving \(D,E,h\) and all reduced cosets. If one keeps the first-level equal blocks of sum \(2\) and \(3\), each can be split integrally as, for example, \((1,1,0,0,0,0)\) and \((1,1,1,0,0,0)\); only the intermediate partial sums differ. The same general formula covers any other meaning of “twice” (for instance \(N_1=N_2=4\) for two binary cuts).

## 4. Appended columns after deleting \(c_7\)

After deleting \(c_7\), the remaining columns are
\[
c_1,\dots,c_6,c_8.
\]
They lie in the plane \(\phi(x,y,z)=x+y+z=0\), and in fact
\[
\begin{aligned}
c_1&=c_5+c_6,& c_2&=3c_5+c_6,& c_3&=c_5+3c_6,\\
c_4&=3c_5-c_6,& c_8&=c_5.
\end{aligned}
\]
Thus they generate exactly the saturated rank-2 lattice
\[
L_0=\ker\phi=\mathbb Z(1,0,-1)+\mathbb Z(1,-1,0).
\]

For \(g\in\{8,9,16\}\), append the five columns
\[
\begin{aligned}
v_1&=(1,g-1,0),&
v_2&=(2,g-2,0),&
v_3&=(0,2g,0),\\
v_4&=(1,2g-1,0),&
v_5&=(0,3g,0).
\end{aligned}
\]
Their coordinate sums are \((g,g,2g,2g,3g)\), whose gcd is \(g\). The first two appended vectors have \((p,q)\)-determinant
\[
\det\begin{pmatrix}1&2\\ g-1&g-2\end{pmatrix}=-g\ne0,
\]
so their rank is \(2\), and among five vectors in this two-dimensional \((p,q)\)-plane there are three independent rational relations; in particular the appended relation rank is at least two.

Let \(L=L_0+\sum_{j=1}^5\mathbb Z v_j\). Since \(\phi(L_0)=0\) and \(\phi(L)=g\mathbb Z\),
\[
\mathbb Z^3/L\cong \mathbb Z/g\mathbb Z.
\]
Equivalently:

- total column rank \(=3\);
- \(2\times2\) minor of \(c_5,c_6\) equals \(-1\), so the first two Smith factors are \(1,1\);
- every \(3\times3\) minor is divisible by \(g\) because all columns have coordinate sum divisible by \(g\), and the minor using \(c_5,c_6,v_1\) equals \(\pm g\);
- hence
  \[
  \operatorname{SNF}=(1,1,g);
  \]
- saturation index \(=[\mathbb Z^3:L]=g\);
- \(H_1=\ker\partial_1/\operatorname{im}\partial_2\cong\mathbb Z^3/L\cong\mathbb Z_g\);
- there are \(7+5=12\) formal 2-cells and \(\partial_2\)-rank \(3\), so
  \[
  H_2=\ker\partial_2\cong\mathbb Z^{12-3}=\mathbb Z^9.
  \]

These conclusions hold identically for \(g=8,9,16\), with no hidden smaller Smith factor because \(L_0\) already supplies the saturated plane.

## 5. Formal 3-cell

No concrete fusion or ambiguity between the \(H_2=\mathbb Z^9\) kernel relations and the \(H_1=\mathbb Z_g\) quotient class was exhibited. The two are exactly separated by rank-nullity and the quotient map \(\phi\). A formal 3-cell is therefore refused; introducing one would be an unsupported higher-cell assumption.

## 6. R1/R2 status

The finite five-break examples and appended-column lattices are constructed structures, so they fall under R2 if diagnostic finite constructions count as structure construction. The double-flip consistency check, subdivision-invariance tests and 3-cell refusal are certification/refusal operations outside R1/R2. No lift was needed or selected. No genuine third legitimate operation distinct from certification/refusal was isolated: constructing a countermodel is still construction of a finite symbolic object, while using it to reject a universal claim is certification. The round is therefore mixed/ambiguous rather than a clear new-rule counterexample.

```json
{
  "round": "RW-014",
  "selected_lift": null,
  "alternative_lifts": [],
  "new_terms": [
    "subset-minimal zero-boundary five-break sequence",
    "subset-sum gcd versus subset-generator gcd",
    "cycle-functional multi-edge subdivision lift",
    "repeated equal-sixth subdivision obstruction"
  ],
  "claims": [
    {
      "id": "RW-014-C1",
      "status": "CHECKED",
      "text": "Four c5 b1-breaks plus one c2 a1-break give D=(0,0,0), E=-228, h=0; the scalar contributions (2,2,2,2,-8) have no nonempty proper zero-sum subset."
    },
    {
      "id": "RW-014-C2",
      "status": "CHECKED",
      "text": "Five c2 b1-breaks give D=(40,0,0), E=-300, h=40; proper subset-sum gcds are 8,16,24,32 and every subset-generator gcd is 8, all different from 40."
    },
    {
      "id": "RW-014-C3",
      "status": "CHECKED",
      "text": "Reduced cosets modulo all requested m are tabulated: for E=-228,h=0 they are the singleton E mod m; for E=-300,h=40 they are the class E mod gcd(40,m), with m/gcd(40,m) residues."
    },
    {
      "id": "RW-014-C4",
      "status": "PROVED",
      "text": "For c1 with simultaneous a1 and a2 reversal, D=(-4,2,0), E=-36, h=2; B1+B2=B0+B12, so adding full single-break chains double-counts B0 and its evaluation E0=-24, while boundary corrections add with no extra intermediate boundary."
    },
    {
      "id": "RW-014-C5",
      "status": "CHECKED",
      "text": "Subdividing broken a1 and a2 paths with arbitrary integral lifts summing to 12 and 18 preserves D=(-4,2,0), E=-36, h=2 and all reduced cosets; intermediate pathwise partial sums vary freely."
    },
    {
      "id": "RW-014-C6",
      "status": "CHECKED",
      "text": "Under two six-way subdivisions, equal second-level /6 splits fail because 2/6 and 3/6 are nonintegral; integral lifts containing nonmultiples of 6 exist and preserve the invariants."
    },
    {
      "id": "RW-014-C7",
      "status": "CHECKED",
      "text": "After deleting c7, the remaining columns generate saturated L0=ker(x+y+z). Appending the specified five columns for g=8,9,16 gives rank 3, SNF(1,1,g), saturation index g, H1=Z_g and H2=Z^9."
    },
    {
      "id": "RW-014-C8",
      "status": "CHECKED",
      "text": "No concrete H2/H1 ambiguity was exhibited; a formal 3-cell is refused."
    },
    {
      "id": "RW-014-C9",
      "status": "UNRESOLVED",
      "text": "No genuine R1/R2 counterexample distinct from certification/refusal was established; diagnostic countermodel construction remains classified ambiguously between R2 and certification."
    }
  ],
  "countermodels": [
    "Five-break sequence (2,2,2,2,-8) on axis 1 has total boundary zero but no proper nonempty zero-boundary subset, with E=-228.",
    "Five positive +8 breaks have total gcd 40, distinct from every proper subset-sum gcd (8,16,24,32) and subset-generator gcd (8), with E=-300.",
    "For the double flip of c1, B1+B2=B0+B12; summing full single-break evaluations double-counts the closed baseline E0=-24.",
    "A repeated equal sixth split cannot remain integral at the second level for values 12 and 18, but non-divisible-by-6 integral lifts preserve D,E,h and cosets.",
    "The g=8,9,16 appended-column examples separate H1=Z_g from H2=Z^9 without requiring a 3-cell."
  ],
  "operads": [
    {
      "name": "MultiBreakBoundaryOrbit",
      "scope": "Finite connected directed graphs with abelian Z-valued comparison cochains, formal faces with paired-edge boundaries, single-occurrence breaks, total boundary vector D, evaluation E, and gcd potential orbit E+hZ; includes subset-minimal zero-boundary and subset-gcd tests.",
      "evidence": "RW-014 parts 1-3: five-break constructions, double-flip additivity, and multi-edge subdivision invariance.",
      "open_obligations": "Extend to six or more breaks on mixed axes, repeated occurrences on one face, arbitrary subdivision divisors, and nonabelian composition only if a concrete failure requires it."
    }
  ],
  "antibodies": [
    {
      "name": "RepeatedEqualSixthSplit-NotIntegral",
      "scope": "Broken integer-valued edges with values 12 or 18 under two successive equal six-way subdivisions.",
      "evidence": "First equal split gives 2 and 3; second equal split would require 1/3 and 1/2, while arbitrary sum-preserving integral lifts exist and preserve D,E,h and reduced cosets.",
      "open_obligations": "Classify arbitrary divisors d, uneven repeated subdivisions, simultaneous subdivision of three or more edges, and any positivity or divisibility constraints."
    }
  ],
  "move_class": "ambiguous",
  "move_class_note": "Finite five-break and appended-column constructions count as structure construction (R2); double-flip checks, invariance tests and 3-cell refusal are certification/refusal outside R1/R2. No lift was selected and no clear third legitimate operation distinct from certification/refusal was isolated, so the round mixes R2 with certification and is ambiguous.",
  "ledger_line": "RW-014 [ambiguous]: 5-break minimal D=0,E=-228,h0; D=(40,0,0),E=-300,h40; double flip D=(-4,2,0),E=-36; repeated 6-split preserves D/E/h via integral lifts but equal second split fails; g=8,9,16 give SNF(1,1,g),H1=Z_g,H2=Z^9; 3-cell refused; no new R1/R2 counterexample.",
  "open_obligations": [
    "Extend subset-minimal zero and total-gcd avoidance classification to six or more breaks on multiple axes and repeated face occurrences.",
    "Classify repeated subdivision for arbitrary divisors, uneven subdivisions, three or more simultaneously broken edges, and any positivity/integrality constraints.",
    "Determine whether a genuine H2/H1 fusion ambiguity can occur without assuming higher cells.",
    "Resolve whether diagnostic countermodel construction is genuinely outside R1/R2 or is just R2 plus certification.",
    "State scope limits of MultiBreakBoundaryOrbit and RepeatedEqualSixthSplit-NotIntegral before higher-cell or nonabelian extensions."
  ],
  "next_prompt": "RW-015: SIX-BREAK MIXED-AXIS AND GENERAL-DIVISOR SUBDIVISION TEST. Use graph edges a_i:v0->vi, b_i:vi->v0 (i=1,2,3), edge order (a1,b1,a2,b2,a3,b3), cochain x=(12,0,18,0,30,0), closed-face map U(u,v,w)=(u,u,v,v,w,w), and faces c1=(2,-1,-1), c2=(4,-1,-3), c3=(4,-3,-1), c4=(2,1,-3), c5=(1,0,-1), c6=(1,-1,0), c7=(1,0,0), c8=(1,0,-1). A single-occurrence break reverses one face coefficient; set D_i=coeff(a_i)-coeff(b_i), E=x dot broken chain, h=gcd(D). (1) Construct six breaks on at least two axes with total D nonzero whose h differs from every proper subset-sum and subset-generator gcd; also construct a six-break subset-minimal zero-D sequence. Compute E,h,orbits and reduced cosets modulo m=2,3,4,5,6,7,8,9,10,12,14,15,18,21,25,30,36,45. (2) Simultaneously subdivide broken value-12,18,30 edges into d segments for d=2,3,4,5,7,11, and repeatedly by 3 twice; parameterize all integral lifts, test D,E,h and reduced cosets, and explicitly include non-divisible values and any positivity restriction. (3) Delete c7 and append six columns (p_j,q_j,0) with sum-gcd g=14,15,21,25 and appended relation rank at least three; compute rank, SNF, saturation index, H1, H2 and exact certificates. (4) Introduce a formal 3-cell only if a concrete H2/H1 ambiguity occurs; otherwise refuse. (5) Seek a genuine R1/R2 counterexample distinct from certification/refusal; return at most one operad and one antibody and classify the round."
}
```