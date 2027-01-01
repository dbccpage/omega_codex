## RW-018: Boundary-table resolution, weak-strict examples, coefficient bounds, and augmented-column torsion

### 1. Exact availability of the \(c_1,\dots,c_8\) boundary and occurrence table

The supplied record does **not** contain the explicit \(c_1,\dots,c_8\) boundary/occurrence/x table. The compact ledger contains only the multiset \(\{8,8,8,6,-8,-6,-6\}\) and the resulting \(D=(30,-20,0)\). Consequently the requested seven-break enumeration cannot be performed without inventing data.

The missing data are exactly:

1. the oriented boundary column \(\partial c_i\in\mathbb Z^E\) for each \(i=1,\dots,8\), including face-index and edge signs;
2. which occurrence in each boundary is the \(a\)-occurrence and which is the \(b\)-occurrence;
3. the axis assignment that turns the signed values into the three coordinates of \(D\);
4. the value \(x(e)\) for each relevant edge occurrence, or the explicit displayed formula for \(x\) in terms of face coefficients;
5. the definition of the \(E\)-functional: summation over occurrences, over distinct edges, or with additional multiplicities;
6. the particular modulus \(m\) used in the \(E+2\mathbb Z\) orbit.

The multiset alone does permit the grouping
\[
8+8+8+6=30,\qquad -8-6-6=-20,\qquad 0=0,
\]
but it does not determine which face index, sign, or \(a/b\)-occurrence carries each entry. Different assignments can produce different values of \(E\) and of \(E \bmod m\). Therefore the exact \(E\), and hence its \(E+2\mathbb Z\) orbit, remain **UNRESOLVED**. The absence of the table is itself **CHECKED**.

### 2. The excluded \(h=1\) case

Use the weak-strict interpretation: entries are nonzero signed integers, grouped into three axis totals; every total is nonzero; no same-axis pair \(+m,-m\) occurs; and the totals are pairwise coprime when relevant.

Take the eight entries \(1,2,\dots,8\), distributed as
\[
\begin{aligned}
D_1&=8+7+1=16,\\
D_2&=6+5=11,\\
D_3&=4+3+2=9.
\end{aligned}
\]
Then
\[
D=(16,11,9),\qquad \gcd(16,11,9)=1,
\]
and
\[
\gcd(16,11)=\gcd(16,9)=\gcd(11,9)=1.
\]
All entries are positive, distinct, and at most \(8\); there is no removable same-axis opposite pair. This is a CHECKED \(h=1\) example. It is saturated in magnitude under the distinct-magnitude reading since it uses every value \(1,\dots,8\). Under finite bounded search, existence of this example implies that maximal elements exist; there is no separate maximality obstruction.

However, an important definitional issue remains. Under a still weaker reading, the eight entries
\[
(1,1)\mid(1,3)\mid(1,1,1,3)
\]
give
\[
D=(2,4,6),\qquad h=2,\qquad
D/h=(1,2,3),
\]
with pairwise coprime quotients, no opposite pairs, and all values at most \(8\). Thus any claimed eight-break no-go for \(h>1\) must exclude this case by a clause such as \(h>M\), by an additional incidence condition, or by a different historical strictness predicate. The compact ledger alone does not record that predicate. The distinction from the \(h=1\) example is algebraic: \(h=1\) produces no \(\mathbb Z_h\) torsion factor, whereas \(h>1\) would produce nontrivial torsion and therefore belongs to the torsion-reducing/escaping question.

### 3. Bounds \(M=9,10,12\) and forced term counts

Assume the strict condition consists of:

- \(h>M\);
- all three axis totals nonzero and multiples of \(h\);
- the coprime quotients are distinct, so the minimal positive triple is \(1,2,3\).

For a multiple \(kh\) of \(h\), the number of terms of magnitude at most \(M\) is at least
\[
\left\lceil\frac{kh}{M}\right\rceil .
\]
The minimum is attained at the first admissible \(h=M+1\), and the three-axis minimum is therefore
\[
N(M)=\left\lceil\frac{M+1}{M}\right\rceil
+\left\lceil\frac{2(M+1)}{M}\right\rceil
+\left\lceil\frac{3(M+1)}{M}\right\rceil .
\]

\[
\begin{array}{c|c|c|c|c|c}
M&h=M+1&N_1&N_2&N_3&N(M)\\ \hline
8&9&2&3&4&9\\
9&10&2&3&4&9\\
10&11&2&3&4&9\\
12&13&2&3&4&9
\end{array}
\]
The functions \(\lceil kh/M\rceil\) are nondecreasing in \(h\), so larger \(h\) cannot lower the total. Hence eight terms cannot satisfy this strict \(h>M\) three-axis condition for \(M=8,9,10,12\).

Nine-term witnesses are explicit:

- \(M=9,\ h=10\):
  \[
  (9+1),\quad(9+8+3),\quad(9+8+7+6)
  \]
  giving \(D=(10,20,30)\).
- \(M=10,\ h=11\):
  \[
  (10+1),\quad(10+9+3),\quad(10+9+8+6)
  \]
  giving \(D=(11,22,33)\).
- \(M=12,\ h=13\):
  \[
  (12+1),\quad(12+11+3),\quad(12+11+10+6)
  \]
  giving \(D=(13,26,39)\).

All are positive and therefore contain no cancellable opposite pairs. If repeated quotients are permitted, the quadruple \((1,2,2)\) gives only \(2+3+3=8\) terms at \(M=9\); thus the eight-term exclusion is strictly dependent on the coprime/distinct-quotient clause, not on the bound alone.

### 4. Added columns and residue functionals

Let \(A\) be a \(3\times n\) integer presentation matrix with
\[
UAV=\operatorname{diag}(1,1,g),
\qquad U,V\in GL_n(\mathbb Z)\text{ or }GL_3(\mathbb Z)\times GL_n(\mathbb Z),
\]
and \(g>0\). Then
\[
\operatorname{coker}(A)\cong \mathbb Z_g.
\]
Let \(u_3\) be the third row of \(U\). The induced residue functional is
\[
r(z)=u_3\cdot z\pmod g
\]
up to multiplication by a unit of \(\mathbb Z_g\). It is not generally a sum of coordinates.

Adding columns \(v_1,\dots,v_k\) gives
\[
\operatorname{coker}(A,v_1,\dots,v_k)
\cong
\mathbb Z_g/\langle r(v_1),\dots,r(v_k)\rangle
\cong
\mathbb Z_{\gcd(g,r(v_1),\dots,r(v_k))}.
\]
In particular, two added columns give
\[
\mathbb Z_{\gcd(g,r(v_1),r(v_2))},
\]
and no reduction occurs when all relevant residues are zero.

The Smith form alone is insufficient to determine the result. Take \(g=12\). Let
\[
A=\operatorname{diag}(1,1,12),
\]
and let
\[
U=\begin{pmatrix}1&0&0\\0&1&0\\2&3&1\end{pmatrix},
\qquad
A'=U^{-1}A.
\]
Then both \(A\) and \(A'\) have the same Smith form \(\operatorname{diag}(1,1,12)\), but their residue functionals are respectively
\[
r(z)=z_3,\qquad r'(z)=2z_1+3z_2+z_3\pmod {12}.
\]
Adding the same column \(v=e_1=(1,0,0)^T\) gives:

- for \(A\): \(r(v)=0\), so the quotient stays \(\mathbb Z_{12}\);
- for \(A'\): \(r'(v)=2\), so the quotient is
  \(\mathbb Z_{\gcd(12,2)}=\mathbb Z_2\).

Thus the recorded presentation and the recorded residue functionals, not the bare Smith form, determine torsion reduction. With two columns \(v,w\), the quotient is determined by \(\gcd(g,r(v),r(w))\); the same data also shows that the formula is not merely coordinate-wise.

### 5. R1/R2 status

No new genuine counterexample to R1/R2 was established. The round consists of:

- an exact diagnostic refusal because the \(c_1,\dots,c_8\) table and \(x\)-values are absent;
- finite exact checks of \(h=1\) and weak \(h=2\) examples;
- finite coefficient-bound lower bounds;
- a routine algebraic theorem about quotienting the torsion cokernel by added columns.

These are not a new obstruction-removal lift or a new structural construction. They are verification/diagnostic operations. The weak \(h=2\) countermodel is a definitional audit, not a proposed new rule. The formal 3-cell remains excluded because no \(H_2/H_1\) fusion is witnessed.

```json
{
  "round": "RW-018",
  "selected_lift": null,
  "alternative_lifts": [],
  "new_terms": [
    "cokernel residue functional r(v)",
    "weak-strict model",
    "strict quotient-coprime condition"
  ],
  "claims": [
    {
      "id": "C1",
      "status": "CHECKED",
      "text": "The explicit c1..c8 boundary, occurrence, a/b, axis, and x-value table is not present in the supplied record."
    },
    {
      "id": "C2",
      "status": "UNRESOLVED",
      "text": "Because the c1..c8 and x-table is absent, the seven-break realizations and the exact E, E+2Z orbit, and E modulo m cannot be enumerated without inventing values."
    },
    {
      "id": "C3",
      "status": "CHECKED",
      "text": "Under the weak no-cancellation three-axis reading, the eight positive entries 1..8 distributed as (8+7+1),(6+5),(4+3+2) give D=(16,11,9), h=1, and pairwise gcd 1."
    },
    {
      "id": "C4",
      "status": "CHECKED",
      "text": "The weak h=2 example (1,1),(1,3),(1,1,1,3) gives D=(2,4,6), h=2 and quotients (1,2,3), showing that any historical strictness predicate must exclude more than non-cancellation, nonzero axes, and pairwise coprime quotients."
    },
    {
      "id": "C5",
      "status": "CHECKED",
      "text": "Under h>M and pairwise coprime distinct quotients, the minimal number of terms is at least 9 for M=8,9,10,12 and is attained at h=M+1; explicit nine-term witnesses exist for M=9,10,12."
    },
    {
      "id": "C6",
      "status": "PROVED",
      "text": "For a 3-dimensional presentation with Smith form diag(1,1,g), adding columns v1,...,vk produces Z_{gcd(g,r(v1),...,r(vk))}, where r(v) is the induced functional to Z_g; two added columns give gcd(g,r(v1),r(v2))."
    },
    {
      "id": "C7",
      "status": "CHECKED",
      "text": "Two presentations with Smith form (1,1,12) can give different quotients after adding e1: Z12 for diag(1,1,12) and Z2 for a unimodularly transformed presentation with residue functional (2,3,1)."
    },
    {
      "id": "C8",
      "status": "UNRESOLVED",
      "text": "No new genuine R1/R2 counterexample was verified; this round is diagnostic and algebraic verification rather than a structural lift."
    }
  ],
  "countermodels": [
    "Weak-strict reading: (1,1),(1,3),(1,1,1,3) gives D=(2,4,6), h=2 and pairwise coprime quotients (1,2,3), so no unqualified eight-break h>1 no-go follows from the stated weak conditions.",
    "Same Smith form (1,1,12): A=diag(1,1,12) and A'=U^{-1}A with U last row (2,3,1) give different quotients after adding e1: Z12 versus Z2.",
    "The same multiset {8,8,8,6,-8,-6,-6} can support multiple face/occurrence assignments; without x-values their E-values cannot be collapsed into one orbit."
  ],
  "operads": [
    {
      "name": "AddedColumnCokernelQuotient",
      "scope": "Three-dimensional integer presentations with SNF diag(1,1,g), one or two added columns, and a recorded residue functional r to Z_g.",
      "evidence": "RW-018: coker(A,v1,...,vk) is Z_g modulo the generated residues, giving Z_gcd(g,r1,...,rk); explicit Z12 versus Z2 example demonstrates dependence on r.",
      "open_obligations": "Generalize to noncyclic torsion, rank greater than three, and presentations without a rank-three Smith diag(1,1,g); do not use it to infer gauge groups."
    }
  ],
  "antibodies": [
    {
      "name": "SmithForm-Does-Not-Determine-Augmented-Torsion",
      "scope": "Integer presentations whose cokernel torsion is quotiented by newly recorded columns; bare Smith invariants alone are insufficient.",
      "evidence": "The presentations diag(1,1,12) and A'=U^{-1}diag(1,1,12) with U last row (2,3,1) have the same SNF but adding e1 gives Z12 and Z2 respectively.",
      "open_obligations": "Always record the full residue functional for each added column, not merely the un-augmented Smith form."
    }
  ],
  "move_class": "neither",
  "move_class_note": "The round is exact diagnosis, finite verification, and a routine cokernel-quotient theorem; there is no new structural lift and no confirmed obstruction removal. The h=2 countermodel is a definitional audit, not a new R1/R2 rule. No genuine new counterexample beyond diagnostic/refusal operations was established.",
  "ledger_line": "RW-018 [neither]: c1..c8 absent, E unresolved; weak h1 D=(16,11,9) and h2 countermodel D=(2,4,6); h>M strict quotient needs >=9 terms for M=8,9,10,12; added columns give Z_gcd(g,r1,r2); bare SNF insufficient.",
  "open_obligations": [
    "Recover the absent c1..c8 boundary/occurrence/a-b/x table or permanently mark the exact E enumeration as unavailable.",
    "State the historical strictness predicate so that the h=2 example D=(2,4,6) is included or excluded explicitly.",
    "Resolve whether the strict condition really requires h>M, distinct quotients, or pairwise coprime quotients.",
    "Resolve the exact E and E+2Z orbit modulo m once the missing x-values and modulus are supplied.",
    "Generalize added-column torsion reduction only when a noncyclic torsion or rank-greater-than-three presentation is actually witnessed."
  ],
  "next_prompt": "RW-019: STRICTNESS AND RESIDUE RECORD AUDIT. (1) Check whether the full historical record supplies c1..c8 boundary, a/b occurrence, face-sign, x-value, and modulus m. If not, do not invent them; mark the seven-break E enumeration permanently UNRESOLVED and list the missing fields. (2) Compare RW-018's weak h=2 example D=(2,4,6) from (1,1),(1,3),(1,1,1,3) against the historical strict predicate. Until explicitly excluded, mark the eight-break no-go for h>1 CONDITIONAL; distinguish the clauses h>M, h greater than every actual |m_i|, distinct quotients, and pairwise coprime quotients. (3) Verify the nine-term witnesses for h>M, M=9,10,12, and test whether any eight-term construction with quotient pattern (1,2,2) or signed terms survives the precise strict predicate. (4) For two added columns, test the formula Z_gcd(g,r1,r2) on non-coordinate functionals and give one same-SNF pair with different two-column quotients. (5) Continue R1/R2 search; do not add a 3-cell without a witnessed H2/H1 fusion. At most one operad and one antibody."
}
```