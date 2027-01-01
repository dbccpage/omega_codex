## RW-017 — Resolution attempt

### 1. The seven-break \(h=10\) class

The supplied compact ledger does not include the explicit incidence/x-value table for \(c_1,\ldots,c_8\). Therefore a numeric enumeration of face indices and a numeric value of \(E=\sum x(e)\) cannot be certified from the present record. It must not be invented.

What can be fixed without that table is the allocation of the multiset
\[
\{8,8,8,6,-8,-6,-6\}
\]
to the displayed vector \(D=(30,-20,0)\).

The total of all positive entries is
\[
8+8+8+6=30.
\]
Including any negative entry in the first coordinate makes a sum of \(30\) impossible, since \(30\) is already the maximum obtainable from the available positive entries. Likewise, leaving out any positive entry cannot be repaired by negative entries. Hence the first coordinate must receive all four positive entries. The remaining three entries necessarily give
\[
-8-6-6=-20
\]
in the second coordinate. No entry remains for the third coordinate. Thus, apart from permutation of identical copies and a conventional choice of axis names,
\[
D=(30,-20,0)
\quad\Longrightarrow\quad
\begin{cases}
\text{axis 1: }8,8,8,6,\\
\text{axis 2: }-8,-6,-6,\\
\text{axis 3: empty}.
\end{cases}
\]
There is no mixed-sign or three-axis realization of this multiset for that \(D\).

Consequently, every concrete realization must consist of seven distinct face occurrences among \(c_1,\ldots,c_8\) carrying coefficient signs and magnitudes
\[
(+8,+8,+8,+6,-8,-6,-6),
\]
with each positive occurrence assigned to axis 1 and each negative occurrence to axis 2. Each selected face index also carries an occurrence choice \(a\) or \(b\). If \(e(i,o)\) denotes that recorded occurrence and \(x(e(i,o))\) its recorded comparison value, then
\[
E=\sum_{\text{seven selected occurrences}}x(e(i,o)).
\]
The corresponding formal orbit is
\[
E+2\mathbb Z.
\]
Modulo a modulus \(m\), this orbit reduces according to
\[
\gcd(2,m)=
\begin{cases}
2,&m\ \text{even},\\
1,&m\ \text{odd}.
\end{cases}
\]
Exact face-index choices and the numerical value of \(E\) remain **UNRESOLVED** until the explicit \(c_1,\ldots,c_8\), their \(a/b\) occurrences, and the \(x\)-values are supplied compactly. If the recorded incidence lacks the required four magnitude-\(8\) and three magnitude-\(6\) signed occurrences, then no seven-break realization exists and the conditional search in item (2) becomes mandatory; that availability question cannot be settled here.

### 2. Eight breaks with all three coordinates nonzero

A strict class is taken here to mean \(h=\gcd(|D_1|,|D_2|,|D_3|)>1\) and no proper nonempty subset has gcd equal to \(h\); removable same-axis cancellation pairs are excluded.

Assume, as indicated by the recorded magnitude \(8\), that every single-break coefficient satisfies \(|m_i|\le 8\). Suppose eight breaks produce three nonzero coordinates with
\[
D=h(a,b,c),\qquad a,b,c>0,\qquad \gcd(a,b,c)=1.
\]
Taking all breaks belonging to a single coordinate is a proper subset whenever that coordinate is nonzero. Avoiding gcd \(h\) forces \(a,b,c>1\). Taking the breaks from any pair of coordinates forces
\[
\gcd(a,b)>1,\qquad \gcd(a,c)>1,\qquad \gcd(b,c)>1.
\]
Thus \(a,b,c\) are three integers \(>1\), pairwise non-coprime, but with overall gcd \(1\). Each prime can divide at most two of them, so the smallest possible pattern comes from three distinct primes and their pairwise products:
\[
(a,b,c)=\{6,10,15\}
\]
up to order, giving \(a+b+c\ge 31\). Since \(h>1\),
\[
|D_1|+|D_2|+|D_3|\ge 2\cdot 31=62,
\]
which is compatible with eight coefficients of size at most \(8\). However, the smallest coordinate totals are
\[
2(6,10,15)=(12,20,30)
\]
in some order. To form coordinate sums of sizes \(12,20,30\) with terms of magnitude at most \(8\) requires at least
\[
\left\lceil\frac{12}{8}\right\rceil+
\left\lceil\frac{20}{8}\right\rceil+
\left\lceil\frac{30}{8}\right\rceil
=2+3+4=9
\]
break terms, even before accounting for same-axis cancellation. Eight breaks cannot suffice. Any larger triple \(\{a,b,c\}\) only increases the requirement.

Therefore:

> **Conditional theorem.** With at most eight breaks, \(|m_i|\le8\), \(h>1\), and strict subset-gcd avoidance, no class with all three \(D\)-coordinates nonzero exists.

The result excludes genuine strict three-axis escapes. Admissible-looking three-axis assignments must therefore either have \(h=1\), fail subset-gcd avoidance, or contain a removable same-axis cancellation pair. The case \(h=1\) is not an escape from primitive torsion and is left explicitly outside the theorem. If the actual recorded coefficient bound exceeds \(8\), the numerical applicability of the theorem must be recomputed.

### 3. Nonuniform whole-path subdivision

Under whole-path subdivision with positive integral edge lifts and preservation of the path functional
\[
\sum_{\text{subedges}}x(\text{subedge})=x(\text{whole path}),
\]
the evaluation \(E\) of a selected family of breaks is unchanged. Redistribution of an integer correction among subedges remains an integer correction; it does not replace the additive subgroup \(2\mathbb Z\) by \(2W\mathbb Z\). Hence the reduced orbit modulo \(m\) remains determined by
\[
\gcd(2,m),
\]
independently of unequal positive lift counts.

The edgewise division-by-\(6\) construction remains a genuine counterexample only to coordinatewise normalization, not to the whole-path rule. Nonintegral subedge potentials or lift counts that divide coefficients are outside the present scope.

### 4. Added columns to a six-column lattice

Let \(L\subset \mathbb Z^3\) be the six-column lattice with Smith form \(\operatorname{diag}(1,1,g)\) and suppose the induced residue functional is the recorded coordinate sum
\[
s(v)=v_1+v_2+v_3\pmod g.
\]
Adding one column \(v\in\mathbb Z^3\) forms \(L'=L+\mathbb Zv\). Then
\[
\mathbb Z^3/(L+\mathbb Zv)\cong \mathbb Z_g/\langle s(v)\rangle.
\]
Writing
\[
d=\gcd(s(v),g),
\]
we obtain
\[
\mathbb Z^3/(L+\mathbb Zv)\cong \mathbb Z_d.
\]
The classes are therefore:

- \(d=1\): the added column generates the whole cyclic quotient and kills the torsion;
- \(1<d<g\): torsion survives as \(\mathbb Z_d\); the added element has order \(g/d\) in the old quotient;
- \(d=g\), i.e. \(s(v)\equiv0\pmod g\): the added column lies in the old lattice and does not alter \(\mathbb Z_g\);
- \(g=1\): trivial in all cases.

For several added columns \(v^{(1)},\ldots,v^{(r)}\),
\[
\mathbb Z^3/(L+\sum_j\mathbb Zv^{(j)})
\cong\mathbb Z_{\gcd(g,s(v^{(1)}),\ldots,s(v^{(r)}))}.
\]
The statement is presentation-dependent: the Smith form alone does not distinguish which residue functional is “coordinate sum.” That identification is part of the acquired structure.

### 5. R1/R2 test

The prime-pattern argument eliminates an alleged class using only existing arithmetic, which can be viewed as obstruction removal at the level of candidate classes. The lattice calculation uses existing quotient structure. However, the refusal to fabricate the missing \(c_i/x\) data is a certification/refusal operation, not cleanly R1 or R2. No genuine additional progress rule was found. The accepted operation therefore remains ambiguous between obstruction removal and certification, while certification-only moves remain outside the strict R1/R2 dichotomy.

```json
{
  "round": "RW-017",
  "selected_lift": null,
  "alternative_lifts": [],
  "new_terms": [
    "three-axis prime-pair obstruction",
    "same-axis removable cancellation",
    "weighted whole-path orbit invariance",
    "augmented-column reduction gcd"
  ],
  "claims": [
    {
      "id": "RW17-C1",
      "status": "PROVED",
      "text": "For the multiset {8,8,8,6,-8,-6,-6}, D=(30,-20,0) forces all four positive entries into one coordinate, all three negative entries into a second, and leaves the third empty."
    },
    {
      "id": "RW17-C2",
      "status": "UNRESOLVED",
      "text": "Exact face-index/occurrence enumeration and numeric E=sum x(e) for the seven-break h=10 class cannot be certified because the compact record does not contain c1..c8, their a/b occurrences, or their x-values."
    },
    {
      "id": "RW17-C3",
      "status": "PROVED",
      "text": "Conditionally on |m_i|<=8, no eight-break strict class with all three D-coordinates nonzero and h>1 exists: pairwise-noncoprime overall-coprime totals require at least (6,10,15) scaled by h, whose minimal coordinate totals (12,20,30) require at least 2+3+4=9 terms."
    },
    {
      "id": "RW17-C4",
      "status": "ASSUMED",
      "text": "The operative recorded single-break coefficient bound for item (3) is 8."
    },
    {
      "id": "RW17-C5",
      "status": "PROVED",
      "text": "Under integral sum-preserving whole-path subdivision, arbitrary positive nonuniform lift counts leave E and the reduced orbit E+2Z unchanged; modulo m the reduction is governed only by gcd(2,m)."
    },
    {
      "id": "RW17-C6",
      "status": "PROVED",
      "text": "If L has six-column Smith form (1,1,g) and residue functional s(v)=sum coordinates mod g, adding column v gives quotient Z_gcd(s(v),g); adding several columns gives Z_gcd(g,s(v1),...,s(vr))."
    },
    {
      "id": "RW17-C7",
      "status": "UNRESOLVED",
      "text": "No conclusion is possible on whether a seven-break h=10 realization exists in the actual c1..c8 incidence until those data are supplied; item (2)'s fallback is therefore not triggered."
    },
    {
      "id": "RW17-C8",
      "status": "CHECKED",
      "text": "The operations of this round yielded no genuine R1/R2 counterexample beyond previously recorded certification/refusal ambiguity."
    }
  ],
  "countermodels": [
    "For g=6 and an added column with coordinate sum divisible by 6, the torsion Z6 survives unchanged; adding a column need not kill torsion.",
    "For g=6 and an added column with coordinate sum 2, torsion reduces to Z2 rather than zero, showing partial, non-killing reduction.",
    "Coordinatewise edge subdivision divided by 6 remains a counterexample to edgewise normalization, but not to the sum-preserving whole-path invariance rule.",
    "Any eight-break three-axis assignment with h=1 or with a same-axis canceling pair lies outside the strict h>1 theorem and is not a countermodel to it."
  ],
  "operads": [
    {
      "name": "AugmentedTorsionColumnQuotient",
      "scope": "Rank-three integer lattices with recorded six-column Smith form (1,1,g), a designated cyclic residue functional s, and one or more added columns.",
      "evidence": "Exact quotient calculation Z^3/(L+sum Zv_j) = Z_gcd(g,s(v_1),...,s(v_r)).",
      "open_obligations": "General rank and noncyclic torsion; cases where the residue functional is not coordinate sum; interaction with higher cells only if an H2/H1 fusion is witnessed."
    }
  ],
  "antibodies": [
    {
      "name": "EightBreakThreeAxis-NeedsAtLeastNineTerms",
      "scope": "Strict subset-gcd-avoiding classes with eight single-occurrence breaks, h>1, all three D-coordinates nonzero, and |m_i|<=8.",
      "evidence": "Pairwise-gcd prime-pattern bound forces scaled totals at least (6,10,15), hence coordinate magnitudes (12,20,30) and at least nine bounded terms.",
      "open_obligations": "Cases with h=1, with relaxations of subset-gcd avoidance, with removable cancellations admitted, or with recorded coefficients exceeding magnitude 8."
    }
  ],
  "move_class": "ambiguous",
  "move_class_note": "The prime-pattern elimination acts like obstruction removal and the lattice calculation uses existing structure, but the missing c1..c8 refusal is certification outside a clean R1/R2 classification; no new rule was justified.",
  "ledger_line": "RW-017 [ambiguous]: h=10 partition unique abstractly; numeric E blocked by absent c1..c8; no strict 3-axis 8-break class if |m|<=8,h>1; weighted whole-path orbit unchanged; added column gives Z_gcd(sum,g); no new R1/R2.",
  "open_obligations": [
    "Supply compactly the explicit boundaries c1..c8, their face coefficient signs, a/b occurrences, and associated x-values so that the h=10 realizations and exact E can be enumerated.",
    "Determine whether the actual recorded incidence contains the required four magnitude-8 and three magnitude-6 signed occurrences; if not, run the least-cardinality fallback search.",
    "Investigate the excluded h=1 three-axis eight-break case to state precisely what fails or what trivial class exists.",
    "Recompute the eight-break three-axis obstruction if the recorded coefficient bound exceeds 8.",
    "Extend the augmented-column classification to several columns, non-coordinate residue functionals, and noncyclic torsion only when concretely needed.",
    "Continue seeking a genuine R1/R2 counterexample distinct from certification/refusal; do not introduce a 3-cell without a witnessed H2/H1 fusion."
  ],
  "next_prompt": "RW-018: BOUNDARY-TABLE RESOLUTION AND SCOPE OF THE EIGHT-BREAK OBSTRUCTION. (1) First state whether the explicit c1..c8 boundary/occurrence/x table is available in the supplied record. If it is, enumerate every seven-break realization of the multiset {8,8,8,6,-8,-6,-6} for D=(30,-20,0), listing face index, face coefficient sign, a-versus-b occurrence and axis, compute each exact E=sum x(e), and verify the corresponding E+2Z orbit modulo m. If it is not available, record the exact missing fields without inventing values and keep the item UNRESOLVED. (2) Test the excluded h=1 case for eight breaks with all three coordinates nonzero: find a strict example under |m_i|<=8 or prove why no maximal such example exists; explicitly distinguish it from h>1 torsion-reducing escapes. (3) Vary the coefficient bound M=9,10,12 and compute the minimal number of terms forced by pairwise-gcd totals; test whether eight breaks can then give a strict three-axis class without removable same-axis cancellation pairs. (4) Generalize the augmented-column result to two added columns and to a non-coordinate residue functional; verify that only the recorded functional, not the bare Smith form, determines torsion reduction. (5) Continue the R1/R2 search. Do not add a formal 3-cell unless an H2/H1 fusion is concretely witnessed. Return at most one operad and one antibody."
}
```