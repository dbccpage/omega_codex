## RW-013: four-break orbits, repeated subdivision, five added columns, and refusal of a 3-cell

Let the graph edges be ordered as \((a_1,b_1,a_2,b_2,a_3,b_3)\), with \(a_i:v_0\to v_i\), \(b_i:v_i\to v_0\), and canonical additive 1-cochain
\[
x=(12,0,18,0,30,0).
\]
For a closed formal face coefficient \((u,v,w)\), put
\[
U(u,v,w)=(u,u,v,v,w,w).
\]
Then
\[
x\cdot U(u,v,w)=12u+18v+30w=:L(u,v,w).
\]

A single-occurrence break reverses one of the two occurrences belonging to one cycle axis. With sign convention
\[
D_i=\operatorname{coeff}(a_i)-\operatorname{coeff}(b_i),
\]
if the \(i\)-th coefficient of a face is \(c_i\in\mathbb Z\), then:

- reversing its occurrence on \(a_i\) gives \(D_i=-2c_i\) and \(E=L-2d_i c_i\);
- reversing its occurrence on \(b_i\) gives \(D_i=2c_i\) and \(E=L\);

where \(d=(12,18,30)\), and \(E=x\cdot(\text{broken chain})\). For a collection of breaks with total boundary \(D=(D_1,D_2,D_3)\), integer vertex-potential changes alter \(E\) by the subgroup
\[
h\mathbb Z,\qquad h:=\gcd(D_1,D_2,D_3),
\]
with \(\gcd(0,0,0)=0\). Thus the potential orbit is \(E+h\mathbb Z\). Modulo \(m\), this reduces to the coset
\[
E+\gcd(h,m)\mathbb Z\pmod m.
\]

### 1. Four-face one-occurrence breaks

The faces are
\[
\begin{aligned}
c_1&=(2,-1,-1),&c_2&=(4,-1,-3),&c_3&=(4,-3,-1),&c_4&=(2,1,-3),\\
c_5&=(1,0,-1),&c_6&=(1,-1,0),&c_7&=(1,0,0),&c_8&=(1,0,-1).
\end{aligned}
\]
(\(c_8=c_5\) as columns, but they are distinct face records.)

#### A. Total \(D=0\), no zero singleton or proper pair

Use \(c_1,c_2,c_3,c_5\) on axis \(3\):

- \(c_1\): reverse \(a_3\), giving \(D=(0,0,2)\), \(E=-24+60=36\);
- \(c_3\): reverse \(a_3\), giving \(D=(0,0,2)\), \(E=-36+60=24\);
- \(c_5\): reverse \(a_3\), giving \(D=(0,0,2)\), \(E=-18+60=42\);
- \(c_2\): reverse \(b_3\), giving \(D=(0,0,-6)\), \(E=-60\).

Hence
\[
D=(0,0,0),\qquad E=42,\qquad h=0,
\]
and the orbit is the singleton \(42+0\mathbb Z=\{42\}\). Every singleton is nonzero, and every pair has third component in \(\{4,-4\}\), never \(0\); even every proper triple is nonzero.

#### B. Nonzero total \(D\), with joint gcd different from every proper subset-lattice gcd

Use \(c_1,c_2,c_3,c_4\) on axis \(1\), reversing \(b_1\) in each case:
\[
\begin{array}{c|c|c}
\text{face}&D&E\\\hline
c_1&(4,0,0)&-24\\
c_2&(8,0,0)&-60\\
c_3&(8,0,0)&-36\\
c_4&(4,0,0)&-48
\end{array}
\]
Therefore
\[
D=(24,0,0),\qquad E=-168,\qquad h=24.
\]
The proper nonempty subset-sum absolute values are \(4,8,12,16,20\), never \(24\). The subset-generator gcds are only \(4\) or \(8\), also never \(24\). Thus the joint gcd \(24\) is distinct from every proper subset-sum gcd and every proper subset-generator lattice gcd.

#### C. Two independent graph-cycle coordinates nonzero

Use \(c_1,c_2,c_3,c_6\):

- \(c_1\): reverse \(b_1\), \(D=(4,0,0)\), \(E=-24\);
- \(c_2\): reverse \(b_1\), \(D=(8,0,0)\), \(E=-60\);
- \(c_3\): reverse \(a_2\), \(D=(0,6,0)\), \(E=-36+108=72\);
- \(c_6\): reverse \(a_2\), \(D=(0,2,0)\), \(E=-6+36=30\).

Thus
\[
D=(12,8,0),\qquad E=18,\qquad h=\gcd(12,8,0)=4,
\]
so both axes \(1\) and \(2\) are nonzero.

#### Reduced cosets for the requested moduli

Write \(r\bmod g\) for the subset \(\{n\in\mathbb Z/m\mathbb Z:n\equiv r\pmod g\}\). Here \(g=1\) means the whole residue ring.

\[
\begin{array}{c|c|c|c}
m&A:\ [42]_m&B:\ 0\bmod\gcd(24,m)&C:\ 18\bmod\gcd(4,m)\\\hline
2&0&0\bmod2&0\bmod2\\
3&0&0\bmod3&0\bmod1\\
4&2&0\bmod4&2\bmod4\\
5&2&0\bmod1&0\bmod1\\
6&0&0\bmod6&0\bmod2\\
8&2&0\bmod8&2\bmod4\\
9&6&0\bmod3&0\bmod1\\
10&2&0\bmod2&0\bmod2\\
12&6&0\bmod12&2\bmod4\\
16&10&0\bmod8&2\bmod4\\
18&6&0\bmod6&0\bmod2\\
20&2&0\bmod4&2\bmod4\\
24&18&0\bmod24&2\bmod4\\
30&12&0\bmod6&0\bmod2\\
36&6&0\bmod12&2\bmod4
\end{array}
\]
For example, in case C modulo \(12\), the reduced coset is \(\{2,6,10\}\), whereas modulo \(5\) it is all of \(\mathbb Z/5\). In case B, because \(-168\in24\mathbb Z\), its orbit is simply \(24\mathbb Z\).

### 2. Repeated subdivision of a broken edge

In case C, the broken occurrence of \(c_3\) and \(c_6\) lies on \(a_2\), whose canonical value is \(18\). Insert two ordered intermediate vertices and replace \(a_2\) by a directed 3-edge path. Every integral lift is a triple
\[
(r,s,t)\in\mathbb Z^3,\qquad r+s+t=18.
\]
All such triples are related by potential changes at the two new intermediate vertices: their difference has zero sum and is of the form
\[
(\phi_1,\phi_2-\phi_1,-\phi_2).
\]
Consequently every face occurrence traversing \(a_2\) has the same coefficient on all three segments, so its evaluation depends only on \(r+s+t=18\). The broken evaluation remains \(E=18\), the total boundary remains \(D=(12,8,0)\), and the orbit remains
\[
18+4\mathbb Z.
\]
Potentials at the new degree-2 intermediate vertices cancel in every broken boundary, so they do not change \(h\).

The non-divisible-by-6 lift
\[
(r,s,t)=(1,2,15)
\]
is integral and valid, as are all triples \((r,s,18-r-s)\). Requiring each segment to be a multiple of \(6\) would retain only \((6k,6\ell,18-6k-6\ell)\) and would exclude \((1,2,15)\). Thus edgewise division by the global gcd \(6\) is presentation-dependent; the invariant notion is evaluation of the whole cycle or broken chain, which is still a multiple of \(6\).

Moreover,
\[
\frac{E}{6}+h\mathbb Z=3+4\mathbb Z
\]
is an integer coset, while
\[
\frac{E+h\mathbb Z}{6}
=\{3+\tfrac{4k}{6}:k\in\mathbb Z\}
=\{3+\tfrac{2k}{3}:k\in\mathbb Z\}
\]
is a rational set containing \(11/3,13/3,\dots\). These are not the same set. Dividing the base evaluation and retaining the unscaled boundary step is different from dividing the entire orbit.

**SELECTED-LIFT: CycleFunctionalSubdivisionNormalization.** Retain all integral segment lifts and evaluate complete cycles or broken chains; divide only an evaluation known to be divisible by \(6\), while keeping the orbit step \(h\) and its modular reduction separate. This removes the edgewise definition obstruction without introducing rational cochain values. Its verification obligation—already checked in this example and required generally—is preservation of total evaluations and intermediate-potential invariance under sum-preserving subdivision. Edgewise-divisibility and rational-orbit scalings are rejected as less faithful or more costly.

### 3. Five columns \((p_j,q_j,0)\) after deleting \(c_7\)

After deleting \(c_7\), the remaining columns
\[
c_1,c_2,c_3,c_4,c_5,c_6,c_8
\]
generate exactly the saturated plane
\[
P=\{(u,v,w)\in\mathbb Z^3:u+v+w=0\},
\]
with basis \(c_5=(1,0,-1)\), \(c_6=(1,-1,0)\). Its rank is \(2\). A basis of its five independent relations is
\[
c_1-c_5-c_6=0,\quad
c_2-3c_5-c_6=0,\quad
c_3-c_5-3c_6=0,\quad
c_4-3c_5+c_6=0,\quad
c_8-c_5=0.
\]
For any \(g\in\{1,2,4,6,12\}\), append the five columns
\[
\begin{aligned}
w_1&=(g,0,0),&
w_2&=(0,g,0),&
w_3&=(2g,-g,0),\\
w_4&=(-g,2g,0),&
w_5&=(g,-g,0).
\end{aligned}
\]
Their sums \(p_j+q_j\) are \(g,g,g,g,0\), whose gcd is exactly \(g\). They have rational rank \(2\) and three independent relations
\[
w_3-2w_1+w_2=0,\qquad
w_4+w_1-2w_2=0,\qquad
w_5-w_1+w_2=0,
\]
so their relation rank is \(3\ge2\). There is also the relation
\[
w_5-gc_6=0.
\]
Together with the five base relations, these give nine independent relations among the twelve columns.

Let \(S(u,v,w)=u+v+w\). Since \(S(P)=0\) and the \(S(w_j)\) generate \(g\mathbb Z\), the resulting image is exactly
\[
L_g=\{(u,v,w):u+v+w\in g\mathbb Z\}.
\]
Hence:
\[
\begin{array}{c|c|c|c|c|c}
g&\operatorname{rank}L_g&\mathrm{SNF}&\text{saturation index}&H_1&H_2\\\hline
1&3&\operatorname{diag}(1,1,1)&1&0&\mathbb Z^9\\
2&3&\operatorname{diag}(1,1,2)&2&\mathbb Z/2&\mathbb Z^9\\
4&3&\operatorname{diag}(1,1,4)&4&\mathbb Z/4&\mathbb Z^9\\
6&3&\operatorname{diag}(1,1,6)&6&\mathbb Z/6&\mathbb Z^9\\
12&3&\operatorname{diag}(1,1,12)&12&\mathbb Z/12&\mathbb Z^9
\end{array}
\]
Exact certificate: every \(3\times3\) minor is divisible by \(g\), because every column has \(S\)-value in \(g\mathbb Z\), while the minor formed by \(c_5,c_6,w_1\) equals \(\pm g\). Also \(H_1\cong \mathbb Z^3/L_g\cong\mathbb Z/g\mathbb Z\), and \(H_2\) has rank \(12-3=9\).

### 4. Formal 3-cell

A formal 3-cell is refused. In every record above, \(H_2=\ker\partial_2\cong\mathbb Z^9\) is distinguished by exact linear equations from the quotient \(H_1=\ker\partial_1/\operatorname{im}\partial_2\). Nonsaturation for \(g>1\) creates torsion in \(H_1\), not an element of \(H_2\); for example \(H_1=\mathbb Z/6\) and \(H_2=\mathbb Z^9\) are simultaneously and unambiguously separated. Adding a 3-cell could alter higher relation structure but cannot convert such a quotient torsion class into a kernel relation. No concrete record exhibiting genuine \(H_2/H_1\) inseparability was found.

### 5. R1/R2 assessment

The cycle-functional subdivision normalization removes a definition obstruction and introduces an invariant comparison convention; it is simultaneously describable as obstruction removal and as construction of an invariant observable, so the selected lift is classed **ambiguous** rather than forcing it into one class. Exact SNF calculations and refusal of an unneeded 3-cell are certification/refusal operations, not genuine structural counterexamples to R1/R2. No genuine legitimate progress operation in this round was found that is neither obstruction removal nor structure construction. The general classification remains open rather than being made true by definition.

```json
{
  "round": "RW-013",
  "selected_lift": {
    "name": "CycleFunctionalSubdivisionNormalization",
    "obstruction": "Edgewise division by the global factor 6 is not defined on arbitrary integral subdivision lifts such as (1,2,15) summing to 18; dividing the entire orbit (E+hZ)/6 produces rationals.",
    "structure": "Retain arbitrary integral segment lifts, evaluate complete cycle/broken-chain sums, divide only divisible base evaluations by 6, and keep boundary orbit step h and modular reduction separate.",
    "retained": "All integral segment lifts; D,E,h; subdivision and intermediate-potential invariance; distinction between E/6+hZ and (E+hZ)/6; all reduced mod-m cosets.",
    "obligation": "Verify for every allowed sum-preserving subdivision and face combination that total evaluations remain divisible by 6 and that intermediate potentials do not alter D,E,h or reduced cosets.",
    "cost": "One normalization convention on total evaluations; no rational cochain values, no metric or geometric structure.",
    "assumptions": [
      "Additive comparison values and sum-preserving subdivision.",
      "Integer-valued potential changes at vertices, including new intermediate vertices.",
      "No edgewise divisibility requirement on individual subdivision segments."
    ]
  },
  "alternative_lifts": [
    {
      "name": "EdgewiseMultipleOf6Lift",
      "why_not_selected": "It excludes valid integral lifts such as (1,2,15) and is not invariant under arbitrary integer intermediate-vertex potentials."
    },
    {
      "name": "RationalScaledOrbitLift",
      "why_not_selected": "It introduces rational cochain/orbit values and conflates (E+hZ)/6 with the integer expression E/6+hZ."
    },
    {
      "name": "NoDivisionRawEvaluation",
      "why_not_selected": "It preserves the raw records but does not provide the requested normalized comparison with the common factor 6."
    }
  ],
  "new_terms": [
    "cycle-functional subdivision evaluation",
    "edgewise 6-divisibility",
    "reduced orbit coset E mod gcd(h,m)",
    "subset-sum versus subset-generator gcd test",
    "saturated plane plus sum-gcd column extension"
  ],
  "claims": [
    {
      "id": "RW013-C1",
      "status": "PROVED",
      "text": "For one-occurrence breaks, the boundary component satisfies D_i=+/-2c_i and integer vertex-potential changes produce exactly the evaluation orbit E+gcd(D1,D2,D3)Z."
    },
    {
      "id": "RW013-C2",
      "status": "CHECKED",
      "text": "The three four-face constructions give (D,E,h)=(0,0,0;42;0), ((24,0,0);-168;24), and ((12,8,0);18;4) with the stated singleton, pair, and dual-axis properties."
    },
    {
      "id": "RW013-C3",
      "status": "CHECKED",
      "text": "Modulo m the orbit E+hZ reduces to the coset determined by E mod gcd(h,m); all requested m=2..36 entries were computed exactly."
    },
    {
      "id": "RW013-C4",
      "status": "CHECKED",
      "text": "All triples (r,s,18-r-s) are integral lifts under two subdivisions of the value-18 broken edge and preserve E=18; (1,2,15) disproves universal edgewise divisibility by 6."
    },
    {
      "id": "RW013-C5",
      "status": "PROVED",
      "text": "For E=18 and h=4, E/6+hZ=3+4Z while (E+hZ)/6 consists of rational numbers 3+2k/3; they are unequal."
    },
    {
      "id": "RW013-C6",
      "status": "CHECKED",
      "text": "For g in {1,2,4,6,12}, the seven base columns plus the five specified added columns have rank 3, SNF diag(1,1,g), saturation index g, H1=Z/g (or 0 for g=1), and H2=Z^9."
    },
    {
      "id": "RW013-C7",
      "status": "CHECKED",
      "text": "The five added columns have relation rank 3, satisfying the rank-at-least-two requirement; five base plus three added plus one cross relation give nine independent kernel relations."
    },
    {
      "id": "RW013-C8",
      "status": "CHECKED",
      "text": "No tested record exhibits genuine ambiguity between an H2 kernel relation and an H1 quotient class; a formal 3-cell is therefore refused."
    },
    {
      "id": "RW013-C9",
      "status": "ASSUMED",
      "text": "The selected cycle-functional normalization is adopted as a convention, not derived as an ontological structure."
    },
    {
      "id": "RW013-C10",
      "status": "UNRESOLVED",
      "text": "Whether any future legitimate progress operation is genuinely outside both obstruction removal and structure construction remains unresolved; certification/refusal alone is not counted as such a counterexample."
    }
  ],
  "countermodels": [
    "Lift (1,2,15) of the value-18 broken edge has segment values not divisible by 6, refuting any universal edgewise-six divisibility rule.",
    "The total D=(24,0,0) has h=24, while all proper subset sums have absolute values 4,8,12,16,20 and all proper subset-generator gcds are 4 or 8.",
    "For E=18,h=4, (E+hZ)/6 contains 11/3, while E/6+hZ contains only integers congruent to 3 mod 4.",
    "With g=6 the extended complex has H1=Z/6 and H2=Z^9, showing that torsion H1 is not an H2 or formal-3-cell ambiguity.",
    "Intermediate subdivision potentials transform different segment triples into one another without changing D,E,h or modular reduced cosets."
  ],
  "operads": [
    {
      "name": "BrokenBoundaryOrbitSubdivision",
      "scope": "Finite connected three-loop oriented graphs with Z-valued additive 1-cochains, formal face columns, single-occurrence sign breaks, boundary gcd orbit E+hZ, and sum-preserving path subdivision.",
      "evidence": "Exact four-break examples A-C, reduced mod-m table, and all-lift analysis of a twice-subdivided value-18 edge.",
      "open_obligations": "Extend beyond three cycle axes, to repeated breaks on one face, to nonabelian composition only if introduced, and to other subdivision divisors; prove scope boundaries."
    }
  ],
  "antibodies": [
    {
      "name": "Subdivision-Division-Not-Edgewise-or-Orbit-Scaled",
      "scope": "Additive cochain records where a common divisor of total comparisons labels an evaluation quotient but individual integral subdivision lifts need not share that divisor.",
      "evidence": "Value-18 edge lift (1,2,15), invariant total E=18, and the inequality between E/6+hZ and (E+hZ)/6.",
      "open_obligations": "Classify divisors other than 6 and interactions with simultaneous subdivision of several edges."
    }
  ],
  "move_class": "ambiguous",
  "move_class_note": "The selected cycle-functional normalization both removes a well-definedness obstruction and introduces an invariant normalized comparison, so it does not separate cleanly into R1 or R2. SNF certification and 3-cell refusal are meta-level certification/refusal, not genuine structural counterexamples; no genuine non-R1/R2 progress operation was established.",
  "ledger_line": "RW-013 [ambiguous] lift=CycleFunctionalSubdivisionNormalization: 4-break D=0/24/(12,8) E=42/-168/18 h=0/24/4; mod cosets tabulated; 3-path lifts preserve E but edgewise /6 fails; five cols g=1,2,4,6,12 SNF(1,1,g), H2=Z^9; 3-cell refused; no genuine non-R1/R2.",
  "open_obligations": [
    "Extend broken-boundary orbit and subset-lattice gcd classification to five or more breaks and to breaks repeated on one face.",
    "Determine whether simultaneous subdivision of several broken edges changes h or only preserves an already fixed orbit.",
    "Classify edgewise normalization under divisors other than 6 and under repeated subdivision.",
    "Test whether any future concrete record can genuinely fuse an H2 kernel relation with an H1 quotient class without assuming a higher cell.",
    "Resolve generally whether certification/refusal is permanently outside R1/R2 while remaining legitimate experimental progress.",
    "Determine scope limits of the BrokenBoundaryOrbitSubdivision operad before any higher-cell or nonabelian extension."
  ],
  "next_prompt": "RW-014: FIVE-BREAK AND MULTI-EDGE SUBDIVISION TEST. Use graph a_i:v0->vi,b_i:vi->v0 (i=1,2,3), edge order (a1,b1,a2,b2,a3,b3), canonical cochain (12,0,18,0,30,0), closed-face map U(u,v,w)=(u,u,v,v,w,w), and formal face records c1..c8=(2,-1,-1),(4,-1,-3),(4,-3,-1),(2,1,-3),(1,0,-1),(1,-1,0),(1,0,0),(1,0,-1). A single-occurrence break reverses one occurrence of one face coefficient; set D_i=coeff(a_i)-coeff(b_i), evaluation E=x dot broken-chain, and potential orbit E+hZ with h=gcd(D). (1) Construct five one-occurrence breaks (faces may be formal duplicates) giving (a) total D=0 with no nonempty proper subset total zero; (b) total D nonzero whose gcd differs from every proper subset-sum gcd and every proper subset-generator gcd. Compute E,h,orbits and reduced cosets modulo m=2,3,4,5,6,8,9,10,12,16,18,24,30,36,40. (2) On one face reverse two nonzero occurrences on different axes simultaneously; compute D,E and compare with the sum of its two single-occurrence breaks, checking whether any double-counting or extra intermediate boundary occurs. (3) Subdivide a broken value-12 edge twice and a broken value-18 edge twice simultaneously; parametrize all integral lifts, compare intermediate potentials, and test preservation of D,E,h and reduced cosets, explicitly including non-divisible-by-6 values. (4) After deleting c7 append five columns (p_j,q_j,0) with relation rank at least two and sum gcds g=8,9,16; compute rank,SNF,saturation index,H1,H2 and exact certificates. (5) Introduce a formal 3-cell only if a concrete H2/H1 ambiguity is exhibited; otherwise refuse. (6) Seek a genuine R1/R2 counterexample distinct from certification/refusal; return at most one operad and one antibody and classify the round."
}
```