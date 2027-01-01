## RW-012: Coordinates and conventions

Write a 1-chain as \((A_1,B_1,A_2,B_2,A_3,B_3)\) on \((a_1,b_1,a_2,b_2,a_3,b_3)\). Since
\(\partial_1 a_i=v_i-v_0\) and \(\partial_1 b_i=v_0-v_i\),
\[
\partial_1(A,B)=(A_1-B_1)(v_1-v_0)+(A_2-B_2)(v_2-v_0)+(A_3-B_3)(v_3-v_0).
\]
Let \(D=(D_1,D_2,D_3)=(A_i-B_i)\). A closed face with triple \(c=(u,v,w)\) has boundary
\[
U(c)=(u,u,v,v,w,w),\qquad D=0,
\]
and canonical evaluation
\[
E_0(c)=x\cdot U(c)=(12,0,18,0,30,0)\cdot(u,u,v,v,w,w)=12u+18v+30w.
\]
If one occurrence of \(c_i\in\{u,v,w\}\) is sign-flipped:
- on \(a_i\): \(D_i\mapsto -2c_i\), and \(E\mapsto E-2c_i\phi_i\);
- on \(b_i\): \(D_i\mapsto +2c_i\), and \(E\mapsto E\),

where \(\phi=(12,18,30)\). For a collection of broken faces with total \(D\) and total raw evaluation \(E\), define
\[
h=\gcd(D_1,D_2,D_3)=\gcd(D),\qquad \operatorname{Orb}=E+h\mathbb Z
\]
(with \(\gcd(0,0,0)=0\)). The coboundary contribution is indeed
\(\sum_iD_i(g(v_i)-g(v_0))\), whose image is \(h\mathbb Z\).

For reduced cosets modulo \(m\), let \(d_m=\gcd(h,m)\). The reduction of \(E+h\mathbb Z\) modulo \(m\) is the coset of \(d_m\mathbb Z_m\) determined by \(E\bmod d_m\), of size \(m/d_m\). We write this as \(r[d_m]\).

All triples below are triples in the free cycle-lattice coordinates; these are finite presentations of graph cycles, not physical coordinates.

## (1) Three-face breaks

The relevant closed-face evaluations are
\[
\begin{array}{c|cccccccc}
c_j&c_1&c_2&c_3&c_4&c_5&c_6&c_7&c_8\\ \hline
c_j&(2,-1,-1)&(4,-1,-3)&(4,-3,-1)&(2,1,-3)&(1,0,-1)&(1,-1,0)&(1,0,0)&(1,0,-1)\\
E_0&-24&-60&-36&-48&-18&-6&12&-18.
\end{array}
\]

### (a) Joint boundary zero, no single or pair closed

Break distinct faces \(c_1,c_4,c_2\), all in the \(u\)-occurrence (cycle coordinate 1):
- \(c_1\), flip \(b_1\): \(D=(4,0,0)\), \(E=-24\);
- \(c_4\), flip \(b_1\): \(D=(4,0,0)\), \(E=-48\);
- \(c_2\), flip \(a_1\): \(D=(-8,0,0)\), \(E=-60-96=-156\).

Thus
\[
D=(0,0,0),\qquad E=-228,\qquad \operatorname{Orb}=-228+0\mathbb Z=\{-228\}.
\]
Each single defect is nonzero; the three pair sums are \(8,-4,-4\), none zero. Hence joint closure does not force pairwise closure. CHECKED.

### (b) Joint boundary zero with one proper pair closed

For three one-occurrence defects, a pair can close only if the third defect is zero, because total zero minus pair zero leaves the third zero. Thus this case necessarily contains a degenerate flip of a zero coefficient.

Take:
- \(c_1\), flip \(a_1\): \(D=(-4,0,0)\), \(E=-24-48=-72\);
- \(c_4\), flip \(b_1\): \(D=(4,0,0)\), \(E=-48\);
- \(c_5=(1,0,-1)\), flip \(a_2\) where the \(v\)-coefficient is zero: \(D=(0,0,0)\), \(E=-18\).

Then
\[
D=\sum D^{(\alpha)}=(0,0,0),\qquad E=-138,\qquad \operatorname{Orb}=\{-138\}.
\]
The pair \(\{c_1,c_4\}\) is closed; \(c_5\) is by itself closed (a degenerate break). CHECKED. This is not merely an example: zero total plus one zero pair implies the remaining defect is zero. PROVED.

### (c) Nonzero joint boundary with changed gcd

Take:
- \(c_5\), flip \(b_1\): defect \(+2\), \(E=-18\);
- \(c_7=(1,0,0)\), flip \(a_1\): defect \(-2\), \(E=12-24=-12\);
- \(c_1\), flip \(b_1\): defect \(+4\), \(E=-24\).

Then
\[
D=(2-2+4,0,0)=(4,0,0),\qquad E=-54,\qquad h=\gcd(4,0,0)=4.
\]
The individual defect gcds are \(2,2,4\), whose gcd is \(2\), whereas the joint boundary gcd is \(4\). Hence
\[
\gcd(D)\ne\gcd(\gcd D^{(c_5)},\gcd D^{(c_7)},\gcd D^{(c_1)}).
\]
Also \(\operatorname{Orb}=-54+4\mathbb Z=2+4\mathbb Z\). CHECKED.

### Reduced cosets modulo the requested moduli

For (a) and (b), \(h=0\), so reduction is a singleton residue modulo \(m\). For (c), \(h=4\). Entries in the last column are of the form \(r[d]\); the reduced coset has \(m/d\) elements.

\[
\begin{array}{r|r|r|c}
m&(a):-228\bmod m&(b):-138\bmod m&(c):-54+4\mathbb Z\bmod m\\ \hline
2&0&0&0[2]\\
3&0&0&0[1]\\
4&0&2&2[4]\\
5&2&2&0[1]\\
6&0&0&0[2]\\
7&3&2&0[1]\\
8&4&6&2[4]\\
9&6&6&0[1]\\
10&2&2&0[2]\\
12&0&6&2[4]\\
15&12&12&0[1]\\
16&12&6&2[4]\\
18&6&6&0[2]\\
20&12&2&2[4]\\
24&12&6&2[4]\\
25&22&12&0[1]\\
30&12&12&0[2]\\
36&24&6&2[4].
\end{array}
\]
For example, for \(m=18\), case (c) has \(d=\gcd(4,18)=2\), so its image is the set of even residues modulo \(18\), size \(9\); for \(m=16\), it is the set of residues congruent to \(2\bmod4\), size \(4\). CHECKED.

## (2) Subdivision of a broken edge and its paired edge

Choose the broken \(c_7\) face from (c): it has coefficient \(-1\) on \(a_1\) and \(+1\) on \(b_1\); the flipped (“broken”) edge is \(a_1\) and its paired edge is \(b_1\). Subdivide each into two oriented segments through one new vertex.

Under sum-preserving subdivision, a coefficient on an old edge is placed on every segment. Therefore, for any total chain, the coefficient at every intermediate vertex cancels, so the old boundary vector \(D\) is unchanged and all new boundary coordinates are zero. Also, if a lifted cochain satisfies \(x'_1+x'_2=x_e\), pairing with every chain whose old-edge coefficient is \(c\) remains \(c x_e\). Thus the raw \(E\), the total \(D\), and the unnormalized joint orbit \(E+h\mathbb Z\) are subdivision-invariant. This follows algebraically, not from any geometric assumption. PROVED.

Here \(x_{a_1}=12\) and \(x_{b_1}=0\). Examples of integer sum-preserving lifts on \(a_1\) are
\[
(6,6),\quad(0,12),\quad(5,7);
\]
on \(b_1\) they are
\[
(0,0),\quad(6,-6),\quad(1,-1).
\]
The first two divisible lifts of \(a_1\) can be divided edgewise by \(6\), giving \((1,1)\) or \((0,2)\); these differ by a potential on the new intermediate vertex. The lift \((5,7)\) cannot be divided edgewise by \(6\) in integers, even though its total is divisible by \(6\). Similarly, \((6,-6)\) gives normalized pair \((1,-1)\), while \((1,-1)\) has no integral edgewise division by \(6\). Hence integral edgewise normalization by \(6\) is a property of the chosen subdivided lift, not of the subdivided cycle data.

Three distinct notions must be kept separate:
1. **Unnormalized joint orbit:** \(E+h\mathbb Z\), here \(-54+4\mathbb Z\); subdivision-invariant without choice.
2. **Edgewise \(/6\) normalized integer lift:** when available, evaluation becomes \(E/6\) and integer potentials still change it by \(h\mathbb Z\), giving \(E/6+h\mathbb Z\). Here this is
   \[
   -9+4\mathbb Z,
   \]
   whose modulo-\(4\) residue is \(3\), unlike the raw residue \(2\). It is unavailable for non-divisible lifts.
3. **Scaling the entire old orbit by \(1/6\):** 
   \[
   (E+h\mathbb Z)/6=E/6+(h/6)\mathbb Z,
   \]
   here \(-9+\frac23\mathbb Z\). This is a rational orbit and is not the same as the orbit obtained by adding integer potentials to an integral cochain.

The scalar \(E/6\) on a cycle or projected broken chain is subdivision-independent whenever \(E\) is divisible by \(6\); but assigning it segment-by-segment is not. No canonical primitive edge-cochain representative exists on the subdivided graph: divisible lifts differ by intermediate-vertex potentials, and some lifts do not admit integral division at all. If one only asks for a label of an integer orbit with \(h\ne0\), the residue modulo \(|h|\) is a canonical coset label, but it is not a canonical cochain or a preferred integer representative inside the orbit. CHECKED.

## (3) Adding columns \((p_j,q_j,0)\) to the base after deleting \(c_7\)

Delete \(c_7\). The remaining seven faces
\[
c_1,c_2,c_3,c_4,c_5,c_6,c_8
\]
span the saturated plane
\[
H=\{(x,y,z)\in\mathbb Z^3:x+y+z=0\}.
\]
An exact basis certificate uses
\[
h_1=c_5=(1,0,-1),\qquad h_2=c_6=(1,-1,0),
\]
with
\[
\begin{aligned}
c_1&=c_5+c_6,& c_2&=3c_5+c_6,\\
c_3&=c_5+3c_6,& c_4&=3c_5-c_6,\\
c_8&=c_5.
\end{aligned}
\]
These give five explicit kernel relations:
\[
c_1-c_5-c_6=0,\quad c_2-3c_5-c_6=0,\quad
c_3-c_5-3c_6=0,\quad c_4-3c_5+c_6=0,\quad c_8-c_5=0.
\]
Thus the base alone has rank \(2\), saturation index \(1\), \(H_1\cong\mathbb Z\), and \(H_2\cong\mathbb Z^{7-2}=\mathbb Z^5\).

Let \(s_j=p_j+q_j\) be the sum of column \(v_j=(p_j,q_j,0)\). Projection by the sum map \(\sigma(x,y,z)=x+y+z\) annihilates \(H\) and identifies \(\mathbb Z^3/H\cong\mathbb Z\). Hence, for
\[
L=H+\mathbb Zv_1+\cdots+\mathbb Zv_k,
\]
\[
L/H\cong \gcd(s_1,\dots,s_k)\mathbb Z.
\]
If \(g=\gcd(s_1,\dots,s_k)>0\), then \(L\) has rank \(3\), saturation \(\mathbb Z^3\), saturation index \(g\),
\[
H_1=\mathbb Z^3/L\cong\mathbb Z_g,
\]
and its nonzero invariant factors are \((1,1,g)\). If \(g=0\), then \(L=H\) has rank \(2\), saturation index \(1\), and \(H_1\cong\mathbb Z\).

Take three columns for each requested \(g\):

\[
\begin{array}{c|c|c|c|c}
g&(v_1,v_2,v_3)&\text{column relation certificate}&\mathrm{SNF}_{\ne0}&H_1\ \ /\ \ H_2\text{ (full / minimal)}\\ \hline
1&((1,0,0),(0,1,0),(1,1,0))&v_1+v_2-v_3=0&(1,1,1)&0\ \ /\ \mathbb Z^7\ /\ \mathbb Z^2\\
2&((1,1,0),(2,0,0),(3,1,0))&v_1+v_2-v_3=0&(1,1,2)&\mathbb Z_2\ \ /\ \mathbb Z^7\ /\ \mathbb Z^2\\
3&((3,0,0),(0,3,0),(1,2,0))&-v_1-2v_2+3v_3=0&(1,1,3)&\mathbb Z_3\ \ /\ \mathbb Z^7\ /\ \mathbb Z^2\\
4&((4,0,0),(0,4,0),(2,2,0))&-v_1-v_2+2v_3=0&(1,1,4)&\mathbb Z_4\ \ /\ \mathbb Z^7\ /\ \mathbb Z^2\\
6&((6,0,0),(0,6,0),(2,4,0))&-v_1-2v_2+3v_3=0&(1,1,6)&\mathbb Z_6\ \ /\ \mathbb Z^7\ /\ \mathbb Z^2.
\end{array}
\]
Here “full” means all seven base faces plus the three new columns, \(N=10\); “minimal” means two generators of \(H\) plus the three new columns, \(N=5\). In both cases \(\operatorname{rank}L=3\), saturation index \(g\), and \(H_2=\ker\partial_2\) is free abelian, of rank \(N-3\): \(7\) in the full presentation and \(2\) in the minimal one. Extraneous base or newly duplicated faces change \(H_2\) rank but not the lattice index or \(H_1\). CHECKED by the displayed exact relations and the primitive projection \(\sigma\).

The \(g=2\) row explicitly exhibits a literal relation among the added columns,
\[
v_1+v_2-v_3=0,
\]
simultaneously with \(H_1\cong\mathbb Z_2\). Thus relations among columns and quotient torsion coexist; neither removes the other.

### Raw and primitive cocycle/exactness

These statements hold for every row above because the base already fixes the relevant gcds.

- **Raw cocycle modulo \(m\):** \(x=(12,0,18,0,30,0)\) pairs to \(12u+18v+30w\). The base evaluations include \(E(c_6)=-6\) and \(E(c_5)=-18\), whose gcd is \(6\); every added column has evaluation \(12p+18q\in6\mathbb Z\). Hence the gcd of all face evaluations is \(6\), and \(x\) is a raw cocycle modulo \(m\) exactly when \(m\mid6\).
- **Raw exactness modulo \(m\):** \(x=\delta g\bmod m\) requires \(12,18,30\equiv0\bmod m\), again exactly \(m\mid6\). An explicit certificate is \(g(v_0)=0,g(v_1)=12,g(v_2)=18,g(v_3)=30\); then \(\delta g(b_i)=-g(v_i)\equiv0\bmod m\).
- **Primitive cocycle modulo \(m\):** dividing the canonical evaluation values by their gcd \(6\) gives \((2,3,5)\), i.e. \(x/6=(2,0,3,0,5,0)\). Since \(c_6\) has primitive evaluation \(-1\), the primitive face-value gcd is \(1\). Thus the primitive cochain is a cocycle modulo \(m\) only for \(m=1\).
- **Primitive exactness modulo \(m\):** requires \(m\mid\gcd(2,3,5)=1\), so only \(m=1\).

Thus, among the moduli used in part (1), raw cocycle/exactness holds for \(m=2,3,6\) and fails for all other listed moduli; primitive cocycle/exactness fails for all listed moduli \(>1\). CHECKED.

## (4) Refusal of a formal 3-cell

Consider the \(g=2\) row. Its relation
\[
v_1+v_2-v_3=0
\]
is an element of \(\ker\partial_2\subset\mathbb Z^{\{v_1,v_2,v_3\}}\): its degree is two and its coordinates live in the face-generator domain. The torsion class in \(H_1\) is instead a coset in
\[
\mathbb Z^3/L\cong\mathbb Z_2,
\]
for example the nonzero class of \((1,0,0)+L\). These objects lie in different degrees and have different exact defining conditions: one maps to zero under \(\partial_2\); the other is a nonzero coset in the cokernel of \(\partial_2\).

No record here assigns the same data uniquely to an \(H_2\)-kernel element versus an \(H_1\)-quotient class. The free rank of \(H_2\), the torsion order in \(H_1\), and the displayed relation are all separately determined. Therefore introduction of a formal 3-cell is refused. A 3-cell would need a genuinely ambiguous witnessed record before imposing relations on \(H_2\); the mere coexistence of a relation and \(H_1\) torsion is not such ambiguity. CHECKED refusal.

## (5) R1/R2 classification and reusable scope

- Triple-break construction and coset tabulation: **neither**. These are diagnostic countermodels exposing joint-closure and gcd phenomena; they do not resolve a pre-existing obstruction or add retained complex structure. They are candidates for an additional rule only if treated as persistent progress operations, which they need not be.
- Subdivision: **ambiguous** between structure construction and controlled presentation change. It adds an intermediate vertex and two edges, hence is formally R2, but the cycle lattice, raw evaluation, and joint orbit are unchanged; the new distinction is only the availability of an edgewise divisible lift.
- Adjoining \((p,q,0)\) columns: **structure construction (R2)**. It builds a larger face lattice; \(g=1\) kills \(H_1\), but that killing was not required by a prior witnessed obstruction, so it is not independently R1.
- Formal-3-cell refusal and cocycle/exactness certification: **neither as progress rules**, but they are verification/refusal bookkeeping and are explicitly not promoted to a new rule, as instructed.
- Overall this round is **ambiguous**, since it mixes R2 column construction with diagnostic/refusal operations outside R1/R2. No universally valid new rule is justified.

A scope-limited operad and antibody are recorded below; neither is claimed universal.

```json
{
  "round": "RW-012",
  "selected_lift": null,
  "alternative_lifts": [
    {
      "name": "Formal3Cell",
      "why_not_selected": "No witnessed record ambiguously assignable between an H2 kernel relation and an H1 quotient class; refusal recorded."
    },
    {
      "name": "GlobalDivisionOfJointOrbitBy6",
      "why_not_selected": "Division of the whole coset gives rational subgroup h/6 Z and differs from the integral edgewise-normalized orbit E/6+hZ; it is not equivalent to lifting a cochain."
    }
  ],
  "new_terms": [
    "triple-break total boundary defect",
    "joint coboundary orbit E+hZ",
    "reduced coset r[d_m]",
    "edgewise /6 normalization",
    "cycle-functional scalar evaluation",
    "sum-gcd saturation index"
  ],
  "claims": [
    {
      "id": "RW-012-C1",
      "status": "CHECKED",
      "text": "Faces c1,c4,c2 with breaks b1,b1,a1 give D=(0,0,0), E=-228, no single or pair closed."
    },
    {
      "id": "RW-012-C2",
      "status": "PROVED",
      "text": "For three one-axis nonzero defects, zero total plus a closed pair forces the remaining single defect to be zero."
    },
    {
      "id": "RW-012-C3",
      "status": "CHECKED",
      "text": "Faces c5,c7,c1 give D=(4,0,0), E=-54, joint h=4 versus individual-defect gcd 2."
    },
    {
      "id": "RW-012-C4",
      "status": "PROVED",
      "text": "Sum-preserving subdivision preserves total boundary D, raw pairing E, and E+hZ; integral edgewise division by 6 can fail or depend on the lift."
    },
    {
      "id": "RW-012-C5",
      "status": "CHECKED",
      "text": "In RW-012, edgewise-normalized orbit is -9+4Z while scaling the whole orbit gives -9+(2/3)Z; these are distinct from the raw -54+4Z."
    },
    {
      "id": "RW-012-C6",
      "status": "CHECKED",
      "text": "With base c1..c6,c8 and three columns sums having gcd g>0, SNF is (1,1,g), saturation index g, H1=Z_g, full H2=Z^7; base alone H2=Z^5."
    },
    {
      "id": "RW-012-C7",
      "status": "CHECKED",
      "text": "For the g=2 three-column example, v1+v2-v3=0 is an H2-domain relation while H1=Z_2 remains nontrivial."
    },
    {
      "id": "RW-012-C8",
      "status": "CHECKED",
      "text": "Raw cocycle and raw exactness modulo m hold iff m divides 6; primitive cocycle and exactness hold only for m=1."
    },
    {
      "id": "RW-012-C9",
      "status": "CHECKED",
      "text": "No concrete H2/H1 ambiguity is present in the displayed presentations, so a formal 3-cell is refused."
    },
    {
      "id": "RW-012-C10",
      "status": "UNRESOLVED",
      "text": "Whether diagnostic countermodel generation should ever count as persistent progress outside R1/R2 remains unresolved; certification/refusal itself is not treated as a new rule."
    }
  ],
  "countermodels": [
    "D=+4,+4,-8 sums to zero with neither any single defect nor any pair zero.",
    "When a three-defect total and one proper pair are zero, the third defect must be zero, giving a degenerate closed face.",
    "Individual defect gcds 2,2,4 have gcd 2, but their axis-aligned sum (4,0,0) has joint gcd 4.",
    "Columns (1,1,0),(2,0,0),(3,1,0) satisfy v1+v2-v3=0 while gcd sums=2 gives H1=Z_2.",
    "Divisible lift (6,6) and divisible lift (0,12) admit edgewise /6 normalization but differ by intermediate-vertex potential; lift (5,7) has no integral edgewise /6 normalization."
  ],
  "operads": [
    {
      "name": "TripleBreakJointOrbit",
      "scope": "Finite directed graph presentations with additive Z-valued comparisons, duplicated a_i/b_i cycle pairs, and three or more single-occurrence face sign breaks.",
      "evidence": "RW-012 part (1): joint-zero/no-pair, pair-cancellation degeneracy, changed gcd, and all closed-form reduced cosets checked exactly.",
      "open_obligations": "Extend to four or more breaks, repeated occurrences, breaks on zero coefficients across multiple axes, composite torsion, and nonabelian composition only if introduced."
    }
  ],
  "antibodies": [
    {
      "name": "Edgewise-Divisibility-Is-Not-Cycle-Normalization",
      "scope": "Subdivided additive cochains whose edge values may be divided by a global divisor, with sum-preserving lifts and possible broken boundaries.",
      "evidence": "RW-012 part (2): (6,6),(0,12),(5,7) lifts show integral edgewise /6 depends on lift while total E/6 and raw E+hZ remain invariant.",
      "open_obligations": "Classify other divisors and repeated subdivisions; determine when h shares factors with the divisor and how intermediate potentials affect naive quotient orbit definitions."
    }
  ],
  "move_class": "ambiguous",
  "move_class_note": "Adjoining columns is R2 structure construction; triple-break countermodels and formal-3-cell/certification checks are diagnostic/refusal operations outside R1/R2; subdivision is ambiguous between adding vertices (R2) and controlled presentation change. Certification/refusal is not promoted to a new rule.",
  "ledger_line": "RW-012 [ambiguous] lift=None: triple breaks joint-zero E=-228, pair-zero=>third-zero E=-138, joint h4 vs ind gcd2 E=-54; subdivision /6 lift-dependent; base+3 cols SNF(1,1,g), g=1,2,3,4,6, H1=Z_g; formal 3-cell refused/cert neither.",
  "open_obligations": [
    "Extend triple-break orbit classification to four or more breaks and breaks repeated on one face.",
    "Determine all possible joint-boundary gcd changes when three defects occupy two or three graph-cycle axes.",
    "Classify edgewise normalization for divisors other than 6 and under repeated subdivision of one or several edges.",
    "Test whether intermediate potential freedom ever yields distinct integral edgewise orbits beyond E/6+hZ.",
    "Determine whether any future genuine H2/H1 ambiguity can occur without adding higher cells by assumption.",
    "Resolve whether diagnostic countermodel generation ever constitutes legitimate progress outside R1/R2; keep certification/refusal outside any new rule."
  ],
  "next_prompt": "RW-013: FOUR-FACE AND REPEATED-SUBDIVISION TEST. Use the same oriented graph a_i:v0->vi,b_i:vi->v0, i=1,2,3, edge order (a1,b1,a2,b2,a3,b3), canonical cochain (12,0,18,0,30,0), boundary U(u,v,w)=(u,u,v,v,w,w), and faces c1..c8=(2,-1,-1),(4,-1,-3),(4,-3,-1),(2,1,-3),(1,0,-1),(1,-1,0),(1,0,0),(1,0,-1). (1) Construct four-face one-occurrence breaks giving: (i) total D=0 with no zero single face and no zero proper pair; (ii) total D nonzero with joint gcd different from every subset-lattice gcd; (iii) two independent graph-cycle coordinates nonzero. Compute D,E,h=gcd(D), orbit E+hZ, and reduced cosets for m=2,3,4,5,6,8,9,10,12,16,18,20,24,30,36. (2) Subdivide one broken edge twice by inserting two ordered intermediate vertices; compare all integral lifts of 12 (or 18) including non-divisible-by-6 lifts, and distinguish E/6+hZ from (E+hZ)/6. (3) Extend the base after deleting c7 to five added columns (p_j,q_j,0), with column relations of rank at least two and sum gcds g=1,2,4,6,12; compute rank, SNF, saturation index, H1,H2 and exact certificates. (4) Introduce a formal 3-cell only upon exhibiting a concrete record whose data genuinely cannot be separated into an H2 kernel relation versus an H1 quotient class; otherwise refuse. (5) Seek a genuine counterexample to R1/R2, distinguish it from certification/refusal, return at most one operad and one antibody, and classify the round."
}
```