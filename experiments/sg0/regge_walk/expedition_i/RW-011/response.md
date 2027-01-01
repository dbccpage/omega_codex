## RW-011: Multi-face breaks and torsion lattices

Continue to use the oriented graph with edges
\[
a_i:v_0\to v_i,\qquad b_i:v_i\to v_0,\qquad i=1,2,3,
\]
and coordinate order \((a_1,b_1,a_2,b_2,a_3,b_3)\). Thus
\[
\partial_1 a_i=v_i-v_0,\qquad \partial_1 b_i=v_0-v_i.
\]
A face with triple \((u,v,w)\) has boundary column
\[
U(u,v,w)=(u,u,v,v,w,w),\qquad \partial_1U(u,v,w)=0.
\]
The canonical cochain is \(x=(12,0,18,0,30,0)\), so
\[
\langle x,U(u,v,w)\rangle=12u+18v+30w.
\]
If an occurrence of value \(q\) on edge \(e\) is sign-flipped, the resulting chain is \(c-2q\,e\). Its vertex-boundary defect is \(-2q\,\partial_1e\), and the raw paired evaluation changes by \(-2q\,x(e)\).

For a broken total chain \(z\), let \(D=\partial_1z\in\mathbb Z^4\) in coordinates \((v_0,v_1,v_2,v_3)\), and let
\[
E=\langle x,z\rangle.
\]
Changing the cochain representative by a graph coboundary \(\delta f\) changes \(E\) by
\[
\langle \delta f,z\rangle=\sum_v D_vf(v).
\]
Hence the vertex-coboundary orbit subgroup is
\[
H_z=\gcd(D_{v_0},D_{v_1},D_{v_2},D_{v_3})\,\mathbb Z,
\]
with \(H_z=\{0\}\) when \(D=0\). Modulo \(m\), the orbit is the coset
\[
E+\gcd(h,m)\mathbb Z\pmod m,\qquad h=\gcd(D_v).
\]
It is determined by \(E\bmod\gcd(h,m)\). Joint closure is \(D=0\); it does not follow from, nor imply, the closures of the constituent broken faces.

### 1. Simultaneous breaks of two distinct faces

The original raw evaluations of faces \(c_1,\ldots,c_8\) are
\[
(-24,-60,-36,-48,-18,-6,12,-18).
\]

#### A. Partial cancellation at \(v_0\)

Break \(c_1=(2,-1,-1)\) on \(a_1\), and break \(c_2=(4,-1,-3)\) on \(a_2\).

- \(c_1\): \(q=2\), defect \(D_1=(4,-4,0,0)\), \(E_1=-24-2(2)(12)=-72\).
- \(c_2\): \(q=-1\), defect \(D_2=(-2,0,2,0)\), \(E_2=-60-2(-1)(18)=-24\).
- Joint:
  \[
  D=(2,-4,2,0),\qquad h=2,\qquad E=-96.
  \]
  The \(v_0\)-contributions \(+4\) and \(-2\) partially cancel. Neither face is closed, and the joint chain is not closed.
  The broken total edge chain is
  \[
  (2,6,0,-2,-4,-4).
  \]
  Its orbit is \(-96+2\mathbb Z\).

#### B. Addition at \(v_0\)

Break \(c_1\) on \(a_1\) as above and \(c_2=(4,-1,-3)\) on \(a_1\).

- \(c_1\): \(D_1=(4,-4,0,0)\), \(E_1=-72\).
- \(c_2\): \(q=4\), \(D_2=(8,-8,0,0)\), \(E_2=-60-2(4)(12)=-156\).
- Joint:
  \[
  D=(12,-12,0,0),\qquad h=12,\qquad E=-228.
  \]
  The defects add. The broken total edge chain is
  \[
  (-6,6,-2,-2,-4,-4).
  \]
  The orbit is \(-228+12\mathbb Z\).
  Individual orbit subgroups would be \(4\mathbb Z\) for \(c_1\) and \(8\mathbb Z\) for \(c_2\), but the joint subgroup is \(12\mathbb Z\), not \(\gcd(4,8)\mathbb Z=4\mathbb Z\): one common vertex potential acts on the summed chain.

#### C. Full cancellation: joint closure without per-face closure

Break \(c_1=(2,-1,-1)\) on \(a_1\), and break \(c_4=(2,1,-3)\) on \(b_1\).

- \(c_1\): \(D_1=(4,-4,0,0)\), \(E_1=-72\).
- \(c_4\): \(q=2\) but on \(b_1\), whose cochain value is zero, so
  \[
  D_2=(-4,4,0,0),\qquad E_2=-48.
  \]
- Joint:
  \[
  D=(0,0,0,0),\qquad h=0,\qquad E=-120.
  \]
  Neither face is closed, yet the joint chain is closed. Its edge vector is
  \[
  (0,0,0,0,-4,-4)=-4(a_3+b_3).
  \]
  The vertex-coboundary orbit is the singleton \(\{-120\}\).

#### Reduced cosets for the requested moduli

Let \(m\in\{2,3,4,5,6,7,8,9,12,16,18,20,24,25,30,36\}\).

- **Case A:** \(h=2\), \(E=-96\equiv0\pmod2\).
  - For odd \(m=3,5,7,9,25\): \(\gcd(2,m)=1\), so the coset is all of \(\mathbb Z_m\).
  - For every even \(m\) in the list: the coset is \(0+2\mathbb Z\pmod m\), i.e. the even residue class.

- **Case B:** \(h=12\), \(E=-228\equiv0\pmod{\gcd(12,m)}\). Since every relevant divisor of \(12\) divides \(228\), the coset is \(0+\gcd(12,m)\mathbb Z\pmod m\):
  \[
  \begin{array}{c|c}
  m & \text{reduced orbit}\\ \hline
  2 & \{0\}\\
  3 & \{0\}\\
  4 & \{0\}\\
  5 & \mathbb Z_5\\
  6 & \{0\}\\
  7 & \mathbb Z_7\\
  8 & \{0,4\}\\
  9 & \{0,3,6\}\\
  12 & \{0\}\\
  16 & \{0,4,8,12\}\\
  18 & \{0,6,12\}\\
  20 & \{0,4,8,12,16\}\\
  24 & \{0,12\}\\
  25 & \mathbb Z_{25}\\
  30 & \{0,6,12,18,24\}\\
  36 & \{0,12,24\}.
  \end{array}
  \]

- **Case C:** \(h=0\), so every orbit is the singleton \(\{-120\bmod m\}\). The residues for the listed moduli are:
  \[
  \begin{array}{c|rrrrrrrrrrrrrrrr}
  m&2&3&4&5&6&7&8&9&12&16&18&20&24&25&30&36\\ \hline
  -120\bmod m&0&0&0&0&0&6&0&6&0&8&6&0&0&5&0&24 .
  \end{array}
  \]

Thus raw paired evaluation modulo a modulus is orbit-invariant only on the corresponding reduced cosets. Per-face closure and joint closure are independent notions: Case C has joint closure with no constituent closure; Cases A and B have neither joint nor per-face closure.

### 2. Deleting \(c_7\) and adjoining closed columns

After deleting \(c_7\), the seven remaining triples include
\[
c_5=(1,0,-1),\qquad c_6=(1,-1,0),\qquad c_8=c_5.
\]
Every remaining triple lies in the plane
\[
S=\{(x,y,z)\in\mathbb Z^3:x+y+z=0\}.
\]
Moreover \(c_5,c_6\) form a \(\mathbb Z\)-basis of the saturated lattice \(S\cap\mathbb Z^3\), since
\[
(x,y,z)=\alpha c_5+\beta c_6\quad\Longrightarrow\quad
\alpha=-z,\ \beta=-y
\]
for \(x+y+z=0\). Hence the base face lattice is exactly \(S\).

Therefore the base after deleting \(c_7\) has:
\[
\operatorname{rank}=2,\quad
\operatorname{SNF}=(1,1),\quad
\text{saturation index}=1,\quad
H_1\cong\mathbb Z,\quad
H_2\cong\mathbb Z^5.
\]
(The row duplication \(U\) introduces only a free summand in the ambient edge lattice and no extra torsion.)

Now adjoin \(r\) columns
\[
(p_j,q_j,0),\qquad j=1,\ldots,r,
\]
with sums \(s_j=p_j+q_j\), and let \(g=\gcd(s_1,\ldots,s_r)\) (using \(g=0\) if all \(s_j=0\)). Because \(S\) is already completely present, each added column matters only through its image under the quotient map
\[
\mathbb Z^3/S\cong\mathbb Z,\qquad (x,y,z)\mapsto x+y+z,
\]
namely through \(s_j\). Determinants obtained with \(c_5,c_6,(p_j,q_j,0)\) have absolute value \(|s_j|\), giving the following complete classification:

- If all \(s_j=0\): rank \(2\), SNF \((1,1)\), saturation index \(1\), \(H_1\cong\mathbb Z\), \(H_2\cong\mathbb Z^{r+5}\).
- If not all \(s_j=0\): rank \(3\), SNF \((1,1,g)\),
  \[
  \text{saturation index}=g,\qquad H_1\cong \mathbb Z/g\mathbb Z,\qquad
  H_2\cong\mathbb Z^{r+4}.
  \]
  Here \(g=1\) means \(H_1=0\).

Thus adding \(T_k=(k,0,0),T_l=(l,0,0)\) is the special case \(r=2\), \(g=\gcd(k,l)\):

- \((k,l)=(2,3)\): \(g=1\), rank \(3\), SNF \((1,1,1)\), saturation index \(1\), \(H_1=0\), \(H_2\cong\mathbb Z^6\).
- \((k,l)=(4,6)\): \(g=2\), rank \(3\), SNF \((1,1,2)\), saturation index \(2\), \(H_1\cong\mathbb Z_2\), \(H_2\cong\mathbb Z^6\).

For the single general column \((p,q,0)=(2,1,0)\), \(r=1\) and \(s=3\): rank \(3\), SNF \((1,1,3)\), saturation index \(3\), \(H_1\cong\mathbb Z_3\), \(H_2\cong\mathbb Z^5\). If this column is added together with other columns, only the gcd of all sums enters.

The face-evaluation gcd remains \(6\) both before and after any such additions: every added evaluation is
\[
12p+18q=6(2p+3q),
\]
while the base evaluations already have gcd \(6\). Also the canonical cycle values \((12,18,30)\) have gcd \(6\). Therefore:

- **raw cocycle condition:** holds modulo \(m>1\) exactly for \(m\mid6\), i.e. \(m\in\{2,3,6\}\);
- **raw graph exactness:** likewise holds exactly for \(m\in\{2,3,6\}\);
- **primitive normalization:** divide by the primitive factor \(6\), giving \((2,3,5)\); its coordinate gcd is \(1\), and the primitive face evaluations already include the value \(-1\) (from \(c_6\)). Hence no modulus \(m>1\) gives primitive cocycle or primitive exactness.
- Adding any \((p,q,0)\) does not change these conclusions, because multiplication by \(6\) cannot remove the existing primitive coprime witnesses.

### 3. Formal 3-cell: refusal

The examples above produce both nonzero \(H_2\) relations and torsion \(H_1\), but they do not create an ambiguity between them using current records:

- A relation among face columns is a kernel element of \(\partial_2\), hence belongs to \(H_2\). For example, with \(T_4=(4,0,0)\) and \(T_6=(6,0,0)\),
  \[
  3T_4-2T_6=0.
  \]
- Torsion \(\mathbb Z_2\) in \(H_1\) is the cokernel phenomenon
  \[
  \mathbb Z^3/\operatorname{im}\partial_2\cong\mathbb Z_2,
  \]
  equivalently the saturation index \(2\) in the rank-three lattice. It is not a 2-cycle.
- Adding a formal 3-cell with chosen \(\partial_3\) equal to a face-column relation can quotient part of \(H_2\); it does not alter \(\partial_1\partial_2=0\), and it cannot alter \(\operatorname{im}\partial_2\) or \(H_1\).

Since no concrete record is compatible with two inequivalent interpretations, one as an \(H_2\) relation and one as an \(H_1\) class, a 3-cell would be speculative. The refusal is recorded. A future 3-cell is justified only after exhibiting a specific combinatorial record whose observable cannot be assigned uniquely to a kernel relation versus a quotient class under the present differentials.

### 4. R1/R2 classification

- (1) Multi-face break computations: **neither** — exact verification and extension of calculations already determined by linearity of \(\partial_1\); no new structure is needed and no obstruction is removed.
- (2a) Deleting \(c_7\): **neither** — a controlled presentation change exposing rank and saturation data, not an obstruction removal.
- (2b) Adjoining closed columns: **structure construction** in the broad sense (additional formal face columns), but not a SELECTED-LIFT: it introduces no new type of incidence or assumption and remains inside the existing formal 2-complex framework. If one reserves “structure construction” for genuinely new structural layers, this operation itself becomes a presentation experiment and is neither.
- (3) Refusal of a 3-cell: **neither** under the stated R1/R2 dichotomy; it is certification/obligation management, not silently promoted to a third rule.
- (4) The classification operation itself is **neither**.

Because the round contains an operation classifiable as structure construction under the broad reading and several strictly neither operations, with no clean single R1/R2 reduction, the round-level classification is **ambiguous**. Certification/refusal remains an unresolved candidate boundary of R1/R2, not an assumed new rule.

```json
{
  "round": "RW-011",
  "selected_lift": null,
  "alternative_lifts": [
    {
      "name": "Formal3CellRelation",
      "why_not_selected": "No concrete H2/H1 ambiguity was exhibited. A formal 3-cell could impose a face-column relation, affecting only the H2-relation side; it does not alter partial_1 partial_2=0 or H1, so introducing it would be speculative."
    }
  ],
  "new_terms": [
    "joint boundary defect",
    "joint vertex-coboundary orbit subgroup",
    "joint closure versus per-face closure",
    "face-column sum invariant",
    "face-column extension gcd"
  ],
  "claims": [
    {
      "id": "RW11-C01",
      "status": "PROVED",
      "text": "For a broken chain z with vertex boundary D=(D_v) and raw evaluation E, the graph-coboundary orbit is E+hZ with h=gcd_v(D_v), and modulo m it reduces to the coset E mod gcd(h,m)."
    },
    {
      "id": "RW11-C02",
      "status": "CHECKED",
      "text": "The three chosen pair-break cases give (D,E,h) = ((2,-4,2,0),-96,2), ((12,-12,0,0),-228,12), and ((0,0,0,0),-120,0)."
    },
    {
      "id": "RW11-C03",
      "status": "CHECKED",
      "text": "All requested reduced cosets were computed: Case A is all of Z_m for odd m and the even class for even m; Case B equals gcd(12,m)Z mod m with zero representative; Case C is the singleton residue -120 mod m."
    },
    {
      "id": "RW11-C04",
      "status": "PROVED",
      "text": "Joint closure is not equivalent to per-face closure: breaking c1 on a1 and c4 on b1 gives zero joint boundary although both individual boundaries are nonzero; conversely additive defects give nonzero joint boundary although each face is separately nonzero."
    },
    {
      "id": "RW11-C05",
      "status": "PROVED",
      "text": "Individual break orbit subgroups do not combine independently: for c1 on a1 and c2 on a1 the individual subgroups are 4Z and 8Z, but the joint boundary gives 12Z."
    },
    {
      "id": "RW11-C06",
      "status": "CHECKED",
      "text": "After deleting c7, c5=(1,0,-1) and c6=(1,-1,0) form a Z-basis of the saturated plane x+y+z=0, giving rank 2, SNF (1,1), saturation index 1, H1=Z, H2=Z^5."
    },
    {
      "id": "RW11-C07",
      "status": "PROVED",
      "text": "Adjoining columns (p_j,q_j,0) with sums s_j=p_j+q_j gives rank 3 and SNF (1,1,g) when not all sums vanish, where g=gcd(s_j); saturation index is g, H1=Z/gZ, and H2 has rank r+4."
    },
    {
      "id": "RW11-C08",
      "status": "CHECKED",
      "text": "Examples: (k,l)=(2,3) gives SNF (1,1,1), H1=0; (4,6) gives SNF (1,1,2), H1=Z_2; single (2,1,0) gives SNF (1,1,3), H1=Z_3; in each case the saturation index equals the last SNF factor."
    },
    {
      "id": "RW11-C09",
      "status": "CHECKED",
      "text": "Raw cocycle and raw exactness hold for m in {2,3,6}; primitive cocycle or exactness holds for no m>1. Added columns (p,q,0) do not change this because all new evaluations remain multiples of 6 and existing primitive evaluations include -1."
    },
    {
      "id": "RW11-C10",
      "status": "PROVED",
      "text": "A formal 3-cell relation lies in ker(partial_2) and can change H2 presentation, but cannot change im(partial_2), H1, or the identity partial_1 partial_2=0; no current record ambiguously identifies an H2 relation with an H1 class."
    },
    {
      "id": "RW11-C11",
      "status": "UNRESOLVED",
      "text": "Whether exact certification, controlled presentation changes, and justified refusal require a permanent move class outside R1/R2 remains unresolved; they are not assumed to be a new rule in this round."
    }
  ],
  "countermodels": [
    "Joint closure without per-face closure: c1 flipped on a1 plus c4 flipped on b1 has D=0 while each individual defect is nonzero.",
    "Naive factorization of simultaneous break orbits: c1 and c2 both flipped on a1 yield joint subgroup 12Z, not gcd(4Z,8Z)=4Z.",
    "Rank does not determine torsion: (k,l)=(2,3) and (4,6) both have rank 3 and two extra columns, but H1 is respectively 0 and Z_2.",
    "A face-column relation and H1 torsion can coexist numerically without ambiguity: for T4,T6, 3T4-2T6=0 is an H2 relation while the index-2 cokernel is H1=Z_2."
  ],
  "operads": [
    {
      "name": "SimultaneousBreakOrbit",
      "scope": "Finite directed graphs with integer additive 1-cochains and formal oriented 2-faces mapped to cycles, under simultaneous single-occurrence edge sign flips of two or more faces; returns the joint vertex boundary, raw evaluation, and coboundary orbit E+gcd(D_v)Z.",
      "evidence": "Three exact pair-break cases gave partial cancellation, addition, and full joint cancellation; all reduced cosets were computed for sixteen moduli.",
      "open_obligations": "Test three or more simultaneous breaks, breaks on zero entries, subdivision compatibility, and canonical or lift-relative primitive normalization of the joint orbit."
    }
  ],
  "antibodies": [
    {
      "name": "JointBreak-Does-Not-Factor-Into-PerFace-Data",
      "scope": "Simultaneous broken faces in an additive chain/cochain framework where one graph coboundary acts on the summed chain.",
      "evidence": "Full cancellation produced joint closure with neither face closed; additive breaks on a1 produced joint subgroup 12Z whereas the individual subgroups were 4Z and 8Z.",
      "open_obligations": "Determine a general composition rule only if simultaneous breaks of three or more faces expose further non-factorable cases; do not generalize beyond additive Z-valued records."
    }
  ],
  "move_class": "ambiguous",
  "move_class_note": "Part (2) is structure construction under a broad reading when closed face columns are adjoined, while parts (1), (3), and (4) are exact verification, refusal, or meta-classification and do not remove an obstruction. Under a narrow reading even (2) is a presentation experiment, so the round mixes neither with a possible R2 operation; certification/refusal is not promoted to a new rule.",
  "ledger_line": "RW-011 [ambiguous] no lift: pair-break joint h=gcd(D); addition h=12 vs individual 4,8; full cancellation joint closed neither closed. Base+columns SNF(1,1,g), H1=Z_g; (2,3) 0, (4,6) Z2, (2,1,0) Z3. Refused formal 3-cell; raw exact m=2,3,6, primitive none.",
  "open_obligations": [
    "Extend simultaneous-break orbit classification to three or more faces and to breaks on zero or repeated edge occurrences.",
    "Test how joint break boundaries and orbit subgroups transform under sum-preserving subdivision and whether primitive normalization is canonical or lift-dependent.",
    "Classify collections of more than two general columns (p_j,q_j,0) together with possible rank-restoring additions and composite torsion orders.",
    "Exhibit a concrete record genuinely ambiguous between an H2 face-relation and an H1 quotient class before introducing any formal 3-cell.",
    "Decide whether certification/refusal and controlled presentation changes belong permanently outside R1/R2 or can be reduced to obstruction removal or structure construction.",
    "Determine scope limits of the Simul-Break-Orbit operad before attempting any nonabelian or higher-cell extension."
  ],
  "next_prompt": "RW-012: THREE-FACE BREAKS, SUBDIVISION, AND MULTI-COLUMN TORSION. Use the same oriented graph edges a_i:v0->vi, b_i:vi->v0 (i=1,2,3), edge order (a1,b1,a2,b2,a3,b3), canonical cochain (12,0,18,0,30,0), and face-boundary map U(u,v,w)=(u,u,v,v,w,w). The face triples are c1..c8 = (2,-1,-1),(4,-1,-3),(4,-3,-1),(2,1,-3),(1,0,-1),(1,-1,0),(1,0,0),(1,0,-1). (1) Break three distinct faces by one edge-sign flip in each. Find at least: (a) joint boundary zero while no pair and no single face is closed; (b) joint boundary zero with one proper pair also closed; (c) nonzero joint boundary whose gcd is not the gcd of the three individual defect gcds. For each compute full total boundary, raw paired evaluation, joint coboundary orbit subgroup, and reduced cosets modulo m=2,3,4,5,6,7,8,9,10,12,15,16,18,20,24,25,30,36. (2) Test subdivision of one chosen broken edge and a chosen paired edge: distinguish lift-dependent edgewise normalization from the cycle-functional joint orbit; state whether a canonical primitive orbit representative exists. (3) Using base after deleting c7 (whose lattice is the saturated plane x+y+z=0), adjoin three or more general columns (p_j,q_j,0), including examples with sum gcds 1,2,3,4,6, and one where a relation among columns coexists with H1 torsion. Classify rank, SNF, saturation index, H1, H2, and raw/primitive cocycle and exactness; keep exact certificates. (4) A formal 3-cell may be introduced only if a concrete record is first exhibited whose data cannot be assigned uniquely to an H2 kernel relation versus an H1 quotient class; otherwise record refusal. (5) Classify each operation as R1/R2/both/neither without treating certification as a new rule. Return at most one operad and one antibody."
}
```