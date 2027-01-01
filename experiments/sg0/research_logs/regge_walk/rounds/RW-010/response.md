## RW-010 — Multi-break orbits, subdivision normalization, and selective face duplication

Throughout this round the edge basis is ordered as  
\((a_1,b_1,a_2,b_2,a_3,b_3)\), with \(\partial_1(a_i)=v_i-v_0\), \(\partial_1(b_i)=v_0-v_i\), and
\[
\phi=(12,0,18,0,30,0).
\]
A face column \((u,v,w)\) is represented by the closed edge chain
\[
(u,u,v,v,w,w).
\]
All statements below are formal finite-chain-complex statements; no metric, connection, geometric curvature, or physical gauge structure is introduced.

### 1. Double-flip broken face

Use face \(c_1=(2,-1,-1)\), whose original boundary chain is
\[
(2,2,-1,-1,-1,-1).
\]
Flip its \(a_1\)-coefficient \(2\mapsto -2\) and its \(a_2\)-coefficient \(-1\mapsto 1\). The resulting broken face is
\[
E=(-2,2,1,-1,-1,-1).
\]
Its pair differences are \((x_i-y_i)=(-4,2,0)\). Therefore
\[
\partial_1 E=-4(v_1-v_0)+2(v_2-v_0)
          =2v_0-4v_1+2v_2.
\]
Thus \(\partial_1E\equiv0\pmod m\) iff \(m\mid 2\), so among the requested moduli closure survives only for \(m=2\).

The raw evaluation is
\[
\phi(E)=-2\cdot12+1\cdot18-1\cdot30=-36.
\]
For a vertex coboundary \(\delta t\), with \(t_i'=t(v_i)-t(v_0)\), the intermediate terms cancel because the original face pair coefficients were equal except at the two flipped positions; hence
\[
\phi(E+\delta t)=\phi(E)-4t_1'+2t_2'.
\]
Consequently the full coboundary orbit of evaluations is
\[
-36+2\mathbb Z.
\]
Modulo \(m\), the coboundary-shift subgroup is
\[
H_m=\langle -4,2\rangle\subseteq\mathbb Z/m
   =\gcd(2,m)\,\mathbb Z/m.
\]
For odd \(m\), \(H_m=\mathbb Z/m\), so the orbit is all of \(\mathbb Z/m\). For even \(m\), \(H_m=2\mathbb Z/m\); since \(-36\) is even, the orbit is the set of all even residues \(\{0,2,\ldots,m-2\}\). The invariant class in \((\mathbb Z/m)/H_m\) is zero for every even \(m\); the quotient is trivial for every odd \(m\).

Exact table:

| \(m\) | \((\partial_1E)_{v_0,v_1,v_2,v_3}\bmod m\) | \(-\,36\bmod m\) | full coboundary orbit modulo \(m\) |
|---:|:---:|---:|:---|
| 2 | (0,0,0,0) | 0 | {0} |
| 3 | (2,2,2,0) | 0 | \(\mathbb Z/3\) |
| 4 | (2,0,2,0) | 0 | {0,2} |
| 5 | (2,1,2,0) | 4 | \(\mathbb Z/5\) |
| 6 | (2,2,2,0) | 0 | {0,2,4} |
| 7 | (2,3,2,0) | 6 | \(\mathbb Z/7\) |
| 8 | (2,4,2,0) | 4 | {0,2,4,6} |
| 9 | (2,5,2,0) | 0 | \(\mathbb Z/9\) |
| 12 | (2,8,2,0) | 0 | {0,2,4,6,8,10} |
| 16 | (2,12,2,0) | 12 | {0,2,4,6,8,10,12,14} |
| 18 | (2,14,2,0) | 0 | even residues mod 18 |
| 20 | (2,16,2,0) | 4 | even residues mod 20 |
| 24 | (2,20,2,0) | 12 | even residues mod 24 |
| 25 | (2,21,2,0) | 14 | \(\mathbb Z/25\) |
| 30 | (2,26,2,0) | 24 | even residues mod 30 |
| 36 | (2,32,2,0) | 0 | even residues mod 36 |

In particular, zero raw evaluation modulo \(m\) does not imply closure: \(m=3,4,6,9,12,18,36\) have raw evaluation \(0\) but nonzero boundary defect.

### 2. Double subdivision and canonical versus orbit edgewise divisibility

Insert a vertex \(w\) and replace \(a_1\) by two directed edges \(a_1':v_0\to w\) and \(a_1'':w\to v_1\). A split \((x,y)\) means
\[
\psi(a_1')=x,\qquad \psi(a_1'')=y,\qquad x+y=12,
\]
with all other edges retaining their canonical values.

Let \(d=6=\gcd(12,18,30)\). Edgewise \(d\)-integrality after division by \(d\) means that every edge value is a multiple of \(d\).

- **Canonical criterion:** in the fixed subdivision presentation, edgewise \(/6\) integrality holds iff \(x\equiv y\equiv0\pmod6\). Since \(x+y=12\equiv0\pmod6\), this simply requires \(x\equiv0\pmod6\).
- **Orbit criterion:** there exists \(t\in\mathbb Z^{\{v_0,\ldots,v_3,w\}}\) such that
  \[
  \psi(e)+t(\operatorname{head}e)-t(\operatorname{tail}e)\in6\mathbb Z
  \quad\text{for every edge }e.
  \]
  This congruence is solvable iff every cycle sum of \(\psi\) is \(0\bmod6\). Cycle sums are \(x+y=12\), \(18\), and \(30\), all divisible by \(6\). Moreover, taking \(t_0=t_1=t_2=t_3=0\) and \(t_w=-x\) changes \((x,y)\) to \((0,12)\). Thus every integer split passes the orbit criterion, including negative splits.

Five signed splits:

| split \((x,y)\) | canonical \(/6\)? | a coboundary making edges divisible by 6 | orbit \(/6\)? |
|:---:|:---:|:---:|:---:|
| (6,6) | yes | \(t_w=0\) gives (6,6) | yes |
| (3,9) | no | \(t_w=-3\) gives (0,12) | yes |
| (0,12) | yes | \(t_w=0\) | yes |
| (-6,18) | yes | \(t_w=0\) gives (-6,18) | yes |
| (-2,14) | no | \(t_w=2\) gives (0,12) | yes |

Thus failure of edgewise divisibility in a chosen canonical split is not an orbit invariant.

**Interaction with the broken face.** Under formal subdivision, the coefficient \(-2\) of \(a_1\) in the broken face \(E\) is distributed to \(a_1'\) and \(a_1''\) separately: \((-2,-2)\). Hence its evaluation is still
\[
-2x-2y+\text{remaining terms}=-24-12=-36,
\]
independent of the split. The boundary at the new vertex vanishes because the two subdivided coefficients are equal, so the full coboundary orbit remains \(-36+2\mathbb Z\).

If one restricts to coboundaries that make every edge value divisible by \(6\), the other three undirected edge pairs force
\[
t_1\equiv t_2\equiv t_3\equiv t_0\pmod6.
\]
Then
\[
E\cdot\delta t=-4(t_1-t_0)+2(t_2-t_0)\in 12\mathbb Z.
\]
Therefore the edgewise-\(/6\) suborbit of broken-face evaluations is
\[
-36+12\mathbb Z,
\]
and after division by \(6\) it is \(-6+2\mathbb Z\). This restricted orbit is strictly smaller than the unrestricted \(-36+2\mathbb Z\). A break localized on only one subdivided segment would give a nonzero boundary coefficient at \(w\), so the intermediate coboundary then matters; the distributed-subdivision case above is the canonical formal substitution.

### 3. Deleting \(c_7\) versus deleting \(c_6\), duplication, and torsion columns

Recall the face triples:
\[
\begin{aligned}
&c_1=(2,-1,-1),\quad c_2=(4,-1,-3),\quad c_3=(4,-3,-1),\\
&c_4=(2,1,-3),\quad c_5=(1,0,-1),\quad c_6=(1,-1,0),\\
&c_7=(1,0,0),\quad c_8=(1,0,-1)=c_5.
\end{aligned}
\]
All columns except \(c_7\) lie in the saturated plane \(P=\{x\in\mathbb Z^3:x_1+x_2+x_3=0\}\).

#### Delete \(c_7\)

The retained columns include \(c_5=(1,0,-1)\) and \(c_6=(1,-1,0)\), which already generate all of \(P\). Hence
\[
L=P,\quad \operatorname{rank}L=2,\quad
\operatorname{SNF}=(1,1,0),\quad
\operatorname{sat}(L)=P,\quad
\text{saturation index}=1,
\]
and
\[
H_1=\mathbb Z^3/P\cong\mathbb Z,\qquad H_2\cong\mathbb Z^{\,7-2}=\mathbb Z^5
\]
when the deleted cell is literally removed. If the deleted column is retained as a zero column (the convention matching the compact RW-009 count “6”), the kernel dimension is \(8-2=6\).

#### Delete \(c_6\)

The retained columns include \(c_5,c_8\), \(c_1\), and \(c_7\). The columns \(c_5,c_1\) generate \(P\), while \(c_7\) has coordinate sum \(1\); hence they generate all of \(\mathbb Z^3\):
\[
L=\mathbb Z^3,\quad \operatorname{rank}L=3,\quad
\operatorname{SNF}=(1,1,1),\quad
\text{saturation index}=1,\quad
H_1=0,\quad H_2\cong\mathbb Z^{\,7-3}=\mathbb Z^4.
\]
With a retained zero slot, \(H_2\) has rank \(5\).

#### Selective duplication of retained faces

Duplicating an existing column does not change the generated image lattice \(L\) or any determinantal ideal. Therefore:

- SNF nonzero invariant factors are unchanged;
- saturation and its index are unchanged;
- \(H_1\) is unchanged;
- raw and primitive cocycle-exactness are unchanged;
- each genuinely new duplicated two-cell increases \(\dim C_2\) by \(1\) and leaves rank unchanged, hence raises \(\operatorname{rank}H_2\) by \(1\).

Thus duplication after deleting \(c_7\) cannot restore rank \(3\) or create torsion, because all retained columns lie in the already saturated plane \(P\). Duplication after deleting \(c_6\) cannot change the already full lattice \(\mathbb Z^3\).

#### Closure-preserving torsion columns

A closed formal face need only satisfy equal coefficients on \(a_i,b_i\); any triple \((u,v,w)\) is allowed. Introduce
\[
T_k=(k,0,0)\quad\longleftrightarrow\quad(k,k,0,0,0,0),\qquad k\ge1.
\]
It is automatically closure preserving. After deleting \(c_7\), adjoining \(T_k\) gives
\[
L_k=P+\mathbb Z(k,0,0)
   =\{x\in\mathbb Z^3:x_1+x_2+x_3\equiv0\pmod k\}.
\]
If \(k=1\), \(L_1=\mathbb Z^3\), restoring the torsion-free result of deleting \(c_6\). If \(k>1\),
\[
\operatorname{rank}L_k=3,\quad
\operatorname{SNF}=(1,1,k),\quad
\operatorname{sat}(L_k)=\mathbb Z^3,\quad
\text{saturation index}=k,
\]
\[
H_1\cong\mathbb Z_k,\qquad
H_2\text{ rank unchanged relative to the pre-addition rank-2 complex}.
\]
Thus closure-preserving torsion columns are constructible, but only after the rank deficiency is restored; they replace the free \(\mathbb Z\) in \(H_1\) by finite torsion \(\mathbb Z_k\).

#### Raw versus primitive cocycle-exactness

Let \(p=(12,18,30)\) be the cycle-sum vector of \(\phi\), and let
\[
q=\frac{p}{6}=(2,3,5)
\]
be the primitive normalization. For a face-image lattice \(L\), exactness modulo \(m\) requires
\[
\exists x\in L:\quad 2x\equiv p\pmod m
\]
for the raw test, and \(2x\equiv q\pmod m\) for the primitive test.

For \(L=P\) (delete \(c_7\)):

- raw exactness for \(m\) odd requires \(m\mid60\);
- raw exactness for \(m\) even requires \(m/2\mid30\) (the components of \(p\) are all even);
- primitive exactness is impossible for even \(m\); for odd \(m\) it requires \(m\mid10\).

Among the requested moduli:
\[
\begin{aligned}
\text{raw: }&\{2,3,4,5,6,12,20,30\},\\
\text{primitive: }&\{5\}.
\end{aligned}
\]

For \(L=\mathbb Z^3\) (delete \(c_6\), or delete \(c_7\) plus \(T_1\)):

- raw exactness holds for every requested \(m\), because every component of \(p\) is even;
- primitive exactness holds for every odd \(m\), i.e. \(\{3,5,7,9,25\}\), and fails for every even \(m\) because \(q=(2,3,5)\) has odd components.

For \(L_k\) with \(k>1\), the unified criterion is: let \(g=\gcd(2,m)\). Solvability requires \(g\mid A_i\) for every component of \(A=p\) or \(q\), and then
\[
\gcd(m/g,k)\mid S_0,
\]
where \(S_0\) is any sum of a solution of \(2x_i\equiv A_i\pmod m\). Equivalently:

- raw, \(m\) odd: \(\gcd(m,k)\mid30\);
- raw, \(m\) even: \(\gcd(m/2,k)\mid30\);
- primitive: even \(m\) fails; odd \(m\) requires \(\gcd(m,k)\mid5\).

Illustrative consequences: \(k=2\) leaves these exactness sets equal to \(k=1\); \(k=3\) makes primitive exactness fail for \(m=3,9\) but retain \(5,7,25\); \(k=4\) makes raw exactness fail at \(m=8,16,24\); \(k=7\) makes both raw and primitive fail at \(m=7\).

### 4. R1/R2 operation classification

| Operation | Class | Reason |
|---|---|---|
| Flip two edge incidences to create \(E\) | neither | Introduces a presentation defect; neither removes an obstruction nor builds new structure. |
| Compute boundary, raw evaluation, and coboundary orbit modulo \(m\) | neither | Certification/diagnosis only; whether this counts as progress remains unresolved. |
| Sum-preserving double subdivision | R2 | Adds one vertex and one edge; refines the formal complex. |
| Intermediate-vertex coboundary \(t_w=-x\) | R1 | Uses existing coboundary structure to remove the witnessed \(/6\) divisibility obstruction. |
| Literal deletion of \(c_6\) or \(c_7\) | neither | Removes a cell; it is not obstruction removal or construction. |
| Selective ordinary duplication of retained faces | R2 | Adds redundant cells, increasing \(H_2\) without changing image lattice or \(H_1\). |
| Adjoin \(T_1=(1,0,0)\) after deleting \(c_7\) | both | Builds a new face and removes the free \(H_1\cong\mathbb Z\) obstruction. |
| Adjoin \(T_k\), \(k>1\) | R2; partial-obstruction status ambiguous | Builds a rank-restoring face but leaves \(H_1=\mathbb Z_k\), so the free part disappears while torsion remains. |
| SNF, saturation, exactness certification | neither | No structural change. |

This round contains pure R1 (coboundary correction of divisibility), pure R2 (subdivision or duplication), a both-class operation (\(T_1\)), and neither-class certification/deletion operations. Hence R1/R2 do not collapse, but they do not partition all operations unless certification and refusal are excluded by a separate decision. That decision is not forced here.

No physical theory, geometric curvature, U(1), SU(2), or SU(3) was reached or introduced.

```json
{
  "round": "RW-010",
  "selected_lift": {
    "name": "SELECTED-LIFT: SubdivisionCoboundaryOrbitRepresentation",
    "obstruction": "A canonical signed split of a subdivided edge can fail edgewise divisibility by the primitive normalization factor 6 even though a vertex coboundary supplies an integral primitive representative; a broken face can also have nonzero boundary modulo m.",
    "structure": "One formal intermediate vertex w, two directed edges replacing a1 with sum-preserving boundary, and consideration of the full integer vertex-coboundary orbit; face coefficients are transported uniformly under subdivision.",
    "retained": "Cycle sums (12,18,30), integral edge-chain boundary, raw versus primitive normalization, canonical versus orbit divisibility, and broken-face evaluation orbits.",
    "obligation": "Verify that edgewise d-divisibility after a coboundary is equivalent to all cycle sums being zero mod d, and verify that distributed subdivision leaves the broken-face boundary and evaluation unchanged while restricting to 12Z under divisibility-preserving coboundaries.",
    "cost": "Adds one vertex and one edge to the finite graph; no higher cell, metric, or physical structure is added.",
    "assumptions": [
      "A sum-preserving subdivision replaces coefficient k on a1 by k on each segment of the two-edge path.",
      "Vertex coboundaries act by t(head)-t(tail) on directed edges.",
      "Signed integer split values are permitted.",
      "Face incidences are transported uniformly unless a localized break is explicitly introduced.",
      "Modular tests use the ring Z/m."
    ]
  },
  "alternative_lifts": [
    {
      "name": "CanonicalSplitOnly",
      "why_not_selected": "It rejects splits such as (3,9) and (-2,14) as non-integral although a single intermediate-vertex coboundary gives (0,12), so it confuses presentation with orbit invariant."
    },
    {
      "name": "UnsubdividedEdgeOnly",
      "why_not_selected": "It preserves cycle sums but cannot test segment-by-segment divisibility or the difference between canonical and coboundary realizations."
    },
    {
      "name": "AdjoinTorsionColumnBeforeComparison",
      "why_not_selected": "It changes rank and H1 before the c6/c7 deletion comparison is complete and costs an unnecessary face at this stage."
    }
  ],
  "new_terms": [
    "double-flip broken boundary orbit",
    "canonical-versus-orbit edgewise d-integrality",
    "closure-preserving torsion column T_k",
    "literal-deletion versus zero-slot H2 convention",
    "restricted edgewise-divisible coboundary suborbit"
  ],
  "claims": [
    {
      "id": "RW010-C1",
      "status": "CHECKED",
      "text": "For E=(-2,2,1,-1,-1,-1), partial_1 E=2v0-4v1+2v2, so closure mod m survives among the tested moduli only at m=2."
    },
    {
      "id": "RW010-C2",
      "status": "CHECKED",
      "text": "phi(E)=-36 and the evaluation orbit under all vertex coboundaries is -36+2Z; modulo even m it is the even-residue class, and modulo odd m it is all of Z/m."
    },
    {
      "id": "RW010-C3",
      "status": "PROVED",
      "text": "For the subdivided edge, edgewise 6-divisibility in some coboundary representative holds iff all cycle sums are 0 mod 6; with x+y=12,18,30 this holds for every integer split."
    },
    {
      "id": "RW010-C4",
      "status": "CHECKED",
      "text": "Of the five tested splits (6,6),(3,9),(0,12),(-6,18),(-2,14), only those with x divisible by 6 pass the canonical /6 test, while all five pass the orbit test."
    },
    {
      "id": "RW010-C5",
      "status": "CHECKED",
      "text": "Uniform transport of the broken face to the subdivided edge leaves its evaluation at -36 and its boundary orbit at -36+2Z; restricting to edgewise-divisible representatives restricts the evaluation orbit to -36+12Z."
    },
    {
      "id": "RW010-C6",
      "status": "CHECKED",
      "text": "Literally deleting c7 gives L=P, SNF (1,1,0), H1=Z, H2 rank 5; deleting c6 gives L=Z3, SNF (1,1,1), H1=0, H2 rank 4. Retaining a zero column adds one to both H2 ranks."
    },
    {
      "id": "RW010-C7",
      "status": "PROVED",
      "text": "Ordinary duplication of a retained face does not change image lattice, nonzero SNF factors, saturation, H1, or cohomological exactness; it increases H2 rank by one per genuinely added duplicate cell."
    },
    {
      "id": "RW010-C8",
      "status": "CHECKED",
      "text": "The closed column T_k=(k,0,0) adjoined after deleting c7 yields SNF (1,1,k), saturation index k, and H1=Z_k for k>1; T_1 restores H1=0."
    },
    {
      "id": "RW010-C9",
      "status": "CHECKED",
      "text": "After deleting c7, raw exactness modulo the tested m occurs for {2,3,4,5,6,12,20,30} and primitive exactness only for {5}; after deleting c6, raw exactness occurs for every tested m and primitive exactness for all odd m {3,5,7,9,25}."
    },
    {
      "id": "RW010-C10",
      "status": "PROVED",
      "text": "After deleting c7 and adding T_k, raw exactness is governed by gcd(m,k)|30 for odd m and gcd(m/2,k)|30 for even m; primitive exactness fails for even m and for odd m requires gcd(m,k)|5."
    },
    {
      "id": "RW010-C11",
      "status": "CHECKED",
      "text": "The round contains pure R1, pure R2, both, and neither operations, so R1/R2 neither collapse nor partition every recorded operation unless certification/refusal is independently ruled in or out."
    },
    {
      "id": "RW010-C12",
      "status": "UNRESOLVED",
      "text": "It remains undecided whether certification/refusal and literal face deletion are permanent additional move classes or only higher-order obligations."
    }
  ],
  "countermodels": [
    "E demonstrates that raw face evaluation 0 mod m does not imply closure mod m: at m=3 the raw evaluation is 0 while partial_1 E=(2,2,2,0) is nonzero.",
    "The split (3,9) is a counterexample to inferring failure of orbit edgewise /6 integrality from failure in the canonical split; t_w=-3 gives (0,12).",
    "T_2 shows that rank restoration alone does not eliminate torsion: rank becomes 3 but H1=Z_2, not 0.",
    "Duplicating retained faces changes H2 but provides a counterexample to any claim that SNF or H1 must change when cells are added."
  ],
  "operads": [
    {
      "name": "BrokenBoundaryCoboundaryOrbit",
      "scope": "Finite directed Z-chain complexes with paired closed graph edges, formal 2-cell columns, arbitrary single- or multi-edge sign flips, vertex coboundary action, raw evaluation, and reduction modulo m.",
      "evidence": "RW-010 double-flip E gives pair differences (-4,2,0), raw evaluation -36, orbit -36+2Z, shift subgroup gcd(2,m)Z/m, and closure only when m divides gcd(4,2). Distributed subdivision leaves the orbit unchanged, while edgewise-divisibility restriction cuts it to -36+12Z.",
      "open_obligations": "Multiple independently broken faces, cancellation between defects on shared edges, localized breaks after subdivision, torsion-valued comparisons, and higher-cell differentials."
    }
  ],
  "antibodies": [
    {
      "name": "FaceDuplication-Preserves-Image-Lattice",
      "scope": "Finite integer chain complexes where a cell is represented by a column of partial_2 and is duplicated without scaling or changing entries.",
      "evidence": "Deleting c7 or c6 and selectively duplicating retained columns leaves determinantal ideals and the generated lattice unchanged; only the domain kernel, hence H2 rank, grows.",
      "open_obligations": "Interactions with a nonzero partial_3, restrictions to specified modular subrings, and weighted or scaled copies that are not literal duplicates."
    }
  ],
  "move_class": "ambiguous",
  "move_class_note": "The round contains pure R1 (coboundary correction of divisibility), pure R2 (subdivision and literal duplication), a both-class operation (T_1 restores rank and removes free H1), and neither-class operations (certification, diagnosis, literal deletion). Whether neither-class certification is legitimate progress remains unresolved; R1/R2 do not collapse.",
  "ledger_line": "RW-010 [ambiguous]: double-flip face has boundary (2,-4,2,0), orbit -36+2Z, closure mod m only m=2. Canonical vs orbit /6 differs; del c7 gives H1=Z vs del c6 0; duplicates only change H2; T_k gives Z_k. R1/R2/certification mixed.",
  "open_obligations": [
    "Decide whether certification/refusal and literal deletion require permanent move classes outside R1/R2.",
    "Test simultaneous breaks on two distinct faces and classify cancellation or reinforcement of their boundary defects and evaluation orbit subgroups.",
    "Classify all closure-preserving new faces that restore rank while producing prescribed torsion orders and index-k saturation defects.",
    "Determine how localized breaks after subdivision interact with the intermediate-vertex coboundary subgroup.",
    "Test whether nonzero partial_3 changes the duplication antibody by allowing relations among duplicated faces or nontrivial H2 torsion.",
    "Extend modular exactness classification to composite torsion lattices not of the form P+Z(k,0,0)."
  ],
  "next_prompt": "RW-011: MULTI-FACE BREAKS AND GENERAL TORSION LATTICES. Use the same vertices v0..v3, edges a_i:v0->vi and b_i:vi->v0, edge order (a1,b1,a2,b2,a3,b3), canonical cochain (12,0,18,0,30,0), and faces c1..c8 mapped by (u,v,w)->(u,u,v,v,w,w) with triples (2,-1,-1),(4,-1,-3),(4,-3,-1),(2,1,-3),(1,0,-1),(1,-1,0),(1,0,0),(1,0,-1). (1) Break two distinct faces simultaneously by choosing one flipped edge in each, including a choice where their boundary defects partially cancel at a vertex and a choice where they add; compute total boundary, raw paired evaluation, vertex-coboundary orbit subgroup and coset modulo m=2,3,4,5,6,7,8,9,12,16,18,20,24,25,30,36. Distinguish per-face closures from joint closure. (2) After deleting c7, adjoin two closed columns T_k=(k,0,0), T_l=(l,0,0) and more generally columns (p,q,0); classify rank, SNF, saturation index, H1, H2, and raw/primitive exactness. Include at least examples (k,l)=(2,3),(4,6), and (p,q)=(2,1). (3) Test whether a formal 3-cell can impose a chosen relation among face columns without changing partial_1 partial_2=0 only if a concrete ambiguity between H2 and H1 is first exhibited; otherwise record the refusal and obligation. (4) Classify each operation as R1,R2,both,neither without assuming certification/refusal is a new rule. Exact certificates only; return at most one operad and one antibody."
}
```