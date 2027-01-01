## RW-009: exact finite-cell analysis

### 0. Presentation

Use edge order \((a_1,b_1,a_2,b_2,a_3,b_3)\) and vertex order \((v_0,v_1,v_2,v_3)\). The boundary is
\[
\partial_1=
\begin{pmatrix}
-1&1&-1&1&-1&1\\
1&-1&0&0&0&0\\
0&0&1&-1&0&0\\
0&0&0&0&1&-1
\end{pmatrix},
\]
so \(a_i+b_i\) is the \(i\)-th fundamental cycle. A face column \(c=(u,v,w)\) lifts to
\[
\partial_2(c)=(u,u,v,v,w,w)^T .
\]
Thus \(\partial_1\partial_2=0\). The eight face columns are
\[
\begin{aligned}
c_1&=(2,-1,-1),&c_2&=(4,-1,-3),&c_3&=(4,-3,-1),&c_4&=(2,1,-3),\\
c_5&=(1,0,-1),&c_6&=(1,-1,0),&c_7&=(1,0,0),&c_8&=(1,0,-1).
\end{aligned}
\]
The starting presentation already has \(c_5=c_8\).

The inherited canonical-tree representative is
\[
\phi=(12,0,18,0,30,0),
\]
i.e. \(a_i\mapsto(12,18,30)\) and \(b_i\mapsto0\). Its loop values are \((12,18,30)\), with \(d=\gcd(12,18,30)=6\).

---

### 1. One broken coefficient on \(a_1\); coboundary orbits modulo \(m\)

For face \(c_j=(u,v,w)\), flipping the coefficient of \(a_1\) changes its lifted boundary to
\[
z_j=(-u,u,v,v,w,w).
\]
Its failure to close is
\[
\partial_1z_j=(2u,-2u,0,0)=2u(v_0-v_1).
\]
Therefore closure survives coefficient reduction modulo \(m\) exactly when
\[
m\mid 2u.
\]

The raw canonical evaluation is
\[
E_j=\langle\phi,z_j\rangle=-12u+18v+30w.
\]
The eight values are:

\[
\begin{array}{c|c|c}
j&u&E_j\\ \hline
1&2&-72\\
2&4&-156\\
3&4&-132\\
4&2&-96\\
5&1&-42\\
6&1&-30\\
7&1&-12\\
8&1&-42
\end{array}
\]

A formal vertex coboundary \(\delta f\) adds \(f(\mathrm{head})-f(\mathrm{tail})\) to each edge value. Its evaluation on \(z_j\) is
\[
\langle\delta f,z_j\rangle=2u(f(v_0)-f(v_1)).
\]
As \(f(v_0)-f(v_1)\) ranges over \(\mathbb Z\), the full set of evaluations under vertex coboundaries is therefore
\[
E_j+2u\mathbb Z.
\]
Modulo \(m\), this is the coset
\[
\{\,r\in\mathbb Z/m\mathbb Z:\ r\equiv E_j\pmod{\gcd(2u,m)}\,\}.
\]
Hence:

- the **coboundary-invariant residue** is \(E_j\bmod g\), where \(g=\gcd(2u,m)\);
- the **lift-dependent terms** are arbitrary multiples of \(g\) modulo \(m\);
- the orbit has \(m/g\) elements.

For the eight faces, all \(E_j\) are even; \(E_1,E_4\equiv0\pmod4\), and \(E_2,E_3\equiv0\pmod4\) but \(\equiv4\pmod8\). Thus the possible residue sets depend only on \(u\in\{1,2,4\}\):

\[
\begin{array}{c|c|c|c}
m&u=1&u=2&u=4\\ \hline
2&\{0\}&\{0\}&\{0\}\\
3&\mathbb Z_3&\mathbb Z_3&\mathbb Z_3\\
4&\{0,2\}&\{0\}&\{0\}\\
5&\mathbb Z_5&\mathbb Z_5&\mathbb Z_5\\
6&\{0,2,4\}&\{0,2,4\}&\{0,2,4\}\\
7&\mathbb Z_7&\mathbb Z_7&\mathbb Z_7\\
8&\{0,2,4,6\}&\{0,4\}&\{4\}\\
9&\mathbb Z_9&\mathbb Z_9&\mathbb Z_9\\
12&\{0,2,4,6,8,10\}&\{0,4,8\}&\{0,4,8\}\\
18&\{0,2,\ldots,16\}&\{0,2,\ldots,16\}&\{0,2,\ldots,16\}\\
24&\{0,2,\ldots,22\}&\{0,4,8,12,16,20\}&\{4,12,20\}
\end{array}
\]
where \(\mathbb Z_m\) denotes all residues.

The closure-preserving moduli are \(m=2\) always; additionally \(m=4\) for \(u=2,4\); and \(m=8\) for \(u=4\). Odd moduli erase the canonical residue entirely because \(2u\) is invertible there.

---

### 2. Two subdivisions of \(a_1\)

Replace \(a_1:v_0\to v_1\) by
\[
v_0\xrightarrow{x_1}w_1\xrightarrow{x_2}w_2\xrightarrow{x_3}v_1,
\qquad x_1+x_2+x_3=12.
\]
Each face occurrence of \(a_1\) subdivides consistently, so closure of intact faces is preserved.

Because the total loop value is \(12\) and the other loop values are \(18,30\), the primitive loop-functional values are always
\[
\left(\frac{12}{6},\frac{18}{6},\frac{30}{6}\right)=(2,3,5)\in\mathbb Z^3.
\]
This integrality of the cycle functional is independent of the split.

A **specified split** admits an edgewise integer primitive cochain \(\phi/6\) iff every segment value is divisible by \(6\):
\[
(x_1,x_2,x_3)=(6r_1,6r_2,6r_3),\qquad r_1+r_2+r_3=2,\quad r_i\in\mathbb Z.
\]
Examples:

- preserving and signed: \((18,-6,0)=(6\cdot3,6\cdot(-1),0)\);
- preserving nonnegative: \((6,6,0)\);
- nonpreserving: \((5,7,0)\);
- nonpreserving and signed: \((-5,7,10)\).

For \((18,-6,0)\), the primitive edge cochain has segment values \((3,-1,0)\). For \((5,7,0)\), the cycle functional remains integral after division by \(6\), and the divided face evaluations remain integral, but the segment cochain has values \((5/6,7/6,0)\), so no integer edgewise primitive cochain exists in that specified lift.

However edgewise divisibility is not invariant under vertex coboundaries. For \((5,7,0)\), setting \(f(v_0)=f(v_1)=0\), \(f(w_1)=1\), \(f(w_2)=0\) gives the coboundary-shifted split
\[
(6,6,0).
\]
More generally, since \(x_1+x_2+x_3=12\equiv0\pmod6\), one can choose \(f(w_1),f(w_2)\) so that all three segments become divisible by \(6\), while keeping \(f(v_0)=f(v_1)=0\). Thus:

- **chosen-split edgewise divisibility** distinguishes \((18,-6,0)\) from \((5,7,0)\);
- **existence of an edgewise primitive representative in the coboundary orbit** does not distinguish them, because all cycle sums vanish modulo \(6\);
- **cycle-functional integrality** is invariant and holds in every case.

---

### 3. Selective face deletion and duplication

Duplicating a retained column never changes the column lattice, SNF, saturation or \(H_1\); it changes only the kernel presentation of \(H_2\). Deleting one face gives two cases, because \(c_5=c_8\):

\[
\begin{array}{c|c|c|c|c|c}
\text{deleted face}&r&\operatorname{SNF}&\Delta_1,\Delta_2,\Delta_3&
\text{saturation index}&H_1&H_2\text{ rank}\\ \hline
c_d,\ d\in\{1,2,3,4,5,6,8\}
&3&(1,1,1)&(1,1,1)&1&0&5\\
c_7&2&(1,1)&(1,1,0)&1&\mathbb Z&6
\end{array}
\]
Here \(\Delta_k\) are the \(k\)-th determinantal divisors. For deletion of \(c_7\), all retained columns lie in the saturated plane \(x+y+z=0\), and \(H_1\cong\mathbb Z\) via summing the three cycle coordinates. In every case
\[
\partial_1\partial_2=0
\]
holds integrally, hence modulo every \(m\).

Two exact kernel bases illustrate the two cases.

**A. Delete \(c_7\), duplicate \(c_1\).** Order the columns as
\((c_1^a,c_1^b,c_2,c_3,c_4,c_5,c_6,c_8)\). A \(\mathbb Z\)-basis of \(H_2=\ker\partial_2\) is
\[
\begin{aligned}
&c_1^a-c_6-c_8,\\
&c_1^b-c_6-c_8,\\
&c_2-c_6-3c_8,\\
&c_3-3c_6-c_8,\\
&c_4+c_6-3c_8,\\
&c_5-c_8.
\end{aligned}
\]
These six relations are independent.

**B. Delete \(c_1\), duplicate \(c_7\).** Order the columns as
\((c_2,c_3,c_4,c_5,c_6,c_7^a,c_7^b,c_8)\). A basis is
\[
\begin{aligned}
&c_2-c_6-3c_8,\\
&c_3-3c_6-c_8,\\
&c_4+c_6-3c_8,\\
&c_5-c_8,\\
&c_7^a-c_7^b.
\end{aligned}
\]

For intact faces the raw defects are
\[
D=(-24,-60,-36,-48,-18,-6,12,-18),
\]
and the primitive defects \(D/6\) are
\[
(-4,-10,-6,-8,-3,-1,2,-3).
\]
For example, in case A the raw and primitive defect multisets are respectively
\[
(-24,-60,-36,-48,-18,-6,-18,-24),
\]
\[
(-4,-10,-6,-8,-3,-1,-3,-4).
\]
In every allowed single deletion plus duplication, the retained raw-defect gcd remains \(6\), and the retained primitive-defect gcd remains \(1\).

Consequently, modulo the listed moduli:

- **chain closure:** holds modulo every \(m\);
- **raw cocycle** \(\langle\phi,\partial_2F\rangle\equiv0\bmod m\): exactly \(m=2,3,6\);
- **primitive cocycle** \(\langle\phi/6,\partial_2F\rangle\equiv0\bmod m\): none of \(m=2,\dots,24\) except the trivial modulus \(1\);
- **raw exactness** \(\phi=\delta f\bmod m\): exactly \(m=2,3,6\), since the loop values are all zero mod \(m\) iff \(m\mid6\);
- **primitive exactness**: none among the listed moduli, since \(\gcd(2,3,5)=1\).

Thus raw cocycle and raw exactness coincide on this particular list, but they are conceptually distinct; primitive certification removes both.

---

### 4. R1/R2 classification

Individual operations classify as follows.

- **Broken-face orbit calculation:** neither class. It diagnoses a closure failure and certifies its coboundary orbit; it neither removes the failure nor builds structure.
- **Double subdivision:** structure construction (R2), by adding two vertices and three directed edges. It does not remove an obstruction and leaves cycle homology unchanged.
- **Coboundary normalization of a split:** neither under a non-collapsing definition. It changes representative inside an already existing orbit; treating every local representational defect as an “obstruction removed” would make R1 universal and empty. It can be described as R1 only if R1 is weakened to include cosmetic lift changes.
- **Face duplication:** structure construction (R2), adding a formal 2-cell.
- **Face deletion:** neither by itself; here it changes presentation/rank but does not eliminate the modular obstruction under study. Deleting \(c_7\) changes \(H_1,H_2\), not by resolving a previously witnessed obstruction.
- **SNF/cocycle/exactness certification and retention of rank-drop data:** neither, consistent with earlier certification/refusal findings.

No pure R1 operation is required this round. The round mixes R2 subdivision/duplication, deconstruction by deletion, and non-R1/R2 certification. Aggregate `move_class` is therefore `ambiguous`.

---

```json
{
  "round": "RW-009",
  "selected_lift": null,
  "alternative_lifts": [],
  "new_terms": [
    "broken-face coboundary orbit",
    "coboundary-invariant modulus gcd(2u,m)",
    "lift-dependent residue class",
    "chosen-split edgewise primitive cochain",
    "cycle-functional primitive integrality",
    "selective face deletion-duplication"
  ],
  "claims": [
    {
      "id": "RW009-C1",
      "status": "PROVED",
      "text": "Flipping the a1 coefficient u of a face gives boundary defect 2u(v0-v1), raw evaluation -12u+18v+30w, and coboundary orbit E+2uZ; modulo m the orbit is exactly the residue class E modulo gcd(2u,m)."
    },
    {
      "id": "RW009-C2",
      "status": "CHECKED",
      "text": "For the eight faces the broken-boundary raw values are (-72,-156,-132,-96,-42,-30,-12,-42), producing the listed residue sets for all eleven moduli."
    },
    {
      "id": "RW009-C3",
      "status": "PROVED",
      "text": "A broken face remains closed modulo m exactly when m divides 2u."
    },
    {
      "id": "RW009-C4",
      "status": "CHECKED",
      "text": "After two subdivisions of the 12-valued edge, splits (18,-6,0) and (6,6,0) admit integer φ/6 edge values, whereas (5,7,0) does not in the specified lift; nevertheless (5,7,0) is coboundary-equivalent to (6,6,0), and the divided cycle functional (2,3,5) remains integral in all cases."
    },
    {
      "id": "RW009-C5",
      "status": "CHECKED",
      "text": "Deleting any one face except c7 followed by duplicating a retained face leaves lattice Z^3, SNF (1,1,1), saturation index 1, H1=0 and H2 rank 5; deleting c7 gives rank 2, SNF (1,1), determinantal divisors (1,1,0), H1=Z, saturation index 1 and H2 rank 6."
    },
    {
      "id": "RW009-C6",
      "status": "CHECKED",
      "text": "Explicit six- and five-relation kernel bases were obtained for representatives deleting c7 and c1 respectively."
    },
    {
      "id": "RW009-C7",
      "status": "CHECKED",
      "text": "After every single deletion and duplication the raw intact-face defect gcd is 6 and primitive defect gcd is 1; raw cocycle and raw exactness hold modulo exactly 2,3,6, while primitive cocycle and primitive exactness hold for none of the listed moduli above 1."
    },
    {
      "id": "RW009-C8",
      "status": "PROVED",
      "text": "Intact face deletion and duplication preserve partial_1 partial_2=0 integrally; only flipping a single edge coefficient breaks closure, with defect 2u(v0-v1)."
    },
    {
      "id": "RW009-C9",
      "status": "ASSUMED",
      "text": "The raw evaluations use the inherited canonical-tree edge representative a_i=(12,18,30), b_i=0 from RW-008; the coboundary orbit statement itself is independent of this choice."
    },
    {
      "id": "RW009-C10",
      "status": "UNRESOLVED",
      "text": "Whether passive coboundary normalization, face deletion, and certification/refusal should count as permanent additional move classes outside R1/R2 remains unresolved."
    }
  ],
  "countermodels": [
    "A closed cycle evaluation need not be invariant under vertex coboundaries once one edge coefficient is flipped; modulo odd m every residue can occur, while for u=4 and m=8 the sole residue is 4.",
    "Split (5,7,0) fails edgewise divisibility by 6 in its specified lift while retaining integral cycle-functional and primitive face evaluations; the coboundary shift f(w1)=1,f(w2)=0 converts it to (6,6,0).",
    "Deleting c7 collapses the face lattice from Z^3 to the saturated plane x+y+z=0, changing H1 from 0 to Z and H2 rank from 5 to 6; duplicating a face leaves the image lattice unchanged."
  ],
  "operads": [
    {
      "name": "BrokenFaceCoboundaryOrbit",
      "scope": "Finite connected directed graphs with Z-valued additive 1-cochains, formal faces whose lifted boundaries may fail closure, and evaluation modulo m under all integer vertex coboundaries.",
      "evidence": "RW-009 exact formula E+2uZ, invariant modulus gcd(2u,m), closure criterion m|2u, and complete residue table for u in {1,2,4}.",
      "open_obligations": "Multiple broken coefficients on distinct edges, simultaneous vertex boundaries, composite moduli beyond the tested list, torsion-valued comparisons, and refinement/face-deletion compatibility."
    }
  ],
  "antibodies": [
    {
      "name": "Edgewise-Divisibility-Is-Lift-Dependent",
      "scope": "Connected directed graphs with additive Z-comparisons whose cycle sums are divisible by d, especially after signed subdivision and vertex-coboundary changes.",
      "evidence": "RW-009 exhibits (5,7,0) versus (6,6,0) after subdivision of a 12-valued edge when d=6: chosen-lift edge divisibility differs while cycle-functional division by 6 remains integral and the two splits are coboundary-equivalent.",
      "open_obligations": "Specify when a canonical tree/lift is intended, distinguish chosen-lift from orbit-existence claims, and test broken faces where coboundary shifts do not cancel."
    }
  ],
  "move_class": "ambiguous",
  "move_class_note": "Individual operations separate cleanly: subdivision and face duplication are R2, broken-face and modular certification are neither, deletion is deconstruction rather than obstruction removal, and coboundary normalization is merely representative-changing. No pure R1 occurs, so the whole mixed round cannot be assigned uniquely to R1 or R2.",
  "ledger_line": "RW-009 [ambiguous]: broken face orbit E+2uZ; invariant mod gcd(2u,m). Subdivision: edgewise /6 lift-dependent vs cycle-functional. Delete c7 gives rank2,H1=Z,H2=6; else rank3,H2=5. Raw cocycle/exact m=2,3,6; primitive none. R2+neither certification.",
  "open_obligations": [
    "Generalize broken-face coboundary orbits to simultaneous breaks on several edges and compare closure-invariant subgroups.",
    "Decide whether edgewise primitive normalization is defined in a canonical lift or only as existence within a coboundary orbit.",
    "Test deleting c7 together with face additions that restore rank three, and track torsion and cocycle classes modulo composite moduli.",
    "Resolve whether representative-changing operations and certification/refusal require permanent move classes outside R1/R2.",
    "Test whether higher cells or torsion-valued comparisons are forced by any new witnessed obstruction; do not introduce them speculatively."
  ],
  "next_prompt": "ROUND RW-010: MULTI-BREAK ORBITS AND NORMALIZATION STABILITY. Work in the finite Z-chain complex from RW-009: v0..v3; edges a_i:v0->vi and b_i:vi->v0 for i=1,2,3; partial_1(a_i)=vi-v0, partial_1(b_i)=v0-vi; faces c1..c8=(2,-1,-1),(4,-1,-3),(4,-3,-1),(2,1,-3),(1,0,-1),(1,-1,0),(1,0,0),(1,0,-1), each mapped to (u,u,v,v,w,w). Canonical phi has edge values (12,0,18,0,30,0). (1) Flip two edge coefficients in one face, choosing at least one break on a1/a2 and one on distinct edge coordinates; compute partial_1 partial_2 mod m, the raw evaluation, and the full set under all vertex coboundaries for m=2,3,4,5,6,7,8,9,12,16,18,20,24,25,30,36. Identify the invariant subgroup and when closure modulo m survives. (2) For double subdivision of a1 into values summing to 12, state a precise canonical-vs-orbit criterion for edgewise primitive integrality; test five signed splits, including negative entries, and check interactions with a broken face. (3) Compare deleting c7 versus deleting c6 while selectively duplicating retained faces; if closure-preserving torsion columns can be constructed, classify changes in SNF, saturation, H1, H2 and raw/primitive cocycle-exactness. (4) Classify every operation as R1,R2,both,neither without forcing certification/refusal. Return exact certificates and at most one operad and one antibody."
}
```