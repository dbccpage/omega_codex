## RW-003: Multi-cycle, face-dependence, and normalization

### 0. A specification obstruction

The requested example cannot exist in an abelian group without torsion: values \(2\) and \(3\) on independent cycles generate the subgroup

\[
\gcd(2,3)\mathbb Z=\mathbb Z,
\]

so \(d=1>\!/\,>1\). No additional independent cycle values can repair this while retaining both \(2\) and \(3\), since every generated subgroup containing them still has gcd \(1\). I therefore use two finite models: \(W_{24}\) with defects \(2,4\) and \(d=2\), and \(W_{23}\) with defects \(2,3\) and \(d=1\). This distinction is retained rather than silently replacing the requested data.

### 1. Graph, cycle lattice, image subgroup, and covers

Let \(W\) have vertices \(v_0,v_1,v_2\) and directed edges

\[
a_0:v_0\to v_1,\quad a_1:v_1\to v_0,\quad
b_0:v_0\to v_2,\quad b_1:v_2\to v_0 .
\]

It is connected, with \(V=3,E=4\), so \(H_1(W;\mathbb Z)\cong\mathbb Z^2\). A basis is

\[
A=a_0+a_1,\qquad B=b_0+b_1 .
\]

For \(c\in C^1(W;\mathbb Z)\), loop evaluation is
\(\phi_c(nA+kB)=n\,c(A)+k\,c(B)\).

Define

\[
W_{24}: c(a_0)=1,c(a_1)=1,c(b_0)=1,c(b_1)=3,
\]
\[
W_{23}: c(a_0)=1,c(a_1)=1,c(b_0)=1,c(b_1)=2.
\]

Then

\[
\phi_{24}(n,k)=2n+4k,\qquad \operatorname{im}\phi_{24}=2\mathbb Z,\ d=2,
\]
\[
\phi_{23}(n,k)=2n+3k,\qquad \operatorname{im}\phi_{23}=\mathbb Z,\ d=1.
\]

The voltage lift has vertices \((v,z)\in V(W)\times\mathbb Z\) and each directed edge \(u\to v\) of value \(q\) lifts to \((u,z)\to(v,z+q)\). The number of components is \([\,\mathbb Z:\operatorname{im}\phi\,]\). Thus:

- \(W_{24}\) gives two components; each has deck stabilizer \(2\mathbb Z\cong\mathbb Z\).
- \(W_{23}\) gives one component with deck group \(\mathbb Z\).
- If \(\operatorname{im}\phi=\{0\}\), there are infinitely many copies and no canonical nonzero divisor.

For a connected graph, \(c\bmod d\) is exact iff every loop evaluation is \(0\bmod d\). Hence, when \(\operatorname{im}\phi=d\mathbb Z\) with \(d>0\), choose \(h\in C^0(W;\mathbb Z)\) such that \(c-\delta h\) is edgewise divisible by \(d\), where \((\delta h)(u\to v)=h(v)-h(u)\), and define the normalized class

\[
c_{\mathrm{norm}}=\frac{c-\delta h}{d}\in H^1(W;\mathbb Z).
\]

Different choices of \(h\) change only a coboundary. For \(W_{24}\), choose \(h(v_0)=0,h(v_1)=1,h(v_2)=1\); then

\[
c-\delta h=(0,2,0,4),\qquad c_{\mathrm{norm}}=(0,1,0,2),
\]

with loop values \(1,2\). Thus the primitive normalized character is obtained uniquely up to sign and coboundary; an actual edge representative depends on the gauge choice. If \(d=1\), division by a nontrivial \(d>1\) is not integral. If a proper divisor of \(d\) is chosen, the result is divisible but not primitive unless that choice is separately specified. If the image is zero, every divisor vacuous works and no canonical one exists.

### 2. Raw reduction versus normalized reduction

Let raw reduction be \(z\mapsto z\bmod m\), and normalized reduction be the reduction of \(\phi/d\bmod m\). A vertex potential exists mod \(m\) iff the corresponding map \(H_1(W;\mathbb Z)\to\mathbb Z/m\) is zero.

For \(W_{24}\), \(\phi(n,k)=2(n+2k)\), while normalized \(\phi'(n,k)=n+2k\).

| \(m\) | raw map | raw kernel | raw potential? | normalized map | normalized kernel | normalized potential? |
|---|---|---|---|---|---|---|
| 2 | \(0\) | all \(\mathbb Z^2\) | yes | \(n\bmod 2\) | \(2\mathbb Z\oplus\mathbb Z\) | no |
| 3 | \(2n+k\bmod 3\) | \(n+2k\equiv0\pmod3\) | no | \(n+2k\bmod3\) | same | no |
| 5 | \(2n+4k\bmod5\) | \(n+2k\equiv0\pmod5\) | no | \(n+2k\bmod5\) | same | no |

Raw mod \(2\) already has potential \(h=(0,1,1)\bmod2\), but normalized mod \(2\) has value \(1\) on \(A\), so no potential exists. For \(m=3,5\), multiplication by \(d=2\) is invertible modulo \(m\), so raw and normalized kernels and potential existence agree. More generally raw and normalized reductions can differ only where \(\gcd(d,m)>1\).

For \(W_{23}\), \(d=1\), so raw and normalized are identical. For \(m=2,3,5\) respectively the kernels are \(k\equiv0\pmod2\), \(n\equiv0\pmod3\), and \(2n+3k\equiv0\pmod5\); the image is all of \(\mathbb Z/m\) and no potential exists in any of these three cases.

### 3. Two formal faces sharing one edge

Use vertices \(v_0,v_1,v_2,v_3\) and directed edges

\[
s:v_0\to v_1,\quad a:v_1\to v_2,\quad b:v_2\to v_0,\quad
c:v_1\to v_3,\quad d:v_3\to v_0.
\]

Here \(V=4,E=5\), so \(H_1\) has rank \(2\). Attach oriented formal 2-cells with

\[
\partial F_1=s+a+b=:C_1,\qquad
\partial F_2=s+c+d=:C_2 .
\]

They share \(s\) with the same orientation. The two boundaries form an integral basis of \(H_1\). Assign

\[
c(s)=1,\ c(a)=1,\ c(b)=0,\ c(c)=1,\ c(d)=2.
\]

Then the face defects are

\[
D(F_1)=c(\partial F_1)=1+1+0=2,\qquad
D(F_2)=c(\partial F_2)=1+1+2=4.
\]

On a general formal 2-chain \(n_1F_1+n_2F_2\), the defect is \(2n_1+4n_2\).

For any gauge shift \(c\mapsto c+\delta h\),

\[
D_{c+\delta h}(F)=c(\partial F)+(\delta h)(\partial F)=D_c(F),
\]

because \((\delta h)(\partial F)=h(\partial\partial F)=0\). Thus the defects \(2,4\), and all their reductions, are gauge-invariant. Potential existence is likewise gauge-invariant, since \(c=\delta p\) implies \(c+\delta h=\delta(p+h)\).

Now subdivide the shared edge \(s\) by inserting \(w\) and replacing it by
\(s_0:v_0\to w\), \(s_1:w\to v_1\), with values \(1,0\). Both face boundaries become \(s_0+s_1+a+b\) and \(s_0+s_1+c+d\), and their defects remain \(2\) and \(4\). Coboundaries telescope:

\[
(\delta h)(s_0)+(\delta h)(s_1)=h(v_1)-h(v_0).
\]

If \(c=\delta p\), choose \(p(w)=p(v_0)+c(s_0)\), and the potential extends; conversely restriction recovers the old potential. Hence potential existence and face defects are invariant under sum-preserving subdivision and simultaneous rewriting of every face boundary. The split itself is not canonical: a subdivision must supply values whose sum equals the original edge value. Without that condition the invariance fails.

Raw reduction modulo \(2\) has zero defects on both faces and hence has a potential; primitive normalized reduction has defects \(1,0\bmod2\) and no potential. This repeats the distinction inside the two-face model.

### 4. Separating the four notions

- A **closed 1-cycle** is an integral 1-chain \(z\) with \(\partial z=0\).
- Its **holonomy** is \(c(z)\in\mathbb Z\), independent of whether a 2-cell exists.
- A **formal filling** is extra incidence data \(\partial F=z'\), not a geometric face or metric surface.
- A **face defect** is \(D_c(F)=c(\partial F)\); it is the value of the would-be cellular coboundary on \(F\), not geometric curvature.

Explicit witnesses:

1. **Nonzero holonomy, no face:** \(W_{23}\) has \(c(A)=2,c(B)=3\) and no 2-cells. There is nonzero holonomy and no face defect at all.
2. **Two faces, no metric:** the five-edge complex above has formal faces \(F_1,F_2\) sharing \(s\), defects \(2,4\), and no metric, dimension, connection, curvature, or geometric filling data.

### 5. Lift menu and selected lift

The obstruction is that raw coefficient reduction can erase a normalized deck character when \(\gcd(d,m)>1\), while the requested defect pair \(2,3\) cannot have \(d>1\). Alternatives considered:

1. **Raw coefficient reduction.** Cheapest, but loses the distinction \(1\in\mathbb Z/2\) on \(W_{24}\); rejected as faithful normalized presentation.
2. **Retain both raw and normalized reductions in parallel.** Retains all finite data, but doubles bookkeeping and does not specify canonical normalization; not least sufficient.
3. **Rational division by \(d\).** Produces fractions outside the integral comparison group and invalidates \(\mathbb Z/m\) reduction; unnecessary and lossy for finite character data.
4. **Primitive deck normalization.** Select the positive generator \(d\) of a nonzero image subgroup \(d\mathbb Z\), solve \(c-\delta h\equiv0\pmod d\), and retain the cohomology class \((c-\delta h)/d\) before any mod-\(m\) reduction. This is the least sufficient lift for comparing raw and normalized monodromy. It introduces only the representational choices of a positive primitive generator and working modulo coboundaries; no geometric or physical structure is added.

This is recorded as **SELECTED-LIFT: PrimitiveDeckNormalization**, not as a derived physical result. For finite connected directed graphs with \(\mathbb Z\)-comparisons its gauge, sign, and subdivision behaviour is checked here; extension to zero image, torsion coefficients, or other composition remains an obligation.

### 6. R1/R2 classification test

Classifying the actual operations:

- Constructing \(W_{23},W_{24}\), cycle bases, and face incidences: **structure construction (R2)**.
- Exhibiting \(\gcd(2,3)=1\) and splitting the specification: the counterexample alone changes no accepted model, while splitting removes the inconsistent request; **ambiguous/obstruction identification**, with the removal component R1.
- Primitive normalization: it removes representative ambiguity and constructs a primitive class; **ambiguous**, since it does both.
- Reduction modulo \(m\): it constructs a quotient coefficient record and can make an obstruction disappear; **ambiguous**, and lossy when used in place of normalized reduction.
- Face attachment and sum-preserving subdivision: **structure construction (R2)**; invariance checks are verification operations.
- Exact proof certification: at model level it neither alters the graph/cochain nor removes an algebraic obstruction; at obligation level it discharges the recorded verification obligation. Thus it is a candidate **neither** operation under the first reading, but is reabsorbed into R1 under the second. This remains unresolved rather than forced by definition.
- Rejection of the raw-reduction lift: a negative selection decision; it can be treated as removing a threatened loss of distinction (R1) or as neither, since no accepted mathematical structure is changed.

Therefore this round contains mixed operations and its overall class is **ambiguous**. Exact certification and lift rejection remain candidate additional operations, but no unequivocal non-collapsing counterexample is established because "recorded unresolved obligation" can be treated as an obstruction.

### 7. Scope-limited reusable products

**Operad: PrimitiveCellularDefect.** Scope: finite connected directed graphs with abelian \(\mathbb Z\)-valued 1-cochains, formal oriented 2-cell boundaries including shared edges, and sum-preserving subdivision; separates loop evaluation, image gcd, primitive normalization, raw/normalized modulus reduction, and face defects. Open: multiple face relations and \(H_2\), zero image, torsion coefficients, and nonabelian composition only if later forced.

**Antibody: RawReduction-May-Erase-PrimitiveHolonomy.** Scope: cases with nonzero image \(d\mathbb Z\) and modulus sharing a factor with \(d\). Evidence: \(W_{24}\) at \(m=2\), where raw reduction has a potential while primitive reduction has nonzero holonomy. Open: general gcd analysis and zero-image case.

```json
{
  "round": "RW-003",
  "selected_lift": {
    "name": "SELECTED-LIFT: PrimitiveDeckNormalization",
    "obstruction": "Raw coefficient reduction can erase a nonprimitive deck character when gcd(d,m)>1, and the requested defects 2 and 3 cannot simultaneously realize d>1 in an abelian Z-comparison group.",
    "structure": "For nonzero image dZ, choose the positive generator d, choose h with c-delta(h) edgewise divisible by d, and retain the coboundary-invariant class (c-delta(h))/d before mod-m reduction.",
    "retained": "Primitive loop evaluations and their distinction under every modulus m, including where raw reduction vanishes; orientation retained up to sign; failed 2,3 specification retained as a separate countermodel.",
    "obligation": "Verify invariance under all gauge choices, basepoint choices, sum-preserving subdivisions, later multi-face relations, zero-image cases, and any future coefficient system; do not treat the lift as derived physical structure.",
    "cost": "One gcd computation, one spanning-tree solution modulo d, and one extra cohomology-normalization record; linear in V+E for finite graphs.",
    "assumptions": [
      "When the image is nonzero, select the positive generator d of its unique subgroup dZ.",
      "An edge representative normalized modulo coboundaries is sufficient; no particular gauge value h is canonical.",
      "Subdivision comparisons require explicitly supplied sum-preserving split values.",
      "No ambient geometry, metric, manifold, dimension, connection, or physical interpretation is assumed."
    ]
  },
  "alternative_lifts": [
    {
      "name": "RawCoefficientModuloM",
      "why_not_selected": "At m=2 on W24 it makes the cochain exact and erases the nonzero primitive holonomy; it is lossy whenever gcd(d,m)>1."
    },
    {
      "name": "ParallelRawAndNormalizedRecords",
      "why_not_selected": "Retains both presentations but duplicates data and does not select a canonical primitive normalization; larger bookkeeping without additional distinction."
    },
    {
      "name": "RationalDivisionByD",
      "why_not_selected": "Leaves the integral Z/m comparison setting and supplies no needed distinction; non-integral presentation is more costly and incompatible with finite mod-m tests."
    }
  ],
  "new_terms": [
    "primitive image subgroup dZ",
    "normalized deck character (c-delta(h))/d",
    "raw versus normalized coefficient reduction",
    "face defect c(partial F)",
    "sum-preserving subdivision"
  ],
  "claims": [
    {
      "id": "RW003-C1",
      "status": "PROVED",
      "text": "gcd(2,3)=1; therefore no subgroup generated by independent Z-comparisons containing both 2 and 3 can have gcd greater than 1."
    },
    {
      "id": "RW003-C2",
      "status": "CHECKED",
      "text": "W24 has H1=Z^2 and loop image 2Z (d=2); W23 has loop image Z (d=1)."
    },
    {
      "id": "RW003-C3",
      "status": "PROVED",
      "text": "For a finite connected graph over Z or Z/mZ, a 1-cochain is a vertex coboundary iff its evaluation vanishes on every closed cycle."
    },
    {
      "id": "RW003-C4",
      "status": "CHECKED",
      "text": "On W24 at m=2, raw reduction is zero on all loops and admits a potential, while primitive normalized reduction sends A to 1 and admits none; at m=3,5 both reductions have the same kernels and no potential."
    },
    {
      "id": "RW003-C5",
      "status": "CHECKED",
      "text": "The two-face shared-edge complex has face defects 2 and 4; gauge shifts leave both unchanged, and sum-preserving subdivision of the shared edge leaves both unchanged."
    },
    {
      "id": "RW003-C6",
      "status": "ASSUMED",
      "text": "SELECTED-LIFT PrimitiveDeckNormalization is adopted for finite Z-comparison graphs; it is not a derived physical or geometric result and carries the stated verification obligation."
    },
    {
      "id": "RW003-C7",
      "status": "PROVED",
      "text": "A formal filling and a face defect do not supply a metric, geometric face, connection, or curvature; closed cycles and formal faces are distinct layers of data."
    },
    {
      "id": "RW003-C8",
      "status": "UNRESOLVED",
      "text": "Exact proof certification and lift rejection are candidate operations outside a strict model-level R1/R2 pair, but can be reabsorbed as obligation removal if unresolved obligations are counted as obstructions."
    }
  ],
  "countermodels": [
    "W23 with loop defects 2 and 3 refutes the premise that defects 2 and 3 on independent cycles yield gcd d>1.",
    "W24 reduced mod 2 refutes identification of raw coefficient potential existence with primitive normalized potential existence: raw mod 2 has a potential, normalized mod 2 does not.",
    "The five-edge two-face complex has formal face defects 2 and 4 but no metric, dimension, connection, or geometric curvature, refuting any inference from formal face defects to geometry.",
    "W23 has nonzero cycle holonomy and no 2-cells, showing that nonzero holonomy does not require or imply a filled face."
  ],
  "operads": [
    {
      "name": "PrimitiveCellularDefect",
      "scope": "Finite connected directed graphs with Z-valued additive 1-cochains, formal oriented 2-cell boundaries, shared edges, and sum-preserving subdivision; separates cycle evaluation, image subgroup gcd, primitive normalization, raw versus normalized mod-m reduction, and face defects.",
      "evidence": "W23, W24, and the two-face shared-edge complex with exact defects 2,4 and explicit normalization h=(0,1,1).",
      "open_obligations": "Multiple faces with boundary relations and nonzero H2, zero image, torsion coefficients, orientation changes, and nonabelian composition only if a concrete failure demands it."
    }
  ],
  "antibodies": [
    {
      "name": "RawReduction-May-Erase-PrimitiveHolonomy",
      "scope": "Finite directed graphs with additive Z-comparisons whose nonzero loop image is dZ and whose reduction modulus m shares a factor with d.",
      "evidence": "W24 at m=2: raw reduction gives a potential while primitive normalized reduction has holonomy 1 in Z/2Z.",
      "open_obligations": "Classify all gcd(d,m)>1 cases, test composite moduli, and state behavior when the image is zero."
    }
  ],
  "move_class": "ambiguous",
  "move_class_note": "Construction of multi-cycle and shared-face models is R2; detecting and splitting the impossible gcd demand removes an obstruction (R1); normalization and quotienting both change representation and can remove ambiguity; certification and rejection remain possible neither operations only under a model-level reading, since they can also be classified as discharging recorded obligations.",
  "ledger_line": "RW-003 [ambiguous]: split impossible defects 2,3 d>1; W24 d=2 vs W23 d=1; raw mod2 differs from primitive mod2; shared-face defects 2,4 gauge/subdivision invariant; selected primitive deck normalization; certification/R1-R2 unresolved.",
  "open_obligations": [
    "Test multiple formal faces whose boundaries have integral relations, including nonzero kernel of the 2-boundary and shared-edge orientation changes.",
    "Formalize behavior of primitive normalization when the loop image is zero and when composite moduli share only part of d.",
    "Resolve whether exact proof certification or rejection of a lift is a genuine third move class rather than discharge of an obligation.",
    "Determine whether the nonunique choice of split values in subdivision affects any claimed intrinsic invariant beyond cohomology and face defect.",
    "Distinguish every formal 2-cell incidence from geometric filling, metric, connection, and curvature claims.",
    "Extend to torsion coefficients only upon a concrete retained distinction that Z-comparisons cannot express; introduce nonabelian composition only after a witnessed failure."
  ],
  "next_prompt": "RW-004: MULTI-FACE RELATIONS, H2 KERNEL, AND CERTIFICATION CLASS TEST. Work only with finite symbolic directed cell complexes and additive Z or Z/m comparisons; do not assume geometry, metric, manifold, dimension, connection, symmetry, or physical interpretation. Begin from RW-003 edges s:v0->v1, a:v1->v2, b:v2->v0, c:v1->v3, d:v3->v0 with values s=1,a=1,b=0,c=1,d=2 and two oriented faces F1=s+a+b, F2=s+c+d. 1) Add a third formal oriented face F3 with boundary C1-C2, compute the 2-boundary matrix, its integral kernel Z_2, resulting H2, H1 quotient, and every face defect. Distinguish an integral relation among 2-cells from a relation among 1-cycles. 2) Compare distinct 2-cycles with the same boundary and verify that evaluation of the 1-cochain on their zero boundary gives zero. 3) Reverse one shared-edge occurrence and record all sign effects. 4) Test raw versus primitive normalized reduction modulo 2,3,5 before and after adding faces, and state exact potential existence whenever the cellular cochain complex makes it meaningful. 5) Subdivide an edge used by several faces with explicit sum-preserving values and check all defects and potential existence. 6) Classify each operation under R1/R2, explicitly testing exact proof certification, refusal of a lossy quotient, invariant normalization, and face attachment; report any clear neither operation without making the classes true by definition. Return strongest exact certificates, a lift menu only if genuinely needed, at most one operad and one antibody, and a self-contained next prompt."
}
```