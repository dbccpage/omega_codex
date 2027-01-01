## 1. Chain complexes and exact homology

Let the five directed edges be \(s,a,b,c,d\) with incidence maps to vertices \(v_0,\ldots,v_3\):
\[
\partial_1 s=v_1-v_0,\quad \partial_1 a=v_2-v_1,\quad
\partial_1 b=v_0-v_2,\quad \partial_1 c=v_3-v_1,\quad
\partial_1 d=v_0-v_3.
\]
Define the two graph cycles
\[
\gamma_1=s+a+b,\qquad \gamma_2=s+c+d,
\]
so \(\partial_1\gamma_1=\partial_1\gamma_2=0\), and
\[
\ker\partial_1=\mathbb Z\gamma_1\oplus\mathbb Z\gamma_2\cong\mathbb Z^2.
\]

The three formal cell complexes have the same 1-skeleton and differ only in \(C_2\to C_1\):
\[
A:\ \partial_2F=\gamma_1;
\]
\[
B:\ \partial_2G=2\gamma_1;
\]
\[
C:\ \partial_2G_1=\partial_2G_2=2\gamma_1.
\]

Because every face boundary is an integer multiple of a closed cycle,
\[
\partial_1\partial_2=0
\]
holds identically in all three complexes.

The exact data are:

| complex | \(\operatorname{rank}\partial_1\) | \(\operatorname{rank}\partial_2\) | \(\ker\partial_2\) | \(\operatorname{im}\partial_2\) | \(H_1\) | \(H_2\) |
|---|---:|---:|---|---|---|---|
| \(A\) | 3 | 1 | \(0\) | \(\mathbb Z\gamma_1\) | \(\mathbb Z\gamma_2\cong\mathbb Z\) | \(0\) |
| \(B\) | 3 | 1 | \(0\) | \(2\mathbb Z\gamma_1\) | \((\mathbb Z/2)\gamma_1\oplus\mathbb Z\gamma_2\cong\mathbb Z/2\oplus\mathbb Z\) | \(0\) |
| \(C\) | 3 | 1 | \(\mathbb Z(G_1-G_2)\) | \(2\mathbb Z\gamma_1\) | \(\mathbb Z/2\oplus\mathbb Z\) | \(\mathbb Z(G_1-G_2)\cong\mathbb Z\) |

Thus \(B\) and \(C\) contain integral \(H_1\) torsion \(\mathbb Z/2\). This is torsion in the homology of a \(\mathbb Z\)-chain complex, not torsion-valued comparison data; no torsion-valued cochain coefficients have been introduced.

The \(H_2\)-generator \(G_1-G_2\) in \(C\) is a formal 2-cycle. It does not change \(\operatorname{im}\partial_2\), hence does not change \(H_1\), and it does not change any face defects. It records redundancy of the two identical face incidences and must not be confused with an enclosed geometric region.

## 2. Face defects and cohomological status

For a 1-cochain \(\alpha\), the face defect is
\[
\Delta_\alpha(\partial_2F):=\alpha(\partial_2F).
\]
For the given raw cochain
\[
\phi(s)=1,\ \phi(a)=1,\ \phi(b)=0,\ \phi(c)=1,\ \phi(d)=2,
\]
one gets
\[
\phi(\gamma_1)=2,\qquad \phi(\gamma_2)=4.
\]
A primitive loop functional is represented, for example, by
\[
L(\gamma_1)=1,\qquad L(\gamma_2)=2,
\]
for instance using an extension \(\ell=(0,0,1,0,2)\) on \((s,a,b,c,d)\). Different extensions differ by a graph coboundary and have the same values on cycles and face boundaries.

The integral face defects are:

| complex | raw \(\phi\) face defect(s) | primitive \(L\) face defect(s) |
|---|---|---|
| \(A\) | \(2\) | \(1\) |
| \(B\) | \(4\) | \(2\) |
| \(C\) | \((4,4)\) | \((2,2)\) |

Over the integers, neither \(\phi\) nor \(L\) is exact on any of the complexes, because \(\phi(\gamma_1)\ne0\) and \(L(\gamma_1)\ne0\). Neither is an integral cocycle in \(A,B,C\), because the indicated face defects are nonzero.

For reduction modulo \(m\), exactness as a vertex potential requires all graph-cycle evaluations to vanish modulo \(m\), while cocycle status requires only evaluation on face boundaries to vanish.

| object and modulus | exact vertex potential? | \(A\) cocycle? | \(B\) cocycle? | \(C\) cocycle? |
|---|---|---|---|---|
| raw \(\phi\bmod2\) | yes | yes | yes | yes |
| raw \(\phi\bmod3\) | no | no | no | no |
| raw \(\phi\bmod5\) | no | no | no | no |
| \(L\bmod2\) | no | no | yes, nontrivial | yes, nontrivial |
| \(L\bmod3\) | no | no | no | no |
| \(L\bmod5\) | no | no | no | no |

In particular, raw \(\phi\bmod2\) is exact and therefore hides all cycle information. Primitive \(L\bmod2\) is not exact, and in \(B,C\) it is a cocycle because
\[
L(2\gamma_1)=2\equiv0\pmod2.
\]
It therefore defines a nonzero mod-2 cohomology class in \(B\) and \(C\). Refusing to replace the primitive class by the exact raw mod-2 reduction preserves a distinction that a lossy quotient would erase. Likewise, retaining the \(\mathbb Z/2\) summand rather than recording only free rank is necessary.

## 3. Edge and cycle reversals

Suppose one occurrence of the shared edge \(s\) in the first face of \(C\) is reversed.

Replacing \(+2s\) by \(-2s\) gives
\[
\partial_2G_1'=-2s+2a+2b,
\]
and hence
\[
\partial_1\partial_2G_1'=-4\partial_1s=-4(v_1-v_0)\ne0.
\]
If “one occurrence” means reversing one of the two constituent traversals of \(s\), then \(2s\) becomes \(s-s=0\), and
\[
\partial_1\partial_2G_1'=-2(v_1-v_0)\ne0.
\]
Both are violations of \(\partial_1\partial_2=0\).

By contrast:

* reversing the whole doubled cycle, \(2\gamma_1\mapsto-2\gamma_1\), changes the boundary by a multiple of the closed cycle \(\gamma_1\), so \(\partial_1\partial_2=0\) remains true;
* reversing one of the two occurrences of \(\gamma_1\) in \(2\gamma_1=\gamma_1+\gamma_1\) gives \(\gamma_1-\gamma_1=0\), also closed, so \(\partial_1\partial_2=0\) remains true.

More generally, a face-boundary modification preserves \(\partial_1\partial_2=0\) exactly when it adds an element of \(\ker\partial_1\); an isolated directed-edge change does not, unless compensated by changes whose edge incidences sum to a cycle. Complete face reversal and complete constituent-cycle reversal are qualitatively different from a single-edge occurrence flip.

## 4. Subdivision and non-invariant intermediate potentials

Subdivide the shared edge \(s:v_0\to v_1\) by inserting \(w\) and replacing \(s\) with
\[
s_1:v_0\to w,\qquad s_2:w\to v_1,
\]
where
\[
\partial_1s_1+\partial_1s_2=\partial_1s.
\]
Preservation of cochain evaluation requires
\[
\phi'(s_1)+\phi'(s_2)=\phi(s)=1.
\]
Two integer splits are:
\[
(\phi'(s_1),\phi'(s_2))=(0,1)\quad\text{or}\quad(1,0).
\]
In both cases the face boundaries become \(2(s_1+s_2+a+b)\), and the invariant data are unchanged:
\[
H_1\cong\mathbb Z/2\oplus\mathbb Z,\qquad
H_2\cong\mathbb Z,\qquad
\ker\partial_1\cong\mathbb Z^2,
\]
with the same cycle evaluations, face defects, kernel, rank, and cocycle/exactness table.

What changes is an intermediate potential value. Modulo 2, raw \(\phi\) is exact; fixing \(p(v_0)=0\) gives
\[
p(v_1)=1,\quad p(v_2)=0,\quad p(v_3)=0.
\]
The new vertex has
\[
p(w)=p(v_0)+\phi'(s_1)\equiv \phi'(s_1)\pmod2.
\]
Thus split \((0,1)\) gives \(p(w)=0\), while split \((1,0)\) gives \(p(w)=1\). This intermediate value is presentation-dependent and is not an invariant; only closed-cycle evaluations, homology, cohomological status, and face defects survive the subdivision comparison.

## 5. R1/R2 testing and classification

The operations in this round separate as follows.

* **Face attachment and comparison \(A,B,C\):** construction of formal 2-cells. Marked structure construction (R2). In \(B,C\), attaching a multiple face creates a non-saturated image and \(H_1\) torsion rather than removing an existing obstruction.
* **Subdivision:** introduces a vertex and two edges; a formal presentation refinement. Marked structure construction (R2), although all invariant quantities are unchanged.
* **Primitive normalization:** replaces loop values \((2,4)\) by their primitive generator values \((1,2)\). It neither clearly removes an object-level obstruction nor adds structure; classification remains ambiguous.
* **Certification of \(\partial_1\partial_2=0\), ranks, kernels, and cocycle conditions:** verifies existing relations but neither removes an obstruction nor builds structure. Clear neither.
* **Refusal of a lossy quotient**, such as retaining primitive parity or torsion instead of recording only raw mod-2 exactness or free rank: a negative acceptance decision, with no object-level structural change. Clear neither.
* **Countermodel reversal probes:** they construct candidate modified incidences to test the boundary condition. The successful invalidation is an obstruction discovery, not its removal; single-edge modification is not a legitimate lift.

There is therefore a genuine nonempty “neither” category in this round: successful certification and refusal of an information-losing quotient cannot honestly be described as object-level obstruction removal or as construction. R1 and R2 do not collapse here: subdivision and face attachment are constructive without resolving a prior obstruction, while the edge-reversal probe identifies a failure rather than repairing one. Whether all future proof-certification acts belong permanently outside the taxonomy remains an explicit obligation rather than a definitional stipulation.

No geometry, metric, connection, curvature, symmetry, or physical interpretation is introduced. No lift menu is required.

```json
{
  "round": "RW-005",
  "selected_lift": null,
  "alternative_lifts": [],
  "new_terms": [
    "non-saturated face image",
    "integral H1 torsion",
    "primitive loop functional",
    "raw-exact primitive-nontrivial split",
    "single-occurrence shared-edge reversal"
  ],
  "claims": [
    {
      "id": "RW005-C1",
      "status": "CHECKED",
      "text": "For A,B,C, partial_1 partial_2=0. Rank partial_1=3 and rank partial_2=1 in every case. Kernels: 0,0,Z(G1-G2); images: Z gamma1, 2Z gamma1, 2Z gamma1."
    },
    {
      "id": "RW005-C2",
      "status": "CHECKED",
      "text": "H1(A)=Z, H1(B)=Z/2+Z, H1(C)=Z/2+Z. H2(A)=H2(B)=0 and H2(C)=Z generated by G1-G2. The 2-cycle does not alter H1 or face defects."
    },
    {
      "id": "RW005-C3",
      "status": "CHECKED",
      "text": "Raw phi has cycle values (2,4); primitive L has (1,2). Face defects are A:(2 raw,1 primitive), B:(4,2), C:((4,4),(2,2))."
    },
    {
      "id": "RW005-C4",
      "status": "CHECKED",
      "text": "Modulo 2 raw phi is exact and cocyclic in A,B,C. Primitive L mod 2 is not exact; it is non-cocyclic in A and a nontrivial cocycle in B and C. Modulo 3 and 5 neither is exact or cocyclic for the listed complexes."
    },
    {
      "id": "RW005-C5",
      "status": "PROVED",
      "text": "Reversing one directed-edge occurrence in a face boundary changes that boundary by a nonzero multiple of a single edge incidence, violating partial_1 partial_2=0. Reversing an entire cycle occurrence changes it by an element of ker partial_1, hence preserves the condition."
    },
    {
      "id": "RW005-C6",
      "status": "CHECKED",
      "text": "Integer sum-preserving splits (0,1) and (1,0) of edge s preserve all homology, face defects, cycle evaluations and cocycle/exactness data, but change the mod-2 intermediate vertex potential p(w) from 0 to 1 when p(v0)=0."
    },
    {
      "id": "RW005-C7",
      "status": "UNRESOLVED",
      "text": "Certification and refusal of information-losing quotients are clear neither-moves in this round; whether a general taxonomy should classify such epistemic operations outside R1/R2 remains unresolved."
    },
    {
      "id": "RW005-C8",
      "status": "PROVED",
      "text": "The Z/2 in H1 is an integral chain-homology torsion summand produced under Z-valued comparisons; no torsion-valued comparison coefficients or nonabelian composition were introduced."
    }
  ],
  "countermodels": [
    "Replacing +2s by -2s in only one face gives partial_1 partial_2 = -4 partial_1(s) != 0; replacing one of two +s traversals by -s gives -2 partial_1(s) != 0.",
    "Raw phi modulo 2 is exact in A,B,C even though its primitive loop datum has nonzero mod-2 class in B and C; raw mod-2 exactness is therefore not a faithful test of the primitive distinction.",
    "In C, adding the redundant second face G2 creates H2=Z via G1-G2 without changing H1 or face-defect values."
  ],
  "operads": [
    {
      "name": "NonSaturatedFaceDefect",
      "scope": "Finite connected directed formal 2-complexes with Z-valued additive 1-cochains and face boundaries that are integer multiples of cycles; tracks image saturation, integral H1 torsion, formal 2-cycles, face defects, primitive normalization, and cohomological status modulo integers.",
      "evidence": "Exact A/B/C calculations: A image is saturated in ker partial_1 while B,C images 2Z gamma1 yield Z/2 in H1; C redundant faces yield a formal H2 generator without changing defects or H1.",
      "open_obligations": "Multiple independent cycles and face relations, higher-index sublattices, composite moduli, compensating edge-orientation changes, and zero cycle images; nonabelian data only after a concrete failure."
    }
  ],
  "antibodies": [
    {
      "name": "RawMod-m-Exactness-Can-Hide-PrimitiveClass",
      "scope": "Finite graphs with additive integer cochain values whose loop image is dZ and whose reduction modulus shares a factor with d, compared against formal face boundaries that are multiples of cycles.",
      "evidence": "Raw phi mod 2 is exact in A,B,C while primitive L mod 2 is a nontrivial cocycle in B,C; suppressing the primitive distinction loses the H1 torsion signal.",
      "open_obligations": "Composite moduli and partial gcd factors, zero loop image, and interaction with multiple independent face boundaries."
    }
  ],
  "move_class": "neither",
  "move_class_note": "Face attachment and subdivision are R2; primitive normalization is ambiguous; successful certification, retention against lossy quotients, and refusal of an unwarranted lift alter no object-level structure and remove no object-level obstruction, so this round contains clear neither operations. R1 and R2 do not collapse.",
  "ledger_line": "RW-005 [neither]: A/B/C exact H1; B,C=Z+Z2; C H2=Z; raw/primitive mod tests; single-edge flip breaks dd=0, cycle flip not; subdivision alters only intermediate potentials; certification/refusal outside R1/R2.",
  "open_obligations": [
    "Test composite moduli and partial common factors between primitive loop image and modulus.",
    "Test multi-generator sublattices of ker partial_1 whose Smith invariants combine several moduli.",
    "Resolve whether certification and refusal are permanently additional move classes or are discharges of higher-order obligations.",
    "Determine all admissible compensating changes that turn a single-edge reversal into a closed face boundary.",
    "Keep formal H2 and torsion distinct from filled geometry, curvature, or physical symmetry.",
    "Introduce torsion-valued coefficients only upon a witnessed distinction that Z-valued comparisons cannot express."
  ],
  "next_prompt": "RW-006: MULTI-GENERATOR LATTICE INDEX AND COMPOSITE TORSION. Work only with finite symbolic directed cells and Z-valued additive comparisons; introduce no geometry, metric, connection, symmetry, or physical interpretation. Use the five-edge graph with cycles gamma1=s+a+b, gamma2=s+c+d and a Z-cochain phi with phi(gamma1)=6, phi(gamma2)=10. Compare complexes with face-boundary images: D1 generated by (2 gamma1, 3 gamma2); D2 generated by (2 gamma1, gamma1+2 gamma2); D3 generated by (2 gamma1, gamma1+2 gamma2, 3 gamma1+3 gamma2); and D4 with four faces all equal to 3 gamma1. For each compute exact partial_1 partial_2, Smith normal form of partial_2 restricted to ker partial_1, H1, H2, image saturation, and all raw and primitive face defects. Test exact potential and cocycle status for raw phi and its primitive normalization modulo 2,3,4,5; distinguish failure of exactness from failure of cocycle status. Reverse one edge occurrence, one constituent cycle occurrence, one entire face, and one whole doubled/tripled cycle, reporting exactly which preserve partial_1 partial_2=0 and which preserve cycle evaluations versus only closure. Subdivide an edge appearing in two faces using three integer sum-preserving splits and separate invariant data from intermediate potentials. Explicitly test R1/R2 on lattice construction, face attachment, normalization, certification, refusal of rank-only or raw-reduction quotients, and reversal probes; report clear neither operations without forcing them into R1/R2. Return exact certificates, at most one operad and one antibody, and a new self-contained prompt."
}
```