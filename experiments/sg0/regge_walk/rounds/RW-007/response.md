For this round work in the existing finite cell-complex formalism; no geometric, metric, connection, or physical interpretation is introduced.

## 1. Rank-three graph and comparison cochain

Let the graph have vertices \(v_0,v_1,v_2,v_3\), and directed edges
\[
a_i:v_0\to v_i,\qquad b_i:v_i\to v_0,\qquad i=1,2,3.
\]
Then
\[
\partial_1(a_i)=v_i-v_0,\qquad \partial_1(b_i)=v_0-v_i,
\]
and
\[
\gamma_i=a_i+b_i,\qquad \partial_1\gamma_i=0,\qquad i=1,2,3.
\]
Every integral cycle is uniquely of the form \(\sum_i x_i\gamma_i\), because in a general 1-chain \(\sum(x_i a_i+y_i b_i)\) boundary zero at \(v_i\) forces \(x_i=y_i\). Hence the cycle lattice is the primitive rank-three summand
\[
K=\ker\partial_1=\mathbb Z\gamma_1\oplus\mathbb Z\gamma_2\oplus\mathbb Z\gamma_3\subset C_1.
\]
Use the cycle coordinates \((x_1,x_2,x_3)\leftrightarrow x_1\gamma_1+x_2\gamma_2+x_3\gamma_3\).

Define the integer 1-cochain \(\varphi\) by
\[
\varphi(a_1)=12,\quad \varphi(a_2)=18,\quad \varphi(a_3)=30,\qquad
\varphi(b_i)=0.
\]
Then
\[
(\varphi(\gamma_1),\varphi(\gamma_2),\varphi(\gamma_3))=(12,18,30).
\]
Because \(6=\gcd(12,18,30)\) divides every chosen edge value, the primitive normalization
\[
\varphi_{\rm prim}=\frac{\varphi}{6}
\]
is again an integer-valued edge cochain, with cycle values \((2,3,5)\).

Any face chain
\[
F\leftrightarrow c=(c_1,c_2,c_3)\in\mathbb Z^3
\]
is mapped to \(\partial_2F=c_1\gamma_1+c_2\gamma_2+c_3\gamma_3\). Since \(\partial_1\gamma_i=0\),
\[
\partial_1\partial_2=0
\]
exactly, for every face list below. Thus it suffices to analyze the \(3\times n\) integer column matrices \(M=\partial_2\).

## 2. Face matrices, SNF, saturation, homology, and defects

The face boundary sets are:

- \(D_1\):
  \[
  (2,0,0),\ (0,3,0),\ (0,0,5).
  \]
- \(D_2\):
  \[
  (2,0,0),\ (1,2,0),\ (0,2,3).
  \]
- \(D_3\): the columns of \(D_2\), plus
  \[
  (6,6,15)
  \]
  and a duplicate of the first face \((2,0,0)\). The choice of duplicated face is declared; the non-duplicate image and SNF are independent of which existing face is duplicated. Here
  \[
  (6,6,15)=4(2,0,0)-2(1,2,0)+5(0,2,3).
  \]
- \(D_4\): choose four distinct all-coordinate-mixing relations, deliberately in a rank-two plane to test saturation:
  \[
  \begin{aligned}
  w_1&=(2,-1,-1),\\
  w_2&=(4,-1,-3),\\
  w_3&=(4,-3,-1),\\
  w_4&=(2,1,-3).
  \end{aligned}
  \]
  Every \(w_j\) has all three coordinates nonzero and satisfies \(x+y+z=0\).

For a rank-\(r\) matrix \(M\), let \(\Delta_k(M)\) be the gcd of its \(k\times k\) minors, \(\Delta_0=1\). The nonzero Smith factors are \(d_k=\Delta_k/\Delta_{k-1}\). All computations below are exact integers.

| Face set | Rank | \(\Delta_0,\Delta_1,\Delta_2,\Delta_3\) | Nonzero SNF factors | \(H_1=K/\operatorname{im}\partial_2\) | \(H_2=\ker\partial_2\) | Saturation of \(\operatorname{im}\partial_2\) in \(K\); index |
|---|---:|---|---|---|---|---|
| \(D_1\) | 3 | \(1,1,1,30\) | \((1,1,30)\) | \(\mathbb Z/30\) | \(0\) | \(\mathbb Z^3\); index \(30\) |
| \(D_2\) | 3 | \(1,1,1,12\) | \((1,1,12)\) | \(\mathbb Z/12\) | \(0\) | \(\mathbb Z^3\); index \(12\) |
| \(D_3\) | 3 | \(1,1,1,12\) | \((1,1,12)\) | \(\mathbb Z/12\) | \(\mathbb Z^2\) | \(\mathbb Z^3\); index \(12\) |
| \(D_4\) | 2 | \(1,1,2,0\) | \((1,2)\) (rank \(2\)) | \(\mathbb Z\oplus\mathbb Z/2\) | \(\mathbb Z^2\) | \(\{x+y+z=0\}\); index \(2\) |

For \(D_4\), the saturated lattice is
\[
L_{\rm sat}=\{x\in\mathbb Z^3:x_1+x_2+x_3=0\},
\]
while the image is
\[
L=\{(x_1,x_2,x_3)\in L_{\rm sat}:x_1\ \text{is even}\}.
\]
Thus \([L_{\rm sat}:L]=2\), and
\[
\mathbb Z^3/L\simeq \mathbb Z\oplus\mathbb Z/2.
\]
A direct gcd check gives \(\Delta_2(D_4)=2\): every 2-minor is even, since all four columns reduce to the same nonzero vector modulo \(2\), while the minor from rows \(x,y\) and columns \(w_1,w_2\) equals \(2\).

Explicit kernel bases:

- For \(D_3\), with columns \(v_1,v_2,v_3,v_4,v_5\) where \(v_5=v_1\),
  \[
  (4,-2,5,-1,0),\qquad (-1,0,0,0,1)
  \]
  form a \(\mathbb Z\)-basis of \(\ker\partial_2\) (the coefficient of \(v_4\) or \(v_5\) is \(-1\) or \(1\), so there is no hidden torsion).
- For \(D_4\),
  \[
  (-4,1,1,0),\qquad (3,-2,0,1)
  \]
  form a \(\mathbb Z\)-basis of \(\ker\partial_2\).

### Raw and primitive face defects

For a face column \(c=(c_1,c_2,c_3)\), the raw defect is
\[
\delta\varphi(c)=c_1\varphi(\gamma_1)+c_2\varphi(\gamma_2)+c_3\varphi(\gamma_3)
=12c_1+18c_2+30c_3,
\]
and the primitive defect is
\[
\delta\varphi_{\rm prim}(c)=2c_1+3c_2+5c_3.
\]

| Face set | Raw face defects | gcd raw | Primitive face defects | gcd primitive |
|---|---|---:|---|---:|
| \(D_1\) | \(24,54,150\) | \(6\) | \(4,9,25\) | \(1\) |
| \(D_2\) | \(24,48,126\) | \(6\) | \(4,8,21\) | \(1\) |
| \(D_3\) | \(24,48,126,630,24\) | \(6\) | \(4,8,21,105,4\) | \(1\) |
| \(D_4\) | \(-24,-60,-36,-48\) | \(12\) | \(-4,-10,-6,-8\) | \(2\) |

The following distinctions are immediate:

1. \(D_1\) and \(D_2\) have the same raw face-defect gcd \(6\), but different image indices \(30\) and \(12\). Face-defect gcd does not determine image saturation or SNF.
2. \(D_4\) has raw face-defect gcd \(12\) and primitive face-defect gcd \(2\), but its image has rank \(2\), free \(H_1\) summand \(\mathbb Z\), and saturation quotient \(\mathbb Z/2\).
3. Adding a duplicate face in \(D_3\) changes \(H_2\) from \(0\) to \(\mathbb Z^2\) without changing \(\operatorname{im}\partial_2\), its SNF, or \(H_1\).

## 3. Exactness versus cocycle status modulo \(m\)

On the graph, a cochain is exact modulo \(m\) exactly when all three cycle evaluations vanish modulo \(m\), since exact first cochains are vertex potentials. Relative to a face presentation, it is a cocycle modulo \(m\) exactly when every face defect is \(0\bmod m\).

Raw cycle evaluations:
\[
(12,18,30)\pmod m.
\]
They are all zero modulo \(m\) iff \(m\mid 6\). Thus among the tested moduli, raw exactness holds only for \(m=6\).

Primitive cycle evaluations:
\[
(2,3,5)\pmod m.
\]
Their gcd is \(1\), so no tested \(m>1\) gives exactness.

For raw cocycles, the relevant divisibility is the face-defect gcd: \(6\) for \(D_1,D_2,D_3\), and \(12\) for \(D_4\). For primitive cocycles, the gcd is \(1\) for \(D_1,D_2,D_3\) and \(2\) for \(D_4\).

| \(m\) | Raw exact? | Raw cocycle \(D_1,D_2,D_3\)? | Raw cocycle \(D_4\)? | Primitive exact? | Primitive cocycle any \(D_i\)? |
|---:|---|---|---|---|---|
| \(4\) | no | no | yes | no | no |
| \(6\) | yes | yes | yes | no | no |
| \(8\) | no | no | no | no | no |
| \(9\) | no | no | no | no | no |
| \(12\) | no | no | yes | no | no |

At \(m=6\), the raw cochain is exact and therefore also a cocycle on every face complex. At \(m=4\) and \(m=12\), the raw \(D_4\) cochain is a cocycle but not exact, giving a genuine nonzero finite-modulus class. The primitive normalization never has a cocycle class among the tested moduli.

## 4. Reversal and sign probes

A general face has the form
\[
F=\sum_{i=1}^3 c_i(a_i+b_i),\qquad \partial_1F=0.
\]
Changing signs must be considered separately for closure, cycle exactness, and face defect modulo \(m\).

### 4.1 Single-edge sign flip in one occurrence

Replace \(c_i a_i\) by \(-c_i a_i\), or \(c_i b_i\) by \(-c_i b_i\), while leaving every other occurrence fixed. Then
\[
\partial_1F'=\partial_1F-2c_i\partial_1(a_i)
=2c_i(v_0-v_i)\ne0
\]
for \(c_i\ne0\), and similarly for \(b_i\). Hence a single-edge sign flip breaks closure in \(\mathbb Z\).

It does not change the cycle values \(\varphi(\gamma_i)\), so exactness modulo \(m\) on the underlying graph is unchanged. Its raw face-defect change depends on the edge presentation:
\[
\Delta\varphi=
\begin{cases}
-2c_i\varphi(a_i)=-2c_i p_i,&a_i\text{ flipped},\\
-2c_i\varphi(b_i)=0,&b_i\text{ flipped}.
\end{cases}
\]
The asymmetry is a property of the chosen edge cochain, not of cycle holonomy.

If instead one reorients an entire graph edge and simultaneously transforms every occurrence of that edge in \(\partial_2\) and in \(\partial_1\), this is a basis change of \(C_1\); closure is preserved and the abstract cycle lattice, SNF, and exactness statuses are unchanged. This is a presentation change, not a local sign flip.

### 4.2 Compensated two-edge reversal

In a single face, flip both \(a_i\) and \(b_i\) occurrences belonging to the same coefficient \(c_i\). The change in boundary is
\[
-2c_i(\partial_1a_i+\partial_1b_i)=0,
\]
so closure is restored. The resulting face is
\[
F-2c_i\gamma_i,
\]
i.e. the term \(c_i\gamma_i\) is reversed to \(-c_i\gamma_i\). The face defect changes by
\[
\Delta\varphi=-2c_i p_i,
\]
with \(p_i\in\{12,18,30\}\). This is a constituent-cycle reversal, not a new filling.

In this graph, the only compensating pairs within one face are \(a_i,b_i\) of the same cycle; edges of different cycles have different nonzero vertex boundaries and cannot cancel unless the altered edge is zero.

### 4.3 Constituent-cycle reversal

Reversing a whole constituent cycle \(\gamma_i\to-\gamma_i\) preserves closure. If viewed as a basis orientation change in the graph, it is a unimodular change and leaves SNF, image lattice, \(H_1\), \(H_2\), and exactness modulo \(m\) unchanged. If only the term \(c_i\gamma_i\) in one face is negated, it is the compensated pair operation above and can change that face defect by \(-2c_i p_i\).

### 4.4 Whole-face reversal

Replacing \(F\) by \(-F\) preserves \(\partial_1F=0\). It is a unimodular sign change of a face generator, so the image lattice, SNF, \(H_1\), and \(H_2\) are unchanged. The face defect changes sign:
\[
\delta\varphi(-F)=-\delta\varphi(F).
\]
Therefore divisibility by \(m\), and hence cocycle status, is unchanged. Whole-face reversal is always orientation bookkeeping, not a geometric change.

### 4.5 Reversal of a whole multiple-cycle subset

For a face \(F=\sum c_i\gamma_i\), reversing a subset \(S\) of coordinate terms means
\[
F'=\sum_{i\in S}(-c_i\gamma_i)+\sum_{i\notin S}c_i\gamma_i.
\]
Because every \(\gamma_i\) is closed, \(\partial_1F'=0\): closure is preserved. The face defect changes by
\[
\delta\varphi(F')-\delta\varphi(F)
=-2\sum_{i\in S}c_i p_i.
\]
Unlike whole-face reversal, this can change the image lattice and individual cocycle residues.

For example, in the \(D_4\) face \(w_1=(2,-1,-1)\), reverse the whole terms for \(\gamma_1,\gamma_2\). This gives
\[
w_1'=(-2,1,-1).
\]
It remains closed. Its raw defect changes from \(-24\) to \(-36\), and its primitive defect from \(-4\) to \(-6\). Raw residues modulo \(4,6,12\) remain \(0\), while modulo \(8\) and \(9\) they change; primitive residues modulo \(4\) change. Thus whole-face reversal is mod-\(m\) invariant, while reversing a proper multiple-cycle subset need not be.

### 4.6 Summary of closure and evaluation status

| Operation | Closure \(\partial_1\partial_2\) | Cycle exactness mod \(m\) | Face defect mod \(m\) |
|---|---|---|---|
| Single-edge occurrence flip | broken in \(\mathbb Z\) | unchanged | can change by \(-2c_i p_i\) on \(a_i\) |
| Global edge reorientation with transformed boundaries | preserved | unchanged | invariant |
| Compensated \(a_i,b_i\) flip | preserved | unchanged | changes by \(-2c_i p_i\) |
| Constituent-cycle global reversal | preserved | unchanged | invariant if basis-transformed |
| Whole-face reversal | preserved | unchanged | sign only; zero/nonzero unchanged |
| Proper multiple-cycle subset reversal | preserved | unchanged | changes by \(-2\sum_S c_i p_i\), may change residue |

## 5. Signed sum-preserving subdivision

Choose edge \(a_1\). It occurs in at least two faces of \(D_2\) (the faces \((2,0,0)\) and \((1,2,0)\)), and also in \(D_3,D_4\). Add a new vertex \(w\) and subdivide \(a_1\) into \(a_1',a_1''\):
\[
v_0\xrightarrow{a_1'}w\xrightarrow{a_1''}v_1,
\]
with
\[
\partial_1(a_1')=w-v_0,\qquad
\partial_1(a_1'')=v_1-w,\qquad
a_1\leftrightarrow a_1'+a_1''.
\]
Every face coefficient \(c_1a_1\) is replaced by \(c_1(a_1'+a_1'')\), preserving \(\partial_1\partial_2=0\).

Use two independent signed sum-preserving integer splits of \(\varphi(a_1)=12\):
\[
\text{Split I:}\quad \varphi(a_1')=5,\quad \varphi(a_1'')=7,
\]
\[
\text{Split II:}\quad \varphi(a_1')=-4,\quad \varphi(a_1'')=16.
\]
Both satisfy \(\varphi(a_1')+\varphi(a_1'')=\varphi(a_1)=12\).

For every face of \(D_2\), the coefficient of \(a_1'\) is \(c_1\) and of \(a_1''\) is \(c_1\), so the combined change is
\[
c_1(\varphi(a_1')+\varphi(a_1''))=c_1\cdot12,
\]
and every face defect is unchanged, under both splits. The cycle lattice is canonically isomorphic under
\[
\gamma_1'=a_1'+a_1''+b_1,\qquad
\gamma_2'=a_2+b_2,\qquad
\gamma_3'=a_3+b_3,
\]
so the SNF, \(H_1,H_2\), and saturation data are identical to those of \(D_2\). Since the cycle lattice is a primitive direct summand of \(C_1\), this remains true when SNF is computed into the whole edge group \(C_1\) rather than the cycle basis.

Only intermediate potentials differ. The raw cochain is exact modulo \(6\); choose \(v_0\mapsto0\). Before subdivision, \(v_1\mapsto12\equiv0\pmod6\). After subdivision, the intermediate vertex must satisfy
\[
p(w)\equiv\varphi(a_1')\pmod6:
\]
\[
\begin{array}{c|c|c}
&\text{Split I}&\text{Split II}\\ \hline
p(w)\bmod6 &5&2\\
p(v_1)-p(w)\bmod6 &1&4
\end{array}
\]
which match the second segment values \(7\equiv1\) and \(16\equiv4\). Thus the intermediate potentials are not invariant, while the cycle, face-defect, SNF, and homology data are invariant. Notice also that neither \(5\) nor \(16\) is divisible by \(6\), so although the primitive cycle functional \(\varphi_{\rm prim}=\varphi/6\) is still integer-valued on every closed cycle and face, it is not represented as an edgewise integer cochain under these signed splits. This is an edge-presentation distinction, not a change in cycle defect.

## 6. R1/R2 classification test

- Exact SNF, determinant, homology, and saturation computation: neither obstruction removal nor structure construction; it is certification/arithmetic analysis.
- Certification of an invariant or refusal to infer geometry from torsion or saturation: clear neither operation; forcing it into R1/R2 would be definitional.
- Attachment of a face: can be R2 (construction of a new 2-cell) and can also appear to remove a cycle obstruction, so it is a genuine ambiguous/overlap case.
- Duplicating an existing face in \(D_3\): adds a free \(H_2\) direction and changes no image; it is a clear structure construction, not obstruction removal.
- Primitive normalization: may appear as removing a nonprimitive artifact, but it is also a normalization convention; classification as R1 or R2 is ambiguous.
- Reversal probes: a single uncompensated flip creates a boundary obstruction; a compensated flip restores closure but changes only a presentation/term. These are diagnostic operations and not clean R1/R2 progress.
- Subdivision with two splits: changes presentation and intermediate potentials, leaves cycle invariants and defects unchanged; it is a presentation refinement, not a new obstruction resolution or new geometric structure.

The classes do not collapse; several complications arise from genuine overlap. But clear neither operations remain, so this round is classified as `neither`.

```json
{
  "round": "RW-007",
  "selected_lift": null,
  "alternative_lifts": [],
  "new_terms": [
    "determinantal divisor",
    "saturation quotient",
    "compensated pair reversal",
    "whole multiple-cycle subset reversal",
    "signed sum-preserving subdivision split",
    "intermediate potential"
  ],
  "claims": [
    {
      "id": "C1",
      "status": "PROVED",
      "text": "The rank-three graph has cycle basis gamma_i=a_i+b_i, and every face column in the cycle basis satisfies partial_1 partial_2=0 exactly."
    },
    {
      "id": "C2",
      "status": "CHECKED",
      "text": "SNF factors are D1:(1,1,30), D2:(1,1,12), D3:(1,1,12), D4:(1,2) with rank 2; corresponding H1 are Z/30, Z/12, Z/12, Z plus Z/2, and H2 are 0,0,Z^2,Z^2."
    },
    {
      "id": "C3",
      "status": "CHECKED",
      "text": "Image indices in saturation are 30,12,12, and D4 saturation index 2; D4 saturation is the plane x+y+z=0 while its image is the even-x sublattice."
    },
    {
      "id": "C4",
      "status": "CHECKED",
      "text": "Raw face-defect gcds are 6,6,6,12; primitive face-defect gcds are 1,1,1,2 for D1-D4."
    },
    {
      "id": "C5",
      "status": "CHECKED",
      "text": "For tested moduli 4,6,8,9,12, raw exactness holds only at m=6; raw D4 cocycle holds at m=4,6,12, giving non-exact cocycles at m=4,12; primitive exactness/cocycle never holds among the tested m>1."
    },
    {
      "id": "C6",
      "status": "CHECKED",
      "text": "A single-occurrence edge flip breaks closure; compensated a_i,b_i flips, constituent-cycle reversal, whole-face reversal, and proper subset reversals preserve closure."
    },
    {
      "id": "C7",
      "status": "CHECKED",
      "text": "Whole-face reversal only changes the sign of a defect, while reversing a proper multiple-cycle subset changes face evaluation by -2 sum_{i in S} c_i p_i and can alter modular residues."
    },
    {
      "id": "C8",
      "status": "CHECKED",
      "text": "Subdividing a1 with splits 5+7 and -4+16 preserves cycle evaluations, face defects, SNF and homology data, while intermediate potentials differ modulo 6 (5 versus 2)."
    },
    {
      "id": "C9",
      "status": "PROVED",
      "text": "Equal raw face-defect gcd does not determine image index or saturation, as witnessed by D1 versus D2 and by D3 versus D4."
    },
    {
      "id": "C10",
      "status": "CHECKED",
      "text": "Adding a duplicate face in D3 changes H2 from 0 to Z^2 without changing image, SNF, H1 or saturation."
    },
    {
      "id": "C11",
      "status": "UNRESOLVED",
      "text": "Whether certification and refusal are permanently distinct move classes or discharges of higher-order obligations remains open."
    }
  ],
  "countermodels": [
    "D1 and D2 have the same raw face-defect gcd 6 but different image indices 30 and 12, so face-defect equality cannot determine image index.",
    "D4 has raw face-defect gcd 12 yet rank-two image, saturation quotient Z/2, and free H1 summand; face divisibility cannot determine saturation or full homology.",
    "D3 duplicates a face without changing image, showing that a duplicate 2-cell can alter H2 while leaving the cycle obstruction unchanged.",
    "Signed subdivisions 5+7 and -4+16 produce different intermediate potentials modulo 6 while giving identical cycle, defect, and SNF invariants.",
    "A single-occurrence edge flip breaks closure in Z, while reversing the paired a_i,b_i occurrences restores it and only negates a constituent-cycle term."
  ],
  "operads": [
    {
      "name": "RankThreeCompositeLatticeDefect",
      "scope": "Finite connected directed graphs with a free rank-three cycle basis and Z-valued additive 1-cochains, supporting integer face-relation matrices, SNF, H2, saturation, and raw/primitive face defects.",
      "evidence": "Exact computations for D1-D4 in RW-007, including rank-deficient saturation, duplicate faces, signed reversal probes, and sum-preserving subdivision.",
      "open_obligations": "Generalize to arbitrary rank; classify shared-edge compensated reversals; compare multiple moduli and non-saturated lattice additions; test whether primitive normalization can be edgewise integer after all signed subdivisions."
    }
  ],
  "antibodies": [
    {
      "name": "FaceDefectGcd-Not-Saturation-Or-SNF",
      "scope": "Integer face complexes with a Z-cochain and raw or primitive face defects; prevents inference of image index, saturation, or homology from the gcd of face defects.",
      "evidence": "D1 versus D2 share raw defect gcd 6 but have indices 30 and 12; D4 has raw defect gcd 12 but saturation index 2 and free H1 summand.",
      "open_obligations": "Determine additional invariants needed to reconstruct image saturation and test composite-modulus face defects without relying on defect gcd."
    }
  ],
  "move_class": "neither",
  "move_class_note": "The round mainly certifies arithmetic, saturation, homology, reversal, and subdivision data in the existing formal framework. Certification and refusal are clear neither operations; duplicate-face attachment is clear structure construction while face attachment can be ambiguous; therefore neither class is forced to cover the round.",
  "ledger_line": "RW-007 [neither]: rank-3 bouquet phi=(12,18,30); D1-D4 SNF (1,1,30),(1,1,12),(1,1,12),(1,2); H1=Z30,Z12,Z12,Z+Z2; H2=0,0,Z2,Z2; sat indices 30,12,12,D4 plane index2; reversals and signed splits checked.",
  "open_obligations": [
    "Classify all compensated multi-edge sign reversals in graphs with shared edges among several cycles.",
    "Resolve when signed subdivision preserves an edgewise integer primitive normalization and when only the cycle functional remains integral.",
    "Test composite moduli and partial gcd factors beyond 4,6,8,9,12.",
    "Determine whether certification and refusal are permanent additional move classes or higher-order obligations.",
    "Test additions of faces to the D4 non-saturated plane lattice and track changes in saturation, SNF, and defect cocycles."
  ],
  "next_prompt": "RW-008: NON-SATURATED PLANE ADDITION AND SHARED-EDGE COMPENSATION. Work only with finite directed cells and Z-valued additive comparisons, with no geometry or physical interpretation. Start from the four-field graph with vertices v0,v1,v2,v3, edges a_i:v0->v_i and b_i:v_i->v0, cycles gamma_i=a_i+b_i and cycle cochain phi(gamma)=(12,18,30). Let L be generated by (2,-1,-1),(4,-1,-3),(4,-3,-1),(2,1,-3), which has rank two, saturation x+y+z=0, and index 2. Add admissible face columns one at a time that can enlarge or saturate L: for example (1,0,-1) (an element of L_sat with odd x), then (1,-1,0), then a face not in the plane and finally a duplicate of a chosen face. For each stage compute exact partial_1 partial_2, SNF, determinantal divisors, H1, H2, image saturation, index, and raw/primitive face defects. Test cocycle and exactness modulo 2,3,4,5,6,7,8,9,10,12,18,24. Use two different faces sharing coefficient a1 and perform single-edge flips, compensated two-edge flips, whole-face reversals, and reversal of at least one multi-cycle subset; report closure versus exactness versus cocycle residues separately. Subdivide one edge appearing in at least three faces using two signed sum-preserving splits, one retaining divisibility of all edge values by 6 and one not, and separate invariant cycle data from intermediate potentials. Explicitly classify each operation as R1, R2, both, or neither, and do not force certification or refusal into R1/R2. Return exact certificates and at most one operad and one antibody."
}
```