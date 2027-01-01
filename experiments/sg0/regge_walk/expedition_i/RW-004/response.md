## RW-004: Multi-face relations, integral kernel, and certification

Work entirely in finite symbolic chain complexes over \(\mathbb Z\) or \(\mathbb Z/m\). Let the graph have vertices \(v_0,v_1,v_2,v_3\) and directed edges

\[
s:v_0\to v_1,\quad a:v_1\to v_2,\quad b:v_2\to v_0,\quad
c:v_1\to v_3,\quad d:v_3\to v_0
\]

with additive 1-cochain values

\[
\phi(s)=1,\quad \phi(a)=1,\quad \phi(b)=0,\quad
\phi(c)=1,\quad \phi(d)=2.
\]

Use ordered bases \(C_1=[s,a,b,c,d]\) and \(C_2=[F_1,F_2,F_3]\). Orient the formal faces by

\[
\partial F_1=s+a+b=:\gamma_1,\qquad
\partial F_2=s+c+d=:\gamma_2,
\]

and attach a third redundant formal face by

\[
\partial F_3=\gamma_1-\gamma_2=a+b-c-d.
\]

The condition for a formal cellular complex, \(\partial_1\partial_2=0\), holds because every \(\partial F_i\) is a directed cycle.

### 1. Boundary matrix, kernel, homology, and defects

Relative to rows \([s,a,b,c,d]\), the 2-boundary matrix is

\[
M=\partial_2=
\begin{pmatrix}
1&1&0\\
1&0&1\\
1&0&1\\
0&1&-1\\
0&1&-1
\end{pmatrix}.
\]

Over \(\mathbb Z\), solve \(Mx=0\) for \(x=(x_1,x_2,x_3)^T\). The \(s\)-row and the \(a\)-row give

\[
x_1+x_2=0,\qquad x_1+x_3=0,
\]

so \(x=(x_1,-x_1,-x_1)\); the remaining rows impose no additional condition. Hence

\[
\ker\partial_2=\mathbb Z(1,-1,-1)=\mathbb Z\,(F_1-F_2-F_3).
\]

There is no torsion. The matrix has rational rank \(2\), so with no 3-cells,

\[
H_2=\ker\partial_2/\operatorname{im}\partial_3
   \cong \mathbb Z\,[F_1-F_2-F_3].
\]

For the graph itself, a 1-chain \(x_s s+x_a a+x_b b+x_c c+x_d d\) is closed exactly when

\[
x_b=x_a,\qquad x_d=x_c,\qquad x_s=x_a+x_c.
\]

Thus

\[
\ker\partial_1=\mathbb Z\,\gamma_1\oplus\mathbb Z\,\gamma_2.
\]

The face boundaries generate \(\gamma_1,\gamma_2,\gamma_1-\gamma_2\), hence generate all of \(\ker\partial_1\) integrally:

\[
\operatorname{im}\partial_2=\ker\partial_1,
\qquad H_1=0.
\]

The connectedness gives \(H_0\cong\mathbb Z\).

The face-defect functional is \(D=\phi\circ\partial_2\):

\[
D(F_1)=2,\qquad D(F_2)=4,\qquad D(F_3)=-2.
\]

On an arbitrary 2-chain \(n_1F_1+n_2F_2+n_3F_3\),

\[
D(n_1F_1+n_2F_2+n_3F_3)=2n_1+4n_2-2n_3.
\]

In particular,

\[
D(F_1-F_2-F_3)=2-4+2=0.
\]

It is essential to distinguish the following two objects:

* the nonzero 2-cycle \(z=F_1-F_2-F_3\in Z_2\), i.e. a column dependency of \(\partial_2\), equivalently \(\partial F_1-\partial F_2-\partial F_3=0\);
* relations among \(\gamma_1,\gamma_2\) as 1-cycles in \(\ker\partial_1\): there are none over \(\mathbb Z\) except the zero relation, since \(\gamma_1,\gamma_2\) form a free basis.

The equation \(\partial F_3=\gamma_1-\gamma_2\) expresses a boundary, not a linear dependency between independent 1-cycles. Also \(H_2\neq0\) here is only a formal cell-complex fact; it is not a claim about geometric filling or physical curvature.

### 2. Distinct 2-chains with the same boundary

The distinct 2-chains \(F_1\) and \(F_2+F_3\) have the same boundary:

\[
\partial(F_2+F_3)=\gamma_2+(\gamma_1-\gamma_2)=\gamma_1=\partial F_1.
\]

Their difference is the 2-cycle \(z=F_1-F_2-F_3\). Their defects agree:

\[
D(F_1)=2,\qquad D(F_2+F_3)=4-2=2.
\]

Also, the distinct 2-cycles \(0\) and \(z\) both have zero boundary, and

\[
\phi(\partial z)=\phi(0)=0.
\]

More generally, if \(\partial C=\partial C'\), then \(C-C'\in Z_2\) and consequently

\[
\phi(\partial C)-\phi(\partial C')=\phi(\partial(C-C'))=0.
\]

This is automatic from \(\phi\) being additive on \(C_1\); no metric or transport structure is being assumed.

### 3. Shared-edge orientation changes

The edge \(s\) occurs positively in \(F_1\) and \(F_2\), and cancels in \(F_3=\gamma_1-\gamma_2\).

A global reversal of the coordinate direction of \(s\) is harmless: replacing \(s\) by \(s'=-s\) gives coordinate entries \(-s'\) in both \(F_1,F_2\), \(\phi(s')=-1\), and unchanged defects \(2,4,-2\), kernel, and homology. This is a change of presentation.

A single-occurrence reversal is different. Replace only the occurrence of \(s\) in \(F_2\):

\[
F'_2=-s+c+d.
\]

Then

\[
\partial(F'_2)=-\partial s+\partial c+\partial d
=2(v_0-v_1)\neq0.
\]

Thus \(\partial_1\partial_2(F'_2)\neq0\), so \(F'_2\) is not a legitimate boundary in a chain complex. Its algebraic defect evaluation changes from \(4\) to

\[
\phi(F'_2)=-1+1+2=2.
\]

If the old \(F_3=a+b-c-d\) is retained, the three boundary columns

\[
(1,1,1,0,0),\quad(-1,0,0,1,1),\quad(0,1,1,-1,-1)
\]

have rational and integral rank \(3\), so their kernel becomes zero. If instead one redefines

\[
F''_3=F_1-F'_2=2s+a+b-c-d
\]

to retain the relation \(F_1-F'_2-F''_3=0\), then its formal defect is \(2-2=0\), but

\[
\partial(F''_3)=-2(v_0-v_1)\neq0,
\]

so the complex still fails \(\partial^2=0\). Therefore single-occurrence sign reversal is not an allowed orientation operation; the valid alternatives are global edge-basis reversal, reversal of an entire face orientation, or compensating changes that preserve \(\partial^2=0\).

### 4. Raw versus primitive normalization modulo \(2,3,5\)

Write \(\gamma_1,\gamma_2\) for the two fundamental graph cycles. Raw evaluation of \(\phi\) gives

\[
\phi(\gamma_1)=2,\qquad \phi(\gamma_2)=4.
\]

The image of the cycle-evaluation map is \(2\mathbb Z\), so \(d=2\). Primitive normalization divides the loop functional by the gcd \(d=2\), yielding the integral functional \(L\) on the cycle lattice with

\[
L(\gamma_1)=1,\qquad L(\gamma_2)=2.
\]

Consistently,

\[
L(F_1)=1,\qquad L(F_2)=2,\qquad L(F_3)=-1.
\]

The following table gives cycle evaluations before face attachment and face defects after attachment. “Exact” means that the corresponding additive 1-cochain, or cycle functional in the primitive case, is representable as a vertex coboundary modulo \(m\).

| \(m\) | raw \((\gamma_1,\gamma_2)\) | raw exact before? | raw after defects \((F_1,F_2,F_3)\) | raw cocycle/exact after? | primitive \((L\gamma_1,L\gamma_2)\) | primitive exact before? | primitive after \((F_1,F_2,F_3)\) | primitive exact after? |
|---|---:|---|---:|---|---:|---|---:|---|
| 2 | \((0,0)\) | yes | \((0,0,0)\) | cocycle, exact \(0\) class | \((1,0)\) | no | \((1,0,1)\) | no |
| 3 | \((2,1)\) | no | \((2,1,1)\) | not cocycle, no | \((1,2)\) | no | \((1,2,2)\) | no |
| 5 | \((2,4)\) | no | \((2,4,3)\) | not cocycle, no | \((1,2)\) | no | \((1,2,4)\) | no |

Explicitly, raw modulo \(2\) has a potential. Taking \(p(v_0)=0\) and using \((\delta p)(u\to v)=p(v)-p(u)\pmod2\), one obtains

\[
p(v_0)=0,\quad p(v_1)=1,\quad p(v_2)=0,\quad p(v_3)=0.
\]

Then \(p(v_1)-p(v_0)=1\), \(p(v_2)-p(v_1)=1\), \(p(v_0)-p(v_2)=0\), \(p(v_3)-p(v_1)=1\), and \(p(v_0)-p(v_3)=0\pmod2\), exactly matching the reduced cochain.

This illustrates the retained distinction:

\[
\text{raw mod }2\text{ is exact},\qquad
\text{primitive-normalized mod }2\text{ is not exact}.
\]

The raw reduction by \(2\) erases the primitive generator \(L(\gamma_1)=1\). This is not a contradiction: modulo-\(1\) division and modulo-\(2\) reduction do not commute when \(d=2\) shares a factor with the modulus.

Attaching formal faces does not alter the graph cycle lattice or the existence of an integral vertex potential. It changes cocycle status in the cellular cochain complex because a cochain must now vanish on face boundaries. Here the faces generate all of \(\ker\partial_1\), so after attachment “cocycle” and “exact potential” coincide. Over any of the prime fields \(2,3,5\), the cellular complex with \(C^2\) has rank data
\[
\dim\operatorname{im}\delta^0=3,\quad
\dim\ker\delta^1=3,\quad H^1=0,\quad H^2\cong \mathbb Z/m.
\]
Before attachment \(C^2=0\) and \(H^1\) has dimension \(2\). For \(m=3,5\), the raw cochain is not even a cocycle after attachment, so it does not define an \(H^1\)-class. The primitive-normalized functional is properly treated on the cycle lattice; a chosen 1-cochain extension is noncanonical, but its face defects are invariant and all are nonzero in the displayed moduli.

When \(\partial^2=0\) is violated, as in the single-occurrence reversal above, cellular cohomological exactness is not meaningful. The table therefore applies only to the standard valid complex.

### 5. Subdivision of a multiply used edge

Subdivide the shared edge \(s\) by inserting a new vertex \(w\):

\[
s_1:v_0\to w,\qquad s_2:w\to v_1,
\]

with explicit sum-preserving cochain values

\[
\phi(s_1)=2,\qquad \phi(s_2)=-1,\qquad
\phi(s_1)+\phi(s_2)=1=\phi(s).
\]

In the new edge basis \([s_1,s_2,a,b,c,d]\),

\[
\begin{aligned}
\partial F_1&=s_1+s_2+a+b,\\
\partial F_2&=s_1+s_2+c+d,\\
\partial F_3&=a+b-c-d.
\end{aligned}
\]

The new boundary matrix has columns

\[
(1,1,1,1,0,0)^T,\quad
(1,1,0,0,1,1)^T,\quad
(0,0,1,1,-1,-1)^T.
\]

Its rank is again \(2\), and its integral kernel is again generated by \((1,-1,-1)\). The condition \(\partial^2=0\) holds. Defects are unchanged:

\[
D(F_1)=2-1+1+0=2,
\]
\[
D(F_2)=2-1+1+2=4,
\]
\[
D(F_3)=1+0-1-2=-2.
\]

The graph still has \(E-V+1=6-5+1=2\) independent cycles, and the face boundaries still generate the entire cycle lattice; thus \(H_2\cong\mathbb Z\) and \(H_1=0\). Raw and primitive exactness modulo \(2,3,5\) are unchanged because all cycle evaluations are unchanged.

Modulo \(2\), the new intermediate vertex has potential \(p(w)=0\) for the split \((2,-1)\). If instead one uses the sum-preserving split \((1,0)\), the new vertex potential becomes \(p(w)=1\), while potentials on the original vertices, all loop/face defects, homology, and exactness remain unchanged. Thus intermediate-vertex potential values are not invariant under presentation subdivision; cycle/face evaluations and cohomological exactness are. This exactly discharges the previously open question about nonuniqueness of split values within the present scope.

The check also shows why sum preservation matters. A split not summing to \(1\) would change both face defects by the same discrepancy; that would be a genuine alteration of the comparison record, not a subdivision.

### 6. Certification and the R1/R2 test

Use the following operational distinction. A witnessed obstruction is a recorded failure of an already required compatibility condition on symbolic data—for example \(\partial^2\neq0\), a nonzero defect where exactness is required, or a mismatch between two claimed invariant descriptions. It is not merely an unanswered question. R1 removes such a failure using existing structure. R2 adds a structural element or assumption when existing structure cannot enforce the requirement.

Classifying the operations of this round:

| Operation | Classification | Reason |
|---|---|---|
| Attaching \(F_3\) with boundary \(\gamma_1-\gamma_2\) | R2: structure construction | Adds a new degree-2 generator/incidence and creates the nonzero kernel generator \(F_1-F_2-F_3\); it does not change \(\operatorname{im}\partial_2\) or remove a previously witnessed \(\partial^2\) failure. |
| Exact computation of \(\partial_2\), \(\ker\partial_2\), \(H_1,H_2\), defects | neither | Certification checks required relations but adds no structure and, when they already hold, removes no object-level failure. |
| Comparing \(F_1\) and \(F_2+F_3\), and verifying defect on the 2-cycle | neither | A consistency certificate; the equality follows once additivity and \(\partial^2=0\) hold. |
| Single-occurrence reversal and diagnosis of \(\partial^2\neq0\) | neither | It constructs a diagnostic countermodel and witnesses an incompatibility; it neither resolves it nor is a legitimate structural lift. |
| Raw/primitive modulo comparisons | neither | They certify a collision and distinguish two functionals; no modification is made. |
| Refusing to infer primitive exactness from raw modulo-2 exactness | neither, as a guard/refusal | It prevents a lossy conclusion without changing the underlying records. If viewed as eliminating a false identification from a candidate conclusion, this can be folded into R1, showing that meta-level guards straddle the classification. |
| Primitive normalization by the existing loop-image gcd \(d=2\) | R1: obstruction removal | Uses the already recorded cycle image \(2\mathbb Z\) to eliminate the raw/primitive collision while adding no new structure. Its extension to image zero or partially shared moduli remains open. |
| Sum-preserving subdivision | neither as certification; presentation operation otherwise | It adds only a refinement already admitted by the transport/subdivision grammar and verifies invariance of defects and homology. No new obstruction or structural kind is introduced. |

There are therefore two clear findings.

First, exact proof certification and diagnostic refusal do not, by themselves, either add structure or remove an object-level compatibility failure. They are genuine operations on the record but lie outside R1/R2 under the stated operational definition. They can be regarded as verification/obligation-discharge operations, or as a candidate third class “certify/refuse”; this round supports the latter only as a limited candidate, not as a universal taxonomy theorem.

Second, normalization and face attachment remain naturally classifiable as R1 and R2 respectively in this instance. The classes have not collapsed: normalization changes no cells and removes a representation mismatch, whereas face attachment changes \(C_2\) and constructs a nonzero \(H_2\) record. However, meta-guards such as refusing a lossy quotient show why an unrestricted epistemic reading of “obstruction” would make the taxonomy vacuous. Universal exhaustion of legitimate progress by R1/R2 remains UNRESOLVED.

No new lift is needed in this round: the standard multi-face complex, primitive normalization, and sum-preserving subdivision all operate within structures already authorized. The single-occurrence reversal is rejected rather than selected.

```json
{
  "round": "RW-004",
  "selected_lift": null,
  "alternative_lifts": [],
  "new_terms": [
    "formal redundant face",
    "2-boundary kernel relation",
    "single-occurrence sign reversal",
    "sum-preserving subdivision",
    "certification-or-refusal guard"
  ],
  "claims": [
    {
      "id": "RW4-C1",
      "status": "PROVED",
      "text": "For F1=s+a+b, F2=s+c+d, F3=F1-F2, the integral kernel of partial_2 is Z(1,-1,-1), H2 is Z, H1 is 0, and H0 is Z."
    },
    {
      "id": "RW4-C2",
      "status": "PROVED",
      "text": "The face defects are 2,4,-2; D(n1F1+n2F2+n3F3)=2n1+4n2-2n3; every 2-cycle has zero defect, and F1 and F2+F3 have equal boundary and equal defect 2."
    },
    {
      "id": "RW4-C3",
      "status": "PROVED",
      "text": "Reversing all occurrences of the shared edge s globally preserves defects and homology, while reversing only the s-occurrence in F2 gives partial_1 partial_2(F2')=2(v0-v1) nonzero and destroys validity of the cell complex."
    },
    {
      "id": "RW4-C4",
      "status": "CHECKED",
      "text": "Raw modulo-2 reduction of phi is vertex-exact before and after adding faces, whereas primitive normalization by the cycle-image gcd 2 is not exact modulo 2,3, or 5; raw modulo 3 and 5 are also not exact."
    },
    {
      "id": "RW4-C5",
      "status": "PROVED",
      "text": "Subdividing s into s1+s2 with values (2,-1) leaves partial_2 kernel, H1, H2, and all face defects unchanged; intermediate vertex potential values depend on the chosen sum-preserving split while cycle/face data do not."
    },
    {
      "id": "RW4-C6",
      "status": "CHECKED",
      "text": "Under an object-level definition of obstruction, exact certification, diagnostic countermodel construction, and refusal of a lossy inference are neither R1 nor R2; primitive normalization is R1 in this case and redundant face attachment is R2."
    },
    {
      "id": "RW4-C7",
      "status": "UNRESOLVED",
      "text": "It remains unresolved whether certification/refusal constitutes a genuine universal third progress class or merely discharge of verification obligations; universal exhaustion by R1/R2 is not claimed."
    },
    {
      "id": "RW4-C8",
      "status": "PROVED",
      "text": "The formal 2-cycle F1-F2-F3 and the basis relations among gamma1,gamma2 are distinct: gamma1,gamma2 are Z-independent in ker(partial_1), while F1-F2-F3 is a nonzero kernel element of partial_2."
    }
  ],
  "countermodels": [
    "Single-occurrence reversal F2'=-s+c+d yields partial_1(F2')=2(v0-v1), so partial_1 partial_2 is nonzero; retaining F3 gives rank-3 columns and zero kernel, while refitting F3'=F1-F2' still leaves a nonzero graph boundary.",
    "Raw modulo-2 reduction admits the vertex potential (0,1,0,0), while primitive-normalized loop data L(gamma1)=1 gives no potential modulo 2; raw and primitive reductions cannot be identified when gcd(2,2)>1.",
    "Adding F3=boundary(gamma1-gamma2) does not enlarge im(partial_2), so H1 is already zero without F3; the new face creates a kernel/H2 element rather than filling a previously unfilled 1-cycle."
  ],
  "operads": [
    {
      "name": "MultiFaceBoundaryKernelDefect",
      "scope": "Finite connected directed formal 2-complexes with Z-valued additive 1-cochains, oriented face boundaries satisfying partial_1 partial_2=0, possible redundant faces, integral kernel of partial_2, and face-defect evaluation.",
      "evidence": "RW-004: computed kernel Z(1,-1,-1), H2=Z, H1=0, defects 2,4,-2, equal-boundary evaluation, and invariance under sum-preserving subdivision.",
      "open_obligations": "Non-saturated face-boundary images and torsion in H1, multiple independent 2-cycles, nonzero H1, higher cells, and nonabelian composition only after a witnessed additive failure."
    }
  ],
  "antibodies": [
    {
      "name": "Single-Occurrence-Flip-Breaks-d2-Zero",
      "scope": "Formal directed cell complexes in which one directed edge occurs in several oriented face boundaries and additive signs are used.",
      "evidence": "RW-004: global reversal of s preserves defects and homology, but reversing only its occurrence in F2 changes defect 4 to 2 and produces partial_1 partial_2=2(v0-v1) nonzero.",
      "open_obligations": "Systematize the distinction among global edge-coordinate reversal, full face-orientation reversal, and compensating sign changes that preserve partial_1 partial_2=0."
    }
  ],
  "move_class": "neither",
  "move_class_note": "The round contains R2 face attachment and R1 primitive normalization, but its central certification test gives clear neither operations: exact proof certification, countermodel diagnosis, and refusal of a lossy inference change no structure and remove no already witnessed object-level compatibility failure. Meta-guards straddle the classification if epistemic uncertainty is counted as obstruction; universal R1/R2 exhaustion remains unresolved.",
  "ledger_line": "RW-004 [neither]: F3=gamma1-gamma2 gives Z2=Z(1,-1,-1), H2=Z, H1=0, defects 2,4,-2; single-occurrence reversal breaks d2=0; raw mod2 exact vs primitive not; certification/refusal outside R1/R2.",
  "open_obligations": [
    "Test complexes where im(partial_2) is a proper sublattice of ker(partial_1), including non-saturated boundaries and torsion in H1.",
    "Test multiple independent 2-cycles and several face-boundary relations rather than a single kernel generator.",
    "Keep certification, obligation discharge, and object-level obstruction removal distinguished without making the taxonomy definitional.",
    "Formalize global edge reversal, complete face reversal, and compensating sign changes that preserve partial_1 partial_2=0.",
    "Determine behavior of primitive normalization when the cycle image is zero or when gcd(d,m)>1 for composite m.",
    "Check whether refinements of multiple shared edges can affect any invariant beyond presentation-level potential values.",
    "Prevent formal H2, face attachment, or torsion from being interpreted as geometric filling, curvature, or physical structure."
  ],
  "next_prompt": "RW-005: NON-SATURATED FACE IMAGES, H1 TORSION, AND CERTIFICATION SCOPE. Work only with finite symbolic directed cell complexes and additive Z or Z/m comparisons; assume no geometry, metric, connection, symmetry, or physical interpretation. Use the five-edge graph s:v0->v1, a:v1->v2, b:v2->v0, c:v1->v3, d:v3->v0 with cochain values s=1,a=1,b=0,c=1,d=2 and cycles gamma1=s+a+b (raw value 2), gamma2=s+c+d (raw value 4). Compare three complexes: A with one face F having boundary gamma1; B with one face G having boundary 2*gamma1; C with faces G1,G2 both having boundary 2*gamma1. For each compute partial_1 partial_2, rank, ker(partial_2), im(partial_2), H1 as an abelian group, H2, and all face defects. Determine exact vertex-potential existence and cocycle status for raw phi and for primitive loop functional L(gamma1)=1,L(gamma2)=2 modulo 2,3,5, noting that B and C may yield Z/2 torsion in H1. Check whether C's kernel G1-G2 is a 2-cycle and whether it changes H1 or defects. Reverse one occurrence of a shared edge or of a doubled gamma1 cycle and report exactly which failures violate partial_1 partial_2=0. Subdivide one edge appearing in two faces with two different integer sum-preserving splits and compare all invariant data versus intermediate potential values. Classify each operation under R1/R2, explicitly testing certification, refusal of a lossy quotient, normalization, and face attachment; report any clear neither operation. Do not introduce torsion-valued comparisons or nonabelian composition unless a witnessed failure demands it. No lift menu unless genuinely required; selected lift must be fully recorded. Return exact certificates, at most one operad and one antibody, and a self-contained next prompt."
}
```