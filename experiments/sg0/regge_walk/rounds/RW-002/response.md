## RW-002 — Boundary, transport, quotient, and curvature test

Let the finite directed graph have vertices \(A,B,C\) and oriented edges
\[
e_1:A\to B,\qquad e_2:B\to C,\qquad e_3:C\to A,
\]
with \(c(e_1)=c(e_2)=c(e_3)=1\in\mathbb Z\). To make reversal and concatenation explicit, adjoin formal reversed edges and set \(c(-e)=-c(e)\).

The boundary map on edges is
\[
\partial e_1=B-A,\quad \partial e_2=C-B,\quad \partial e_3=A-C.
\]
For \(\gamma=e_1+e_2+e_3\),
\[
\partial\gamma=(B-A)+(C-B)+(A-C)=0.
\]
Thus \(\gamma\) is a closed 1-cycle, independently of any 2-cell.

A base potential \(f:V\to\mathbb Z\) would require
\[
f(B)-f(A)=1,\quad f(C)-f(B)=1,\quad f(A)-f(C)=1.
\]
Summing gives \(0=3\), impossible in \(\mathbb Z\). Equivalently,
\[
\langle c,\gamma\rangle=c(e_1)+c(e_2)+c(e_3)=3\ne0,
\]
whereas for every coboundary \(\delta f(u\to v)=f(v)-f(u)\),
\[
\langle\delta f,\gamma\rangle=\langle f,\partial\gamma\rangle=0.
\]
So the cycle defect \(3\) is invariant under changing vertex reference values by a coboundary.

### Closed cycle versus filled 2-cell

A closed 1-cycle means \(\partial\gamma=0\) in the 1-chain boundary. A filled 2-cell is additional structure: a generator \(F\) and an incidence declaration
\[
\partial F=\gamma.
\]
Then \(\gamma\) belongs to \(\operatorname{im}\partial_2\); this is strictly stronger than belonging to \(\ker\partial_1\). Filling does not make the comparison sum zero. It only makes \(\gamma\) a boundary in the chain complex. If \(c\) is extended over the resulting 2-dimensional incidence complex, then
\[
(\delta c)(F)=c(\partial F)=\langle c,\gamma\rangle=3.
\]
Hence attaching a face records a nonzero face defect; requiring flatness would force \((\delta c)(F)=0\), which is impossible for this \(c\) over \(\mathbb Z\). Filling a cycle and having zero transport defect are distinct operations.

### The three completions

**C1 — Cover only.**  
Use \(A_n,B_n,C_n\) for \(n\in\mathbb Z\), edges
\[
A_n\to B_n,\quad B_n\to C_n,\quad C_n\to A_{n+1},
\]
and lifted potential
\[
p(A_n)=3n,\quad p(B_n)=3n+1,\quad p(C_n)=3n+2.
\]
Every edge difference is \(1\). A base loop starting at \(A_n\) ends at \(A_{n+1}\). In sheet-index normalization the monodromy is deck shift \(+1\); in the \(p\)-coordinate it changes \(p\) by \(+3\). These two statements describe the same lifted loop with different normalization and must not be conflated.

- Obstruction addressed: absence of a single-valued base potential while requiring edge equations locally.
- Added structure: countable \(\mathbb Z\)-indexed sheets, projection, lifted edges, free deck translation.
- Retained: exact defect \(3\), orientation, winding distinctions, absence of base potential.
- Verification obligation: all lifted edge equations, projection commutation, deck equivariance; no claim of a face.
- Cost: countably infinite vertices and edges; unbounded discrete coordinate.
- Assumptions: additive \(\mathbb Z\)-coordinate and a free deck action. No face, metric, or curvature.

**C2 — One formal oriented face plus minimal transport.**  
Retain the finite graph and \(c\), add one generator \(F\) with \(\partial F=\gamma\), and define the face defect by \((\delta c)(F)=\langle c,\partial F\rangle=3\). No metric or higher transport is introduced.

- Obstruction addressed: without a 2-cell, a face-supported defect cannot be distinguished from holonomy on an unfilled loop; the word “curvature” has no face on which to live.
- Added structure: one oriented 2-cell, its boundary incidence, additive edge transport, and face evaluation.
- Retained: exact defect \(3\), orientation, closed-cycle versus boundary distinction, absence of a base potential, absence of metric.
- Verification obligation: check boundary incidence, gauge invariance of the face evaluation, subdivision invariance, and that only qualified “formal discrete face defect/curvature” is claimed.
- Cost: one additional generator and one incidence relation; finite.
- Assumptions: oriented formal cell incidence and additive \(\mathbb Z\)-cochains. These are selected symbolic structures, not derived physical geometry.

**C3 — Coefficient quotient modulo \(3\).**  
Let \(q_3:\mathbb Z\to\mathbb Z/3\mathbb Z\) and set \(\bar c=q_3\circ c\). Then all three edge values are \(1\in\mathbb Z/3\mathbb Z\), and
\[
f(A)=0,\quad f(B)=1,\quad f(C)=2\pmod 3
\]
satisfies every edge equation. Thus \(\bar c=\delta f\).

- Obstruction addressed only after changing the coefficient target: exactness in \(\mathbb Z/3\mathbb Z\) replaces failure of exactness in \(\mathbb Z\).
- Added structure: congruence classes modulo \(3\), quotient homomorphism, finite coefficient group.
- Retained: residues of edge comparisons and orientation signs.
- Deleted: distinction among \(0,3,-3,6,\ldots\); exact defect magnitude and exact winding.
- Verification obligation: confirm well-definedness as a quotient and record that \(q_3(3)=0\).
- Cost: finite codomain, but kernel \(3\mathbb Z\) is nonzero information loss.
- Assumptions: acceptance of coefficient reduction modulo \(3\). This is not gauge transformation, subdivision, or structural removal of the original obstruction.

For the round’s stated demand of retaining exact defect while giving the term “curvature” a legitimate formal face, **C2 plus minimal additive transport is selected**. C1 answers only the earlier demand for a locally single-valued lift. C3 is unsuitable when exact defect must be retained.

### Minimal transport and subdivision

Transport on a path is additive: the identity path has value \(0\), concatenation adds values, and reversal negates. Backtracking cancels because \(c(e)+c(-e)=0\). Consequently transport factors through removal of immediate backtracking. It does not factor through filling a cycle unless a 2-cell is present and a flatness condition is imposed.

Suppose \(e:u\to v\), \(c(e)=w\), is subdivided as \(u\to x\to v\) with values \(a,b\). Then composite transport is preserved exactly when \(a+b=w\). If \(a+b\ne w\), the record has been changed rather than re-presented; it is not subdivision invariance. Preserving-sum subdivision preserves every path transport, including open paths. By contrast, a vertex reference change \(c\mapsto c+\delta h\) preserves only closed-loop and closed-face evaluations and is a gauge-type change, not a refinement. A coefficient quotient changes the codomain and is neither.

### When the word “curvature” is legitimate

Before any non-metaphorical curvature claim, the record needs at least:

1. a specified 1-dimensional transport/connection record;
2. a collection of oriented 2-cell boundaries, so that face quantities exist;
3. a declared evaluation of transport around each face boundary, \((\delta c)(F)\);
4. invariance under admissible vertex reference changes on closed boundaries;
5. an explicit separation between loop holonomy on unfilled cycles and face-supported defect;
6. explicit denial of metric, manifold, or geometric Riemannian content unless those are separately introduced.

The original graph with no 2-cells and \(c(e_i)=1\) has nonzero holonomy \(3\), but no face and therefore no curvature record. Conversely, the finite complex with \(\partial F=\gamma\) and \((\delta c)(F)=3\) has a formal face defect and still has no metric, length, angle, manifold, or geometric connection. Thus neither “nonzero holonomy” nor “presence of a face” alone implies geometric curvature; and filling a cycle does not force flatness.

### Quotient and loop characters

Two different operations must be separated.

First, reducing comparison values gives \(q_3\circ c\). Its evaluation on the base cycle is \(q_3(3)=0\), so it trivializes this cycle evaluation and yields the base potential \(f\) above. It is lossy: \(3\) and \(0\) become indistinguishable.

Second, the cover normalizes the loop evaluation by its common factor \(3\). Let
\[
\phi_c:\pi_1(G,A)\to\mathbb Z,\qquad \phi_c([\gamma])=3.
\]
Since the graph’s fundamental group here is generated by one loop, \(\phi_c(\pi_1)=3\mathbb Z\), so
\[
\mu([\gamma])=\frac{\phi_c([\gamma])}{3}\in\mathbb Z
\]
is well-defined for this particular cover. It sends the generator to \(1\). Reducing \(\mu\) modulo \(3\) gives a **nontrivial** character
\[
\pi_1(G,A)\to\mathbb Z/3\mathbb Z,\qquad [\gamma]\mapsto1.
\]
This produces a connected three-sheeted deck quotient, unlike the trivial loop evaluation of \(\bar c=q_3\circ c\). Both retain only modulo-\(3\) information relative to their respective exact integers; both are lossy, but they are not the same quotient. The division by \(3\) is justified here by the observed range \(3\mathbb Z\), and would require a gcd/normalization analysis on a larger graph.

With phases considered, characters from this cyclic loop group \(\mathbb Z\) into complex numbers of modulus \(1\) are determined by the image of the generator:
\[
\chi_t([\gamma]^n)=\exp(2\pi i n t),\qquad t\in\mathbb R/\mathbb Z.
\]
Finite characters factoring through order-\(3\) residues are the three values
\[
1,\quad e^{2\pi i/3},\quad e^{4\pi i/3}.
\]
These are obtained as characters of the present loop group; no larger continuous, unitary, or higher-rank structure is thereby derived or assumed. In particular, reaching a three-valued character is not evidence for a physical gauge theory.

### R1/R2 classification and counterexample search

Operation-by-operation:

- **Cover construction (prior):** builds sheets to solve local integrability; it both constructs structure and removes an exactness obstruction, hence ambiguous if one insists on exclusive labels.
- **Face attachment and edge transport:** structure construction, R2. It does not remove the defect; it localizes it on a face.
- **Coefficient quotient modulo \(3\):** removes failure of exactness only in a changed target while deleting distinctions. It is lossy retargeting; call it ambiguous rather than a genuine removal of the original obstruction.
- **Subdivision-invariance certification and cycle/boundary–cohomology distinction:** does not add an assumption or solve a witnessed inconsistency. It certifies a property and separates two notions. Under a strict obstruction definition this is neither R1 nor R2; candidate additional rule R3, verification/certification.
- **Gauge versus subdivision versus quotient separation:** likewise a certification/classification operation, not a structural lift.

If “obstruction” is stretched to include every unanswered verification question, then certification becomes R1 and R1 swallows all proof activity; that would collapse the distinction by overgeneralization, not establish that R1/R2 are exhaustive. Under the operational criterion “witnessed failure of a required equation or incidence,” subdivision certification is a genuine candidate counterexample. Its universal status remains unresolved.

No geometric metric, physical curvature, or higher-rank physical symmetry has been derived. The strongest acquisition is the exact separation between unfilled-cycle holonomy, filled-face coboundary defect, coefficient quotients, and normalized loop characters.

```json
{
  "round": "RW-002",
  "selected_lift": {
    "name": "FormalFace-MinimalTransport",
    "obstruction": "Without a 2-cell there is no face-supported quantity, so nonzero loop holonomy cannot be separated from a formal curvature defect; the term curvature has no incidence support.",
    "structure": "Retain the directed triangle and additive Z-valued 1-cochain c(e_i)=1; define edge transports by addition and reversal by negation; adjoin one formal oriented 2-cell F with boundary partial F=A->B+B->C+C->A and face defect (delta c)(F)=3.",
    "retained": "Exact defect 3; orientation; non-existence of an integer base potential; distinction between closed 1-cycle and boundary; no metric, manifold, or geometric connection.",
    "obligation": "Verify partial F=gamma, (delta c)(F)=3, gauge invariance under c->c+delta h, subdivision invariance when split values sum to the original, and restrict curvature language to formal discrete face defect.",
    "cost": "One additional 2-cell generator, one boundary incidence, and explicit additive transport rules; finite.",
    "assumptions": [
      "Additive Z-valued comparisons, already present from RW-001.",
      "Formal oriented cell incidence partial F=gamma.",
      "Face evaluation defined by cochains: (delta c)(F)=c(partial F).",
      "No metric, geometric curvature, or physical interpretation asserted."
    ]
  },
  "alternative_lifts": [
    {
      "name": "CoverOnly",
      "why_not_selected": "It supplies local single-valued lifted potentials and preserves winding, but creates no 2-cell and therefore cannot support a face-supported curvature test."
    },
    {
      "name": "Modulo3CoefficientQuotient",
      "why_not_selected": "It gives an exact base potential only after mapping 3 to 0, deleting the exact defect and unbounded distinctions; unsuitable when exact preservation is demanded."
    },
    {
      "name": "MetricOrHigher2TransportLift",
      "why_not_selected": "A metric or separate 2-transport is unnecessary for recording a combinatorial face defect and would introduce unsupported geometric assumptions."
    }
  ],
  "new_terms": [
    "closed 1-cycle",
    "filled 2-cell incidence",
    "formal face defect",
    "minimal additive transport",
    "sum-preserving subdivision refinement",
    "coefficient quotient",
    "normalized deck-loop character",
    "certification operation"
  ],
  "claims": [
    {
      "id": "C1",
      "status": "PROVED",
      "text": "For the triangle with all edge comparisons 1, partial of gamma is 0 while sum c(e_i)=3; no integer potential exists because the three potential equations sum to 0=3."
    },
    {
      "id": "C2",
      "status": "CHECKED",
      "text": "The Z-cover A_n->B_n, B_n->C_n, C_n->A_{n+1} with p=(3n,3n+1,3n+2) realizes every edge difference as 1; the base loop has sheet shift +1 and p-change +3."
    },
    {
      "id": "C3",
      "status": "PROVED",
      "text": "Attaching F with partial F=gamma makes gamma a boundary but not zero-valued: (delta c)(F)=3. Boundary membership and flatness are distinct."
    },
    {
      "id": "C4",
      "status": "PROVED",
      "text": "Additive path transport is preserved under subdivision exactly when the two split edge values sum to the original edge value; it is gauge-invariant on closed loops under c->c+delta h."
    },
    {
      "id": "C5",
      "status": "PROVED",
      "text": "Reducing c modulo 3 yields an exact cochain with potential (0,1,2) modulo 3, because q_3(3)=0; this deletes exact information."
    },
    {
      "id": "C6",
      "status": "PROVED",
      "text": "Normalizing the cover monodromy gives mu(gamma)=1; reducing mu modulo 3 gives a nontrivial character gamma->1 in Z/3Z, distinct from reducing c modulo 3."
    },
    {
      "id": "C7",
      "status": "PROVED",
      "text": "Characters of the cyclic loop group to complex phases are chi_t(gamma^n)=exp(2*pi*i*n*t); characters factoring through order 3 have values 1, exp(2*pi*i/3), exp(4*pi*i/3)."
    },
    {
      "id": "C8",
      "status": "ASSUMED",
      "text": "The selected face and additive transport are formal symbolic structures introduced for the stated demand; they are not derived geometric objects."
    },
    {
      "id": "C9",
      "status": "UNRESOLVED",
      "text": "Under the strict operational definition of obstruction, subdivision-invariance certification is neither obstruction removal nor structure construction and may justify a third rule R3."
    },
    {
      "id": "C10",
      "status": "CHECKED",
      "text": "The record contains a nonzero-holonomy model with no face and a face-defect model with no metric; neither warrants a geometric curvature claim."
    }
  ],
  "countermodels": [
    "Original triangle with c(e_i)=1 and no 2-cells: holonomy 3 is nonzero but no face or curvature exists.",
    "Triangle plus F with partial F=gamma and (delta c)(F)=3: a face defect exists with no metric, and filling does not force flatness.",
    "Modulo-3 coefficient reduction maps the defect 3 to 0 and admits a potential, whereas the original integer record has no potential.",
    "Adding F with partial F=gamma changes homology without changing c(gamma)=3, so topological filling cannot be treated as flatness.",
    "Connected mod-3 cover obtained from normalized monodromy differs from the trivial loop character obtained by reducing raw edge values modulo 3."
  ],
  "operads": [
    {
      "name": "TransportBoundaryDefect",
      "scope": "Finite directed graphs with additive abelian 1-cochains, formal reversal, concatenation, sum-preserving subdivision, and optional oriented 2-cell boundary incidences; separates unfilled-loop holonomy from face coboundary evaluation.",
      "evidence": "Triangle RW-002 with exact defect 3, cover normalization, formal face (delta c)(F)=3, and modulo-3 comparison.",
      "open_obligations": "Extend to multiple independent cycles and faces, shared boundaries, torsion coefficients, gcd normalization of loop values, and nonabelian composition only if later introduced."
    }
  ],
  "antibodies": [
    {
      "name": "Holonomy-Filling-Quotient-Not-Curvature",
      "scope": "Comparison records with closed cycles, optional formal faces, gauge-like vertex shifts, subdivision refinements, and coefficient quotients, but no metric or geometric structure.",
      "evidence": "RW-001 holonomy-only antibody extended in RW-002 by face model without metric, nonzero face defect, and separation of raw coefficient quotient from normalized loop character.",
      "open_obligations": "Check multi-face shared-edge cases, formalize when a separate 2-transport is required, and prevent physical-gauge interpretations of finite characters."
    }
  ],
  "move_class": "ambiguous",
  "move_class_note": "The selected face-plus-transport lift is structure_construction (R2). The coefficient quotient is ambiguous/lossy retargeting, while subdivision-invariance certification is neither under the strict obstruction criterion and is a candidate R3. The round therefore aggregates as ambiguous; R1/R2 do not collapse, and R3 remains scope-limited and unresolved.",
  "ledger_line": "RW-002: cycle defect 3 is closed-1-cycle holonomy, not a face; added minimal formal face with (delta c)(F)=3 and additive transport. Mod-3 raw coefficient quotient gives potential, while normalized deck monodromy gives distinct nontrivial mod-3 character; no metric/geometry derived.",
  "open_obligations": [
    "Generalize TransportBoundaryDefect to multiple cycles and multiple faces, including shared edges and two-dimensional cohomology.",
    "Determine when division of loop values by their gcd defines a canonical deck normalization.",
    "Formalize which transformations are gauge, presentation refinement, or coefficient quotient.",
    "Test whether certification/verification is an independent third operation once obstruction is defined operationally.",
    "Introduce nonabelian composition only if a concrete failure of additive comparisons demands it."
  ],
  "next_prompt": "RW-003: MULTI-CYCLE, FACE-DEPENDENCE, AND NORMALIZATION TEST. Keep only finite symbolic data; do not assume geometry, metric, manifold, dimension, or physical gauge groups. Build a connected directed graph with two independent cycles and assign exact abelian comparisons in Z so that the subgroup of loop evaluations has gcd d>1, for example defects 2 and 3 on independent cycles. 1) Compute the loop evaluation homomorphism, the abelianized cycle lattice, and the Z-cover or covers; determine when division by d yields a well-defined normalized deck character and when no such division is canonical. 2) Compare raw coefficient reduction mod m with reduction of normalized monodromy; test m=2,3,5 and record kernel loss and potential existence. 3) Attach two formal oriented 2-cells with specified boundaries and one shared edge; compute all face defects and test whether cochain potentials, gauge shifts c->c+delta h, and face attachments commute with subdivision. 4) Separate again closed 1-cycles, fillings, holonomy, and face defects; explicitly construct one nonzero-holonomy/no-face model and one multi-face/no-metric model. 5) Continue the R1/R2 counterexample search by classifying every operation, especially proof certification, invariant normalization, quotienting, and rejection of a lift. Return strongest exact certificate, lift menu if a new demand arises, at most one operad and one antibody, and a self-contained next prompt. Do not name target symmetry groups or infer physics."
}
```