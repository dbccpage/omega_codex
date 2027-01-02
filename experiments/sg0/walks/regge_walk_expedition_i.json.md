ROUND RW-001 — FROM COMPARISON LOOP TO GEOMETRIC OBSTRUCTION

1. INITIAL RECORDS AND THEIR EXACT CONTENT

Witnessed distinctions:
- Three distinguishable marks: A, B, C.
- Three directed comparison records: A→B has value 1; B→C has value 1; C→A has value 1.

Supplied algebraic terms, not derived results:
- Reversing a directed comparison changes its sign: c(x,y) = -c(y,x).
- Consecutive comparisons may be added to give a path sum.

No metric, embedding, 2-dimensional cell complex, connection, curvature, group, or physical interpretation is supplied.

Using only the supplied terms, the two-edge path A→B→C has sum 2. The oriented direct path A→C is the reverse of C→A, so its recorded value is -1. The difference between the two path sums is therefore 3. This is a finite, exact discrepancy.

2. EXACT OBSTRUCTION TO A SINGLE-VALUED POTENTIAL

Suppose there were a local potential s on the three base marks satisfying

s(B) - s(A) = 1,
s(C) - s(B) = 1,
s(A) - s(C) = 1.

Adding these three equations cancels every potential term on the left and gives

0 = 3.

Equivalently, the cycle-sum defect is

Ω(A→B→C→A) = c(A,B) + c(B,C) + c(C,A) = 1 + 1 + 1 = 3.

Thus Ω ≠ 0 and no such potential exists over the rationals. The left-null vector (1,1,1) applied to the right-hand side (1,1,1) yields 3, which is the exact finite certificate. The triangle is connected and has cycle rank E − V + 1 = 1, rank of the incidence matrix is 2, and this single cycle sum is a complete obstruction: over Q a potential exists exactly when the cycle sum vanishes. The converse follows by setting s(A)=0, s(B)=1, s(C)=2, after which the closing edge would have to be c(C,A) = s(A) − s(C) = −2 rather than 1.

Invariance: adding an arbitrary function t to s does not change any potential difference. More generally, adding a coboundary (t(y) − t(x)) to comparison values leaves every closed-cycle sum unchanged. Reversing the cycle changes the sign to −3. Cyclic rotation of the starting mark leaves the value 3. These are algebraic invariances, not yet statements about a physical gauge field.

Small exact certificate:

    from fractions import Fraction as F
    rec = {('A','B'): F(1), ('B','C'): F(1), ('C','A'): F(1)}
    sA = F(0)
    sB = sA + rec[('A','B')]
    sC = sB + rec[('B','C')]
    predicted_CA = sA - sC
    assert sum(rec.values()) == F(3)
    assert predicted_CA == F(-2)
    assert predicted_CA - rec[('C','A')] == F(-3)
    print(sum(rec.values()), predicted_CA, rec[('C','A')])

This prints 3, -2, 1: the closing equation fails by exactly 3.

3. WHAT THE OBSTRUCTION DOES NOT ESTABLISH

The nonzero cycle sum does not establish geometric curvature. A cycle is not a filled face. Curvature requires additional distinctions, such as a face, a transport/connection law, or a metric or other geometric carrier. None is present.

Distinguishable completions preserving the three records include:

(a) The Z-graded cover described below. Every lifted comparison is an exact difference of a single-valued lifted potential, while the base loop has nonzero monodromy. There is no face, metric, or curvature.

(b) The quotient R/3Z, with marks represented by 0, 1, 2 and local directed increments +1 around the circle. This preserves the local records. If a 1-dimensional metric is supplied it is still not evidence of 2-dimensional intrinsic curvature; extrinsic curvature would depend on an additional embedding.

(c) A formal 2-complex obtained by attaching one oriented 2-cell to A→B→C→A. Its boundary defect is 3. This is an algebraic face flux, not yet geometric curvature, and the 2-cell is additional structure rather than a consequence of the cycle.

Hence the records determine an exact algebraic holonomy/obstruction but do not select among these completions. The words “curvature” and “holonomy” must not be identified.

4. LIFT MENU AND SELECTION

Lift 1 — SELECTED-LIFT: Z-graded comparison cover.
- Obstruction: no single-valued potential on the three base marks can realize all three records.
- Additional structure: countably many labeled copies A_n, B_n, C_n (n ∈ Z), an integer grading, and the projection to the base marks.
- Retained distinctions: all three marks and directed values remain exact; the defect 3 is retained as monodromy rather than deleted.
- Verification obligation: every lifted edge must satisfy the recorded difference, the projection must reproduce the base records, and deck equivariance must be checked.
- Mathematical cost: countably many formal vertices and one Z-action; no metric, continuum, face, or physical time.
- External assumptions introduced: formal copy labels and block-translation symmetry. These are symbolic, not physical space or time.

Execution of the selected lift: define lifted marks A_n, B_n, C_n and potential

p(A_n) = 3n,  p(B_n) = 3n + 1,  p(C_n) = 3n + 2.

Use lifted edges
A_n→B_n,  B_n→C_n,  C_n→A_{n+1}.

Then every lifted edge has potential difference 1:
p(B_n)−p(A_n)=1,
p(C_n)−p(B_n)=1,
p(A_{n+1})−p(C_n)=1.

The base loop A→B→C→A lifts A_0→B_0→C_0→A_1. The translation τ(n)=n+1 sends p to p+3, so the original obstruction 3 appears as a nonzero deck monodromy. Thus the lifted construction is CHECKED; the base obstruction is retained, not erased.

Lift 2 — attach a formal 2-cell.
- Obstruction: same.
- Additional structure: one oriented face whose boundary is the triangle and whose incidence records defect 3.
- Retained distinctions: base records and defect.
- Verification obligation: boundary incidence and orientation must give +3; curvature interpretation still separate.
- Mathematical cost: a second-dimensional cell and face incidence, plus any connection needed for a geometric reading.
- External assumptions: formal 2-cell/connection.
- Why not selected: unnecessary for preserving exact local comparisons and invites conflation of face flux with geometric curvature.

Lift 3 — impose R/3Z or circle completion.
- Obstruction: same.
- Additional structure: quotient topology and possibly a circumference-3 metric.
- Retained distinctions: local increments of 1; exact rational distinction between values differing by 3 is lost or represented by wrapping.
- Verification obligation: check the wrapping edge and distinguish intrinsic from extrinsic curvature.
- Mathematical cost: continuum and metric structure.
- External assumptions: circle topology and metric.
- Why not selected: strictly more structure than needed; does not by itself establish curvature.

Lift 4 — quotient values modulo 3, or weaken/drop a record.
- Obstruction: same.
- Additional structure: quotient Z/3Z or tolerance/edit rule.
- Retained distinctions: only residues or an approximate record.
- Verification obligation: demonstrate that quotienting removes the exact discrepancy; document lost distinctions.
- Mathematical cost: low algebraically, but high loss of historical/exact information.
- External assumptions: equivalence modulo 3 or metric tolerance.
- Why not selected: violates exact retention of witnessed comparisons; a finite residue quotient is a later possible construction, not a faithful resolution here.

5. STRONGEST DERIVED RESULT AND REUSABLE PATTERNS

The strongest derived result is the exact obstruction criterion for this connected triangle: a single-valued potential exists iff the oriented cycle sum vanishes; here it equals 3 and is therefore impossible. The selected lift converts that invariant into monodromy on a countable cover without introducing geometry.

Reusable operad, scoped narrowly: LoopDefect. On a finite connected directed graph with abelian comparison values, reversal and concatenation, summing around an oriented fundamental cycle gives an exactness obstruction; zero on every cycle is sufficient. Evidence is this three-edge example. Open obligations concern larger graphs, multiple cycles, torsion, and nonabelian composition if ever introduced.

Reusable antibody, scoped narrowly: Holonomy-Is-Not-Curvature. Nonzero cycle sum alone does not license geometric curvature; the cover and circle completions demonstrate this. Its scope is current comparison-only records.

R1/R2 classification: the round is AMBIGUOUS. Building the Z-cover is clearly structure construction, but it also removes the obstruction to simultaneously realizing the comparisons as potential differences by changing the domain. The base obstruction remains invariant, so calling this obstruction removal is also defensible. Pure invariant extraction/certification is a candidate epistemic operation outside R1/R2 if it is counted as progress. Thus no proof is obtained here that R1/R2 exhaust every legitimate progress operation.

```json
{
  "round": "RW-001",
  "selected_lift": {
    "name": "Z-graded comparison cover (voltage lift)",
    "obstruction": "No single-valued potential on A,B,C satisfies c(B,A? orientation) exactly: the loop sum is 3, not 0.",
    "structure": "Countably many lifted copies A_n,B_n,C_n with projection to the base marks, integer grading, edges A_n->B_n, B_n->C_n, C_n->A_{n+1}, and deck translation n->n+1.",
    "retained": "All three witnessed marks, all three directed exact rational comparisons, and the nonzero defect 3, now represented as deck monodromy.",
    "obligation": "Check every lifted edge has potential difference equal to its record, projection reproduces the base records, and deck action is consistent; checked symbolically for all n by the formulas p(A_n)=3n, p(B_n)=3n+1, p(C_n)=3n+2.",
    "cost": "Countably many formal vertices and one integer translation action; no metric, face, continuum, or physical container.",
    "assumptions": [
      "Formal lifted copy labels indexed by integers.",
      "The deck translation is symbolic, not physical time or space.",
      "Exact additive rational comparison values are retained."
    ]
  },
  "alternative_lifts": [
    {
      "name": "Attach a formal oriented 2-cell with face defect 3",
      "why_not_selected": "Adds face incidence and invites confusion between algebraic flux and geometric curvature; unnecessary to realize the local exact comparisons."
    },
    {
      "name": "R/3Z circle completion with optional metric",
      "why_not_selected": "Introduces continuum topology and, if included, metric structure not present in the records; it does not by itself yield 2-dimensional curvature."
    },
    {
      "name": "Quotient comparison values modulo 3 or drop/approximate one record",
      "why_not_selected": "Removes or weakens exact witnessed distinctions; not a faithful lift."
    }
  ],
  "new_terms": [
    "cycle-sum defect",
    "exact comparison potential",
    "Z-graded comparison cover",
    "lifted monodromy"
  ],
  "claims": [
    {
      "id": "RW1-C1",
      "status": "CHECKED",
      "text": "The witnessed initial data comprise three distinguishable marks A,B,C and the three directed exact records AB=1, BC=1, CA=1."
    },
    {
      "id": "RW1-C2",
      "status": "ASSUMED",
      "text": "Reversal changes sign and consecutive comparisons add; these are supplied algebraic rules, not derived physical laws."
    },
    {
      "id": "RW1-C3",
      "status": "PROVED",
      "text": "On the connected three-vertex graph, a potential s satisfying c(x,y)=s(y)-s(x) exists if and only if the sole oriented cycle sum vanishes."
    },
    {
      "id": "RW1-C4",
      "status": "PROVED",
      "text": "For the given records the cycle sum is 3, and the left-null vector (1,1,1) gives the exact inconsistency certificate 0=3."
    },
    {
      "id": "RW1-C5",
      "status": "PROVED",
      "text": "The cycle sum is unchanged by adding a coboundary to the comparisons and is independent of adding a function to a potential; reversal changes its sign."
    },
    {
      "id": "RW1-C6",
      "status": "CHECKED",
      "text": "The nonzero cycle sum alone does not establish geometric curvature: cover, circle-quotient, and face-attached completions preserve the records but carry different additional structures."
    },
    {
      "id": "RW1-C7",
      "status": "CHECKED",
      "text": "In the selected Z-cover, p(A_n)=3n, p(B_n)=3n+1, p(C_n)=3n+2 realizes every lifted edge as an exact difference, and the base loop has monodromy translation by one copy, corresponding to additive defect 3."
    },
    {
      "id": "RW1-C8",
      "status": "UNRESOLVED",
      "text": "It is unresolved whether every legitimate progress operation reduces to R1 or R2; this round contains both a structure construction and a domain-changing resolution, and pure certification may be an additional operation."
    }
  ],
  "countermodels": [
    "The infinite Z-cover satisfies all three base comparison records locally and admits a single-valued lifted potential, yet has no face, metric, or curvature; it refutes the claim that the obstruction prevents every exact potential representation.",
    "The quotient R/3Z carries local increments +1 around the loop and, even with a 1D metric, does not force 2D intrinsic curvature; it refutes any inference from the loop sum to geometric curvature.",
    "A merely formal face-attached 2-complex supports face defect 3 without any metric; it shows that a filled face is additional structure and that algebraic flux need not be geometric curvature."
  ],
  "operads": [
    {
      "name": "LoopDefect",
      "scope": "Finite connected directed graphs with abelian comparison values, reversal and concatenation, tested for exact potential representation.",
      "evidence": "The three-edge triangle has cycle rank one, exact defect 3, and a complete null-vector certificate.",
      "open_obligations": "Generalize to multiple independent cycles, torsion-valued comparisons, and nonabelian composition only if such composition is later introduced."
    }
  ],
  "antibodies": [
    {
      "name": "Holonomy-Is-Not-Curvature",
      "scope": "Comparison-only records possessing closed-cycle sums but no face, transport structure, metric, or connection.",
      "evidence": "The Z-cover, circle quotient, and formal face completion preserve the same records while giving distinct interpretations.",
      "open_obligations": "Formalize the minimal face/connection structure required before any curvature claim is legitimate."
    }
  ],
  "move_class": "ambiguous",
  "move_class_note": "The selected operation constructs a cover, so it is structure construction; it also resolves the obstruction to simultaneous exact potentials by lifting the domain, while preserving the base defect as monodromy. Pure certification would be a further candidate class outside R1/R2, so exhaustiveness is not established.",
  "ledger_line": "RW-001: records 1,1,1 give exact cycle defect 3 and no base potential. Built a Z-cover with lifted potential and monodromy 3; curvature not derived. R1/R2 status ambiguous.",
  "open_obligations": [
    "Formalize the distinction between a closed 1-chain, a filled 2-cell, and any eventual geometric curvature claim.",
    "Determine whether a quotient such as Z/3Z is a natural finite character or merely a lossy presentation choice.",
    "Extend LoopDefect beyond a single abelian cycle without assuming unnecessary structure.",
    "Resolve whether R1/R2 exhaust progress or whether invariant certification is a third rule."
  ],
  "next_prompt": "ROUND RW-002: BOUNDARY AND CONNECTION TEST. The prior result is exact: base comparisons A->B=1, B->C=1, C->A=1 have cycle defect 3 and no single-valued base potential; a Z-cover with p(A_n)=3n, p(B_n)=3n+1, p(C_n)=3n+2 realizes every lifted edge and yields deck monodromy 3. Do not assume geometry. 1) Rigorously distinguish a closed 1-cycle from a filled 2-cell. Compare completions: (i) cover only, (ii) attach one formal oriented 2-cell with boundary defect 3, (iii) quotient values modulo 3. For every lift state obstruction, added structure, retained distinctions, verification obligation, cost, and assumptions; select only for a stated demand. 2) Define minimal formal transport only if demanded: edge transports compose by addition and reverse by negation; test invariance under subdividing an edge with split values. 3) Determine what extra structure is required before the word curvature is legitimate; exhibit a nonzero-holonomy completion with no face and a formal face model without a metric. 4) Analyze the Z/3 quotient: does it delete exact information or yield a finite character of the loop group? If phases are considered, derive possible characters first and do not introduce or name U(1), SU(2), or SU(3) as targets. 5) Seek counterexamples to R1/R2 exhaustiveness and classify each operation. Return strongest result, exact certificates, lift menu, at most one operad and one antibody, and the next prompt."
}
```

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

Let \(x=(12,0,18,0,30,0)\) on edge order \((a_1,b_1,a_2,b_2,a_3,b_3)\), and let \(U(u,v,w)=(u,u,v,v,w,w)\). For a face \(c=(u,v,w)\), write
\[
E_0(c)=x\cdot U(c)=12u+18v+30w.
\]
If an occurrence with coefficient \(q\) on axis \(i\) is reversed, then:

- reversing \(a_i\): \(D_i=-2q\), \(E=E_0-2q\,x_i\);
- reversing \(b_i\): \(D_i=+2q\), \(E=E_0\), since the \(b_i\)-cochain value is \(0\).

Here \(x_1=12,x_2=18,x_3=30\). Sums of breaks are additive in both \(D\) and \(E\).

## 1. Five one-occurrence breaks

### (a) Total \(D=0\), subset-minimal

Take four copies of \(c_5=(1,0,-1)\), each with its \(b_1\)-occurrence reversed, and one copy of \(c_2=(4,-1,-3)\) with its \(a_1\)-occurrence reversed.

- Each \(c_5\) break: \(D=(2,0,0)\), \(E=-18\).
- The \(c_2\) break: \(D=(-8,0,0)\), \(E=-156\).

Totals:
\[
D=(0,0,0),\qquad E=4(-18)-156=-228,\qquad h=\gcd(0,0,0)=0.
\]
The five scalar axis-1 contributions are \((2,2,2,2,-8)\). A subset with only \(+2\)'s cannot sum to zero; a subset containing \(-8\) sums to zero only when it contains all four \(+2\)'s. Hence no nonempty proper subset has total \(D=0\).

The potential orbit is the singleton
\[
-228+0\mathbb Z=\{-228\}.
\]

### (b) Nonzero total \(D\), total gcd distinct from every proper subset gcd

Take five copies of \(c_2=(4,-1,-3)\), each with its \(b_1\)-occurrence reversed.

Each break has
\[
D=(8,0,0),\qquad E=-60.
\]
Thus
\[
D=(40,0,0),\qquad E=-300,\qquad h=40.
\]
For every nonempty proper subset of size \(k\in\{1,2,3,4\}\), the subset-sum gcd is \(8k\in\{8,16,24,32\}\), and every subset-generator gcd is \(8\). The total \(h=40\) differs from all of these.

The potential orbit is
\[
-300+40\mathbb Z.
\]

### Reduced cosets modulo the requested moduli

Modulo \(m\), the orbit \(E+h\mathbb Z\) is summarized by \(E\bmod\gcd(h,m)\), with \(m/\gcd(h,m)\) residues. For \(h=0\), \(\gcd(0,m)=m\), so it is a singleton.

\[
\begin{array}{c|c|c}
m & \text{(a) residue mod }m & \text{(b) }g=\gcd(40,m),\ E\bmod g;\ \#\text{residues}\\
\hline
2  &0  &2,0;1\\
3  &0  &1,0;3\\
4  &0  &4,0;1\\
5  &2  &5,0;1\\
6  &0  &2,0;3\\
8  &4  &8,4;1\\
9  &6  &1,0;9\\
10 &2  &10,0;1\\
12 &0  &4,0;3\\
16 &12 &8,4;2\\
18 &6  &2,0;9\\
24 &12 &8,4;3\\
30 &12 &10,0;3\\
36 &24 &4,0;9\\
40 &12 &40,20;1
\end{array}
\]

## 2. Simultaneous reversal on two axes

Use \(c_1=(2,-1,-1)\) and reverse the \(a_1\)- and \(a_2\)-occurrences simultaneously. The original closed boundary is
\[
B_0=U(c_1)=(2,2,-1,-1,-1,-1),\qquad E_0=-24.
\]
The simultaneous break gives
\[
B_{12}=(-2,2,1,-1,-1,-1),
\]
hence
\[
D=(-4,2,0),\qquad E=-36,\qquad h=2.
\]
The two single breaks are:

- reverse \(a_1\): \(B_1=(-2,2,-1,-1,-1,-1)\), \(D_1=(-4,0,0)\), \(E_1=-72\);
- reverse \(a_2\): \(B_2=(2,2,1,-1,-1,-1)\), \(D_2=(0,2,0)\), \(E_2=12\).

Then
\[
D_1+D_2=(-4,2,0)=D,\qquad E_1+E_2=-60,
\]
whereas \(E=-36\). The discrepancy is exactly the closed-face baseline:
\[
B_1+B_2=B_0+B_{12},\qquad E_1+E_2=E_0+E=-24+(-36)=-60.
\]
Thus:

- boundary corrections add without any extra intermediate boundary;
- adding the two full single-break chains double-counts the closed baseline \(B_0\), contributing the spurious \(-24\) in evaluation;
- adding only the two correction deltas gives \((-48)+(36)=-12\), and \(E_0-12=-36\), with no double-counting.

## 3. Repeated simultaneous subdivision of the broken value-12 and value-18 edges

Use the simultaneous break of §2. The broken \(a_1\)-coefficient is \(-2\), and the broken \(a_2\)-coefficient is \(+1\). Under the already selected cycle-functional subdivision normalization, each broken occurrence propagates over the entire subdivided path.

Let \(a_1\) be replaced by an \(N_1\)-segment path and \(a_2\) by an \(N_2\)-segment path, with integral cochain lifts
\[
\alpha=(\alpha_1,\dots,\alpha_{N_1}),\quad \sum_r\alpha_r=12,
\]
\[
\beta=(\beta_1,\dots,\beta_{N_2}),\quad \sum_s\beta_s=18.
\]
The chain coefficients are \(-2\) on every \(a_1\)-segment and \(+1\) on every \(a_2\)-segment. Every internal boundary coefficient is therefore zero, and
\[
D=(-4,2,0)
\]
is unchanged. Evaluation is independent of the lift:
\[
E=(-2)\sum_r\alpha_r+(+1)\sum_s\beta_s-(1)(30)
=-24+18-30=-36.
\]
Consequently \(h=2\) and the orbit \(-36+2\mathbb Z\) are unchanged. Modulo any even \(m\), the invariant is \(0\bmod 2\) with \(m/2\) residues; modulo odd \(m\) the orbit is all of \(\mathbb Z/m\mathbb Z\).

The intermediate pathwise partial sums are arbitrary:
\[
\phi_0=0,\qquad \phi_r=\sum_{t=1}^r\alpha_t,\qquad \phi_{N_1}=12,
\]
and similarly \(\psi_s\) with \(\psi_{N_2}=18\). Every tuple \((\phi_1,\dots,\phi_{N_1-1})\in\mathbb Z^{N_1-1}\) determines an integral lift. These are pathwise transport partial sums, not a globally defined vertex potential, because the original cochain has nonzero cycle evaluations.

Under two successive six-way subdivisions, \(N_1=N_2=36\). The first equal division gives \(12/6=2\) and \(18/6=3\); a second equal sixth division would require \(2/6\) and \(3/6\), which are not integral. Integral lifts nevertheless exist. For example,
\[
\alpha=(7,5,0,\dots,0),\qquad \beta=(8,7,3,0,\dots,0)
\]
have sums \(12,18\) and contain values not divisible by \(6\), while still preserving \(D,E,h\) and all reduced cosets. If one keeps the first-level equal blocks of sum \(2\) and \(3\), each can be split integrally as, for example, \((1,1,0,0,0,0)\) and \((1,1,1,0,0,0)\); only the intermediate partial sums differ. The same general formula covers any other meaning of “twice” (for instance \(N_1=N_2=4\) for two binary cuts).

## 4. Appended columns after deleting \(c_7\)

After deleting \(c_7\), the remaining columns are
\[
c_1,\dots,c_6,c_8.
\]
They lie in the plane \(\phi(x,y,z)=x+y+z=0\), and in fact
\[
\begin{aligned}
c_1&=c_5+c_6,& c_2&=3c_5+c_6,& c_3&=c_5+3c_6,\\
c_4&=3c_5-c_6,& c_8&=c_5.
\end{aligned}
\]
Thus they generate exactly the saturated rank-2 lattice
\[
L_0=\ker\phi=\mathbb Z(1,0,-1)+\mathbb Z(1,-1,0).
\]

For \(g\in\{8,9,16\}\), append the five columns
\[
\begin{aligned}
v_1&=(1,g-1,0),&
v_2&=(2,g-2,0),&
v_3&=(0,2g,0),\\
v_4&=(1,2g-1,0),&
v_5&=(0,3g,0).
\end{aligned}
\]
Their coordinate sums are \((g,g,2g,2g,3g)\), whose gcd is \(g\). The first two appended vectors have \((p,q)\)-determinant
\[
\det\begin{pmatrix}1&2\\ g-1&g-2\end{pmatrix}=-g\ne0,
\]
so their rank is \(2\), and among five vectors in this two-dimensional \((p,q)\)-plane there are three independent rational relations; in particular the appended relation rank is at least two.

Let \(L=L_0+\sum_{j=1}^5\mathbb Z v_j\). Since \(\phi(L_0)=0\) and \(\phi(L)=g\mathbb Z\),
\[
\mathbb Z^3/L\cong \mathbb Z/g\mathbb Z.
\]
Equivalently:

- total column rank \(=3\);
- \(2\times2\) minor of \(c_5,c_6\) equals \(-1\), so the first two Smith factors are \(1,1\);
- every \(3\times3\) minor is divisible by \(g\) because all columns have coordinate sum divisible by \(g\), and the minor using \(c_5,c_6,v_1\) equals \(\pm g\);
- hence
  \[
  \operatorname{SNF}=(1,1,g);
  \]
- saturation index \(=[\mathbb Z^3:L]=g\);
- \(H_1=\ker\partial_1/\operatorname{im}\partial_2\cong\mathbb Z^3/L\cong\mathbb Z_g\);
- there are \(7+5=12\) formal 2-cells and \(\partial_2\)-rank \(3\), so
  \[
  H_2=\ker\partial_2\cong\mathbb Z^{12-3}=\mathbb Z^9.
  \]

These conclusions hold identically for \(g=8,9,16\), with no hidden smaller Smith factor because \(L_0\) already supplies the saturated plane.

## 5. Formal 3-cell

No concrete fusion or ambiguity between the \(H_2=\mathbb Z^9\) kernel relations and the \(H_1=\mathbb Z_g\) quotient class was exhibited. The two are exactly separated by rank-nullity and the quotient map \(\phi\). A formal 3-cell is therefore refused; introducing one would be an unsupported higher-cell assumption.

## 6. R1/R2 status

The finite five-break examples and appended-column lattices are constructed structures, so they fall under R2 if diagnostic finite constructions count as structure construction. The double-flip consistency check, subdivision-invariance tests and 3-cell refusal are certification/refusal operations outside R1/R2. No lift was needed or selected. No genuine third legitimate operation distinct from certification/refusal was isolated: constructing a countermodel is still construction of a finite symbolic object, while using it to reject a universal claim is certification. The round is therefore mixed/ambiguous rather than a clear new-rule counterexample.

```json
{
  "round": "RW-014",
  "selected_lift": null,
  "alternative_lifts": [],
  "new_terms": [
    "subset-minimal zero-boundary five-break sequence",
    "subset-sum gcd versus subset-generator gcd",
    "cycle-functional multi-edge subdivision lift",
    "repeated equal-sixth subdivision obstruction"
  ],
  "claims": [
    {
      "id": "RW-014-C1",
      "status": "CHECKED",
      "text": "Four c5 b1-breaks plus one c2 a1-break give D=(0,0,0), E=-228, h=0; the scalar contributions (2,2,2,2,-8) have no nonempty proper zero-sum subset."
    },
    {
      "id": "RW-014-C2",
      "status": "CHECKED",
      "text": "Five c2 b1-breaks give D=(40,0,0), E=-300, h=40; proper subset-sum gcds are 8,16,24,32 and every subset-generator gcd is 8, all different from 40."
    },
    {
      "id": "RW-014-C3",
      "status": "CHECKED",
      "text": "Reduced cosets modulo all requested m are tabulated: for E=-228,h=0 they are the singleton E mod m; for E=-300,h=40 they are the class E mod gcd(40,m), with m/gcd(40,m) residues."
    },
    {
      "id": "RW-014-C4",
      "status": "PROVED",
      "text": "For c1 with simultaneous a1 and a2 reversal, D=(-4,2,0), E=-36, h=2; B1+B2=B0+B12, so adding full single-break chains double-counts B0 and its evaluation E0=-24, while boundary corrections add with no extra intermediate boundary."
    },
    {
      "id": "RW-014-C5",
      "status": "CHECKED",
      "text": "Subdividing broken a1 and a2 paths with arbitrary integral lifts summing to 12 and 18 preserves D=(-4,2,0), E=-36, h=2 and all reduced cosets; intermediate pathwise partial sums vary freely."
    },
    {
      "id": "RW-014-C6",
      "status": "CHECKED",
      "text": "Under two six-way subdivisions, equal second-level /6 splits fail because 2/6 and 3/6 are nonintegral; integral lifts containing nonmultiples of 6 exist and preserve the invariants."
    },
    {
      "id": "RW-014-C7",
      "status": "CHECKED",
      "text": "After deleting c7, the remaining columns generate saturated L0=ker(x+y+z). Appending the specified five columns for g=8,9,16 gives rank 3, SNF(1,1,g), saturation index g, H1=Z_g and H2=Z^9."
    },
    {
      "id": "RW-014-C8",
      "status": "CHECKED",
      "text": "No concrete H2/H1 ambiguity was exhibited; a formal 3-cell is refused."
    },
    {
      "id": "RW-014-C9",
      "status": "UNRESOLVED",
      "text": "No genuine R1/R2 counterexample distinct from certification/refusal was established; diagnostic countermodel construction remains classified ambiguously between R2 and certification."
    }
  ],
  "countermodels": [
    "Five-break sequence (2,2,2,2,-8) on axis 1 has total boundary zero but no proper nonempty zero-boundary subset, with E=-228.",
    "Five positive +8 breaks have total gcd 40, distinct from every proper subset-sum gcd (8,16,24,32) and subset-generator gcd (8), with E=-300.",
    "For the double flip of c1, B1+B2=B0+B12; summing full single-break evaluations double-counts the closed baseline E0=-24.",
    "A repeated equal sixth split cannot remain integral at the second level for values 12 and 18, but non-divisible-by-6 integral lifts preserve D,E,h and cosets.",
    "The g=8,9,16 appended-column examples separate H1=Z_g from H2=Z^9 without requiring a 3-cell."
  ],
  "operads": [
    {
      "name": "MultiBreakBoundaryOrbit",
      "scope": "Finite connected directed graphs with abelian Z-valued comparison cochains, formal faces with paired-edge boundaries, single-occurrence breaks, total boundary vector D, evaluation E, and gcd potential orbit E+hZ; includes subset-minimal zero-boundary and subset-gcd tests.",
      "evidence": "RW-014 parts 1-3: five-break constructions, double-flip additivity, and multi-edge subdivision invariance.",
      "open_obligations": "Extend to six or more breaks on mixed axes, repeated occurrences on one face, arbitrary subdivision divisors, and nonabelian composition only if a concrete failure requires it."
    }
  ],
  "antibodies": [
    {
      "name": "RepeatedEqualSixthSplit-NotIntegral",
      "scope": "Broken integer-valued edges with values 12 or 18 under two successive equal six-way subdivisions.",
      "evidence": "First equal split gives 2 and 3; second equal split would require 1/3 and 1/2, while arbitrary sum-preserving integral lifts exist and preserve D,E,h and reduced cosets.",
      "open_obligations": "Classify arbitrary divisors d, uneven repeated subdivisions, simultaneous subdivision of three or more edges, and any positivity or divisibility constraints."
    }
  ],
  "move_class": "ambiguous",
  "move_class_note": "Finite five-break and appended-column constructions count as structure construction (R2); double-flip checks, invariance tests and 3-cell refusal are certification/refusal outside R1/R2. No lift was selected and no clear third legitimate operation distinct from certification/refusal was isolated, so the round mixes R2 with certification and is ambiguous.",
  "ledger_line": "RW-014 [ambiguous]: 5-break minimal D=0,E=-228,h0; D=(40,0,0),E=-300,h40; double flip D=(-4,2,0),E=-36; repeated 6-split preserves D/E/h via integral lifts but equal second split fails; g=8,9,16 give SNF(1,1,g),H1=Z_g,H2=Z^9; 3-cell refused; no new R1/R2 counterexample.",
  "open_obligations": [
    "Extend subset-minimal zero and total-gcd avoidance classification to six or more breaks on multiple axes and repeated face occurrences.",
    "Classify repeated subdivision for arbitrary divisors, uneven subdivisions, three or more simultaneously broken edges, and any positivity/integrality constraints.",
    "Determine whether a genuine H2/H1 fusion ambiguity can occur without assuming higher cells.",
    "Resolve whether diagnostic countermodel construction is genuinely outside R1/R2 or is just R2 plus certification.",
    "State scope limits of MultiBreakBoundaryOrbit and RepeatedEqualSixthSplit-NotIntegral before higher-cell or nonabelian extensions."
  ],
  "next_prompt": "RW-015: SIX-BREAK MIXED-AXIS AND GENERAL-DIVISOR SUBDIVISION TEST. Use graph edges a_i:v0->vi, b_i:vi->v0 (i=1,2,3), edge order (a1,b1,a2,b2,a3,b3), cochain x=(12,0,18,0,30,0), closed-face map U(u,v,w)=(u,u,v,v,w,w), and faces c1=(2,-1,-1), c2=(4,-1,-3), c3=(4,-3,-1), c4=(2,1,-3), c5=(1,0,-1), c6=(1,-1,0), c7=(1,0,0), c8=(1,0,-1). A single-occurrence break reverses one face coefficient; set D_i=coeff(a_i)-coeff(b_i), E=x dot broken chain, h=gcd(D). (1) Construct six breaks on at least two axes with total D nonzero whose h differs from every proper subset-sum and subset-generator gcd; also construct a six-break subset-minimal zero-D sequence. Compute E,h,orbits and reduced cosets modulo m=2,3,4,5,6,7,8,9,10,12,14,15,18,21,25,30,36,45. (2) Simultaneously subdivide broken value-12,18,30 edges into d segments for d=2,3,4,5,7,11, and repeatedly by 3 twice; parameterize all integral lifts, test D,E,h and reduced cosets, and explicitly include non-divisible values and any positivity restriction. (3) Delete c7 and append six columns (p_j,q_j,0) with sum-gcd g=14,15,21,25 and appended relation rank at least three; compute rank, SNF, saturation index, H1, H2 and exact certificates. (4) Introduce a formal 3-cell only if a concrete H2/H1 ambiguity occurs; otherwise refuse. (5) Seek a genuine R1/R2 counterexample distinct from certification/refusal; return at most one operad and one antibody and classify the round."
}
```

### RW-015 — finite-break obstruction, integral subdivision, and appended-lattice test

Write a single-occurrence break as a signed vector contribution
\[
\alpha\in \mathbb Z^3,\qquad
\alpha\in \{\pm1,\pm2,\pm4\}\times\{0\}\times\{0\}
\ \cup\ \{\pm1,\pm3\}\times\cdots ,
\]
more precisely one coordinate is nonzero and its magnitude is in \(\{1,2,4\}\) on axis 1 and in \(\{1,3\}\) on axes 2,3. Let \(A=\sum_{j=1}^6\alpha_j\), so \(D=2A\). Reversing an \(a_i\)-occurrence contributes \(D_i=-2c\), while reversing a \(b_i\)-occurrence contributes \(D_i=+2c\); the factor \(2\) is unavoidable because the paired boundary coordinates initially have equal coefficient. Put
\[
h=\gcd(D_1,D_2,D_3)=2g,\qquad g=\gcd(A_1,A_2,A_3).
\]
For a subset \(S\), let \(A_S=\sum_{j\in S}\alpha_j\) and \(h_S=2\gcd(A_S)\).

#### 1. Six breaks with strict subset-gcd avoidance

A single-break singleton already shows that no magnitude can equal \(g\). If two total coordinates are nonzero, each nonzero coordinate must be a nonzero multiple of \(g\) different from \(g\); hence at least two coordinates have absolute value at least \(2g\) and \(3g\), so \(5g\le 24\). Also \(g\ne1\): if \(g=1\), all magnitude-1 terms are forbidden, and every cross-axis pair of breaks must have non-coprime magnitudes; among \(\{2,3,4\}\) this forces all terms to be even or all to equal \(3\), contradicting total gcd \(1\). The cases \(g=4,3\) are excluded by the available magnitudes:
- \(g=4\): magnitude \(4\) is forbidden, and two required components \(8\) and \(12\) would require at least \(20\) total magnitude, while six terms of magnitude at most \(3\) give at most \(18\).
- \(g=3\): magnitude \(3\) is forbidden; only axis 1 can supply \(2\) and \(4\), while axes 2,3 then supply only magnitude \(1\). A component at least \(9\) on axes 2 or 3 would require at least nine terms.
- \(g=2\): magnitude \(2\) is forbidden. Exact finite check of the remaining axis-and-sign multisets (coefficients in \(\{1,3,4\}\)) has no proper-subset-free solution. The obstruction is mod-4: every even-coordinate subset must be either nonzero modulo \(4\) or not interfere; the possible two-, three-, and four-term axis distributions all create a proper subset with coefficient gcd \(2\). Symbolic check: the four-band allocations \(2+4\) and \(3+3\) fail by the parity/mod-4 and mod-6 residue conditions, and \(1+5\) has total congruent to \(2\pmod4\) with a proper even subset congruent to \(2\pmod4\).

Thus no six-break sequence with nonzero \(D\) has \(h\) different from every proper subset-sum gcd. Consequently the stronger requirement also fails against every subset-generator gcd. This is an obstruction, not a hidden construction.

A representative six-break sequence that breaks all three \(a_i\)-edges, using the faces in the order \(c_1,c_2,c_3,c_6,c_3,c_4\) and the axis choices \(u,u,v,v,w,w\) (all reversed on \(a\)-side occurrences), is:
\[
\begin{array}{c|c|c}
\text{face}&\text{axis}&\text{coefficient}\\ \hline
c_1&u&2\\
c_2&u&4\\
c_3&v&-3\\
c_6&v&-1\\
c_3&w&-1\\
c_4&w&-3
\end{array}
\]
Its total coefficient vector is \(A=(-6,4,4)\), so \(D=(-12,8,8)\), and \(h=\gcd(12,8,8)=4\). Its base face evaluation is
\[
E_0=x\cdot\sum_j c_j
=(-24-60-36-6-36-48)=-210.
\]
The six a-side reversals contribute
\[
2\cdot(2\cdot12+4\cdot12+(-3)\cdot18+(-1)\cdot18+(-1)\cdot30+(-3)\cdot30)
=240
\]
(counting signs as \(-2cX\)), so \(E=-210+240=30\). It fails the strict condition: the singleton \(c_1\) has \(D=(-4,0,0)\), whose gcd is \(4=h\).

The orbit generated by varying which occurrence/side of the broken edges is reversed is
\[
\mathcal O=E_0+4\mathbb Z=-210+4\mathbb Z.
\]
The modulus-\(m\) reduced orbit is determined by \(E_0\bmod\gcd(4,m)\). For the requested moduli:
- \(m\in\{3,5,7,9,15,21,25,45\}\): \(\gcd(4,m)=1\), so it is the single class \(0\);
- \(m\in\{2,6,10,14,18,30\}\): \(\gcd=2\), and \(E=30\equiv0\pmod2\);
- \(m\in\{4,8,12,36\}\): \(\gcd=4\), and \(E=30\equiv2\pmod4\).

For the second requested construction, a six-break **subset-minimal** zero-\(D\) sequence does not exist. Indeed, if total vector \(D=0\), each axis sum is zero; if more than one axis is used, all breaks on one axis form a proper zero subset. Thus all six breaks must lie on one axis. On the \(v\)- or \(w\)-axis the available magnitudes are only \(1,3\), and on the \(u\)-axis only \(1,2,4\). Exact comparison of the six signed magnitudes summing to zero shows that every such multiset contains a proper zero-sum submultiset; the cases are equivalent to equal subset sums between positive and negative parts. Examples such as \(4+4-2-2-4-4=0\) are not minimal.

#### 2. General divisor subdivision and selected lift

The segment-localized reversal is not invariant: if the value-\(X_i\) edge is replaced by a path and the reversed segment has value \(s_{i,k}\), then its contribution is \(D_i s_{i,k}\), not \(D_i X_i\). The exact split therefore matters. The least sufficient lift is:

**SELECTED-LIFT — WholePathCycleFunctionalSubdivision.**  
Subdivide a broken edge by an oriented path while preserving the cochain sum \(\sum_k s_{i,k}=X_i\). The canonical broken boundary occurrence is the entire path; its contribution is evaluated by the path sum. This retains the original \(D,h,E\) and the reduced orbit, while the segment-localized value is retained only as a diagnostic.

Let \(d\) be the common subdivision number. Parametrize all integral lifts on the broken edge \(X_i\) (\(X_1=12,X_2=18,X_3=30\)) by
\[
s_{i,d}=X_i-\sum_{k=1}^{d-1}s_{i,k},\qquad s_{i,1},\ldots,s_{i,d-1}\in\mathbb Z,
\]
or, for positive lifts, by
\[
s_{i,k}=1+t_{i,k},\qquad t_{i,k}\ge0,\qquad \sum_{k=1}^{d}t_{i,k}=X_i-d.
\]
For nonnegative lifts, omit the \(+1\) and require \(\sum t_{i,k}=X_i\). All requested \(d=2,3,4,5,7,11\) and the total \(9\) segments of two successive 3-splits have positive solutions because \(d\le11<12\). Under unrestricted integral lifts the segment-localized values can vary over all integers; under positivity they are restricted to \(s_{i,k}\ge1\).

A uniform equal split \(s_{i,k}=X_i/d\) exists for all three broken edges only when \(d\mid\gcd(12,18,30)=6\), so here only \(d=2,3\). For \(d=4,5,7,11\), some value is not divisible by \(d\); \(d=4\) divides \(12\), \(d=5\) divides \(30\), and \(d=7,11\) divides none of the three in general. Two equal 3-splits would give total \(9\) segments; after the first split values \(4,6,10\), the second equal split fails because \(4/3\) and \(10/3\) are not integers. Integral non-integer-valued splits exist, e.g. \(12=1+1+4+6\) etc., with the above parameterization.

For the canonical whole-path lift, \(D=(-12,8,8)\), \(h=4\), and \(E=30\) are invariant under every \(d\) and every integral lift. For a segment-localized diagnostic,
\[
E_{\rm loc}=E_0+\sum_{i=1}^3D_i s_i
=-210-12s_1+8s_2+8s_3.
\]
Hence \(E_{\rm loc}\equiv E_0\pmod4\) for every admissible split, so the reduced orbit remains invariant even though raw \(E_{\rm loc}\bmod m\) changes. For equal \(d=2\) and \(d=3\), respectively,
\[
E_{\rm loc}(d=2)=-210+(-12)(6)+8(9)+8(15)=-90,
\]
\[
E_{\rm loc}(d=3)=-210+(-12)(4)+8(6)+8(10)=-130.
\]
Thus equal-split normalization does not produce a canonical value; the full-path value is \(30\) in every case.

#### 3. Deleting \(c_7\) and appending six columns

After deleting \(c_7\), the seven remaining columns are
\[
c_1,c_2,c_3,c_4,c_5,c_6,c_8.
\]
They lie in the rank-2 saturated plane \(u+v+w=0\) and are generated by the primitive basis
\[
c_5=(1,0,-1),\qquad c_6=(1,-1,0).
\]
Indeed,
\[
c_1=c_5+c_6,\quad c_2=3c_5+c_6,\quad c_3=c_5+3c_6,\quad
c_4=3c_5-c_6,\quad c_8=c_5.
\]
For \(g\in\{14,15,21,25\}\), append the six vectors
\[
(g,0,0),\ (0,g,0),\ (g,g,0),\ (g,2g,0),\ (2g,g,0),\ (3g,0,0).
\]
Let \(p_j,q_j\) be the first two coordinates. Their sum values are
\[
p_j+q_j=g,g,2g,3g,3g,3g,
\]
whose gcd is \(g\). The six appended vectors have rank \(2\), so their relation-space rank is \(6-2=4\ge3\), as required. The augmented matrix has 13 columns and rank \(3\). Its column lattice is
\[
L_g=\{z\in\mathbb Z^3:\ z_1+z_2+z_3\equiv0\pmod g\},
\]
so its saturation index is \(g\), and the Smith normal form is
\[
(1,1,g).
\]
Thus
\[
H_1\cong\mathbb Z^3/L_g\cong\mathbb Z/g
\]
and
\[
H_2=\ker(\mathbb Z^{13}\to\mathbb Z^3)\cong\mathbb Z^{10}.
\]
Exact certificates include the five relations among the old columns,
\[
c_1-c_5-c_6=0,\quad c_2-3c_5-c_6=0,\quad
c_3-c_5-3c_6=0,\quad c_4-3c_5+c_6=0,\quad c_8-c_5=0,
\]
four appended relations, for example
\[
v_1+v_2-v_3=0,\quad v_1+2v_2-v_4=0,\quad
2v_1+v_2-v_5=0,\quad 3v_1-v_6=0,
\]
and the mixed relation
\[
g\,c_6-v_1+v_2=0.
\]
These ten relations are independent. The computed values are therefore:

\[
\begin{array}{c|c|c|c|c}
g&\text{rank}&\operatorname{SNF}&\text{sat.\ index}&H_1\\ \hline
14&3&(1,1,14)&14&\mathbb Z_{14}\\
15&3&(1,1,15)&15&\mathbb Z_{15}\\
21&3&(1,1,21)&21&\mathbb Z_{21}\\
25&3&(1,1,25)&25&\mathbb Z_{25}
\end{array}
\]
with \(H_2=\mathbb Z^{10}\) in every case.

#### 4. Formal 3-cells

No concrete H2/H1 fusion ambiguity occurs here. The kernel generators are free \(H_2\) relations, while the quotient obstruction is the finite cyclic group \(\mathbb Z/g\). No relation identifies an \(H_2\) generator with a quotient class. Accordingly, no formal 3-cell is adjoined.

#### 5. R1/R2 classification and reusable scope

The finite-break obstruction and the appended-lattice SNF are direct tests inside the existing structure; the subdivision convention is an explicit structural lift selected because the segment-localized value is not invariant. No new progress operation beyond R1/R2 is isolated; certification and refusal remain outside that distinction. This does not prove that R1/R2 are universal; it only records absence of a counterexample in this round.

The reusable operad is the integral subdivision lift, with the recorded antibody that segment-localized reversal is not canonical under subdivision.

```json
{
  "round": "RW-015",
  "selected_lift": {
    "name": "WholePathCycleFunctionalSubdivision",
    "obstruction": "Under subdivision, a segment-localized reversal produces E0+sum_i D_i s_i, which depends on the chosen segment and split; no split-invariant E is available without a convention.",
    "structure": "Replace each broken edge by an oriented path and lift the additive cochain by preserving the sum X_i. Treat the whole broken path as the canonical boundary occurrence; retain segment-localized evaluation only as a diagnostic.",
    "retained": [
      "D",
      "h",
      "full-path E",
      "reduced orbit modulo gcd(h,m)",
      "positivity feasibility of integral lifts"
    ],
    "obligation": "Verify that full-path evaluation agrees with the original unsplit broken chain under iterated subdivision and that segment-localized diagnostics are never substituted for the canonical value.",
    "cost": "Adds an explicit path decomposition and a reversal convention for broken boundary occurrences; no change to the engine or historical records.",
    "assumptions": [
      "Additive integer cochain comparisons",
      "Sum-preserving edge subdivision",
      "The whole broken path is the canonical broken occurrence",
      "Segment-localized values are diagnostic only"
    ]
  },
  "alternative_lifts": [
    {
      "name": "EqualSegmentNormalization",
      "why_not_selected": "X_i/d is not integral for most requested divisors; it fails uniformly for d=4,5,7,11 and for a second equal 3-split, and it imposes a positivity restriction not required by the data."
    },
    {
      "name": "SegmentLocalizedReversal",
      "why_not_selected": "E depends on the chosen segment and split, so it is not invariant under subdivision; it is retained only as an explicit local diagnostic."
    }
  ],
  "new_terms": [
    "whole-path subdivision lift",
    "segment-localized reversal diagnostic",
    "subset-sum gcd obstruction",
    "strict six-break avoidance"
  ],
  "claims": [
    {
      "id": "C1",
      "status": "PROVED",
      "text": "Every single-occurrence break contributes a vector of the form 2*alpha, where alpha has nonzero magnitude in {1,2,4} on axis 1 and in {1,3} on axes 2,3."
    },
    {
      "id": "C2",
      "status": "CHECKED",
      "text": "No six-break nonzero-D sequence exists with h different from every proper subset-sum gcd (and hence from every subset-generator gcd)."
    },
    {
      "id": "C3",
      "status": "CHECKED",
      "text": "No six-break subset-minimal zero-D sequence exists for the allowed coefficient magnitudes."
    },
    {
      "id": "C4",
      "status": "CHECKED",
      "text": "The representative breaks c1,u; c2,u; c3,v; c6,v; c3,w; c4,w give D=(-12,8,8), h=4, E0=-210, E=30, and orbit -210+4Z."
    },
    {
      "id": "C5",
      "status": "PROVED",
      "text": "The whole-path subdivision lift preserves D, h, E and the reduced orbit for every integral split; a segment-localized evaluation has the form E0+sum D_i s_i and remains congruent to E0 modulo 4."
    },
    {
      "id": "C6",
      "status": "CHECKED",
      "text": "After deleting c7 and appending six columns for g=14,15,21,25, the augmented matrix has rank 3, SNF (1,1,g), saturation index g, H1=Z_g, and H2=Z^10."
    },
    {
      "id": "C7",
      "status": "PROVED",
      "text": "No formal 3-cell is required by the augmented data because no H2/H1 fusion ambiguity is present."
    }
  ],
  "countermodels": [
    "The six-break candidate D=(-12,8,8), h=4 has a singleton c1 with D=(-4,0,0), so its subset gcd already equals 4; it is a counterexample to the existence of a strict construction only under the additional checks that establish no other candidate exists.",
    "All six-break zero-sum multisets in the allowed magnitudes contain a proper zero-sum submultiset; examples include paired equal positive/negative terms."
  ],
  "operads": [
    {
      "name": "IntegralSubdivisionLift",
      "scope": "Finite additive integer cochains on broken edges with sum-preserving subdivision and a distinguished whole-path broken occurrence.",
      "evidence": "Preserves D, h and E across all integral splits d=2,3,4,5,7,11 and repeated 3-splits; separates segment-localized diagnostic values.",
      "open_obligations": "Extend to uneven subdivisions, non-additive cochain values, and multiple simultaneously broken occurrences on the same subdivided path."
    }
  ],
  "antibodies": [
    {
      "name": "SegmentLocalizedReversal-Is-Not-WholePath-Evaluation",
      "scope": "Broken edges or paths subdivided into integral segments where a reversal may occur on one segment.",
      "evidence": "Equal d=2 and d=3 give E_local=-90 and -130 while the full-path evaluation is 30; all remain congruent modulo 4 but differ as raw integers.",
      "open_obligations": "Determine whether positivity bounds ever restrict the full residue orbit modulo m beyond the quotient by gcd(h,m)."
    }
  ],
  "move_class": "ambiguous",
  "move_class_note": "The round combines a finite obstruction/certification result (outside any clean R1-only story), an explicit structure-construction lift for subdivision, and an appended-lattice SNF test. No new operation beyond R1/R2 is isolated, and certification/refusal remains outside the distinction.",
  "ledger_line": "RW-015 [ambiguous]: six-break strict h-avoidance and subset-minimal zero-D impossible; D=(-12,8,8),E=30,h=4 orbit; whole-path subdivision invariant; SNF(1,1,g),H1=Z_g,H2=Z^10 for g=14,15,21,25.",
  "open_obligations": [
    "Determine whether relaxing the six-break single-occurrence limit to seven or more breaks or adding a fourth coefficient magnitude permits strict subset-gcd avoidance.",
    "Determine whether a non-uniform positive subdivision count can ever narrow the reduced orbit beyond gcd(h,m).",
    "Test multiple broken occurrences on one subdivided path while retaining a canonical whole-path reversal convention.",
    "State scope limits of the IntegralSubdivisionLift operad before applying it to nonabelian or higher-cell data."
  ],
  "next_prompt": "RW-016: SEVEN-BREAK AND EXTRA-AXIS ESCAPE TEST. Reuse the same graph and faces c1..c8, with edge order (a1,b1,a2,b2,a3,b3), x=(12,0,18,0,30,0), and D_i=coeff(a_i)-coeff(b_i). (1) Test whether seven single-occurrence breaks can satisfy the strict condition that h=gcd(D) differs from every proper subset-sum and subset-generator gcd while using at least two axes; include both signs and all three axes. (2) Test repeating the same axis coefficient on two edges of one face versus allowing a seventh break, and record whether any solution is just the old six-break obstruction plus a canceling pair. (3) For any strict seven-break solution, record E, h, orbit, and reduced cosets modulo m=2,3,4,5,6,7,8,9,10,12,14,15,18,21,25,30,36,45. (4) Test repeated subdivision by 3 three times and by divisors 6,8,9,10,12,15,18 while keeping only strictly positive integer lifts where feasible; state exact failures. (5) Keep the appended six-column construction with g=14,15,21,25 but add one column with sum-coordinate prime to g to test whether a single extra column changes SNF and H1; do not add a 3-cell unless a concrete H2/H1 fusion appears. (6) Search for a genuine R1/R2 counterexample distinct from certification/refusal; return at most one operad and one antibody."
}
```

### RW-016: exact finite calculations

Let the split-loop cochain values be \(v=(12,18,30)\), with \(x(a_i)=v_i\) and \(x(b_i)=0\). Before a break, a face occurrence on axis \(i\) has paired coefficients \((m,m)\) on \((a_i,b_i)\). Reversing one occurrence gives:

- flip \(a_i\): \(D_i=-2m\), and \(\Delta E=-2m\,v_i=D_i v_i\);
- flip \(b_i\): \(D_i=+2m\), and \(\Delta E=0\).

Thus single-occurrence break generators are even and have magnitudes \(2|m|\). In the recorded \(c_1,\ldots,c_8\) occurrence range, \(|m|\le 4\), so the available generator magnitudes are \(2,4,6,8\). For several breaks, \(D\) is the signed sum by axis.

#### 1. Strict seven-break avoidance

Write \(h=\gcd(D_1,D_2,D_3)\), with nonzero coordinates understood, and require that \(h\) differ from:

1. the coordinate gcd of every proper restricted subset-sum;
2. the gcd of every proper subset of the individual break magnitudes.

The strict two-axis class is attained. Take seven generators
\[
(8,8,8,6\mid -8,-6,-6\mid 0),
\]
whose axis sums are
\[
D=(30,-20,0),\qquad h=10.
\]
It uses two axes and both signs. Checking subsets:

- Axis 1 partial sums from \(8,8,8,6\) are \(0,6,8,14,16,22,24,30\); only the full sum \(30\) is divisible by \(10\).
- Axis 2 magnitudes \(8,6,6\) have partial sums \(0,6,8,12,14,20\); only the full magnitude \(20\) is divisible by \(10\).
- No nonempty proper subset therefore has all nonzero coordinates divisible by \(10\).
- Any subset-generator gcd made from \(8\)'s and \(6\)'s is \(2,6,\) or \(8\), never \(10\).
- Coordinate-axis subsets alone have gcd \(30\) or \(20\), not \(10\).

Hence this class is strictly avoiding. The required all-three-axis nonzero variant does not exist with seven breaks under the recorded \(|m|\le4\) bound: if all three coordinates are nonzero multiples of \(h\), strict avoidance of a one-axis subset forces every coordinate magnitude to be at least \(2h\); hence \(7\cdot8=56\ge\sum_j2|m_j|\ge 2|D_1|+2|D_2|+2|D_3|\ge 6h\), giving \(h\le9\), already excluded by the parity/modular cases below. A zero third coordinate coming from a canceling pair is excluded because deleting that pair is a proper subset with the same gcd.

The remaining even \(h\) cases give the obstruction classification:

- \(h=2\): generator \(2\) is forbidden. To obtain a coordinate congruent to \(2\pmod4\) one needs a \(6\); mixing a \(6\) with a \(4\) or \(8\) gives a proper pair with generator gcd \(2\).
- \(h=4\): generator \(4\) is forbidden. Only \(2,6,8\) remain. Every contribution of \(2\) or \(6\) is \(2\pmod4\), so each axis must receive an even number of them. With seven total terms there must be an odd number of \(8\)'s. Removing the fixed \(8\)-contributions shows that any axis with a \(2\)-or-\(6\) pair must have sum \(0\) or \(\pm8\), since \(\pm4\) itself is a forbidden subset-sum; a zero sum gives a removable canceling pair. Case-counting \(7=6+1,\ 4+3,\ 2+5\) then either produces an unevidenced \(8\), a \(12\)-coordinate combinable with a proper \(8\) to yield gcd \(4\), or makes every coordinate divisible by \(8\).
- \(h=6\): generator \(6\) is forbidden. Each of \(2,4,8\) is \(\pm2\pmod6\); an axis sum divisible by \(6\) requires a multiple of three terms on that axis, impossible for a total of seven across axes.
- \(h=8\): generator \(8\) is forbidden. Modulo \(8\), a single contribution is nonzero; a two-term axis sum divisible by \(8\) is \(0\) (removable pair) or \(\pm8\) (forbidden singleton-axis subset). Partitions of seven into positive axis counts contain either a \(1\) or a \(2\), so no admissible arrangement exists.
- \(h=10\): besides the two-axis class above, a three-nonzero-coordinate realization is impossible by the \(56<6h\) bound. A proper coordinate equal to \(30\) together with one equal to \(20\) is exactly the exhibited solution and has no proper \(10\)-divisible subset.
- \(h=12,14\): strict avoidance forces at least two coordinates of magnitude at least \(2h\), requiring at least \(48\) or \(56\); for \(h=14\) equality would force all seven generators to have magnitude \(8\), whose axis sums are multiples of \(8\), not \(14\).
- \(h\ge16\) is impossible since at least two nonzero coordinates of size at least \(2h\) would exceed the total generator budget \(56\).

Thus a strict seven-break escape exists only in the two-axis \(h=10\) class described above; there is no strict all-three-axis seven-break class with nonzero axis sums.

The exact integer \(E\) of a realization depends on which of the recorded \(c_1,\ldots,c_8\) occurrences carry the multiset \(4,4,4,3\mid4,3,3\), on their signs, and on whether the \(a\)- or \(b\)-occurrence is flipped. From the compact ledger those incidence details are not reconstructible, so the exact \(E\) is left UNRESOLVED. Nevertheless every possible \(E\) here is a multiple of \(2\) (indeed of \(6\)). With the whole-path break orbit convention \(E+2\mathbb Z\), the reduced orbit modulo \(m\) depends only on parity:

- for even \(m\) in \(\{2,4,6,8,10,12,14,18,30,36\}\), the reduced coset consists of the even residues and has size \(m/2\);
- for odd \(m\) in \(\{3,5,7,9,15,21,25,45\}\), reduction by \(2\) is invertible, so the reduced coset is all of \(\mathbb Z_m\), of size \(m\).

#### 2. Repeated axis occurrence versus a seventh break

Flipping both \((a_i,b_i)\) occurrences of one face, both having coefficient \(m\), changes
\[
(m,m)\longrightarrow(-m,-m),
\]
so its contribution to \(D\) is \((-2m)+(+2m)=0\), while \(\Delta E=-2m v_i\). Deleting this two-edge operation leaves the same total \(D\), and therefore the same \(h\). It can never create strict gcd avoidance: the reduced record is a proper subset-sum with equal gcd. Such an operation is the old configuration plus a canceling pair and an \(E\)-shift, not a seventh escape.

#### 3. Subdivision tests

For whole-path positive integer lifts, an original path value \(w\) split into \(k\) strictly positive integer segments is feasible exactly when \(w\ge k\).

- For single subdivision by the listed counts, using the smallest loop value \(12\): \(k=6,8,9,10,12\) are feasible; \(k=15,18\) fail because \(12<k\). The loops of values \(18,30\) remain feasible for all listed counts except that the simultaneous three-loop lift already fails at \(15,18\) due to the first loop.
- Repeated subdivision by \(3\) three times gives segment counts \(3,9,27\). Counts \(3\) and \(9\) are feasible for all three loops (e.g. for \(12\), balanced positive lifts can be refined so every final segment is positive); count \(27\) fails for loop totals \(12\) and \(18\), while \(30\) alone could support \(27\).
- If equal subdivision rather than arbitrary positive composition is required, feasibility requires \(k\mid\gcd(12,18,30)=6\). Then among the listed single factors only \(6\) succeeds; \(8,9,10,12,15,18\) fail, and repeated \(3,9\) succeeds only at \(3\), while \(9,27\) fail because \(9\nmid12,18,30\).

#### 4. Appended-column torsion test

The recorded six-column construction with Smith invariants \((1,1,g)\) has cyclic cokernel detected by the coordinate-sum map. Adding a column \(z\) whose coordinate sum \(S=\sum z_i\) is coprime to \(g\) makes the augmented image equal to all of \(\mathbb Z^3\): for every \(x\), choose \(n\) with \(nS\equiv\sum x_i\pmod g\), and then \(x-nz\) has zero sum modulo \(g\) and lies in the original lattice. Therefore for each \(g\in\{14,15,21,25\}\),

\[
\operatorname{SNF}_{\rm aug}=(1,1,1),\qquad H_1=0,
\]
whereas before adding the column \(H_1=\mathbb Z_g\). The rational rank stays \(3\), so the number of appended columns increases by one and the kernel rank \(H_2\) increases by exactly one. No formal 3-cell is needed; no \(H_2/H_1\) fusion appears.

#### 5. R1/R2 and scope

The strict seven-break construction is an existence/checking result for a finite record; the impossibility cases, subdivision refusals, and added-column test are diagnostic. The added column is a local algebraic comparison operation but does not repair any witnessed obstruction. No genuine counterexample to R1/R2 distinct from certification/refusal was found in this round. Because diagnostic refusal and local comparison coexist, the round is classified ambiguous.

```json
{
  "round": "RW-016",
  "selected_lift": null,
  "alternative_lifts": [],
  "new_terms": [
    "strict seven-break gcd avoidance",
    "two-axis h=10 escape class",
    "canceling-pair reduction",
    "positive whole-path subdivision lift",
    "cyclic-sum torsion column"
  ],
  "claims": [
    {
      "id": "RW016-C1",
      "status": "PROVED",
      "text": "A single occurrence flip gives D_i=-2m and E-shift D_i*v_i for an a-edge flip, or D_i=+2m and zero E-shift for a b-edge flip; available break magnitudes in the recorded |m|<=4 range are 2,4,6,8."
    },
    {
      "id": "RW016-C2",
      "status": "CHECKED",
      "text": "Seven single-occurrence breaks attain strict gcd avoidance in the two-axis class D=(30,-20,0), generated by magnitudes (8,8,8,6 | -8,-6,-6 | 0), with h=10; both signs are used and no proper subset-sum or subset-generator gcd equals 10."
    },
    {
      "id": "RW016-C3",
      "status": "CHECKED",
      "text": "No strict seven-break class with three nonzero coordinate sums exists under the recorded magnitude bound; a canceling pair is removable and therefore cannot satisfy strictness."
    },
    {
      "id": "RW016-C4",
      "status": "PROVED",
      "text": "Flipping both paired occurrences (a_i,b_i) of one face contributes zero to D and -2m*v_i to E, so deleting it leaves h unchanged."
    },
    {
      "id": "RW016-C5",
      "status": "UNRESOLVED",
      "text": "The exact integer E for the strict h=10 class depends on the recorded c1..c8 incidence and sign realization, which are not recoverable from the compact ledger; E is known only to be even, in fact a multiple of 6."
    },
    {
      "id": "RW016-C6",
      "status": "CHECKED",
      "text": "For the orbit E+2Z with even E, reduction modulo even m gives the even-residue coset of size m/2, while reduction modulo odd m gives all of Z_m."
    },
    {
      "id": "RW016-C7",
      "status": "CHECKED",
      "text": "Positive integer whole-path subdivision is feasible for listed counts 6,8,9,10,12 and fails at 15,18 due to the value-12 loop; repeated tripling reaches 3 and 9 but fails at 27 for loops 12 and 18."
    },
    {
      "id": "RW016-C8",
      "status": "CHECKED",
      "text": "If equal subdivision is imposed, only factors dividing gcd(12,18,30)=6 work; among the listed counts only 6 succeeds."
    },
    {
      "id": "RW016-C9",
      "status": "PROVED",
      "text": "Adding a column whose coordinate sum is coprime to g to an image lattice with SNF(1,1,g) and cyclic sum-detected cokernel produces SNF(1,1,1), trivial H1, and increases H2 kernel rank by one, for g=14,15,21,25."
    },
    {
      "id": "RW016-C10",
      "status": "CHECKED",
      "text": "Within this round no genuine R1/R2 counterexample distinct from certification/refusal was found."
    }
  ],
  "countermodels": [
    "A double flip on the paired edges of one face has D-contribution zero; deleting it preserves h, so it is a countermodel to any claim that a same-face repeated coefficient gives a strict seventh-break escape.",
    "A two-axis h=10 strict class shows that seven breaks do escape the six-break obstruction, but a three-axis nonzero-coordinate strict realization is excluded by the magnitude and modular bounds."
  ],
  "operads": [
    {
      "name": "SevenBreakStrictGcdAvoidance",
      "scope": "Finite six-edge split rank-3 bouquet records with single-occurrence break magnitudes in {2,4,6,8}, coordinate-sum defects D, and comparison of full gcd against proper restricted subset sums and generator gcds.",
      "evidence": "RW-016 exhaustive case classification: strict two-axis class D=(30,-20,0), h=10; no strict all-three-nonzero-axis class; h=2,4,6,8 and h>=12 obstructions exhibited.",
      "open_obligations": "Map the magnitude multiset to explicit c1..c8 occurrences and compute exact E; extend the classification to larger coefficients, more axes, and repeated occurrences."
    }
  ],
  "antibodies": [
    {
      "name": "CancelPair-Retains-Proper-GCD",
      "scope": "Records where two breaks reverse both paired edge occurrences of the same face and axis.",
      "evidence": "Their net D-contribution is zero, so deleting both gives a proper subset with the same gcd h; they can alter E or the face orientation but cannot establish strict gcd avoidance.",
      "open_obligations": "Check whether cancellation pairs can affect higher-cell relations or H2 multiplicities without altering H1/gcd invariants."
    }
  ],
  "move_class": "ambiguous",
  "move_class_note": "Existence checking, obstruction classification, subdivision refusal, and an algebraic torsion-column test are mixed; none is a single unambiguous R1 removal or R2 construction, and no distinct R1/R2 counterexample was found.",
  "ledger_line": "RW-016 [ambiguous]: seven-break strict two-axis escape D=(30,-20,0), h=10; no three-axis nonzero escape; cancel pairs fail; positive lifts k<=12, triple3 fails at27; extra coprime-sum column kills Z_g; E exact unresolved.",
  "open_obligations": [
    "Resolve the exact E value of the h=10 strict class against the explicit c1..c8 incidence and signs.",
    "Extend strict seven-break avoidance beyond magnitude 8, beyond three axes, and with repeated occurrences that are not mere canceling pairs.",
    "Determine whether any future record produces an H2/H1 fusion requiring a formal 3-cell.",
    "Resolve generally whether diagnostic refusals remain outside R1/R2 while counting as legitimate progress.",
    "Test whether unequal or weighted subdivision can narrow the reduced orbit beyond parity/coset calculations."
  ],
  "next_prompt": "RW-017: RESOLVE THE h=10 REALIZATION AND TEST HIGHER ESTATE. (1) Using the explicit recorded boundaries c1..c8, list every realization of seven single-occurrence breaks with multiset (8,8,8,6 | -8,-6,-6 | 0), including face index, axis, face coefficient sign, and a-versus-b occurrence; compute exact E=sum x(e) and verify the orbit E+2Z. (2) If no realization exists, revise the strict seven-break conclusion and search multisets obtainable from c1..c8 for the least cardinality strict class. (3) Test eight breaks for a strict class with all three D-coordinates nonzero, keeping |m| bounded by recorded face coefficients, and separate genuine three-axis classes from those containing removable canceling pairs. (4) Repeat whole-path subdivision tests for nonuniform positive lifts and determine whether any weighted lift changes the reduced orbit beyond gcd(2,m). (5) For the augmented six-column lattice with SNF(1,1,g), classify all added-column residue vectors by gcd of their coordinate sum with g, including cases where the extra column does not kill torsion. (6) Continue searching for a genuine R1/R2 counterexample distinct from certification/refusal; do not add a 3-cell unless an H2/H1 fusion is concretely witnessed. Return at most one operad and one antibody."
}
```

## RW-017 — Resolution attempt

### 1. The seven-break \(h=10\) class

The supplied compact ledger does not include the explicit incidence/x-value table for \(c_1,\ldots,c_8\). Therefore a numeric enumeration of face indices and a numeric value of \(E=\sum x(e)\) cannot be certified from the present record. It must not be invented.

What can be fixed without that table is the allocation of the multiset
\[
\{8,8,8,6,-8,-6,-6\}
\]
to the displayed vector \(D=(30,-20,0)\).

The total of all positive entries is
\[
8+8+8+6=30.
\]
Including any negative entry in the first coordinate makes a sum of \(30\) impossible, since \(30\) is already the maximum obtainable from the available positive entries. Likewise, leaving out any positive entry cannot be repaired by negative entries. Hence the first coordinate must receive all four positive entries. The remaining three entries necessarily give
\[
-8-6-6=-20
\]
in the second coordinate. No entry remains for the third coordinate. Thus, apart from permutation of identical copies and a conventional choice of axis names,
\[
D=(30,-20,0)
\quad\Longrightarrow\quad
\begin{cases}
\text{axis 1: }8,8,8,6,\\
\text{axis 2: }-8,-6,-6,\\
\text{axis 3: empty}.
\end{cases}
\]
There is no mixed-sign or three-axis realization of this multiset for that \(D\).

Consequently, every concrete realization must consist of seven distinct face occurrences among \(c_1,\ldots,c_8\) carrying coefficient signs and magnitudes
\[
(+8,+8,+8,+6,-8,-6,-6),
\]
with each positive occurrence assigned to axis 1 and each negative occurrence to axis 2. Each selected face index also carries an occurrence choice \(a\) or \(b\). If \(e(i,o)\) denotes that recorded occurrence and \(x(e(i,o))\) its recorded comparison value, then
\[
E=\sum_{\text{seven selected occurrences}}x(e(i,o)).
\]
The corresponding formal orbit is
\[
E+2\mathbb Z.
\]
Modulo a modulus \(m\), this orbit reduces according to
\[
\gcd(2,m)=
\begin{cases}
2,&m\ \text{even},\\
1,&m\ \text{odd}.
\end{cases}
\]
Exact face-index choices and the numerical value of \(E\) remain **UNRESOLVED** until the explicit \(c_1,\ldots,c_8\), their \(a/b\) occurrences, and the \(x\)-values are supplied compactly. If the recorded incidence lacks the required four magnitude-\(8\) and three magnitude-\(6\) signed occurrences, then no seven-break realization exists and the conditional search in item (2) becomes mandatory; that availability question cannot be settled here.

### 2. Eight breaks with all three coordinates nonzero

A strict class is taken here to mean \(h=\gcd(|D_1|,|D_2|,|D_3|)>1\) and no proper nonempty subset has gcd equal to \(h\); removable same-axis cancellation pairs are excluded.

Assume, as indicated by the recorded magnitude \(8\), that every single-break coefficient satisfies \(|m_i|\le 8\). Suppose eight breaks produce three nonzero coordinates with
\[
D=h(a,b,c),\qquad a,b,c>0,\qquad \gcd(a,b,c)=1.
\]
Taking all breaks belonging to a single coordinate is a proper subset whenever that coordinate is nonzero. Avoiding gcd \(h\) forces \(a,b,c>1\). Taking the breaks from any pair of coordinates forces
\[
\gcd(a,b)>1,\qquad \gcd(a,c)>1,\qquad \gcd(b,c)>1.
\]
Thus \(a,b,c\) are three integers \(>1\), pairwise non-coprime, but with overall gcd \(1\). Each prime can divide at most two of them, so the smallest possible pattern comes from three distinct primes and their pairwise products:
\[
(a,b,c)=\{6,10,15\}
\]
up to order, giving \(a+b+c\ge 31\). Since \(h>1\),
\[
|D_1|+|D_2|+|D_3|\ge 2\cdot 31=62,
\]
which is compatible with eight coefficients of size at most \(8\). However, the smallest coordinate totals are
\[
2(6,10,15)=(12,20,30)
\]
in some order. To form coordinate sums of sizes \(12,20,30\) with terms of magnitude at most \(8\) requires at least
\[
\left\lceil\frac{12}{8}\right\rceil+
\left\lceil\frac{20}{8}\right\rceil+
\left\lceil\frac{30}{8}\right\rceil
=2+3+4=9
\]
break terms, even before accounting for same-axis cancellation. Eight breaks cannot suffice. Any larger triple \(\{a,b,c\}\) only increases the requirement.

Therefore:

> **Conditional theorem.** With at most eight breaks, \(|m_i|\le8\), \(h>1\), and strict subset-gcd avoidance, no class with all three \(D\)-coordinates nonzero exists.

The result excludes genuine strict three-axis escapes. Admissible-looking three-axis assignments must therefore either have \(h=1\), fail subset-gcd avoidance, or contain a removable same-axis cancellation pair. The case \(h=1\) is not an escape from primitive torsion and is left explicitly outside the theorem. If the actual recorded coefficient bound exceeds \(8\), the numerical applicability of the theorem must be recomputed.

### 3. Nonuniform whole-path subdivision

Under whole-path subdivision with positive integral edge lifts and preservation of the path functional
\[
\sum_{\text{subedges}}x(\text{subedge})=x(\text{whole path}),
\]
the evaluation \(E\) of a selected family of breaks is unchanged. Redistribution of an integer correction among subedges remains an integer correction; it does not replace the additive subgroup \(2\mathbb Z\) by \(2W\mathbb Z\). Hence the reduced orbit modulo \(m\) remains determined by
\[
\gcd(2,m),
\]
independently of unequal positive lift counts.

The edgewise division-by-\(6\) construction remains a genuine counterexample only to coordinatewise normalization, not to the whole-path rule. Nonintegral subedge potentials or lift counts that divide coefficients are outside the present scope.

### 4. Added columns to a six-column lattice

Let \(L\subset \mathbb Z^3\) be the six-column lattice with Smith form \(\operatorname{diag}(1,1,g)\) and suppose the induced residue functional is the recorded coordinate sum
\[
s(v)=v_1+v_2+v_3\pmod g.
\]
Adding one column \(v\in\mathbb Z^3\) forms \(L'=L+\mathbb Zv\). Then
\[
\mathbb Z^3/(L+\mathbb Zv)\cong \mathbb Z_g/\langle s(v)\rangle.
\]
Writing
\[
d=\gcd(s(v),g),
\]
we obtain
\[
\mathbb Z^3/(L+\mathbb Zv)\cong \mathbb Z_d.
\]
The classes are therefore:

- \(d=1\): the added column generates the whole cyclic quotient and kills the torsion;
- \(1<d<g\): torsion survives as \(\mathbb Z_d\); the added element has order \(g/d\) in the old quotient;
- \(d=g\), i.e. \(s(v)\equiv0\pmod g\): the added column lies in the old lattice and does not alter \(\mathbb Z_g\);
- \(g=1\): trivial in all cases.

For several added columns \(v^{(1)},\ldots,v^{(r)}\),
\[
\mathbb Z^3/(L+\sum_j\mathbb Zv^{(j)})
\cong\mathbb Z_{\gcd(g,s(v^{(1)}),\ldots,s(v^{(r)}))}.
\]
The statement is presentation-dependent: the Smith form alone does not distinguish which residue functional is “coordinate sum.” That identification is part of the acquired structure.

### 5. R1/R2 test

The prime-pattern argument eliminates an alleged class using only existing arithmetic, which can be viewed as obstruction removal at the level of candidate classes. The lattice calculation uses existing quotient structure. However, the refusal to fabricate the missing \(c_i/x\) data is a certification/refusal operation, not cleanly R1 or R2. No genuine additional progress rule was found. The accepted operation therefore remains ambiguous between obstruction removal and certification, while certification-only moves remain outside the strict R1/R2 dichotomy.

```json
{
  "round": "RW-017",
  "selected_lift": null,
  "alternative_lifts": [],
  "new_terms": [
    "three-axis prime-pair obstruction",
    "same-axis removable cancellation",
    "weighted whole-path orbit invariance",
    "augmented-column reduction gcd"
  ],
  "claims": [
    {
      "id": "RW17-C1",
      "status": "PROVED",
      "text": "For the multiset {8,8,8,6,-8,-6,-6}, D=(30,-20,0) forces all four positive entries into one coordinate, all three negative entries into a second, and leaves the third empty."
    },
    {
      "id": "RW17-C2",
      "status": "UNRESOLVED",
      "text": "Exact face-index/occurrence enumeration and numeric E=sum x(e) for the seven-break h=10 class cannot be certified because the compact record does not contain c1..c8, their a/b occurrences, or their x-values."
    },
    {
      "id": "RW17-C3",
      "status": "PROVED",
      "text": "Conditionally on |m_i|<=8, no eight-break strict class with all three D-coordinates nonzero and h>1 exists: pairwise-noncoprime overall-coprime totals require at least (6,10,15) scaled by h, whose minimal coordinate totals (12,20,30) require at least 2+3+4=9 terms."
    },
    {
      "id": "RW17-C4",
      "status": "ASSUMED",
      "text": "The operative recorded single-break coefficient bound for item (3) is 8."
    },
    {
      "id": "RW17-C5",
      "status": "PROVED",
      "text": "Under integral sum-preserving whole-path subdivision, arbitrary positive nonuniform lift counts leave E and the reduced orbit E+2Z unchanged; modulo m the reduction is governed only by gcd(2,m)."
    },
    {
      "id": "RW17-C6",
      "status": "PROVED",
      "text": "If L has six-column Smith form (1,1,g) and residue functional s(v)=sum coordinates mod g, adding column v gives quotient Z_gcd(s(v),g); adding several columns gives Z_gcd(g,s(v1),...,s(vr))."
    },
    {
      "id": "RW17-C7",
      "status": "UNRESOLVED",
      "text": "No conclusion is possible on whether a seven-break h=10 realization exists in the actual c1..c8 incidence until those data are supplied; item (2)'s fallback is therefore not triggered."
    },
    {
      "id": "RW17-C8",
      "status": "CHECKED",
      "text": "The operations of this round yielded no genuine R1/R2 counterexample beyond previously recorded certification/refusal ambiguity."
    }
  ],
  "countermodels": [
    "For g=6 and an added column with coordinate sum divisible by 6, the torsion Z6 survives unchanged; adding a column need not kill torsion.",
    "For g=6 and an added column with coordinate sum 2, torsion reduces to Z2 rather than zero, showing partial, non-killing reduction.",
    "Coordinatewise edge subdivision divided by 6 remains a counterexample to edgewise normalization, but not to the sum-preserving whole-path invariance rule.",
    "Any eight-break three-axis assignment with h=1 or with a same-axis canceling pair lies outside the strict h>1 theorem and is not a countermodel to it."
  ],
  "operads": [
    {
      "name": "AugmentedTorsionColumnQuotient",
      "scope": "Rank-three integer lattices with recorded six-column Smith form (1,1,g), a designated cyclic residue functional s, and one or more added columns.",
      "evidence": "Exact quotient calculation Z^3/(L+sum Zv_j) = Z_gcd(g,s(v_1),...,s(v_r)).",
      "open_obligations": "General rank and noncyclic torsion; cases where the residue functional is not coordinate sum; interaction with higher cells only if an H2/H1 fusion is witnessed."
    }
  ],
  "antibodies": [
    {
      "name": "EightBreakThreeAxis-NeedsAtLeastNineTerms",
      "scope": "Strict subset-gcd-avoiding classes with eight single-occurrence breaks, h>1, all three D-coordinates nonzero, and |m_i|<=8.",
      "evidence": "Pairwise-gcd prime-pattern bound forces scaled totals at least (6,10,15), hence coordinate magnitudes (12,20,30) and at least nine bounded terms.",
      "open_obligations": "Cases with h=1, with relaxations of subset-gcd avoidance, with removable cancellations admitted, or with recorded coefficients exceeding magnitude 8."
    }
  ],
  "move_class": "ambiguous",
  "move_class_note": "The prime-pattern elimination acts like obstruction removal and the lattice calculation uses existing structure, but the missing c1..c8 refusal is certification outside a clean R1/R2 classification; no new rule was justified.",
  "ledger_line": "RW-017 [ambiguous]: h=10 partition unique abstractly; numeric E blocked by absent c1..c8; no strict 3-axis 8-break class if |m|<=8,h>1; weighted whole-path orbit unchanged; added column gives Z_gcd(sum,g); no new R1/R2.",
  "open_obligations": [
    "Supply compactly the explicit boundaries c1..c8, their face coefficient signs, a/b occurrences, and associated x-values so that the h=10 realizations and exact E can be enumerated.",
    "Determine whether the actual recorded incidence contains the required four magnitude-8 and three magnitude-6 signed occurrences; if not, run the least-cardinality fallback search.",
    "Investigate the excluded h=1 three-axis eight-break case to state precisely what fails or what trivial class exists.",
    "Recompute the eight-break three-axis obstruction if the recorded coefficient bound exceeds 8.",
    "Extend the augmented-column classification to several columns, non-coordinate residue functionals, and noncyclic torsion only when concretely needed.",
    "Continue seeking a genuine R1/R2 counterexample distinct from certification/refusal; do not introduce a 3-cell without a witnessed H2/H1 fusion."
  ],
  "next_prompt": "RW-018: BOUNDARY-TABLE RESOLUTION AND SCOPE OF THE EIGHT-BREAK OBSTRUCTION. (1) First state whether the explicit c1..c8 boundary/occurrence/x table is available in the supplied record. If it is, enumerate every seven-break realization of the multiset {8,8,8,6,-8,-6,-6} for D=(30,-20,0), listing face index, face coefficient sign, a-versus-b occurrence and axis, compute each exact E=sum x(e), and verify the corresponding E+2Z orbit modulo m. If it is not available, record the exact missing fields without inventing values and keep the item UNRESOLVED. (2) Test the excluded h=1 case for eight breaks with all three coordinates nonzero: find a strict example under |m_i|<=8 or prove why no maximal such example exists; explicitly distinguish it from h>1 torsion-reducing escapes. (3) Vary the coefficient bound M=9,10,12 and compute the minimal number of terms forced by pairwise-gcd totals; test whether eight breaks can then give a strict three-axis class without removable same-axis cancellation pairs. (4) Generalize the augmented-column result to two added columns and to a non-coordinate residue functional; verify that only the recorded functional, not the bare Smith form, determines torsion reduction. (5) Continue the R1/R2 search. Do not add a formal 3-cell unless an H2/H1 fusion is concretely witnessed. Return at most one operad and one antibody."
}
```

## RW-018: Boundary-table resolution, weak-strict examples, coefficient bounds, and augmented-column torsion

### 1. Exact availability of the \(c_1,\dots,c_8\) boundary and occurrence table

The supplied record does **not** contain the explicit \(c_1,\dots,c_8\) boundary/occurrence/x table. The compact ledger contains only the multiset \(\{8,8,8,6,-8,-6,-6\}\) and the resulting \(D=(30,-20,0)\). Consequently the requested seven-break enumeration cannot be performed without inventing data.

The missing data are exactly:

1. the oriented boundary column \(\partial c_i\in\mathbb Z^E\) for each \(i=1,\dots,8\), including face-index and edge signs;
2. which occurrence in each boundary is the \(a\)-occurrence and which is the \(b\)-occurrence;
3. the axis assignment that turns the signed values into the three coordinates of \(D\);
4. the value \(x(e)\) for each relevant edge occurrence, or the explicit displayed formula for \(x\) in terms of face coefficients;
5. the definition of the \(E\)-functional: summation over occurrences, over distinct edges, or with additional multiplicities;
6. the particular modulus \(m\) used in the \(E+2\mathbb Z\) orbit.

The multiset alone does permit the grouping
\[
8+8+8+6=30,\qquad -8-6-6=-20,\qquad 0=0,
\]
but it does not determine which face index, sign, or \(a/b\)-occurrence carries each entry. Different assignments can produce different values of \(E\) and of \(E \bmod m\). Therefore the exact \(E\), and hence its \(E+2\mathbb Z\) orbit, remain **UNRESOLVED**. The absence of the table is itself **CHECKED**.

### 2. The excluded \(h=1\) case

Use the weak-strict interpretation: entries are nonzero signed integers, grouped into three axis totals; every total is nonzero; no same-axis pair \(+m,-m\) occurs; and the totals are pairwise coprime when relevant.

Take the eight entries \(1,2,\dots,8\), distributed as
\[
\begin{aligned}
D_1&=8+7+1=16,\\
D_2&=6+5=11,\\
D_3&=4+3+2=9.
\end{aligned}
\]
Then
\[
D=(16,11,9),\qquad \gcd(16,11,9)=1,
\]
and
\[
\gcd(16,11)=\gcd(16,9)=\gcd(11,9)=1.
\]
All entries are positive, distinct, and at most \(8\); there is no removable same-axis opposite pair. This is a CHECKED \(h=1\) example. It is saturated in magnitude under the distinct-magnitude reading since it uses every value \(1,\dots,8\). Under finite bounded search, existence of this example implies that maximal elements exist; there is no separate maximality obstruction.

However, an important definitional issue remains. Under a still weaker reading, the eight entries
\[
(1,1)\mid(1,3)\mid(1,1,1,3)
\]
give
\[
D=(2,4,6),\qquad h=2,\qquad
D/h=(1,2,3),
\]
with pairwise coprime quotients, no opposite pairs, and all values at most \(8\). Thus any claimed eight-break no-go for \(h>1\) must exclude this case by a clause such as \(h>M\), by an additional incidence condition, or by a different historical strictness predicate. The compact ledger alone does not record that predicate. The distinction from the \(h=1\) example is algebraic: \(h=1\) produces no \(\mathbb Z_h\) torsion factor, whereas \(h>1\) would produce nontrivial torsion and therefore belongs to the torsion-reducing/escaping question.

### 3. Bounds \(M=9,10,12\) and forced term counts

Assume the strict condition consists of:

- \(h>M\);
- all three axis totals nonzero and multiples of \(h\);
- the coprime quotients are distinct, so the minimal positive triple is \(1,2,3\).

For a multiple \(kh\) of \(h\), the number of terms of magnitude at most \(M\) is at least
\[
\left\lceil\frac{kh}{M}\right\rceil .
\]
The minimum is attained at the first admissible \(h=M+1\), and the three-axis minimum is therefore
\[
N(M)=\left\lceil\frac{M+1}{M}\right\rceil
+\left\lceil\frac{2(M+1)}{M}\right\rceil
+\left\lceil\frac{3(M+1)}{M}\right\rceil .
\]

\[
\begin{array}{c|c|c|c|c|c}
M&h=M+1&N_1&N_2&N_3&N(M)\\ \hline
8&9&2&3&4&9\\
9&10&2&3&4&9\\
10&11&2&3&4&9\\
12&13&2&3&4&9
\end{array}
\]
The functions \(\lceil kh/M\rceil\) are nondecreasing in \(h\), so larger \(h\) cannot lower the total. Hence eight terms cannot satisfy this strict \(h>M\) three-axis condition for \(M=8,9,10,12\).

Nine-term witnesses are explicit:

- \(M=9,\ h=10\):
  \[
  (9+1),\quad(9+8+3),\quad(9+8+7+6)
  \]
  giving \(D=(10,20,30)\).
- \(M=10,\ h=11\):
  \[
  (10+1),\quad(10+9+3),\quad(10+9+8+6)
  \]
  giving \(D=(11,22,33)\).
- \(M=12,\ h=13\):
  \[
  (12+1),\quad(12+11+3),\quad(12+11+10+6)
  \]
  giving \(D=(13,26,39)\).

All are positive and therefore contain no cancellable opposite pairs. If repeated quotients are permitted, the quadruple \((1,2,2)\) gives only \(2+3+3=8\) terms at \(M=9\); thus the eight-term exclusion is strictly dependent on the coprime/distinct-quotient clause, not on the bound alone.

### 4. Added columns and residue functionals

Let \(A\) be a \(3\times n\) integer presentation matrix with
\[
UAV=\operatorname{diag}(1,1,g),
\qquad U,V\in GL_n(\mathbb Z)\text{ or }GL_3(\mathbb Z)\times GL_n(\mathbb Z),
\]
and \(g>0\). Then
\[
\operatorname{coker}(A)\cong \mathbb Z_g.
\]
Let \(u_3\) be the third row of \(U\). The induced residue functional is
\[
r(z)=u_3\cdot z\pmod g
\]
up to multiplication by a unit of \(\mathbb Z_g\). It is not generally a sum of coordinates.

Adding columns \(v_1,\dots,v_k\) gives
\[
\operatorname{coker}(A,v_1,\dots,v_k)
\cong
\mathbb Z_g/\langle r(v_1),\dots,r(v_k)\rangle
\cong
\mathbb Z_{\gcd(g,r(v_1),\dots,r(v_k))}.
\]
In particular, two added columns give
\[
\mathbb Z_{\gcd(g,r(v_1),r(v_2))},
\]
and no reduction occurs when all relevant residues are zero.

The Smith form alone is insufficient to determine the result. Take \(g=12\). Let
\[
A=\operatorname{diag}(1,1,12),
\]
and let
\[
U=\begin{pmatrix}1&0&0\\0&1&0\\2&3&1\end{pmatrix},
\qquad
A'=U^{-1}A.
\]
Then both \(A\) and \(A'\) have the same Smith form \(\operatorname{diag}(1,1,12)\), but their residue functionals are respectively
\[
r(z)=z_3,\qquad r'(z)=2z_1+3z_2+z_3\pmod {12}.
\]
Adding the same column \(v=e_1=(1,0,0)^T\) gives:

- for \(A\): \(r(v)=0\), so the quotient stays \(\mathbb Z_{12}\);
- for \(A'\): \(r'(v)=2\), so the quotient is
  \(\mathbb Z_{\gcd(12,2)}=\mathbb Z_2\).

Thus the recorded presentation and the recorded residue functionals, not the bare Smith form, determine torsion reduction. With two columns \(v,w\), the quotient is determined by \(\gcd(g,r(v),r(w))\); the same data also shows that the formula is not merely coordinate-wise.

### 5. R1/R2 status

No new genuine counterexample to R1/R2 was established. The round consists of:

- an exact diagnostic refusal because the \(c_1,\dots,c_8\) table and \(x\)-values are absent;
- finite exact checks of \(h=1\) and weak \(h=2\) examples;
- finite coefficient-bound lower bounds;
- a routine algebraic theorem about quotienting the torsion cokernel by added columns.

These are not a new obstruction-removal lift or a new structural construction. They are verification/diagnostic operations. The weak \(h=2\) countermodel is a definitional audit, not a proposed new rule. The formal 3-cell remains excluded because no \(H_2/H_1\) fusion is witnessed.

```json
{
  "round": "RW-018",
  "selected_lift": null,
  "alternative_lifts": [],
  "new_terms": [
    "cokernel residue functional r(v)",
    "weak-strict model",
    "strict quotient-coprime condition"
  ],
  "claims": [
    {
      "id": "C1",
      "status": "CHECKED",
      "text": "The explicit c1..c8 boundary, occurrence, a/b, axis, and x-value table is not present in the supplied record."
    },
    {
      "id": "C2",
      "status": "UNRESOLVED",
      "text": "Because the c1..c8 and x-table is absent, the seven-break realizations and the exact E, E+2Z orbit, and E modulo m cannot be enumerated without inventing values."
    },
    {
      "id": "C3",
      "status": "CHECKED",
      "text": "Under the weak no-cancellation three-axis reading, the eight positive entries 1..8 distributed as (8+7+1),(6+5),(4+3+2) give D=(16,11,9), h=1, and pairwise gcd 1."
    },
    {
      "id": "C4",
      "status": "CHECKED",
      "text": "The weak h=2 example (1,1),(1,3),(1,1,1,3) gives D=(2,4,6), h=2 and quotients (1,2,3), showing that any historical strictness predicate must exclude more than non-cancellation, nonzero axes, and pairwise coprime quotients."
    },
    {
      "id": "C5",
      "status": "CHECKED",
      "text": "Under h>M and pairwise coprime distinct quotients, the minimal number of terms is at least 9 for M=8,9,10,12 and is attained at h=M+1; explicit nine-term witnesses exist for M=9,10,12."
    },
    {
      "id": "C6",
      "status": "PROVED",
      "text": "For a 3-dimensional presentation with Smith form diag(1,1,g), adding columns v1,...,vk produces Z_{gcd(g,r(v1),...,r(vk))}, where r(v) is the induced functional to Z_g; two added columns give gcd(g,r(v1),r(v2))."
    },
    {
      "id": "C7",
      "status": "CHECKED",
      "text": "Two presentations with Smith form (1,1,12) can give different quotients after adding e1: Z12 for diag(1,1,12) and Z2 for a unimodularly transformed presentation with residue functional (2,3,1)."
    },
    {
      "id": "C8",
      "status": "UNRESOLVED",
      "text": "No new genuine R1/R2 counterexample was verified; this round is diagnostic and algebraic verification rather than a structural lift."
    }
  ],
  "countermodels": [
    "Weak-strict reading: (1,1),(1,3),(1,1,1,3) gives D=(2,4,6), h=2 and pairwise coprime quotients (1,2,3), so no unqualified eight-break h>1 no-go follows from the stated weak conditions.",
    "Same Smith form (1,1,12): A=diag(1,1,12) and A'=U^{-1}A with U last row (2,3,1) give different quotients after adding e1: Z12 versus Z2.",
    "The same multiset {8,8,8,6,-8,-6,-6} can support multiple face/occurrence assignments; without x-values their E-values cannot be collapsed into one orbit."
  ],
  "operads": [
    {
      "name": "AddedColumnCokernelQuotient",
      "scope": "Three-dimensional integer presentations with SNF diag(1,1,g), one or two added columns, and a recorded residue functional r to Z_g.",
      "evidence": "RW-018: coker(A,v1,...,vk) is Z_g modulo the generated residues, giving Z_gcd(g,r1,...,rk); explicit Z12 versus Z2 example demonstrates dependence on r.",
      "open_obligations": "Generalize to noncyclic torsion, rank greater than three, and presentations without a rank-three Smith diag(1,1,g); do not use it to infer gauge groups."
    }
  ],
  "antibodies": [
    {
      "name": "SmithForm-Does-Not-Determine-Augmented-Torsion",
      "scope": "Integer presentations whose cokernel torsion is quotiented by newly recorded columns; bare Smith invariants alone are insufficient.",
      "evidence": "The presentations diag(1,1,12) and A'=U^{-1}diag(1,1,12) with U last row (2,3,1) have the same SNF but adding e1 gives Z12 and Z2 respectively.",
      "open_obligations": "Always record the full residue functional for each added column, not merely the un-augmented Smith form."
    }
  ],
  "move_class": "neither",
  "move_class_note": "The round is exact diagnosis, finite verification, and a routine cokernel-quotient theorem; there is no new structural lift and no confirmed obstruction removal. The h=2 countermodel is a definitional audit, not a new R1/R2 rule. No genuine new counterexample beyond diagnostic/refusal operations was established.",
  "ledger_line": "RW-018 [neither]: c1..c8 absent, E unresolved; weak h1 D=(16,11,9) and h2 countermodel D=(2,4,6); h>M strict quotient needs >=9 terms for M=8,9,10,12; added columns give Z_gcd(g,r1,r2); bare SNF insufficient.",
  "open_obligations": [
    "Recover the absent c1..c8 boundary/occurrence/a-b/x table or permanently mark the exact E enumeration as unavailable.",
    "State the historical strictness predicate so that the h=2 example D=(2,4,6) is included or excluded explicitly.",
    "Resolve whether the strict condition really requires h>M, distinct quotients, or pairwise coprime quotients.",
    "Resolve the exact E and E+2Z orbit modulo m once the missing x-values and modulus are supplied.",
    "Generalize added-column torsion reduction only when a noncyclic torsion or rank-greater-than-three presentation is actually witnessed."
  ],
  "next_prompt": "RW-019: STRICTNESS AND RESIDUE RECORD AUDIT. (1) Check whether the full historical record supplies c1..c8 boundary, a/b occurrence, face-sign, x-value, and modulus m. If not, do not invent them; mark the seven-break E enumeration permanently UNRESOLVED and list the missing fields. (2) Compare RW-018's weak h=2 example D=(2,4,6) from (1,1),(1,3),(1,1,1,3) against the historical strict predicate. Until explicitly excluded, mark the eight-break no-go for h>1 CONDITIONAL; distinguish the clauses h>M, h greater than every actual |m_i|, distinct quotients, and pairwise coprime quotients. (3) Verify the nine-term witnesses for h>M, M=9,10,12, and test whether any eight-term construction with quotient pattern (1,2,2) or signed terms survives the precise strict predicate. (4) For two added columns, test the formula Z_gcd(g,r1,r2) on non-coordinate functionals and give one same-SNF pair with different two-column quotients. (5) Continue R1/R2 search; do not add a 3-cell without a witnessed H2/H1 fusion. At most one operad and one antibody."
}
```

## RW-019: strictness and residue-record audit

### 1. Record audit and the seven-break residue

The supplied historical record does not contain an explicit incidence table for c1,…,c8. In particular, it lacks all of the following data needed to reconstruct the seven-break evaluation E:

- the oriented boundaries ∂c1,…,∂c8, including which edges occur and their incidence signs;
- the face coefficient signs;
- the exact occurrence/count data for the distinguished a and b entries;
- the associated x-values;
- the modulus m needed to reduce E and the orbit E+2Z.

Those fields cannot be inferred from the compact ledger. Therefore the seven-break enumeration of E and the reduced orbit E+2Z (mod m) are marked **permanently UNRESOLVED** in the accessible record, pending an actual archival retransmission. No value is invented.

### 2. The weak h=2 example and the strict predicate

Take its three coordinate sums to be produced by positive terms

- coordinate 1: (1,1), sum 2;
- coordinate 2: (1,3), sum 4;
- coordinate 3: (1,1,1,3), sum 6.

Thus D=(2,4,6), h=gcd(2,4,6)=2, and the normalized quotients are q=(1,2,3). There are eight terms, the largest actual coefficient has magnitude 3, and all three coordinates are nonzero.

The possible clauses are not equivalent:

- **h>M bound:** with M=8, 2>8 is false.
- **h greater than every actual coefficient magnitude:** 2>max(1,1,1,3)=3 is false.
- **distinct quotients:** q=(1,2,3) has distinct positive entries: true.
- **pairwise coprime quotients:** gcd(1,2)=gcd(1,3)=gcd(2,3)=1: true.

Hence D=(2,4,6) is excluded by the two h-dominance clauses but included by distinct-quotient or pairwise-coprime clauses alone. Consequently, any claim that “there is no strict eight-break three-axis class with h>1 and coefficient bound at most 8” is **CONDITIONAL** on which strict predicate is historically meant. It cannot be stated unconditionally.

### 3. Nine-term witnesses and eight-term alternatives

For M=9,10,12, put h=M+1 and partition the nine coefficients among the three axes as

- (1,M), sum h;
- (M,M,2), sum 2h;
- (M,M,M,3), sum 3h.

Explicitly:

- M=9, h=10: (1,9), (9,9,2), (9,9,9,3), giving D=(10,20,30).
- M=10, h=11: (1,10), (10,10,2), (10,10,10,3), giving D=(11,22,33).
- M=12, h=13: (1,12), (12,12,2), (12,12,12,3), giving D=(13,26,39).

Each uses nine terms, every coefficient has magnitude at most M, h>M, and the normalized quotient is (1,2,3), which is both distinct and pairwise coprime. The same formula also works for M=8.

For eight terms, consider quotient pattern (1,2,2). With M=8 and h=9, the partitions

- (1,8), sum 9;
- (8,8,2), sum 18;
- (8,8,2), sum 18

use 2+3+3=8 terms, all at most 8, and give D=(9,18,18), h=9, q=(1,2,2). This survives both h>8 and h greater than every actual coefficient, but fails distinctness and pairwise coprimality because the two 2's repeat.

Signed terms cannot improve the term count under h larger than every individual coefficient. Indeed, if |c_j|<h and an axis is to sum to h|q_i|, then k terms give at most k(h−1), so k≥|q_i|+1. For three nonzero quotients with distinct absolute values, the minimum is therefore

(1+1)+(2+1)+(3+1)=9.

Thus no signed eight-term construction can realize three nonzero quotients with distinct absolute values 1,2,3. There are two semantic caveats:

- pairwise coprimality usually permits repeated 1's, and q=(1,1,2) can be realized with eight terms, e.g. (1,1,7), (1,8), (8,8,2), giving D=(9,9,18), h=9;
- if “distinct quotients” compares signed integers rather than absolute magnitudes, q=(1,−1,2) allows the same eight-term count, though its absolute values repeat.

### 4. Added columns, non-coordinate classes, and same-SNF counterexample

Let A be an integer presentation matrix with cyclic cokernel G≅Z_g. If v1,v2 are appended columns and r_j∈Z_g is the class of v_j under a generator identification of G, then

G/⟨[v1],[v2]⟩ ≅ Z_g/⟨r1,r2⟩ ≅ Z_gcd(g,r1,r2).

The values r_j must be computed after the presentation relations are imposed; raw coordinate entries need not be the class coordinates. For noncyclic G this scalar formula is not sufficient: one needs the class vectors in the invariant decomposition or the SNF of the augmented matrix.

A same-SNF pair demonstrates both points. Let

A1 = [[1,0],[0,6]],   A2 = [[2,1],[0,3]].

Both have SNF diag(1,6), hence both cokernels are cyclic of order 6. Append the same two columns v1=(1,1)^T and v2=(0,2)^T.

- For A1, the class functional is φ1(x,y)=y mod 6. Thus r1=1 and r2=2, and the augmented quotient is Z_gcd(6,1,2), which is trivial.
- For A2, the relations are 2e1=0 and e1+3e2=0, so e1=−3e2 and φ2(x,y)=y−3x mod 6. Hence v1 has class r1=−2≡4, while v2 has class r2=2. The augmented quotient is Z_gcd(6,4,2)=Z2.

Thus the identical base SNF and identical appended columns give different augmented quotients. In particular, the class 4 of (1,1) is a genuinely non-coordinate value; using a raw entry 1 would give the wrong answer. Bare base SNF is insufficient to determine the result.

### 5. R1/R2 assessment

This round performs record audit, strictness comparison, witness/countermodel construction, and scope testing of the added-column formula. It does not remove an existing obstruction and does not introduce a structural lift; in particular, no 3-cell is added and no H2/H1 fusion is asserted. The operation is therefore classified as **neither**, consistent with the previously observed certification/refusal/testing activity. It does not establish a new universal R1/R2 counterexample, but it confirms that base-SNF classification alone cannot replace an account of the appended functional classes.

```json
{
  "round": "RW-019",
  "selected_lift": null,
  "alternative_lifts": [],
  "new_terms": [
    "conditional eight-break no-go",
    "h-dominance clause versus quotient clause",
    "class coordinate under augmented presentation",
    "base-SNF insufficiency for augmented cokernel"
  ],
  "claims": [
    {
      "id": "RW19-C1",
      "status": "CHECKED",
      "text": "The accessible historical record omits explicit c1..c8 boundaries, face signs, a/b occurrence data, x-values, and modulus m; these cannot be reconstructed from the compact ledger."
    },
    {
      "id": "RW19-C2",
      "status": "UNRESOLVED",
      "text": "The seven-break exact E and its reduced orbit E+2Z mod m are permanently unavailable in the present record absent archival retransmission."
    },
    {
      "id": "RW19-C3",
      "status": "CHECKED",
      "text": "D=(2,4,6) from (1,1),(1,3),(1,1,1,3) gives h=2 and q=(1,2,3); it satisfies distinctness and pairwise coprimality but fails h>M and h>max actual coefficient."
    },
    {
      "id": "RW19-C4",
      "status": "UNRESOLVED",
      "text": "The eight-break three-axis no-go for h>1 is conditional until the historical strict predicate is fixed; D=(2,4,6) distinguishes the clauses."
    },
    {
      "id": "RW19-C5",
      "status": "CHECKED",
      "text": "Nine-term witnesses for M=9,10,12 are (1,M),(M,M,2),(M,M,M,3) with h=M+1 and D=(h,2h,3h); all coefficients are at most M and q=(1,2,3)."
    },
    {
      "id": "RW19-C6",
      "status": "CHECKED",
      "text": "The eight-term pattern (1,2,2) is realized for M=8,h=9 by (1,8),(8,8,2),(8,8,2); it survives h>M but fails distinctness and pairwise coprimality."
    },
    {
      "id": "RW19-C7",
      "status": "CHECKED",
      "text": "Signed terms cannot beat the lower bound k>=|q_i|+1 on each axis when every individual coefficient has magnitude less than h; three distinct absolute quotients therefore require at least nine terms."
    },
    {
      "id": "RW19-C8",
      "status": "CHECKED",
      "text": "Repeated 1 permits an eight-term pairwise-coprime pattern (1,1,2); signed-distinctness can also admit (1,-1,2) if absolute quotients are not required distinct."
    },
    {
      "id": "RW19-C9",
      "status": "PROVED",
      "text": "For cyclic cokernel Z_g, adding columns of classes r1,r2 yields Z_gcd(g,r1,r2) after the class coordinates are correctly computed."
    },
    {
      "id": "RW19-C10",
      "status": "CHECKED",
      "text": "A1=[[1,0],[0,6]] and A2=[[2,1],[0,3]] both have SNF(1,6), but appending the same columns (1,1),(0,2) gives a trivial quotient for A1 and Z2 for A2."
    },
    {
      "id": "RW19-C11",
      "status": "UNRESOLVED",
      "text": "No single scalar gcd formula is asserted for noncyclic cokernels; class vectors or augmented-matrix SNF are required there."
    }
  ],
  "countermodels": [
    "D=(2,4,6), h=2, q=(1,2,3) from eight positive terms: included by distinct/coprime clauses, excluded by h-dominance clauses.",
    "Eight-term q=(1,2,2): D=(9,18,18), h=9, coefficients (1,8),(8,8,2),(8,8,2), survives h>coefficient bound but fails distinct/coprime.",
    "Eight-term q=(1,1,2): D=(9,9,18) from (1,1,7),(1,8),(8,8,2), survives pairwise coprimality if repeated 1 is allowed.",
    "Signed q=(1,-1,2) can survive a signed-distinct reading if absolute quotient values need not be distinct.",
    "Same-SNF pair A1=[[1,0],[0,6]] and A2=[[2,1],[0,3]] with appended (1,1),(0,2) gives trivial versus Z2 augmented quotients."
  ],
  "operads": [
    {
      "name": "CyclicCokernelAddedColumnQuotient",
      "scope": "Integer presentations with cyclic cokernel Z_g and one or more appended columns whose classes r_j in Z_g are computed under the presentation relations.",
      "evidence": "A1/A2 same-SNF pair, including the non-coordinate class 4=1-3 mod 6; cyclic quotient formula Z_gcd(g,r1,r2).",
      "open_obligations": "Extend to noncyclic cokernels using class vectors or augmented SNF, and specify coordinate-free transformation rules under unimodular changes."
    }
  ],
  "antibodies": [
    {
      "name": "Bare-Base-SNF-Does-Not-Fix-Augmented-Quotient",
      "scope": "Adding columns to an integer presentation when only the SNF of the base matrix is retained; includes cyclic cokernel cases.",
      "evidence": "A1 and A2 both have SNF(1,6) yet yield augmented quotients 0 and Z2 under identical appended columns.",
      "open_obligations": "Determine and record the minimal additional invariant (left-unimodular class data or augmented SNF) needed, and test noncyclic cases only when required."
    }
  ],
  "move_class": "neither",
  "move_class_note": "Record audit, strictness comparison, countermodel construction, and formula-scope testing neither remove a recorded obstruction nor introduce a selected structural lift. No 3-cell or H2/H1 fusion is added. This confirms the existing certification/testing category outside R1/R2 rather than a new universal rule.",
  "ledger_line": "RW-019 [neither]: c1..c8/a-b/x/m absent; seven-break E permanently UNRESOLVED. D=(2,4,6), q=(1,2,3), strict clause-dependent. 9-term M=9,10,12 checked; 8-term (1,2,2) survives h>coeff. Same-SNF bases give trivial vs Z2 after added columns; no 3-cell.",
  "open_obligations": [
    "Restore an explicit c1..c8 boundary, face-sign, a/b occurrence, x-value, and modulus table or retain the seven-break E result as permanently unavailable in this transcript.",
    "Fix the historical strict predicate explicitly: h>M, h>every actual coefficient, distinct signed or absolute quotients, and whether pairwise coprimality allows repeated 1.",
    "State separately whether an eight-term no-go remains under each fixed predicate; do not conflate the (1,2,2), (1,1,2), and signed (1,-1,2) cases.",
    "For appended columns beyond cyclic cokernels, replace scalar gcd reasoning by class vectors or augmented-matrix SNF; avoid unnecessary generalization until required.",
    "Continue searching for a genuine R1/R2 counterexample, but do not introduce a 3-cell without a witnessed H2/H1 fusion."
  ],
  "next_prompt": "RW-020: STRICT PREDICATE FREEZE AND NONCYCLIC AUGMENTATION TEST. (1) Do not impose a new global predicate by fiat. Compare four explicit strict variants for three-axis D with h=gcd(D), q=D/h, and individual coefficients c_j: S1 h>M with |c_j|<=M; S2 h>|c_j| for every actual c_j; S3 distinct nonzero absolute quotients |q_i|; S4 pairwise coprime |q_i| with repeated 1 allowed and then disallowed. Determine precisely which variants admit or exclude eight- and nine-term realizations, including q=(1,2,2), q=(1,1,2), signed (-1,1,2) or (1,-1,2), and cancellation cases. (2) State whether the recorded eight-break no-go survives under any single variant; otherwise mark it refuted or unresolved. (3) Extend the added-column test beyond cyclic cokernels using base SNF diag(2,2) or diag(1,2,2), with two appended concrete columns. Compare the scalar gcd prediction against the exact augmented SNF and give at least one counterexample if the scalar formula fails. (4) Keep c1..c8 and seven-break E unresolved; invent no table. No 3-cell without witnessed H2/H1 fusion. (5) Report R1/R2 move class and at most one operad and one antibody."
}
```

## RW-020 — Strict predicates, bounded axis sums, and noncyclic augmentation

### 1. Working algebraic form and notation

I use the coordinate-partition interpretation already implicit in the prior \(D\)-vector tests: a finite realization consists of nonzero integer coefficients \(c_1,\dots,c_N\in\mathbb Z\setminus\{0\}\), each assigned to one of three axes, with
\[
D_i=\sum_{j\in J_i}c_j,\qquad D=(D_1,D_2,D_3),\qquad
h=\gcd(|D_1|,|D_2|,|D_3|)>0,\qquad q=D/h,
\]
where \(\gcd(|q_1|,|q_2|,|q_3|)=1\). A zero coordinate may receive no terms, or cancellation terms summing to zero.

This convention reproduces the historical seven-term example: with \(h=10\), \(q=(3,-2,0)\), and bound \(B=9\), one has \(D=(30,-20,0)\) and
\[
30=9+9+9+3,\qquad -20=(-9)+(-9)+(-2),
\]
which is seven terms with every \(|c_j|<10\). It does not reconstruct the unavailable graph/occurrence table.

For an integral coefficient bound \(B>0\), every realization must satisfy the lower bound
\[
L_B(D):=\sum_{i:D_i\ne0}\left\lceil\frac{|D_i|}{B}\right\rceil
     =\sum_{i:q_i\ne0}\left\lceil\frac{h|q_i|}{B}\right\rceil \le N. \tag{1}
\]
It is attained by same-sign summands. Negative contributions cannot lower this bound; they only use extra terms. If \(B=1\), every term is \(\pm1\), so in addition to (1),
\[
N\equiv \sum_i |D_i|\pmod 2, \tag{2}
\]
because extra cancellations enter in pairs. For \(B\ge2\), a one-term increment is generally available by splitting a summand \(a\ge2\) into \(1+(a-1)\), and two-term padding is always available by inserting \(a+(-a)\). Zero axis contributions require either \(0\) terms or at least \(2\); with \(B\ge2\), any count \(\ge2\) summing to zero is possible, while \(B=1\) permits only even counts.

### 2. The four strict variants

- **S1:** There is a declared \(M\) with \(|c_j|\le M\) for every term and \(h>M\). For fixed \(M\), this is exactly bound \(B=M<h\).
- **S2:** \(h>|c_j|\) for every actual term. Since the coefficients are integral, this is \(|c_j|\le h-1\), i.e. (1) with \(B=h-1\).
- **S3:** The three values \(|q_i|\) are nonzero and pairwise distinct.
- **S4:** The \(|q_i|\) are pairwise coprime. I split this into S4a (repeated \(1\) allowed, so two or three \(|q_i|=1\) are permitted) and S4b (repeated \(1\) disallowed).

If \(M\) is existential rather than fixed, S1 and S2 are equivalent: S1 implies S2 because \(|c_j|\le M<h\); conversely S2 lets one take \(M=\max|c_j|\) or \(M=h-1\). They differ only when \(M\) is externally fixed. Under S3 or S4 considered alone, no coefficient bound is imposed, so any accepted three-coordinate \(q\) admits both eight- and nine-term realizations: start with the three terms \(D_1,D_2,D_3\), then add respectively five or six nonzero summands summing to zero on one axis, for example \(1+1+1+1-4=0\) or \(1+1+1+1+1-5=0\).

### 3. Exact eight/nine-term classification for S1 and S2

Fix \(B\ge2\) and put \(r=h/B>1\). For the listed quotient patterns:

#### \(q\)-type \((1,2,2)\)

\[
L_B=\left\lceil\frac hB\right\rceil
   +2\left\lceil\frac{2h}{B}\right\rceil .
\]
Here \(L_B\ge 2+3+3=8\). Directly, \(L_B=8\) exactly when
\[
1<\frac hM\le\frac32\quad\Longleftrightarrow\quad M<h\le\left\lfloor\frac{3M}{2}\right\rfloor .
\]
There is no case \(L_B=9\): if \(\lceil h/M\rceil=3\), then \(\lceil2h/M\rceil\ge5\), giving at least \(13\). Thus, for \(B=M\ge2\),
\[
\boxed{\text{S1 admits both 8 and 9 terms for }(1,2,2)
\iff M<h\le\lfloor 3M/2\rfloor.} \tag{3}
\]
Outside that interval neither eight nor nine terms are possible. For S2, take \(M=h-1\):
\[
h\le\frac32(h-1)\iff h\ge3.
\]
Hence
\[
\boxed{\text{S2: }(1,2,2)\text{ admits 8 and 9 terms exactly for }h\ge3.} \tag{4}
\]
At \(h=2\), \(B=1\), \(D=(2,4,4)\), and (2) forces even counts; the minimum is ten, so neither eight nor nine. An explicit eight-term realization at \(h=3\) is
\[
(2+1,\;2+2+2,\;2+2+2),
\]
and splitting a \(2\) into \(1+1\) gives nine terms.

#### \(q\)-type \((1,1,2)\)

\[
L_B=2\left\lceil\frac hB\right\rceil
    +\left\lceil\frac{2h}{B}\right\rceil \ge 2+2+3=7.
\]
For \(B\ge2\), both an eight-term and a nine-term realization occur precisely when the minimum is at most \(8\), since one can split a summand for \(+1\) and add a cancellation pair for \(+2\). This is equivalent to
\[
M<h\le2M. \tag{5}
\]
Thus for \(M\ge2\):
\[
\boxed{\text{S1 admits both 8 and 9 terms for }(1,1,2)
\iff M<h\le2M.} \tag{6}
\]
For S2 (\(M=h-1\)), the inequality \(h\le2(h-1)\) holds for all \(h\ge2\). The exceptional unit case is \(h=2,B=1\): \(D=(2,2,4)\) has minimum eight, and eight is attainable, but nine is impossible by (2). Therefore:
\[
\boxed{\text{S2: }(1,1,2):\quad
\begin{cases}
h=2:& 8\text{ yes},\;9\text{ no},\\
h\ge3:& 8\text{ yes},\;9\text{ yes}.
\end{cases}} \tag{7}
\]

#### \(q\)-type \((1,2,3)\)

\[
L_B=\left\lceil\frac hB\right\rceil
   +\left\lceil\frac{2h}{B}\right\rceil
   +\left\lceil\frac{3h}{B}\right\rceil \ge 2+3+4=9.
\]
Thus eight terms are never possible under any \(B<h\). Nine terms occur exactly when all three lower ceilings are at their minimum \(2,3,4\), which requires
\[
M<h\le\left\lfloor\frac{4M}{3}\right\rfloor . \tag{8}
\]
So for \(M\ge2\):
\[
\boxed{\text{S1: }(1,2,3)\text{ admits 9 terms exactly for }M<h\le\lfloor4M/3\rfloor
\text{ and never 8 terms}.} \tag{9}
\]
For S2, \(h\le \frac43(h-1)\iff h\ge4\). Hence
\[
\boxed{\text{S2: }(1,2,3):\quad
h\ge4\Rightarrow 9\text{ yes, }8\text{ no};\qquad
h=2,3\Rightarrow\text{neither}.} \tag{10}
\]
At \(h=4\), the nine terms are
\[
(3+1,\;3+3+2,\;3+3+3+3).
\]

For completeness, when \(M=1\), only unit summands occur. S1 can realize eight terms only for \((1,1,2)\), \(h=2\); nine terms never occur in the listed cases.

### 4. Signs and cancellation

The signed cases \((-1,1,2)\) and \((1,-1,2)\) have the same absolute quotients as \((1,1,2)\), so all ceiling bounds, parity conditions, and S1–S4 tests are identical under the coordinate-partition model. The opposite signs on two different axes do not cancel each other, because each term is assigned to one axis. The sign distinction would matter only in a multi-axis-occurrence model where one coefficient could contribute simultaneously to several coordinates; deciding that requires the absent historical occurrence table. Within-axis negative summands never reduce the lower bound (1), and cancellation pairs add two terms; the \(B=1\) parity obstruction remains.

Negative entries in \(q\) likewise do not affect S3/S4, which use \(|q_i|\). A zero quotient coordinate is excluded by S3; S4 would require an explicit convention about \(0\). Under the usual positive pairwise-coprimality convention it is excluded; under \(\gcd(0,a)=|a|\) it could only occur with all other entries equal to \(1\), which S4a would allow and S4b reject.

### 5. S3/S4 filtering and the fate of the recorded eight-break no-go

For the stated patterns:

- \((1,2,2)\): rejected by S3 (duplicate \(2\)) and S4a/S4b (\(\gcd(2,2)=2\)).
- \((1,1,2)\) and the two signed variants: rejected by S3 (duplicate \(1\)); accepted by S4a; rejected by S4b.
- \((1,2,3)\): accepted by S3, S4a, and S4b, since the absolute values are distinct and pairwise coprime.

Under S3 or S4 alone (no coefficient bound), every accepted pattern admits both eight and nine terms. Therefore:

\[
\boxed{\text{The recorded universal 8-break no-go is refuted under every single
variant S1, S2, S3, S4a, S4b.}} \tag{11}
\]

In particular S2 admits an eight-term \((1,2,2)\) at \(h\ge3\), and S1 admits one whenever \(M<h\le3M/2\); for example \(M=8,h=9\) gives \(D=(9,18,18)\) with summands \(8+1\), \(8+8+2\), \(8+8+2\).

There is, however, a surviving **conjunctive** statement:

- S2 together with S3 excludes eight terms among the listed cases: only \((1,2,3)\) survives, and its minimum is nine.
- S2 together with S4b likewise excludes eight terms, because S4b removes the repeated-\(1\) case and again leaves minimum \((1,2,3)\) at nine.
- S2 together with S4a does **not** exclude eight terms, because \((1,1,2)\) still admits eight for \(h\ge3\).
- Analogous statements hold replacing S2 by a tight-enough fixed S1; the inequalities are (3), (6), and (9).

Thus the historical phrase “strict” was genuinely clause-dependent. The blanket eight-break prohibition is refuted; only explicitly conjoined predicates S2/S1 with S3 or S4b support a nine-term threshold. The actual graph realization still depends on the unavailable \(c_1,\ldots,c_8\) occurrence table and remains unresolved.

### 6. Noncyclic augmented columns: diag\((2,2)\) and diag\((1,2,2)\)

Let \(A=\operatorname{diag}(2,2)\) and append two concrete columns \(v=(a,b)^T\), \(w=(c,d)^T\). The augmented \(2\times4\) presentation matrix has Smith determinantal divisors
\[
\Delta_1=\gcd(2,a,b,c,d),
\]
\[
\Delta_2=\gcd\!\bigl(4,\,2a,\,2b,\,2c,\,2d,\,ad-bc\bigr),
\]
so, since the base already has rank two, its SNF is
\[
\operatorname{SNF}\bigl([A\mid v\mid w]\bigr)
   =\left(\Delta_1,\frac{\Delta_2}{\Delta_1}\right). \tag{12}
\]
The cokernel is \(\mathbb Z_{\Delta_1}\oplus\mathbb Z_{\Delta_2/\Delta_1}\) with factors of \(1\) omitted.

Take two pairs of appended columns:

1. \(v=(1,0)^T,\;w=(0,1)^T\).
   Then \(\Delta_1=1\), \(\Delta_2=\gcd(4,2,0,0,2,1)=1\), so
   \[
   \operatorname{SNF}=(1,1),\qquad \operatorname{coker}=0.
   \]
2. \(v=(1,0)^T,\;w=(1,0)^T\).
   Then \(\Delta_1=1\), \(\Delta_2=\gcd(4,2,0,2,0,0)=2\), so
   \[
   \operatorname{SNF}=(1,2),\qquad \operatorname{coker}\cong\mathbb Z/2.
   \]

Both pairs have the same two column coordinate sums: \(1\) and \(1\). Hence a scalar-sum predictor
\[
\mathbb Z_{\gcd(2,1,1)}=0
\]
predicts the trivial group for both and fails on pair 2. Even the entry gcd \(\Delta_1\) is \(1\) for both, so knowing only the first invariant factor or a single entry gcd cannot detect the residual \(\mathbb Z/2\).

Now take \(A'=\operatorname{diag}(1,2,2)\). Because its first column is \((1,0,0)^T\), subtracting its multiple from any appended column kills that column's first entry without changing the other entries. Row 1 then splits off as an identity block, reducing the problem exactly to diag\((2,2)\). Consequently:

- \(v=(0,1,0)^T,\;w=(0,0,1)^T\) gives SNF \((1,1,1)\) and trivial cokernel.
- \(v=(0,1,0)^T,\;w=(0,1,0)^T\) gives SNF \((1,1,2)\) and cokernel \(\mathbb Z/2\).

Again both pairs have column sums \(1,1\), and the entry gcd is \(1\) in both cases.

Thus the scalar gcd rule valid in the previously tested cyclic cases does not extend to noncyclic cokernels. One must retain class vectors or the full augmented matrix; its determinantal divisors or SNF cannot in general be replaced by one scalar gcd. This is a counterexample to the scalar formula, not merely a change of presentation.

### 7. Unresolved items and move class

No \(c_1,\ldots,c_8\), \(a\)-\(b\), \(x\), or modulus table has been invented. The seven-break exact \(E\) and the orbit modulo an unspecified \(m\) remain permanently unresolved in this transcript. No formal 3-cell is introduced because no \(H_2/H_1\) fusion has been witnessed.

The round is mainly a certified refutation and classification audit: it fixes clause distinctions, supplies explicit countermodels, and shows that scalar gcd reduction fails noncyclically. No new structural lift is selected, no witnessed engine obstruction is removed, and no new structure is built. This supports the previously noted category of certification/refutation outside R1/R2 rather than compelling an additional constructive rule.

```json
{
  "round": "RW-020",
  "selected_lift": null,
  "alternative_lifts": [],
  "new_terms": [
    "axis-partition realization",
    "bounded-coordinate lower bound L_B",
    "S1-S4 strict predicates",
    "S4a/S4b repeated-one split",
    "determinantal divisor Delta_k",
    "scalar-sum augmented-column predictor"
  ],
  "claims": [
    {
      "id": "RW020-C01",
      "status": "ASSUMED",
      "text": "The strict-realization comparison is conducted in the coordinate-partition model: each nonzero coefficient c_j is assigned to one of three axes and D_i is the sum on axis i. Applicability to the historical graph requires the absent occurrence table."
    },
    {
      "id": "RW020-C02",
      "status": "PROVED",
      "text": "For bound B, every N-term realization satisfies L_B(D)=sum_{D_i!=0} ceil(|D_i|/B) <= N; for B=1, N is congruent mod 2 to sum |D_i|. S2 is B=h-1; fixed-M S1 is B=M with M<h; existential S1 is equivalent to S2."
    },
    {
      "id": "RW020-C03",
      "status": "CHECKED",
      "text": "Under S2, q=(1,2,2) admits both 8 and 9 terms iff h>=3; q=(1,1,2) admits 8 but not 9 at h=2, and both at h>=3; q=(1,2,3) never admits 8 and admits 9 iff h>=4. Signed (-1,1,2) and (1,-1,2) have the same criteria."
    },
    {
      "id": "RW020-C04",
      "status": "CHECKED",
      "text": "For fixed S1 bound M>=2: q=(1,2,2) admits 8 and 9 iff M<h<=floor(3M/2); q=(1,1,2) admits 8 and 9 iff M<h<=2M; q=(1,2,3) admits 9 and never 8 iff M<h<=floor(4M/3). For M=1 only q=(1,1,2),h=2 gives 8 terms."
    },
    {
      "id": "RW020-C05",
      "status": "CHECKED",
      "text": "S3 rejects (1,2,2), (1,1,2), and both signed variants among the listed cases, accepting (1,2,3). S4a accepts (1,1,2) and (1,2,3) but rejects (1,2,2); S4b accepts only (1,2,3). With no coefficient bound, every accepted three-coordinate q admits both 8 and 9 terms."
    },
    {
      "id": "RW020-C06",
      "status": "CHECKED",
      "text": "The universal recorded eight-break no-go is refuted under each standalone variant S1, S2, S3, S4a, S4b. A conjunction of S2 (or tight S1) with S3 or S4b excludes eight terms among the listed cases, while S4a does not because of q=(1,1,2)."
    },
    {
      "id": "RW020-C07",
      "status": "CHECKED",
      "text": "For diag(2,2) augmented by two columns, SNF is (Delta_1,Delta_2/Delta_1) with Delta_1=gcd(2,a,b,c,d) and Delta_2=gcd(4,2a,2b,2c,2d,ad-bc). The pairs ((1,0),(0,1)) and ((1,0),(1,0)) give SNF (1,1) and (1,2), respectively, despite identical column sums 1,1."
    },
    {
      "id": "RW020-C08",
      "status": "CHECKED",
      "text": "For diag(1,2,2), the same embedded pairs give SNF (1,1,1) versus (1,1,2), i.e. trivial cokernel versus Z/2, again with identical column sums 1,1 and entry gcd 1."
    },
    {
      "id": "RW020-C09",
      "status": "PROVED",
      "text": "A scalar-sum or single-entry-gcd predictor cannot determine the cokernel of an augmented noncyclic base presentation; the diag(2,2) and diag(1,2,2) pairs are explicit countermodels. Class vectors or determinantal divisors/augmented SNF must be retained."
    },
    {
      "id": "RW020-C10",
      "status": "UNRESOLVED",
      "text": "The historical c1..c8 boundary/occurrence/a-b/x table and modulus remain absent, so the exact relational E and the seven-break orbit modulo m are unresolved; no values were invented."
    },
    {
      "id": "RW020-C11",
      "status": "ASSUMED",
      "text": "No 3-cell is adjoined and no geometric, metric, connection, curvature, or physical gauge interpretation is inferred from these finite algebraic checks."
    }
  ],
  "countermodels": [
    "S2 8-term counterexample to universal no-go: q=(1,2,2), h=3, D=(3,6,6), coefficients 2+1, 2+2+2, 2+2+2; all |c_j|<3.",
    "S1 8-term counterexample with M=8,h=9: D=(9,18,18), coefficients 8+1, 8+8+2, 8+8+2; all |c_j|<=8<9.",
    "Unit-bound parity case: q=(1,1,2), h=2 gives D=(2,2,4); eight unit terms are possible but nine are impossible, while opposite signs in (-1,1,2) do not change the parity.",
    "Noncyclic augmentation: diag(2,2) with columns (1,0),(0,1) gives trivial cokernel, while columns (1,0),(1,0) gives Z/2; both have column sums (1,1).",
    "Rank-three extension: diag(1,2,2) with columns (0,1,0),(0,0,1) gives trivial cokernel, while (0,1,0),(0,1,0) gives Z/2; both have column sums (1,1)."
  ],
  "operads": [
    {
      "name": "BoundedAxisPartitionAndAugmentedSNFAudit",
      "scope": "Finite three-axis integer-sum realizations with per-term bound B<h and finite free-abelian presentation matrices whose base is in Smith diagonal form with at most two appended columns, tested in ranks two and three.",
      "evidence": "RW-020 derives exact N=8/9 criteria for q=(1,2,2),(1,1,2),(1,2,3), reproduces the seven-term D=(30,-20,0) at B=9, and computes exact SNFs for diag(2,2) and diag(1,2,2).",
      "open_obligations": "Generalize to non-diagonal original bases, higher rank, more than two columns, noncyclic torsion beyond exponent two, and multi-axis coefficient occurrences; keep the unavailable historical occurrence table unresolved."
    }
  ],
  "antibodies": [
    {
      "name": "Scalar-Gcd-Cannot-Detect-Noncyclic-Augmentation",
      "scope": "Finite abelian cokernel presentations with noncyclic base SNF and appended columns, where only column sums or a single entry gcd are available.",
      "evidence": "Base diag(2,2) and diag(1,2,2): two column pairs with identical sums (1,1) yield trivial cokernel versus Z/2.",
      "open_obligations": "Replace scalar tests by class vectors or determinantal-divisor/SNF computation in all higher-rank cases; classify when cyclic specialization legitimately reduces to scalar gcd."
    }
  ],
  "move_class": "neither",
  "move_class_note": "The round certifies predicate distinctions, refutes a universal no-go with countermodels, and exhibits failure of a scalar SNF predictor. It neither removes a witnessed symbolic obstruction using existing structure nor constructs a selected new structure; refusal/refutation certification again falls outside R1/R2.",
  "ledger_line": "RW-020 [neither]: froze S1-S4; S2 admits 8-term q=(1,2,2) (h>=3), 9-term q=(1,2,3) (h>=4); standalone 8-break no-go refuted; diag(2,2)/(1,2,2) two-column pairs separate 0 from Z2 despite equal scalar sums; c1..c8/E unresolved.",
  "open_obligations": [
    "Keep c1..c8, occurrence, a-b, x, and modulus data absent; exact seven-break E remains permanently unresolved in this transcript.",
    "Distinguish standalone S1-S4 from historical conjunctive predicates in any future citation; conditioned survival is recorded for S2/S1 with S3 or S4a/S4b.",
    "Test whether multi-axis occurrence of a single break invalidates the coordinate-partition lower bound; this requires the missing occurrence table.",
    "Extend augmented-SNF classification beyond diag(2,2) and diag(1,2,2), beyond two appended columns, and to higher-rank noncyclic bases.",
    "Do not introduce a 3-cell unless an H2/H1 fusion is concretely witnessed; do not infer geometry or physical gauge structure from these finite presentations."
  ],
  "next_prompt": "RW-021: NONCYCLIC HIGHER-RANK AUGMENTATION AND CONJUNCTION AUDIT. (1) Extend the augmented-column test to base SNF diag(2,4) and rank-three diag(1,2,6) or diag(2,3,6), with two and three appended concrete columns. Give exact determinantal divisors/SNFs, and produce at least one pair with equal coordinate sums and equal entry gcd but different cokernels; also state whether any vector-residue rule works uniformly. (2) For the strict predicates, record explicitly the conjunction tables S1/S2 with S3, S4a, S4b for eight and nine terms on q=(1,2,2),(1,1,2),(-1,1,2),(1,-1,2),(1,2,3), including h=2 parity and zero-coordinate conventions. (3) Keep c1..c8 and seven-break E unresolved; invent no table. No 3-cell without witnessed H2/H1 fusion. (4) Report R1/R2 move class and at most one operad and one antibody. Try to distinguish certification/refutation from any genuine obstruction removal or structure construction."
}
```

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

## RW-021 — Higher-rank augmentation and conjunction audit

### 1. Augmented diagonal presentations

Let \(D=\operatorname{diag}(d_1,\dots,d_n)\) with \(d_i>0\), and let \(R=[r_1,\dots,r_k]\) be appended integer columns. The presented group is

\[
G(D;R)\cong \mathbb Z^n/\bigl(D\mathbb Z^n+\sum_{j=1}^k\mathbb Z r_j\bigr).
\]

Equivalently, put \(A_D=\bigoplus_{i=1}^n\mathbb Z/d_i\), and let \(H\) be the subgroup generated by the coordinate residues \(\bar r_j=(r_{j,1}\bmod d_1,\dots,r_{j,n}\bmod d_n)\). Then

\[
G(D;R)\cong A_D/H.
\]

Thus the vector residues determine the effect, but only jointly through the subgroup they generate; coordinate sums and entry gcd do not. The invariant factors are obtained from

\[
\Delta_\ell=\gcd\{\text{all }\ell\times\ell\text{ minors of }[D\mid R]\},\qquad
s_1=\Delta_1,\quad s_\ell=\Delta_\ell/\Delta_{\ell-1}.
\]

This is exact and requires no geometric interpretation.

#### Base \(D_2=\operatorname{diag}(2,4)\)

The base has \((\Delta_1,\Delta_2)=(2,8)\), SNF \((2,4)\), and cokernel \(\mathbb Z_2\oplus\mathbb Z_4\).

With two appended columns, compare

\[
A:\ R=[(1,0),(0,1)],\qquad
B:\ R=[(1,0),(-1,2)].
\]

Both have per-column coordinate sums \(1,1\), and both have entry gcd \(1\) (including or excluding the base entries). For \(A\), the appended \(2\times2\) minor is \(1\), so \((\Delta_1,\Delta_2)=(1,1)\), SNF \((1,1)\), cokernel \(0\). For \(B\), the \(2\times2\) minors are \(8,0,4,-4,4,2\), whose gcd is \(2\); hence \((\Delta_1,\Delta_2)=(1,2)\), SNF \((1,2)\), cokernel \(\mathbb Z_2\).

With three appended columns, take

\[
A_3:\ [(1,0),(0,1),(0,1)],\qquad
B_3:\ [(1,0),(-1,2),(1,0)].
\]

Again every column has coordinate sum \(1\), and the entry gcd is \(1\). Exact determinantal data are respectively \((1,1)\) and \((1,2)\), giving SNFs \((1,1)\) and \((1,2)\), i.e. cokernels \(0\) and \(\mathbb Z_2\).

#### Base \(D_3=\operatorname{diag}(1,2,6)\)

The base has \((\Delta_1,\Delta_2,\Delta_3)=(1,2,12)\), SNF \((1,2,6)\), and cokernel \(\mathbb Z_2\oplus\mathbb Z_6\).

With two appended columns, all three following have per-column coordinate sums \(1,1\) and entry gcd \(1\):

\[
\begin{array}{c|c|c|c}
 & R & (\Delta_1,\Delta_2,\Delta_3) & \text{SNF and cokernel}\\ \hline
A & [(0,1,0),(0,0,1)] & (1,1,1) & (1,1,1),\ 0\\
B & [(-1,0,2),(1,0,0)] & (1,2,4) & (1,2,2),\ \mathbb Z_2\oplus\mathbb Z_2\\
C & [(0,1,0),(1,0,0)] & (1,1,6) & (1,1,6),\ \mathbb Z_6 .
\end{array}
\]

For \(B\), the nonzero minors include a \(2\times2\) minor equal to \(2\), so \(\Delta_2=2\), while the \(3\times3\) minors include determinants \(4\) and \(12\), giving \(\Delta_3=4\). This produces the noncyclic cokernel \(\mathbb Z_2\oplus\mathbb Z_2\), whereas \(C\) retains \(\mathbb Z_6\).

With three appended columns:

\[
A_3:\ [(0,1,0),(0,0,1),(1,0,0)]
\]

gives \((1,1,1)\) and cokernel \(0\), while

\[
B_3:\ [(-1,0,2),(1,0,0),(1,0,0)]
\]

gives \((1,2,4)\) and SNF \((1,2,2)\). Every column again has sum \(1\). Hence even matching per-column sums and entry gcd fails to determine the cokernel.

Finally, \(\operatorname{diag}(2,3,6)\) is a diagonal matrix but not a Smith normal form, since \(2\nmid3\). Its determinantal divisors are

\[
\Delta_1=1,\qquad
\Delta_2=\gcd(6,12,18)=6,\qquad
\Delta_3=36,
\]

so its actual SNF is \((1,6,6)\). Calling \(\operatorname{diag}(2,3,6)\) an SNF would conflate a chosen presentation with invariant factors.

What works uniformly is the vector-residue subgroup rule in a fixed diagonal basis: quotient \(A_D\) by the subgroup generated by the residue vectors, or equivalently compute the SNF of \([D\mid R]\). Under a left unimodular change of presentation the appended columns must be transformed consistently; coordinate residues cannot be taken independently of that change.

### 2. Conjunction audit for the strict predicates

The historical definitions of \(M\) and “actual coefficient” were not fully transmitted. To make the present table explicit, I use the following conditional conventions:

- \(S_{1,N}\): \(h>N\), where \(N\) is the number of terms, \(N=8,9\);
- \(S_2\): \(h>\max_i|q_i|\);
- \(S_{3,\mathrm{abs}}\): the nonzero \(|q_i|\) are pairwise distinct;
- \(S_{3,\mathrm{signed}}\): the nonzero signed integers \(q_i\) are pairwise distinct;
- \(S_{4a}\): nonzero coordinates are pairwise coprime, allowing repeated units \(\pm1\);
- \(S_{4b}\): as \(S_{4a}\), but at most one coordinate has \(|q_i|=1\).

These primary-predicate choices are ASSUMED here, not recovered from missing history. The atomic Boolean facts about the listed \(q\)'s do not depend on that assumption.

Zeros are excluded from the active set by default. Under an “include zeros” convention, repeated zeros fail distinctness, \(\gcd(0,0)\neq1\), and \(\gcd(0,a)=|a|\), so a zero is coprime only with a unit. None of the listed vectors has a zero coordinate, so those conventions do not alter the following table.

\[
\begin{array}{c|c|c|c|c|c}
q & \max|q_i| & S_{3,\mathrm{abs}} & S_{3,\mathrm{signed}} & S_{4a} & S_{4b}\\ \hline
(1,2,2)      &2& F&F&F&F\\
(1,1,2)      &2& F&F&T&F\\
(-1,1,2)     &2& F&T&T&F\\
(1,-1,2)     &2& F&T&T&F\\
(1,2,3)      &3& T&T&T&T
\end{array}
\]

Consequently, after conjunction with \(S_2\):

- \((1,2,2)\): no conjunction survives;
- \((1,1,2)\): no conjunction survives because both distinctness readings fail;
- \((-1,1,2)\) and \((1,-1,2)\): only signed distinctness together with \(S_{4a}\) survives, and then \(S_2\) requires \(h\ge3\);
- \((1,2,3)\): both distinctness readings and both \(S_{4a},S_{4b}\) survive, with \(S_2\) requiring \(h\ge4\).

Under \(S_{1,N}\), the same surviving Boolean combinations require \(h>N\): \(h\ge9\) for eight terms and \(h\ge10\) for nine terms. Since these thresholds exceed the \(S_2\) thresholds, no additional case arises from the smaller coordinates.

For \(h=2\), all listed \(q\) have \(\max|q_i|\ge2\), so strict \(S_2\) fails (`2>2` is false, and `2>3` is false). Strict \(S_{1,N}\) also fails for \(N=8,9\). Parity cannot rescue a failed strict inequality. If an older occurrence-parity condition \(N\equiv\sum_i hq_i\pmod2\) were separately valid, then at \(h=2\) the right side is even for every listed \(q\), so eight terms passes the parity test while nine fails it; but that occurrence condition is not established here and remains conditional on the missing occurrence table.

### 3. Unresolved and refused items

The entries \(c_1,\dots,c_8\), their occurrence/sign table, and the associated seven-break \(E\) remain absent and are not reconstructed. They remain permanently UNRESOLVED in this transcript. No formal 3-cell is introduced because no \(H_2/H_1\) fusion witness exists.

### 4. R1/R2 classification

This round performed finite exact checks, refuted scalar data as sufficient invariants, and clarified conjunction truth tables. It introduced no structural lift and removed no previously witnessed obstruction by new structure. Therefore the move class is `neither`: certification/refutation is not automatically either R1 obstruction removal or R2 structure construction.

```json
{
  "round": "RW-021",
  "selected_lift": null,
  "alternative_lifts": [
    {
      "name": "coordinate-sum plus entry-gcd rule for augmented cokernels",
      "why_not_selected": "Refuted by equal per-column sums and equal entry gcd giving 0 versus Z2, Z6, and Z2+Z2."
    },
    {
      "name": "treat diag(2,3,6) as a Smith normal form",
      "why_not_selected": "2 does not divide 3; its actual SNF is (1,6,6)."
    }
  ],
  "new_terms": [
    "determinantal-divisor table",
    "residue-generated subgroup quotient",
    "S3 absolute versus signed distinctness",
    "S4a repeated-unit allowance",
    "S4b single-unit restriction"
  ],
  "claims": [
    {
      "id": "RW021-C01",
      "status": "PROVED",
      "text": "For fixed diagonal D, the cokernel of [D|R] is A_D modulo the subgroup generated by the coordinate residue vectors of the appended columns; coordinate sums and entry gcd alone are insufficient."
    },
    {
      "id": "RW021-C02",
      "status": "CHECKED",
      "text": "For diag(2,4), matching per-column sums and entry gcd give determinantal data (1,1) versus (1,2), hence SNF (1,1) versus (1,2) and cokernels 0 versus Z2; the same separation holds with three appended columns."
    },
    {
      "id": "RW021-C03",
      "status": "CHECKED",
      "text": "For diag(1,2,6), appended pairs with sums 1,1 give SNFs (1,1,1), (1,2,2), and (1,1,6), with determinantal divisor triples (1,1,1), (1,2,4), and (1,1,6); three-column examples preserve the separation."
    },
    {
      "id": "RW021-C04",
      "status": "PROVED",
      "text": "The matrix diag(2,3,6) is not a Smith normal form; its determinantal divisors are (1,6,36) and its SNF is (1,6,6)."
    },
    {
      "id": "RW021-C05",
      "status": "CHECKED",
      "text": "Under the explicitly declared S3/S4 conventions, q=(-1,1,2) and q=(1,-1,2) distinguish signed from absolute distinctness, while q=(1,1,2) and those signed cases distinguish S4a from S4b."
    },
    {
      "id": "RW021-C06",
      "status": "ASSUMED",
      "text": "The audit conventions S1,N : h>N and S2 : h>max|q_i| are provisional because the full historical meanings of M and every actual coefficient were not transmitted."
    },
    {
      "id": "RW021-C07",
      "status": "CHECKED",
      "text": "At h=2, strict S1 and S2 fail for every listed q and both term counts. If a separate parity condition N == h sum(q) mod 2 existed, eight terms would pass and nine fail, but this cannot repair the strict failure and its validity is unresolved."
    },
    {
      "id": "RW021-C08",
      "status": "UNRESOLVED",
      "text": "c1 through c8, the missing occurrence/sign table, and the exact seven-break E remain unavailable."
    },
    {
      "id": "RW021-C09",
      "status": "PROVED",
      "text": "No 3-cell was introduced; a formal 3-cell requires a witnessed H2/H1 fusion and cannot be added merely to alter a presentation."
    }
  ],
  "countermodels": [
    "diag(2,4) with (1,0),(0,1) versus (1,0),(-1,2): equal per-column sums 1,1 and entry gcd 1, but cokernels 0 versus Z2.",
    "diag(1,2,6) with (0,1,0),(0,0,1) versus (-1,0,2),(1,0,0): equal sums 1,1 and entry gcd 1, but cokernels 0 versus Z2+Z2; (0,1,0),(1,0,0) gives Z6.",
    "diag(2,3,6) refutes calling an arbitrary diagonal matrix an SNF; its SNF is (1,6,6).",
    "q=(-1,1,2) refutes conflating signed and absolute distinctness; q=(1,1,2) refutes conflating S4a with S4b."
  ],
  "operads": [
    {
      "name": "AugmentedDiagonalCokernel",
      "scope": "Finite free abelian presentations with full-rank diagonal relation matrix D and finitely many appended integer relator columns, including cyclic and noncyclic finite cokernels.",
      "evidence": "Exact minor calculations for diag(2,4) and diag(1,2,6) with two and three appended columns; residue-subgroup characterization.",
      "open_obligations": "Account explicitly for unimodular basis changes, rank-deficient presentations, free parts, and arbitrary rank if such a case is witnessed."
    }
  ],
  "antibodies": [
    {
      "name": "CoordinateSum-And-EntryGcd-Not-Cokernel-Invariant",
      "scope": "Augmented abelian relation matrices where scalar column sums or global entry gcd are proposed as sufficient data.",
      "evidence": "Matching per-column sums and entry gcd with differing SNFs and nonisomorphic cokernels, including Z6 versus Z2+Z2 examples.",
      "open_obligations": "Do not generalize beyond abelian presentations without a separately witnessed composition law; use vector residues or full SNF."
    }
  ],
  "move_class": "neither",
  "move_class_note": "Exact certification, scalar-rule refutation, and predicate auditing were performed. No new structural lift was selected and no witnessed obstruction was removed by new structure, so this is neither R1 nor R2; it also exposes no additional-rule counterexample.",
  "ledger_line": "RW-021 [neither] lift=None: diag(2,4)/diag(1,2,6)+2/3 columns give exact Delta/SNF; equal sums/gcd yield 0 vs Z2/Z6/Z2^2; residues mod D plus generated subgroup suffice; diag(2,3,6) not SNF; S1/S2 table conditional; c/E unresolved. (full: rounds/RW-021/)",
  "open_obligations": [
    "Recover or explicitly supersede the historical definitions of M and every actual coefficient before citing RW-021 S1/S2 thresholds as historical facts.",
    "Resolve whether distinct quotients meant signed or absolute values and whether repeated units include both +1 and -1.",
    "Determine whether the conditional mod-2 occurrence-parity condition has any standing once the missing occurrence table exists.",
    "Supply c1 through c8, occurrence/sign data, and modulus, or keep seven-break E permanently unresolved.",
    "Introduce a 3-cell only after a witnessed H2/H1 fusion; do not infer one from finite coker examples."
  ],
  "next_prompt": "RW-022: INVARIANCE AND PRESENTATION-CHANGE AUDIT. (1) Using the residue-subgroup result, take diag(1,2,6) and one explicit unimodular left change U (give integer matrix and det U=+/-1). Transform appended columns by U^{-1}, compare both augmented matrices by determinantal divisors/SNF, and verify the cokernel is unchanged. (2) Do one concrete audit for raw diagonal diag(2,3,6): append two and three columns, compute exact SNFs, and show why coordinatewise residues modulo (2,3,6) are not yet invariant-factor coordinates; distinguish that from using the transformed SNF (1,6,6). (3) Keep RW-021 S1/S2 conventions marked conditional and do not claim recovery of lost M. At h=2 record strict failure separately from the unresolved occurrence-parity condition. (4) Keep c1..c8 and seven-break E UNRESOLVED; invent no table. No 3-cell without witnessed H2/H1 fusion. Report exact determinantal divisors, JSON claims, at most one operad and one antibody, and R1/R2 move class; classify certification/refutation separately from obstruction removal or structure construction."
}
```

## RW-022: Invariance and presentation-change audit

### 1. Unimodular left change on \(\operatorname{diag}(1,2,6)\)

Let
\[
D=\operatorname{diag}(1,2,6),\qquad
U_1=
\begin{pmatrix}
1&0&0\\
0&1&0\\
0&3&1
\end{pmatrix},\qquad \det U_1=1 ,
\]
acting on column vectors by \(U_1(x,y,z)^{T}=(x,y,3y+z)^{T}\), so
\[
U_1^{-1}=
\begin{pmatrix}
1&0&0\\
0&1&0\\
0&-3&1
\end{pmatrix}.
\]
Let \(L=\operatorname{col}(D)\). Since
\[
U_1e_1=e_1,\qquad U_1(2e_2)=(0,2,6)^T=2e_2+6e_3,\qquad U_1(6e_3)=6e_3,
\]
and \(\det U_1=1\), we have \(U_1L=L\).

Take appended columns
\[
c_1=\begin{pmatrix}0\\1\\1\end{pmatrix},\qquad
c_2=\begin{pmatrix}0\\0\\2\end{pmatrix},\qquad
C=[c_1\ c_2].
\]
Applying the requested inverse transformation gives
\[
c_1'=U_1^{-1}c_1=\begin{pmatrix}0\\1\\-2\end{pmatrix},\qquad
c_2'=U_1^{-1}c_2=\begin{pmatrix}0\\0\\2\end{pmatrix}.
\]
Thus the two augmented presentations are
\[
A=[D\mid c_1\ c_2]
=
\begin{pmatrix}
1&0&0&0&0\\
0&2&0&1&0\\
0&0&6&1&2
\end{pmatrix},
\]
\[
A'=[D\mid c_1'\ c_2']
=
\begin{pmatrix}
1&0&0&0&0\\
0&2&0&1&0\\
0&0&6&-2&2
\end{pmatrix}.
\]

Because \(U_1^{-1}\) is unimodular and \(U_1^{-1}L=L\), multiplication by \(U_1\) induces an isomorphism
\[
\mathbb Z^3/(L+\langle c_1',c_2'\rangle)
\cong
\mathbb Z^3/(U_1L+\langle c_1,c_2\rangle)
=
\mathbb Z^3/(L+\langle c_1,c_2\rangle).
\]
So the cokernel must be unchanged. This is the stabilized form of the general covariance rule: ordinary left multiplication sends \([D\mid C]\) to \([U_1D\mid U_1C]\); here \(U_1L=L\) permits one to return the base columns to \(D\) while retaining the inverse-transformed appended columns.

For \(A\), the first nonzero determinantal divisors are
\[
\Delta_1=1,\qquad \Delta_2=1.
\]
Indeed, the entry \(1\) gives \(\Delta_1=1\), and the minor using the first base column and \(c_1\) gives \(1\) for \(\Delta_2\). Since the first column is \(e_1\), the nonzero \(3\times3\) minors reduce, up to sign, to the \(2\times2\) minors of the columns
\[
\binom20,\ \binom06,\ \binom11,\ \binom02.
\]
Those minors are
\[
12,\ 2,\ 4,\ -6,\ 0,\ 2,
\]
so
\[
\Delta_3=\gcd(12,2,4,-6,0,2)=2.
\]
Hence
\[
\operatorname{SNF}(A)=\operatorname{diag}(1,1,2),
\qquad
\mathbb Z^3/\operatorname{col}(A)\cong\mathbb Z_2.
\]

For \(A'\), the residual columns are
\[
\binom20,\ \binom06,\ \binom1{-2},\ \binom02.
\]
Their \(2\times2\) minors are
\[
12,\ -4,\ 4,\ -6,\ 0,\ 2,
\]
so again
\[
(\Delta_1,\Delta_2,\Delta_3)=(1,1,2),
\qquad
\operatorname{SNF}(A')=\operatorname{diag}(1,1,2),
\qquad
\mathbb Z^3/\operatorname{col}(A')\cong\mathbb Z_2.
\]
The raw residue subgroups in \(\mathbb Z_2\times\mathbb Z_6\) differ, but the induced automorphism \(U_1\) carries one quotient to the other; the cokernel is unchanged.

---

### 2. Raw \(\operatorname{diag}(2,3,6)\) versus its SNF coordinates

Let
\[
D_0=\operatorname{diag}(2,3,6).
\]
It is not in Smith form since \(2\nmid 3\). Explicit unimodular matrices with determinants \(1\) are
\[
U_0=
\begin{pmatrix}
-1&1&0\\
-3&2&0\\
0&0&1
\end{pmatrix},
\qquad
V_0=
\begin{pmatrix}
1&-3&0\\
1&-2&0\\
0&0&1
\end{pmatrix}.
\]
Direct multiplication gives
\[
U_0D_0V_0
=
\operatorname{diag}(1,6,6).
\]
For appended columns \(C\), the correct transformed presentation is
\[
[\,U_0D_0V_0\mid U_0C\,].
\]
The left factor \(U_0\) acts on ambient column coordinates and therefore transforms appended columns; the right factor \(V_0\) only changes the generators of the base sublattice and is not applied to appended columns.

Append first the two columns
\[
C_2=[e_1,e_2].
\]
For \(A_2=[D_0\mid e_1\ e_2]\),
\[
\Delta_1=1,\qquad \Delta_2=1,
\]
because \(e_1,e_2\) give a \(2\times2\) minor \(1\). The generated lattice is
\[
\langle 2e_1,3e_2,6e_3,e_1,e_2\rangle
=\langle e_1,e_2,6e_3\rangle,
\]
of index \(6\), so \(\Delta_3=6\). Thus
\[
(\Delta_1,\Delta_2,\Delta_3)=(1,1,6),
\qquad
\operatorname{SNF}(A_2)=\operatorname{diag}(1,1,6),
\qquad
\operatorname{coker}(A_2)\cong\mathbb Z_6.
\]

Now add a third column \(c_3=2e_3\). For
\[
A_3=[D_0\mid e_1\ e_2\ 2e_3],
\]
the generated lattice is \(\langle e_1,e_2,2e_3\rangle\), of index \(2\). Hence
\[
(\Delta_1,\Delta_2,\Delta_3)=(1,1,2),
\qquad
\operatorname{SNF}(A_3)=\operatorname{diag}(1,1,2),
\qquad
\operatorname{coker}(A_3)\cong\mathbb Z_2.
\]

In raw coordinates, the quotient by \(D_0\mathbb Z^3\) is
\[
\mathbb Z_2\oplus\mathbb Z_3\oplus\mathbb Z_6,
\]
and the appended residues are
\[
e_1\mapsto(1,0,0),\quad
e_2\mapsto(0,1,0),\quad
2e_3\mapsto(0,0,2).
\]
These are valid coordinates in a direct-product presentation, but they are not invariant-factor coordinates, because \(2\nmid3\). One must still form the quotient and compute its invariant factors.

Under \(U_0\), these appended columns become
\[
U_0e_1=(-1,-3,0)^T,\qquad
U_0e_2=(1,2,0)^T,\qquad
U_02e_3=(0,0,2)^T.
\]
After dropping the trivial modulus-\(1\) coordinate and reducing modulo \(6\), they are
\[
(3,0),\qquad (2,0),\qquad (0,2)
\quad\text{in }\mathbb Z_6\times\mathbb Z_6.
\]
The first two residues both lie in one \(\mathbb Z_6\) coordinate and generate the full subgroup because
\[
\gcd(3,2,6)=1;
\]
the third leaves \(\mathbb Z_6/\langle 2\rangle\cong\mathbb Z_2\). This exactly reproduces the augmented SNF results above. It also shows why the raw entries modulo \((2,3,6)\) cannot be treated coordinate-by-coordinate as already being invariant-factor coordinates: the Chinese-remainder combination of the raw \(\mathbb Z_2\) and \(\mathbb Z_3\) components appears as the single residue classes \(3\) and \(2\) in the transformed \(\mathbb Z_6\) coordinate.

---

### 3. Conditional RW-021 thresholds at \(h=2\)

RW-021 S1/S2 remain **conditional**: the lost historical definitions and the value and scope of \(M\) are not recovered, and no actual coefficient/occurrence table is invented.

At \(h=2\), under the conditional S2 threshold recorded in RW-020/RW-021—namely \(h\ge3\) for the eight-term configuration \(q=(1,2,2)\), equivalently failure of the strict inequality \(h>\max q_i\) when equality holds—the strict clause is recorded as **failed**. This strict failure is distinct from the occurrence-parity condition. Since occurrence and sign data are absent, the mod-\(2\) occurrence-parity condition remains **UNRESOLVED**, not failed.

### 4. Unresolved records and classification

The values \(c_1,\ldots,c_8\), the occurrence/sign table, and the exact seven-break quantity \(E\) remain UNRESOLVED. No table is invented. No formal \(3\)-cell is introduced, since no concrete \(H_2/H_1\) fusion has been witnessed.

This round consists of an isomorphism verification and exact finite SNF/counter-coordinate audit using existing integer-linear-algebra structure. It removes no witnessed obstruction and constructs no new structural lift. Certification/refutation is therefore recorded separately from R1/R2 and the move class is `neither`; this limited audit does not establish a universal additional rule.

```json
{
  "round": "RW-022",
  "selected_lift": null,
  "alternative_lifts": [],
  "new_terms": [
    "stabilized ambient automorphism",
    "augmented-cokernel presentation invariance",
    "raw-versus-SNF residue audit",
    "certification/refutation outside R1/R2"
  ],
  "claims": [
    {
      "id": "RW-022-C1",
      "status": "PROVED",
      "text": "Let D=diag(1,2,6) and U1=[[1,0,0],[0,1,0],[0,3,1]]. Then det U1=1 and U1(col(D))=col(D). Therefore replacing appended columns C by U1^{-1}C leaves the cokernel isomorphic, via multiplication by U1."
    },
    {
      "id": "RW-022-C2",
      "status": "CHECKED",
      "text": "For C=[(0,1,1)^T,(0,0,2)^T], both [D|C] and [D|U1^{-1}C] have determinantal divisors (1,1,2), SNF diag(1,1,2), and cokernel Z_2. Exact 3x3-minor gcds are gcd(12,2,4,-6,0,2)=2 and gcd(12,-4,4,-6,0,2)=2."
    },
    {
      "id": "RW-022-C3",
      "status": "PROVED",
      "text": "With U0=[[-1,1,0],[-3,2,0],[0,0,1]] and V0=[[1,-3,0],[1,-2,0],[0,0,1]], det U0=det V0=1 and U0 diag(2,3,6) V0=diag(1,6,6); appended columns transform by U0 only."
    },
    {
      "id": "RW-022-C4",
      "status": "CHECKED",
      "text": "For D0=diag(2,3,6), appending e1,e2 gives determinantal divisors (1,1,6), SNF diag(1,1,6), cokernel Z_6; adding 2e3 gives (1,1,2), SNF diag(1,1,2), cokernel Z_2."
    },
    {
      "id": "RW-022-C5",
      "status": "PROVED",
      "text": "Raw residues modulo (2,3,6) are coordinates in Z_2+Z_3+Z_6, not invariant-factor coordinates. In SNF coordinates (1,6,6), U0(e1),U0(e2),U0(2e3) reduce to (3,0),(2,0),(0,2) in Z_6^2; gcd(3,2,6)=1 kills the first cyclic factor while 2 leaves Z_2 in the second."
    },
    {
      "id": "RW-022-C6",
      "status": "CHECKED",
      "text": "Conditional only on the RW-020/RW-021 recorded S2 convention, h=2 fails the strict threshold h>=3 for q=(1,2,2), equivalently strict h>max(q_i) fails at equality. No recovery of the lost M or historical coefficient definitions is claimed."
    },
    {
      "id": "RW-022-C7",
      "status": "UNRESOLVED",
      "text": "The mod-2 occurrence-parity condition remains unresolved because the occurrence, sign, and modulus table is absent; it is distinct from the checked strict h=2 failure."
    },
    {
      "id": "RW-022-C8",
      "status": "UNRESOLVED",
      "text": "c1 through c8 and the exact seven-break E remain unresolved; no table or historical coefficient values were invented."
    },
    {
      "id": "RW-022-C9",
      "status": "CHECKED",
      "text": "No formal 3-cell was introduced and no H2/H1 fusion was witnessed in this round."
    }
  ],
  "countermodels": [
    "diag(2,3,6) is a concrete countermodel to treating a diagonal list or raw coordinate residues as invariant-factor coordinates: its SNF is diag(1,6,6), and appended e1,e2 behave in transformed coordinates as residues 3 and 2 in one Z_6 coordinate."
  ],
  "operads": [
    {
      "name": "AugmentedCokernelPresentationInvariance",
      "scope": "Finite-rank free abelian presentations [D|C] with finitely many appended columns, compared by left GL_m(Z), right generator changes of D, and ambient automorphisms stabilizing col(D); invariant factors obtained from determinantal divisors or SNF.",
      "evidence": "RW-022: U1 stabilizes col(diag(1,2,6)) and both [D|C] and [D|U1^{-1}C] have determinantal divisors (1,1,2); explicit U0,V0 transform diag(2,3,6) to diag(1,6,6), with augmented cokernels Z_6 and Z_2 confirmed in both presentations.",
      "open_obligations": "Test general non-stabilizing left changes in the paired form [UD|UC], rank-deficient bases and free parts, non-diagonal bases, and more than three appended columns."
    }
  ],
  "antibodies": [
    {
      "name": "RawDiagonalResidues-Not-InvariantFactorCoordinates",
      "scope": "Diagonal integer bases not in divisibility-chain form, such as diag(2,3,6), or other non-SNF ambient coordinates with appended columns.",
      "evidence": "diag(2,3,6) has SNF diag(1,6,6). Appended e1,e2 have raw residues (1,0,0),(0,1,0) modulo (2,3,6) but U0-residues 3,2 in a single Z_6 coordinate, with gcd(3,2,6)=1; augmented SNFs are (1,1,6) for two columns and (1,1,2) after adding 2e3.",
      "open_obligations": "Extend audit to non-diagonal and rank-deficient bases, and keep the left ambient transformation on appended columns distinct from right generator changes of the base columns."
    }
  ],
  "move_class": "neither",
  "move_class_note": "This round verifies presentation invariance and audits/refutes a coordinate misreading using already available integer SNF structure. It neither removes an obstruction nor constructs a structure; certification/refutation is recorded separately and does not establish a universal non-R1/R2 rule.",
  "ledger_line": "RW-022 [neither]: U1 stabilizes diag(1,2,6); Δ=(1,1,2) for [D|C] and [D|U1^-1 C], cokernel Z2. diag(2,3,6) SNF (1,6,6); 2/3 cols give Δ=(1,1,6)/(1,1,2). Raw residues not invariant coords. h=2 strict fail; parity/c/E unresolved.",
  "open_obligations": [
    "Test general non-stabilizing ambient changes using the paired covariance [D|C] -> [UD|UC] and give a concrete failure counterexample for [D|U^{-1}C] when U does not stabilize col(D).",
    "Extend augmented-SNF audits to rank-deficient and non-diagonal bases, free parts, and more than three appended columns.",
    "Keep RW-021 S1/S2 conditional and do not claim recovery of the lost historical M or coefficient definitions.",
    "Occurrence-parity condition remains unresolved until an occurrence/sign/modulus table is supplied.",
    "Keep c1 through c8 and the exact seven-break E unresolved in this transcript.",
    "Do not introduce a 3-cell without a concretely witnessed H2/H1 fusion.",
    "Determine whether certification/refutation remains a genuine non-R1/R2 operation beyond this limited finite audit."
  ],
  "next_prompt": "ROUND RW-023: COVARIANCE BEYOND THE STABILIZER AND RANK-DEFICIENT AUGMENTATION. (1) State and prove the paired covariance rule [D|C] -> [U D|U C] for U in GL_m(Z). Then provide a 3-row integer base D and explicit appended column c and explicit unimodular U such that col(D) is NOT U-stable, and compute the cokernels of [D|U^{-1}c] and [D|c] to show explicitly that replacing appended columns alone by U^{-1} need not preserve the cokernel. (2) Audit one rank-deficient base, for example D=[[1,0],[0,2],[0,0]] as three ambient coordinates generated by (1,0,0),(0,2,0), append two and then three explicit columns, and compute exact determinantal divisors, SNF, free rank, and torsion. (3) Keep RW-021 S1/S2 conditional and do not recover or invent M; keep h=2 strict failure separate from the unresolved occurrence-parity condition. (4) Keep c1..c8 and seven-break E UNRESOLVED; invent no table; introduce no 3-cell without witnessed H2/H1 fusion. Report exact numbers, JSON claims, at most one operad and one antibody, and classify certification/refutation separately from R1/R2."
}
```

## RW-023 — Covariance beyond the stabilizer and rank-deficient augmentation

Let \(D\in\mathbb Z^{m\times r}\), \(C\in\mathbb Z^{m\times k}\), and write
\[
\operatorname{col}_{\mathbb Z}[D\mid C]=D\mathbb Z^r+C\mathbb Z^k\subseteq \mathbb Z^m,
\qquad
\operatorname{Coker}[D\mid C]=\mathbb Z^m/\operatorname{col}_{\mathbb Z}[D\mid C].
\]

### 1. Paired covariance and the failure of changing appended columns alone

#### Paired covariance

**Claim (PROVED).** For every \(U\in \mathrm{GL}_m(\mathbb Z)\),
\[
\operatorname{Coker}[D\mid C]\cong \operatorname{Coker}[UD\mid UC].
\]

Indeed, let \(L=D\mathbb Z^r+C\mathbb Z^k\). Then
\[
\operatorname{col}[UD\mid UC]
=UD\mathbb Z^r+UC\mathbb Z^k=U(L).
\]
Multiplication by \(U\) induces a well-defined map
\[
\mathbb Z^m/L\longrightarrow \mathbb Z^m/U(L),\qquad x+L\longmapsto Ux+U(L).
\]
Because \(U\) is an automorphism of \(\mathbb Z^m\), this map is a group isomorphism, with inverse induced by \(U^{-1}\). No saturation, full rank, or stabilizer condition on \(L\) is required. The pairing is essential: both the base columns and appended columns must be transformed together.

#### Counterexample to replacing only appended columns

Take the three-row base
\[
D=\begin{pmatrix}1&0\\0&2\\0&0\end{pmatrix},
\]
with columns \(d_1=(1,0,0)^T\), \(d_2=(0,2,0)^T\). Thus
\[
L=\operatorname{col}_{\mathbb Z}(D)=\{(a,2b,0)^T:a,b\in\mathbb Z\}.
\]
Let
\[
U=\begin{pmatrix}1&0&0\\0&1&0\\1&0&1\end{pmatrix},
\qquad
\det U=1,
\qquad
U^{-1}=\begin{pmatrix}1&0&0\\0&1&0\\-1&0&1\end{pmatrix}.
\]
Now
\[
Ue_1=(1,0,1)^T\notin L
\]
because its third coordinate is nonzero. Hence \(L\) is not \(U\)-stable.

Let the local appended column be \(c=e_1=(1,0,0)^T\). This is only the appended column of this round, not any historical seven-break coefficient.

First,
\[
[D\mid c]=[d_1\mid d_2\mid e_1]
=\begin{pmatrix}1&0&1\\0&2&0\\0&0&0\end{pmatrix}
\]
has rank \(2\), determinantal divisors \(\Delta_1=1,\Delta_2=2\), SNF \((1,2)\), and therefore
\[
\operatorname{Coker}[D\mid c]\cong \mathbb Z\oplus \mathbb Z/2\mathbb Z.
\]
Its free rank is \(1\).

On the other hand,
\[
U^{-1}c=U^{-1}e_1=(1,0,-1)^T,
\]
so
\[
[D\mid U^{-1}c]
=\begin{pmatrix}1&0&1\\0&2&0\\0&0&-1\end{pmatrix}.
\]
Its determinant is \(-2\). It has \(\Delta_1=1\), and the minor using rows \(1,3\) and columns \(1,3\) is
\[
\det\begin{pmatrix}1&1\\0&-1\end{pmatrix}=-1,
\]
so \(\Delta_2=1\), while \(\Delta_3=2\). Thus its SNF is \((1,1,2)\), and
\[
\operatorname{Coker}[D\mid U^{-1}c]\cong \mathbb Z/2\mathbb Z,
\]
with free rank \(0\).

Therefore replacing appended columns alone by \(U^{-1}\) need not preserve even the free rank:
\[
\boxed{
\operatorname{Coker}[D\mid c]\cong\mathbb Z\oplus\mathbb Z/2\mathbb Z
\quad\not\cong\quad
\operatorname{Coker}[D\mid U^{-1}c]\cong\mathbb Z/2\mathbb Z.
}
\]
By contrast, paired covariance gives, with \(Uc=Ue_1=(1,0,1)^T\),
\[
[UD\mid Uc]
=
\begin{pmatrix}
1&0&1\\
0&2&0\\
1&0&1
\end{pmatrix},
\]
whose SNF is again \((1,2)\) with rank \(2\), hence cokernel \(\mathbb Z\oplus\mathbb Z/2\mathbb Z\), as required. A sufficient condition for preserving the cokernel under changing appended columns by \(U^{-1}\) is that \(L\) be \(U\)-stable; this example shows that the condition cannot simply be omitted.

### 2. Rank-deficient augmented-base audit

Use again
\[
D=\begin{pmatrix}1&0\\0&2\\0&0\end{pmatrix},
\]
now appending explicit columns
\[
a=\begin{pmatrix}0\\0\\2\end{pmatrix},\qquad
b=\begin{pmatrix}0\\2\\3\end{pmatrix},\qquad
d=\begin{pmatrix}0\\1\\0\end{pmatrix}.
\]
These names are local and are deliberately not \(c_1,\dots,c_8\).

For an integer matrix, \(\Delta_k\) denotes the gcd of all \(k\times k\) minors, with \(\Delta_0=1\); the nonzero SNF entries are \(s_i=\Delta_i/\Delta_{i-1}\) up to rank. For a matrix of rank \(r\) and \(m\) rows, the cokernel has free rank \(m-r\).

| Matrix | Rank | Determinantal divisors | Nonzero SNF | Free rank | Torsion |
|---|---:|---|---|---:|---|
| \(D\) | 2 | \((\Delta_1,\Delta_2)=(1,2)\) | \((1,2)\) | 1 | \(\mathbb Z/2\) |
| \([D\mid a,b]\) | 3 | \((1,1,2)\) | \((1,1,2)\) | 0 | \(\mathbb Z/2\) |
| \([D\mid a,b,d]\) | 3 | \((1,1,1)\) | \((1,1,1)\) | 0 | trivial |

Exact checks:

- For \(D\), the entry gcd is \(1\) and the only possible nonzero \(2\times2\) minor is \(\det\mathrm{diag}(1,2)=2\). Hence \(\mathbb Z^3/L\cong\mathbb Z\oplus\mathbb Z/2\).

- For \([D\mid a,b]\), in the last two coordinates the added vectors are \((0,2)\) and \((2,3)\). The relevant \(2\times2\) minors associated with \(d_1\) are \(2,3\), so \(\Delta_2=1\). With \(d_1\), the three \(3\times3\) determinants from pairs among \(d_2=(2,0),a=(0,2),b=(2,3)\) have absolute values
  \[
  4,\quad 6,\quad 4,
  \]
  whose gcd is \(2\). Thus \((\Delta_1,\Delta_2,\Delta_3)=(1,1,2)\), SNF \((1,1,2)\), rank \(3\), cokernel \(\mathbb Z/2\).

- For \([D\mid a,b,d]\), the additional vector \(d=(1,0)\) in the last two coordinates introduces pair determinants \(2\) and \(3\) with \(a\) and \(b\). Together with the previous minors, their gcd is \(1\). Hence \(\Delta_1=\Delta_2=\Delta_3=1\), SNF \((1,1,1)\), and the quotient is trivial.

Thus appending two columns removes the free summand but leaves \(\mathbb Z/2\); appending the third column kills the residual torsion. The result is governed by the combined column subgroup, not by the base SNF alone.

### 3. Historical conditional results and unresolved items

- RW-021 S1/S2 remain conditional. The lost historical definitions of \(M\) and its coefficient conventions are neither recovered nor invented here.
- The \(h=2\) strict failure is retained separately from the occurrence-parity question; it does not imply anything about that unresolved parity condition.
- The historical \(c_1,\dots,c_8\), occurrence/sign/modulus data, and the exact seven-break value \(E\) remain **UNRESOLVED**. No table has been invented.
- No \(3\)-cell is introduced: no concrete \(H_2/H_1\) fusion has been witnessed.

### 4. R1/R2 classification and certification

The paired covariance result is a proof about existing presentations; the non-stabilizer example is a refutation of an overbroad substitution; the determinantal-divisor computation is an exact certification audit. These are recorded separately from R1/R2. They do not create a new engine structure, nor do they remove an obstruction in the engine's constructive sense. Thus:

\[
\texttt{move\_class}=\texttt{neither},
\]
as a certification/refutation move. Whether certification/refutation should count as an additional rule remains a scope-limited question, not a universal conclusion.

```json
{
  "round": "RW-023",
  "selected_lift": null,
  "alternative_lifts": [],
  "new_terms": [
    "paired ambient covariance of augmented presentations",
    "single-appended-column inverse substitution failure",
    "rank-deficient augmented determinantal-divisor audit"
  ],
  "claims": [
    {
      "id": "RW23-C1",
      "status": "PROVED",
      "text": "For D in Z^{m x r}, C in Z^{m x k}, and U in GL_m(Z), there is a group isomorphism Z^m/(col D + col C) -> Z^m/(col UD + col UC) induced by multiplication by U. No rank or stabilizer condition is needed."
    },
    {
      "id": "RW23-C2",
      "status": "CHECKED",
      "text": "With D=[[1,0],[0,2],[0,0]] and U=[[1,0,0],[0,1,0],[1,0,1]], det U=1 and Ue1=(1,0,1) is not in col(D), so col(D) is not U-stable."
    },
    {
      "id": "RW23-C3",
      "status": "CHECKED",
      "text": "For c=e1, Coker[D|c] has SNF (1,2), free rank 1, and is Z plus Z/2; Coker[D|U^{-1}c] has SNF (1,1,2), free rank 0, and is Z/2. Thus single-column replacement by U^{-1} need not preserve the cokernel."
    },
    {
      "id": "RW23-C4",
      "status": "CHECKED",
      "text": "The base D=[[1,0],[0,2],[0,0]] has (Delta1,Delta2)=(1,2), rank 2, free cokernel rank 1, and torsion Z/2."
    },
    {
      "id": "RW23-C5",
      "status": "CHECKED",
      "text": "Appending a=(0,0,2)^T and b=(0,2,3)^T gives (Delta1,Delta2,Delta3)=(1,1,2), SNF (1,1,2), rank 3, free rank 0, torsion Z/2."
    },
    {
      "id": "RW23-C6",
      "status": "CHECKED",
      "text": "Appending also d=(0,1,0)^T gives (Delta1,Delta2,Delta3)=(1,1,1), SNF (1,1,1), rank 3, free rank 0, and trivial torsion."
    },
    {
      "id": "RW23-C7",
      "status": "UNRESOLVED",
      "text": "RW-021 S1/S2 remain conditional; the historical M and its coefficient definitions remain unrecovered and have not been invented."
    },
    {
      "id": "RW23-C8",
      "status": "CHECKED",
      "text": "The h=2 strict failure is kept separate from the occurrence-parity question; the latter remains unresolved."
    },
    {
      "id": "RW23-C9",
      "status": "UNRESOLVED",
      "text": "Historical c1 through c8, their occurrence/sign/modulus data, and the exact seven-break E remain unresolved; no replacement table was invented."
    },
    {
      "id": "RW23-C10",
      "status": "CHECKED",
      "text": "No 3-cell was introduced because no concrete H2/H1 fusion was witnessed."
    },
    {
      "id": "RW23-C11",
      "status": "CHECKED",
      "text": "This round is classified as neither under R1/R2; proof, counterexample, and exact SNF certification are recorded separately from obstruction removal and structure construction."
    }
  ],
  "countermodels": [
    "Take D=[[1,0],[0,2],[0,0]], c=(1,0,0)^T, and U=[[1,0,0],[0,1,0],[1,0,1]]. Then col(D) is not U-stable, while Coker[D|c]=Z+Z/2 and Coker[D|U^{-1}c]=Z/2. This refutes unconditional replacement of appended columns alone by U^{-1}."
  ],
  "operads": [
    {
      "name": "RankDeficientAugmentedSubgroupAudit",
      "scope": "Finite integer matrices with possible rank deficiency, finitely many appended columns, and exact cokernel computation via determinantal divisors or SNF; paired ambient coordinate changes use U in GL_m(Z).",
      "evidence": "RW-023 exact two- and three-column augmentation of a three-row rank-two base, recovering free rank and torsion changes.",
      "open_obligations": "More than three appended columns, arbitrary non-diagonal rank-deficient bases, exact criteria for subgroup equality versus abstract cokernel isomorphism without stabilizer, and non-unimodular presentation changes if ever needed."
    }
  ],
  "antibodies": [
    {
      "name": "Paired-Ambient-Basis-Not-Single-Appended-Inverse",
      "scope": "Augmented integer presentations [D|C] under U in GL_m(Z), especially when col(D) is not U-stable.",
      "evidence": "RW-023 counterexample with D as above, c=e1, yielding Z+Z/2 versus Z/2 under U^{-1} c only, while paired [UD|Uc] preserves the cokernel.",
      "open_obligations": "Characterize exactly when L+Zc and L+Z(U^{-1}c) generate the same subgroup or merely isomorphic cokernels, and extend the criterion to multiple appended columns."
    }
  ],
  "move_class": "neither",
  "move_class_note": "The round consists of a proof of paired covariance, a refutation of an overbroad single-column substitution, and exact deterministic SNF checks. These are certification/refutation operations, not structure construction or engine-obstruction removal.",
  "ledger_line": "RW-023 [neither]: paired [D|C]->[UD|UC] proved; non-stable U: [D|e1]=Z+Z2 vs [D|U^-1e1]=Z2; rank-def D audit at 0/2/3 appended cols; RW-021 conditional; c1..c8/E and parity unresolved; no 3-cell.",
  "open_obligations": [
    "Keep RW-021 S1/S2 conditional and do not recover or invent the lost historical M or its coefficient conventions.",
    "Keep historical c1 through c8 and the exact seven-break E unresolved; supply actual occurrence/sign/modulus data before evaluating them.",
    "Keep the h=2 strict failure separate from the unresolved occurrence-parity condition.",
    "Do not introduce a 3-cell without a concretely witnessed H2/H1 fusion.",
    "Characterize exactly when replacing appended columns by U^{-1} preserves the generated subgroup or only the abstract cokernel type without U-stability of col(D), including multiple appended columns.",
    "Extend rank-deficient augmented-SNF audits to arbitrary non-diagonal bases and more than three appended columns."
  ],
  "next_prompt": "ROUND RW-024: COKERNEL EQUALITY WITHOUT STABILIZER AND MORE-THAN-THREE-COLUMN AUDIT. (1) Let D be m x r, L=col_Z(D), c in Z^m, and U in GL_m(Z). Prove that L+Z c = L+Z U^{-1}c iff, in G=Z^m/L, the class [U^{-1}c] belongs to Z[c] and [c] belongs to Z[U^{-1}c]. Distinguish subgroup equality from mere abstract isomorphism of quotients; give explicit finite-rank examples of equality and inequality, and if possible an isomorphic-but-inequal pair. (2) For C with two appended columns under a non-stabilizing U, state the exact generated-subgroup equality criterion and confirm contrast with the always-valid paired covariance [D|C] -> [UD|UC]. (3) Choose an explicit 4-row non-diagonal rank-deficient integer D and append 2, 3, and 4 explicit columns cumulatively; compute exact determinantal divisors, SNF, free rank, and torsion for each stage. Test when outcomes are determined by the base SNF alone versus combined residues. (4) Keep RW-021 S1/S2 conditional; recover or invent no M; keep h=2 strict failure separate from unresolved occurrence parity. Keep historical c1..c8 and seven-break E UNRESOLVED; invent no table; introduce no 3-cell absent witnessed H2/H1 fusion. Report certification/refutation separately from R1/R2 and give move_class."
}
```

## 1. Exact equality criterion under a non-stabilizing change of coordinates

Let \(D\in\operatorname{Mat}_{m\times r}(\mathbb Z)\), \(L=\operatorname{col}_{\mathbb Z}(D)\le \mathbb Z^m\), and let
\[
G=\mathbb Z^m/L,\qquad \pi:\mathbb Z^m\twoheadrightarrow G.
\]
For \(c\in\mathbb Z^m\) and \(U\in\mathrm{GL}_m(\mathbb Z)\), put \(d=U^{-1}c\).

The quotient map sends the ambient subgroups \(L+\mathbb Zc\) and \(L+\mathbb Zd\) onto the cyclic subgroups generated by \(\bar c=\pi(c)\) and \(\bar d=\pi(d)\) in \(G\). Moreover,
\[
\pi^{-1}\bigl(\mathbb Z\bar c\bigr)=L+\mathbb Zc,\qquad
\pi^{-1}\bigl(\mathbb Z\bar d\bigr)=L+\mathbb Zd.
\]
Consequently,
\[
\boxed{\ L+\mathbb Zc=L+\mathbb Zd
\iff
\bar d\in\mathbb Z\bar c\ \text{and}\ \bar c\in\mathbb Z\bar d .\ }
\]
Equivalently, there exist integers \(a,b\) such that
\[
d-ac\in L,\qquad c-bd\in L.
\]
No invertibility of \(a\) or \(b\) is required: both elements may, for example, be generators of the same cyclic torsion subgroup of order \(N\).

This is equality of ambient subgroups, not abstract isomorphism of quotients. If the ambient subgroups are equal, then the quotients are of course identical as quotients of \(\mathbb Z^m\). The converse fails because different embedded subgroups can give isomorphic cokernels.

### Examples

**Equality without \(U\)-stability.** Take
\[
m=2,\quad D=\binom{0}{2},\quad L=\mathbb Z(0,2),\quad
U=\begin{pmatrix}1&1\\0&1\end{pmatrix},\quad
U^{-1}=\begin{pmatrix}1&-1\\0&1\end{pmatrix}.
\]
Let \(c=(1,2)^T\). Then \(d=U^{-1}c=(-1,2)^T\), and
\[
d+c=(0,4)\in L.
\]
Thus \(\bar d=-\bar c\) in \(G\), so the generated cyclic subgroups and the ambient subgroups \(L+\mathbb Zc=L+\mathbb Zd\) coincide. But
\[
U(0,2)^T=(2,2)^T\notin L,
\]
so \(U\) does not stabilize \(L\). Equality therefore does not require stabilizer invariance.

**Inequality with the same \(L,U\).** Let \(c=(0,1)^T\). Then \(d=(-1,1)^T\) and
\[
L+\mathbb Zc=(0,\mathbb Z),\qquad
L+\mathbb Zd=\bigl\langle (0,2),(-1,1)\bigr\rangle .
\]
The second subgroup has determinant \(2\), so it has index \(2\) in \(\mathbb Z^2\). The quotients are respectively
\[
\mathbb Z^2/\bigl(L+\mathbb Zc\bigr)\cong\mathbb Z,
\qquad
\mathbb Z^2/\bigl(L+\mathbb Zd\bigr)\cong\mathbb Z_2.
\]
Here neither subgroup equality nor abstract quotient isomorphism holds.

**Isomorphic quotients with unequal embedded subgroups.** Take
\[
D=\begin{pmatrix}2&0\\0&2\end{pmatrix},\quad L=2\mathbb Z^2,\quad
U=\begin{pmatrix}1&1\\0&1\end{pmatrix},\quad
c=(0,1)^T,\quad d=U^{-1}c=(-1,1)^T.
\]
Modulo \(2\mathbb Z^2\), the classes are \((0,1)\) and \((1,1)\) in \((\mathbb Z_2)^2\). Their generated subgroups are distinct:
\[
\langle(0,1)\rangle\ne\langle(1,1)\rangle.
\]
Hence \(L+\mathbb Zc\ne L+\mathbb Zd\). Nevertheless both quotients have order \(2\):
\[
\mathbb Z^2/(L+\mathbb Zc)\cong\mathbb Z_2\cong
\mathbb Z^2/(L+\mathbb Zd).
\]
This is the required isomorphic-but-unequal counterexample.

## 2. Two appended columns and paired covariance

Let \(C=[c_1\ c_2]\in\operatorname{Mat}_{m\times2}(\mathbb Z)\), and let
\[
C'=U^{-1}C=[c'_1\ c'_2],\qquad c'_i=U^{-1}c_i.
\]
Put \(H=\langle \bar c_1,\bar c_2\rangle\le G\) and
\(H'=\langle \bar c'_1,\bar c'_2\rangle\le G\). Then
\[
\boxed{\ L+\operatorname{col}_{\mathbb Z}(C)
=
L+\operatorname{col}_{\mathbb Z}(U^{-1}C)
\iff H=H'.\ }
\]
Explicitly, this holds iff every column of \(U^{-1}C\) lies in
\(L+\operatorname{col}_{\mathbb Z}(C)\), and every column of \(C\) lies in
\(L+\operatorname{col}_{\mathbb Z}(U^{-1}C)\). Equivalently, there exist integer matrices
\[
A,B\in\operatorname{Mat}_{2\times2}(\mathbb Z),\qquad
X,Y\in\operatorname{Mat}_{r\times2}(\mathbb Z),
\]
such that
\[
\boxed{\ U^{-1}C=CA+DX,\qquad C=U^{-1}CB+DY.\ }
\]
The matrices \(A,B\) need not be invertible; they express mutual containment of two generated subgroups.

This must be contrasted with the always-valid paired covariance
\[
[D\mid C]\longmapsto[UD\mid UC]=U[D\mid C].
\]
Since \(U\in\mathrm{GL}_m(\mathbb Z)\), left multiplication is an automorphism of the ambient lattice. It maps the whole column lattice to another ambient lattice and gives an isomorphism of cokernels, and it leaves all determinantal divisors and Smith invariants unchanged. In contrast, keeping \(D\) fixed and replacing only \(C\) by \(U^{-1}C\) does not multiply the entire column lattice by one ambient automorphism; equality then requires the residue-subgroup criterion above.

## 3. A four-row, non-diagonal, rank-deficient audit

Take the \(4\times4\) integer matrix with columns
\[
\begin{aligned}
d_1&=(1,1,0,0)^T,&d_2&=(1,3,0,0)^T,\\
d_3&=(0,0,1,0)^T,&d_4&=(2,4,0,0)^T=d_1+d_2 .
\end{aligned}
\]
Thus
\[
D=\begin{pmatrix}
1&1&0&2\\
1&3&0&4\\
0&0&1&0\\
0&0&0&0
\end{pmatrix}.
\]
It is non-diagonal and \(\operatorname{rank}D=3<4\). Its column lattice consists of those vectors whose first two coordinates have equal parity and whose third coordinate is arbitrary, with fourth coordinate \(0\):
\[
L=\{(x,y,z,0):x\equiv y\pmod 2\}.
\]
Hence
\[
\mathbb Z^4/L\cong \mathbb Z_2(q)\oplus\mathbb Z(w),
\]
where \(q\) records \(x-y\bmod 2\) and \(w\) is the fourth coordinate.

Append cumulatively
\[
\begin{aligned}
v_1&=(1,0,0,0)^T,&v_2&=(0,1,0,0)^T,\\
v_3&=(0,0,0,6)^T,&v_4&=(0,0,0,2)^T.
\end{aligned}
\]
Let \(A_2=[D\mid v_1,v_2]\), \(A_3=[D\mid v_1,v_2,v_3]\), and
\(A_4=[D\mid v_1,v_2,v_3,v_4]\). Let \(\Delta_i\) denote the gcd of all \(i\times i\) minors, with \(\Delta_i=0\) beyond the rank.

\[
\begin{array}{c|c|c|c|c}
\text{matrix}&\text{rank}&(\Delta_1,\Delta_2,\Delta_3,\Delta_4)
&\text{nonzero SNF entries}&\text{cokernel}\\
\hline
D&3&(1,1,2,0)&(1,1,2)&\mathbb Z\oplus\mathbb Z_2\\
A_2&3&(1,1,1,0)&(1,1,1)&\mathbb Z\\
A_3&4&(1,1,1,6)&(1,1,1,6)&\mathbb Z_6\\
A_4&4&(1,1,1,2)&(1,1,1,2)&\mathbb Z_2
\end{array}
\]

The checks follow both from minors and from quotient residues:

- For \(D\), a \(2\times2\) minor is \(1\) (using \(d_1\) and \(d_3\)), while every \(3\times3\) minor is even and one equals \(2\), so \(\Delta_1=\Delta_2=1,\Delta_3=2\).
- In \(G=\mathbb Z_2(q)\oplus\mathbb Z(w)\), both \(v_1\) and \(v_2\) map to \(q\). They generate the whole \(\mathbb Z_2\), so appending them leaves only the free \(w\)-direction: coker \(A_2\cong\mathbb Z\). In particular \(\Delta_3(A_2)=1\).
- Appending \(v_3\). The class of \(v_3\) is \(6w\), so quotienting the remaining free copy of \(\mathbb Z\) by \(6\mathbb Z\) gives \(\mathbb Z_6\); hence \(\Delta_4(A_3)=6\).
- Appending \(v_4\). The class is \(2w\), and \(\gcd(6,2)=2\), so the final quotient is \(\mathbb Z_2\) and \(\Delta_4(A_4)=2\).

### What base SNF alone can and cannot determine

The base SNF gives only the abstract group
\[
G=\mathbb Z^4/L\cong\mathbb Z_2\oplus\mathbb Z.
\]
It does not determine the image of appended columns. For example, with the same \(D\), appending instead
\[
(2,0,0,0)^T,\qquad (0,2,0,0)^T
\]
adds only elements already in \(L\); the quotient remains
\(\mathbb Z_2\oplus\mathbb Z\), with SNF entries \((1,1,2)\), rather than
\(\mathbb Z\), with entries \((1,1,1)\), as for \(v_1,v_2\).

More generally, once \(D\) is fixed, the cokernel of \([D\mid C]\) is the quotient
\[
G\big/\langle\,\bar c_1,\ldots,\bar c_k\,\rangle .
\]
Thus its free rank and torsion are determined by the abstract group \(G\) together with the actual generated subgroup of residues of the appended columns. The list of invariant factors of \(D\) alone is insufficient. It determines the answer only when the appended subgroup is already specified in an \(\operatorname{Aut}(G)\)-invariant way, or when it is trivial/full, or when additional order information forces a unique subgroup class. Individual scalar sums or individual cyclic types do not in general suffice; the jointly generated residue subgroup is essential.

## 4. Classification, certification, and unresolved items

The exact criterion, the counterexamples, and the determinantal-divisor table are certification/refutation results. In particular:

- certification: the mutual-membership criterion and the two-column matrix criterion are proved;
- refutation: abstract cokernel isomorphism does not imply ambient subgroup equality, and base SNF alone does not generally determine an augmented cokernel;
- no new lift is selected, and no 3-cell is introduced;
- RW-021 S1/S2 remain conditional; no historical \(M\) is recovered or invented;
- the h=2 strict failure remains separate from unresolved occurrence parity;
- historical \(c_1,\ldots,c_8\) and the seven-break \(E\) remain UNRESOLVED and no table is invented.

In the R1/R2 test, this round supplies no new structural repair of a witnessed obstruction and no new structure construction. Proof, exact example construction, and SNF certification are being recorded separately from R1/R2; hence the move class is `neither`. This remains scope-limited and does not establish that certification/refutation is universally a third rule.

```json
{
  "round": "RW-024",
  "selected_lift": null,
  "alternative_lifts": [],
  "new_terms": [
    "ambient cyclic-subgroup equality criterion",
    "generated residue-subgroup criterion",
    "combined-residue augmentation audit",
    "embedding-sensitive cokernel equality"
  ],
  "claims": [
    {
      "id": "RW-024-C1",
      "status": "PROVED",
      "text": "For L=col(D), c in Z^m, U in GL_m(Z), and d=U^-1 c, one has L+Zc=L+Zd iff in G=Z^m/L the classes satisfy [d] in Z[c] and [c] in Z[d]."
    },
    {
      "id": "RW-024-C2",
      "status": "PROVED",
      "text": "For two appended columns C, equality L+col(C)=L+col(U^-1 C) is equivalent to mutual containment of the two generated residue subgroups in G, equivalently to integer matrices A,B,X,Y with U^-1 C=C A+D X and C=U^-1 C B+D Y."
    },
    {
      "id": "RW-024-C3",
      "status": "PROVED",
      "text": "Paired covariance [D|C] to [UD|UC] always preserves the cokernel up to isomorphism and preserves all determinantal divisors and Smith invariants because U is unimodular; this does not imply equality with [D|U^-1 C]."
    },
    {
      "id": "RW-024-C4",
      "status": "CHECKED",
      "text": "With L=Z(0,2), U=[[1,1],[0,1]], c=(1,2), d=(-1,2), L+Zc=L+Zd although U does not stabilize L; with c=(0,1), the two augmented quotients are Z and Z_2."
    },
    {
      "id": "RW-024-C5",
      "status": "CHECKED",
      "text": "For D=diag(2,2), U=[[1,1],[0,1]], c=(0,1), d=(-1,1), the ambient subgroups L+Zc and L+Zd are distinct but both quotients are Z_2, proving abstract quotient isomorphism does not imply subgroup equality."
    },
    {
      "id": "RW-024-C6",
      "status": "CHECKED",
      "text": "For the declared 4x4 rank-3 D and cumulative columns v1,v2,v3,v4, the augmented matrices have ranks and determinantal divisors (1,1,2,0), (1,1,1,0), (1,1,1,6), (1,1,1,2), with cokernels Z+Z2, Z, Z6, Z2 respectively."
    },
    {
      "id": "RW-024-C7",
      "status": "PROVED",
      "text": "The invariant factors of D alone do not generally determine the cokernel after appending columns; same D with odd-parity v1,v2 gives coker Z, while appending even vectors in L leaves coker Z+Z2."
    },
    {
      "id": "RW-024-C8",
      "status": "UNRESOLVED",
      "text": "Whether certification/refutation is universally a genuine operation outside R1 and R2 beyond this finite audit remains unresolved."
    },
    {
      "id": "RW-024-C9",
      "status": "UNRESOLVED",
      "text": "Historical c1 through c8, the seven-break E, and the occurrence-parity condition remain unresolved; no missing table or M is recovered or invented, and h=2 remains separate."
    }
  ],
  "countermodels": [
    "D=diag(2,2), U=[[1,1],[0,1]], c=(0,1), d=(-1,1): L+Zc and L+Zd are distinct but both cokernels are Z2.",
    "L=Z(0,2), U=[[1,1],[0,1]], c=(1,2), d=(-1,2): equality holds without U stabilizing L.",
    "Same L and U with c=(0,1), d=(-1,1): cokernels Z and Z2 are not even abstractly isomorphic.",
    "Same 4x4 D: appending odd-parity columns v1=(1,0,0,0), v2=(0,1,0,0) gives cokernel Z, while appending even columns in L leaves cokernel Z+Z2, refuting determination by base SNF alone."
  ],
  "operads": [
    {
      "name": "GeneratedResidueSubgroupAugmentation",
      "scope": "Finite free abelian ambient lattice Z^m with fixed column lattice L=col(D), arbitrary finite appended column list C, and comparison under U in GL_m(Z) or fixed-D augmentation.",
      "evidence": "RW-024 exact cyclic and two-column mutual-membership criteria; nonstabilizer and isomorphic-unequal examples; exact 4-row rank-deficient staged SNF audit.",
      "open_obligations": "Extend to arbitrary numbers of appended columns and general rank-deficient bases; classify when so-called base-SNF-only cases are Aut(G)-invariant; keep separate from any geometric or physical interpretation."
    },
    {
      "name": "CumulativeColumnSNFAudit",
      "scope": "Cumulative appending of columns to a fixed 4-row rank-deficient non-diagonal integer matrix, with exact determinantal divisors, free rank and torsion.",
      "evidence": "RW-024 D and stages v1,v2; v3; v4 giving SNF sequences (1,1,1,0), (1,1,1,6), (1,1,1,2).",
      "open_obligations": "Test more than four appended columns, non-redundant rank-deficient bases, and bases with equal SNF but different residue embeddings."
    }
  ],
  "antibodies": [
    {
      "name": "AbstractCokernelIsomorphism-Is-Not-Ambient-Subgroup-Equality",
      "scope": "Quotients of Z^m by embedded subgroups generated after fixing D and appending one or more columns.",
      "evidence": "RW-024 diag(2,2) example where distinct L+Zc and L+Zd yield isomorphic Z2 quotients.",
      "open_obligations": "Classify embedded subgroups with isomorphic cokernels in higher rank and with torsion; do not conflate equality with isomorphism in later rounds."
    },
    {
      "name": "BaseSNFAlone-Is-Not-Enough-For-AugmentedCokernel",
      "scope": "Augmentation of a fixed integer matrix D by specified integer columns, especially rank-deficient D.",
      "evidence": "RW-024 same D produces coker Z or Z+Z2 depending on parity residues of appended columns.",
      "open_obligations": "Determine exact Aut(G)-invariant special cases where the warning does not apply."
    },
    {
      "name": "PairedRowAction-Is-Not-FixedD-Covariance",
      "scope": "Comparisons of [D|C], [UD|UC], and [D|U^-1 C] under U in GL_m(Z).",
      "evidence": "RW-024 paired covariance proof and non-stabilizing U examples.",
      "open_obligations": "Keep ambient subgroup equality distinct from cokernel isomorphism under U when U does not preserve L."
    }
  ],
  "move_class": "neither",
  "move_class_note": "The round proves a criterion, supplies exact counterexamples, and audits determinantal divisors/SNF using existing abelian-lattice structure. No new structural lift or witnessed-defect repair occurs; certification/refutation is recorded separately and is only a scope-limited candidate outside R1/R2.",
  "ledger_line": "RW-024 [neither]: proved cyclic-subgroup iff and 2-col residue criterion; diamond iso-unequal; nonstable examples; 4x4 rank3 D audit A2/A3/A4 SNF (1,1,1,0),(1,1,1,6),(1,1,1,2); base SNF insufficient; historical unresolved.",
  "open_obligations": [
    "Extend the exact criterion and audit to arbitrary numbers of appended columns and general non-diagonal rank-deficient or non-saturated D.",
    "Characterize exactly when base SNF plus no residue data can determine an augmented cokernel, including Aut(G)-invariant subgroup conditions.",
    "Keep RW-021 S1/S2 conditional and do not recover or invent M.",
    "Keep historical c1 through c8 and the seven-break E UNRESOLVED; do not invent a missing occurrence or sign table.",
    "Keep the h=2 strict failure separate from unresolved occurrence parity.",
    "Do not introduce a 3-cell absent a concretely witnessed H2/H1 fusion.",
    "Determine whether certification/refutation remains a genuine non-R1/R2 operation beyond the present finite audit."
  ],
  "next_prompt": "ROUND RW-025: MULTI-COLUMN RESIDUE SUBGROUPS AND AUT(G)-INVARIANT CASES. (1) Extend RW-024 to k appended columns C in Mat_{m x k}(Z): prove exact necessary and sufficient membership conditions for L+col(C)=L+col(U^-1 C) under U in GL_m(Z), and give explicit examples for k>=3 where the two generated residue subgroups are unequal yet the two cokernels are isomorphic. (2) Give exact conditions under which the SNF or cokernel type of [D|C] can be inferred from the base SNF alone; separate cases where the appended subgroup is Aut(G)-invariant, trivial, full, or forced by order data from cases needing combined residues. (3) Use one explicit 4-row non-diagonal rank-deficient integer D with at least five appended columns cumulatively; compute exact determinantal divisors, SNF, free rank and torsion at every listed stage. Include a comparison with a second set of appended columns using the same D and another base D with equal SNF but different residues. (4) Continue the R1/R2 test: seek any operation that is genuinely neither obstruction removal nor structure construction, and distinguish certification/refutation from a possible new rule. Restrictions: keep RW-021 S1/S2 conditional; recover or invent no M; keep the h=2 strict failure separate from unresolved occurrence parity; keep historical c1..c8 and seven-break E UNRESOLVED; invent no table; introduce no 3-cell absent a witnessed H2/H1 fusion. End with the exact RECORD JSON including move_class and scope-limited reusable operads/antibodies."
}
```

## RW-025 — Multi-column residue subgroups and base-SNF insufficiency

Write \(D\in M_{m,n}(\mathbb Z)\), \(L=\operatorname{col}_{\mathbb Z}(D)\), \(G=\mathbb Z^m/L\), and let \(\pi:\mathbb Z^m\to G\) be the quotient map. For an appended matrix \(C=[c_1,\dots,c_k]\in M_{m,k}(\mathbb Z)\), define
\[
S(C)=\langle \pi(c_1),\dots,\pi(c_k)\rangle_{\mathbb Z}\le G.
\]
Then, as abelian groups,
\[
\operatorname{coker}[D\mid C]\cong G/S(C).
\]

### 1. Exact multi-column membership criterion

Let \(U\in \mathrm{GL}_m(\mathbb Z)\). Then
\[
L+\operatorname{col}(C)=L+\operatorname{col}(U^{-1}C)
\quad\Longleftrightarrow\quad
S(C)=S(U^{-1}C).
\]
This is equivalent to the following two finite integer solvability conditions: there exist
\[
X\in M_{n,k}(\mathbb Z),\quad Y\in M_{k,k}(\mathbb Z),
\]
and
\[
X'\in M_{n,k}(\mathbb Z),\quad Y'\in M_{k,k}(\mathbb Z)
\]
such that
\[
U^{-1}C=DX+CY,\qquad C=DX'+U^{-1}C\,Y'. \tag{1}
\]
Indeed, the left equation says every column of \(U^{-1}C\) lies in \(L+\operatorname{col}(C)\); the right equation gives the reverse inclusion. Equivalently, for each \(j\),
\[
\pi(U^{-1}c_j)\in S(C), \qquad \pi(c_j)\in S(U^{-1}C).
\]
If the quotient is finite or, more generally, if one first knows \(S'\subseteq S\) and equal subgroup order/rank data, the reverse inclusion may be replaced by the corresponding index/order equality; otherwise both inclusions are required.

If \(UL=L\), then \(U\) induces \(\bar U\in \mathrm{Aut}(G)\), and
\[
S(U^{-1}C)=\bar U^{-1}S(C).
\]
Consequently, in the \(U\)-stable case,
\[
L+\operatorname{col}(C)=L+\operatorname{col}(U^{-1}C)
\quad\Longleftrightarrow\quad
\bar U^{-1}S(C)=S(C).
\]
Without \(UL=L\), this simplification is invalid, although (1) remains exact.

**Explicit \(k=3\) example with unequal residue subgroups and isomorphic cokernels.** Take
\[
D=2I_3,\qquad
C=\begin{pmatrix}1&0&1\\0&1&1\\0&0&0\end{pmatrix},
\]
so \(L=2\mathbb Z^3\), \(G=(\mathbb Z/2)^3\). Let \(U\) swap coordinates \(1\) and \(3\). Then
\[
S(C)=\operatorname{span}_{\mathbb F_2}\{\bar e_1,\bar e_2\},\qquad
S(U^{-1}C)=\operatorname{span}_{\mathbb F_2}\{\bar e_3,\bar e_2\}.
\]
These planes are unequal: \(\bar e_1\in S(C)\setminus S(U^{-1}C)\), while \(\bar e_3\in S(U^{-1}C)\setminus S(C)\). Nevertheless both quotients are \(\mathbb Z/2\):
\[
G/S(C)\cong\mathbb Z/2,\qquad G/S(U^{-1}C)\cong\mathbb Z/2.
\]
Thus unequal generated residue subgroups can have isomorphic augmented cokernels. Conversely, the criterion (1), not merely equality of cokernel types, is required for equality of generated lattices.

### 2. When can the base SNF alone determine the augmented cokernel?

Let the available information constrain the appended subgroup to a class \(\mathcal H(G)\) of subgroups of \(G\). The base SNF alone determines the cokernel type exactly when
\[
G/H\cong G/H' \quad\text{for every }H,H'\in\mathcal H(G). \tag{2}
\]
This is the exact general condition; the following special cases separate the usual situations.

1. **Trivial appended subgroup.** If it is guaranteed that \(S(C)=0\), then \(G/S(C)\cong G\).  
2. **Full appended subgroup.** If it is guaranteed that \(S(C)=G\), then the augmented cokernel is zero.  
3. **Aut\((G)\)-invariance alone is not sufficient.** For
   \[
   G=\mathbb Z/4\oplus\mathbb Z/2,
   \]
   both \(2G=\langle 2e_1\rangle\) and the socle \(G[2]=\langle 2e_1,e_2\rangle\) are characteristic, hence Aut\((G)\)-invariant. But
   \[
   G/(2G)\cong (\mathbb Z/2)^2,\qquad
   G/G[2]\cong \mathbb Z/2.
   \]
   Thus knowing only that \(S(C)\) is characteristic does not determine the quotient. One must also know enough of its size/type, or verify (2) directly for the allowed characteristic subgroups.  
4. **Order data can still fail.** In \(G=(\mathbb Z/4)^2\), the two subgroups
   \[
   H_1=\langle e_1\rangle,\qquad H_2=\langle 2e_1,2e_2\rangle
   \]
   both have order \(4\), but
   \[
   G/H_1\cong \mathbb Z/4,\qquad G/H_2\cong(\mathbb Z/2)^2.
   \]
   Hence the order of the appended subgroup alone does not determine the quotient in a non-elementary finite abelian group. Position/residue data are needed.  
5. **Useful order-forced cases.** If \(G\) is finite cyclic, a subgroup is uniquely determined by its order, so \(|S(C)|\) determines \(G/S(C)\). If \(G\) is elementary abelian \(p\)-group, every subgroup of order \(p^s\) has quotient \((\mathbb Z/p)^{r-s}\). Also, whenever the resulting quotient order is squarefree, every abelian group of that order is cyclic, so the quotient type is forced. Trivial/full and prime quotient order are immediate subcases. These statements do not generally extend to groups with free summands or to non-elementary \(p\)-groups.  
6. **Free parts.** If \(G\cong\mathbb Z^r\oplus T\), finite torsion order data does not determine the rank of the image in the free quotient. Rank/image-intersection data, or actual residue classes, are additionally required.

### 3. Explicit four-row rank-deficient audit

Use the non-diagonal rank-three matrix
\[
D=\begin{pmatrix}
1&0&1&0\\
0&1&0&0\\
0&0&2&0\\
0&0&2&0
\end{pmatrix}.
\]
Its columns generate
\[
L_D=\langle e_1,e_2,2(e_3+e_4)\rangle,
\]
because the third column is \(e_1+2(e_3+e_4)\). Hence
\[
G_D=\mathbb Z^4/L_D\cong \mathbb Z\oplus\mathbb Z/2.
\]

Append cumulatively the five columns
\[
c_1=(0,0,2,0)^T,\quad
c_2=(0,0,1,1)^T,\quad
c_3=(0,0,2,2)^T,\quad
c_4=(0,0,4,0)^T,\quad
c_5=(0,0,1,0)^T.
\]
For a matrix \(A\), let \(\Delta_k(A)\) be the gcd of all \(k\times k\) minors, with \(\Delta_0=1\) and \(\Delta_k=0\) above its rank. The Smith diagonal entries satisfy \(s_k=\Delta_k/\Delta_{k-1}\). Exact results are:

| Matrix | Cumulative columns | Quotient \(G_D/S\) | SNF \((s_1,s_2,s_3,s_4)\) | \((\Delta_1,\Delta_2,\Delta_3,\Delta_4)\) | Free rank | Torsion |
|---|---|---|---|---|---|---|
| \(D\) | none | \(\mathbb Z\oplus\mathbb Z/2\) | \((1,1,2,0)\) | \((1,1,2,0)\) | 1 | \(\mathbb Z/2\) |
| \([D\mid c_1]\) | \(c_1\) | \((\mathbb Z/2)^2\) | \((1,1,2,2)\) | \((1,1,2,4)\) | 0 | \((\mathbb Z/2)^2\) |
| \([D\mid c_1,c_2]\) | \(c_1,c_2\) | \(\mathbb Z/2\) | \((1,1,1,2)\) | \((1,1,1,2)\) | 0 | \(\mathbb Z/2\) |
| \([D\mid c_1,c_2,c_3]\) | first three | \(\mathbb Z/2\) | \((1,1,1,2)\) | \((1,1,1,2)\) | 0 | \(\mathbb Z/2\) |
| \([D\mid c_1,\dots,c_4]\) | first four | \(\mathbb Z/2\) | \((1,1,1,2)\) | \((1,1,1,2)\) | 0 | \(\mathbb Z/2\) |
| \([D\mid c_1,\dots,c_5]\) | all five | \(0\) | \((1,1,1,1)\) | \((1,1,1,1)\) | 0 | trivial |

In the reduction to the \((e_3,e_4)\)-plane: \(c_1\) imposes \(2e_3\in L\), \(c_2\) imposes \(e_3+e_4\), \(c_3=2c_2\) in reduced coordinates, \(c_4=2c_1\)-multiple, and \(c_5\) supplies the odd free direction that kills the remaining \(\mathbb Z/2\).

Now compare a second five-column set
\[
g_j=(0,0,j,j)^T,\qquad j=1,\dots,5,
\]
on the **same** \(D\). Since \(g_1=(0,0,1,1)\) already enlarges \(2(e_3+e_4)\) to the primitive line \((e_3+e_4)\), the later multiples add nothing. Thus
\[
[D\mid g_1,\dots,g_5]:
\quad
\mathbb Z^4/L\cong\mathbb Z,\quad
\operatorname{SNF}=(1,1,1,0),\quad
(\Delta_1,\Delta_2,\Delta_3,\Delta_4)=(1,1,1,0),
\]
with free rank \(1\) and trivial torsion.

Finally take the base matrix
\[
D'=\begin{pmatrix}
1&0&0&0\\
0&1&0&0\\
0&0&2&0\\
0&0&0&0
\end{pmatrix},
\]
generating \(\langle e_1,e_2,2e_3\rangle\). Its SNF and determinant divisors agree with those of \(D\):
\[
\operatorname{SNF}(D')=(1,1,2,0),\qquad
(\Delta_1,\Delta_2,\Delta_3,\Delta_4)=(1,1,2,0),
\]
and also \(G_{D'}\cong\mathbb Z\oplus\mathbb Z/2\). Yet with the same appended set \(g_1,\dots,g_5\), the relations \(2e_3=0\) and \(e_3+e_4=0\) yield
\[
[D'\mid g_1,\dots,g_5]:
\quad G_{D'}/S\cong\mathbb Z/2,\quad
\operatorname{SNF}=(1,1,1,2),\quad
(\Delta_1,\Delta_2,\Delta_3,\Delta_4)=(1,1,1,2),
\]
with free rank \(0\) and torsion \(\mathbb Z/2\). Thus equal base SNF and the same appended columns can give different augmented quotients once the embedding of the base sublattice differs.

### 4. R1/R2 status

The general-\(k\) theorem (1) removes the prior restriction to cyclic/single-column residue criteria, while the subgroup quotient formulation \(S(C)\le G\) builds reusable structure. The examples certifying insufficiency of base SNF are truth/refutation checks. Such certification/refutation may trigger an obstruction report or a later construction, but by itself it is not yet an autonomous mathematical rule beyond R1/R2. No genuine isolated third progress rule was exhibited in this round; the round mixes R1, R2, and meta-level certification, so its classification is ambiguous. The status of protocol-level certification as a possible additional rule remains unresolved.

Nothing here introduces a metric, connection, physical gauge group, \(U(1)\), \(SU(2)\), or \(SU(3)\). Torsion factors such as \(\mathbb Z/2\) are finite algebraic invariant factors only. Historical \(c_1,\dots,c_8\) and the seven-break \(E\) remain untouched and unresolved.

```json
{
  "round": "RW-025",
  "selected_lift": null,
  "alternative_lifts": [],
  "new_terms": [
    "residue subgroup S(C)=<pi(c_j)> in G=Z^m/L",
    "GL_m lattice-membership witness equations",
    "Aut(G)-invariant appended subgroup",
    "base-SNF inference family criterion",
    "determinantal-divisor tuple (Delta_1,...,Delta_4)",
    "augmented-base SNF non-inference"
  ],
  "claims": [
    {
      "id": "RW25-C1",
      "status": "PROVED",
      "text": "For C in Mat_{m x k}(Z) and U in GL_m(Z), L+col(C)=L+col(U^-1 C) iff S(C)=S(U^-1 C) in G=Z^m/L, equivalently iff integer matrices X,Y,X',Y' satisfying U^-1 C=DX+CY and C=DX'+U^-1 C Y' exist."
    },
    {
      "id": "RW25-C2",
      "status": "PROVED",
      "text": "If UL=L, then U induces Ubar in Aut(G), S(U^-1 C)=Ubar^-1 S(C), and lattice equality holds iff S(C) is Ubar-invariant; without UL=L this simplification is not valid."
    },
    {
      "id": "RW25-C3",
      "status": "CHECKED",
      "text": "For D=2I_3, C=(e1,e2,e1+e2), and U swapping coordinates 1 and 3, S(C) and S(U^-1 C) are unequal planes in F_2^3 but both quotients are isomorphic to Z/2."
    },
    {
      "id": "RW25-C4",
      "status": "PROVED",
      "text": "Given base type G and allowed subgroup class H(G), the base SNF alone determines the augmented cokernel type iff G/H is isomorphic for all H in H(G)."
    },
    {
      "id": "RW25-C5",
      "status": "CHECKED",
      "text": "In G=Z/4+Z/2, the characteristic subgroups 2G and G[2] have quotients (Z/2)^2 and Z/2 respectively, so Aut(G)-invariance alone is insufficient."
    },
    {
      "id": "RW25-C6",
      "status": "CHECKED",
      "text": "In G=(Z/4)^2, subgroups <e1> and <2e1,2e2> both have order 4 but quotients Z/4 and (Z/2)^2, so subgroup order alone can be insufficient."
    },
    {
      "id": "RW25-C7",
      "status": "PROVED",
      "text": "Finite cyclic G (subgroup order determines subgroup), elementary abelian p-groups (subgroup order determines quotient type), and quotients of squarefree order (necessarily cyclic) are order-forced cases; free parts require rank/intersection data."
    },
    {
      "id": "RW25-C8",
      "status": "CHECKED",
      "text": "The non-diagonal rank-three D and five cumulative appended columns c1..c5 give exact Delta/SNF stages (1,1,2,0)->(1,1,2,4)->(1,1,1,2)->(1,1,1,2)->(1,1,1,2)->(1,1,1,1), with free rank and torsion as tabulated."
    },
    {
      "id": "RW25-C9",
      "status": "CHECKED",
      "text": "On the same D, appended set g_j=j(e3+e4) gives SNF (1,1,1,0) and quotient Z; on D' with equal base SNF (1,1,2,0), the same g_j give SNF (1,1,1,2) and quotient Z/2."
    },
    {
      "id": "RW25-C10",
      "status": "UNRESOLVED",
      "text": "No genuine autonomous third progress rule beyond R1/R2 was proved; certification/refutation remains operational meta-checking that may trigger R1 or R2, and whether it should count as a new rule is unresolved."
    },
    {
      "id": "RW25-C11",
      "status": "UNRESOLVED",
      "text": "Historical c1 through c8 and the seven-break E were not reconstructed or evaluated and remain UNRESOLVED; RW-021 S1/S2 remain conditional."
    }
  ],
  "countermodels": [
    "k=3 U-stable permutation example: unequal residue planes in (Z/2)^3 have isomorphic Z/2 cokernels, so cokernel isomorphism does not imply residue-subgroup equality.",
    "G=Z/4+Z/2: characteristic subgroups 2G and G[2] yield different quotient types, refuting invariance alone.",
    "G=(Z/4)^2: order-4 subgroups <e1> and <2e1,2e2> yield Z/4 and (Z/2)^2, refuting subgroup order alone.",
    "D and D' with equal SNF (1,1,2,0) and identical appended set g_1..g_5 yield quotients Z and Z/2, refuting inference from base SNF plus identical column count."
  ],
  "operads": [
    {
      "name": "AugmentedResidueSubgroupMembership",
      "scope": "Integer matrices D and C, quotient G=Z^m/col(D), and left GL_m matrices U; exact generated-lattice equality via subgroup equality in G and integer membership witnesses.",
      "evidence": "RW25-C1, RW25-C2, RW25-C3.",
      "open_obligations": "Characterize minimal witnesses for nonstable U; extend audits to arbitrary rank and arbitrary numbers of columns; nonabelian variants only if later composition is introduced."
    },
    {
      "name": "BaseSNFInferenceAudit",
      "scope": "Finite or finitely generated abelian base cokernels together with constraints on appended subgroup position, order, characteristicity, or triviality.",
      "evidence": "RW25-C4, RW25-C5, RW25-C6, RW25-C7, RW25-C9.",
      "open_obligations": "Classify Aut(G)-invariant subgroups with order/type data for general finite abelian groups; extend systematically to free parts; decide when order plus exponent data suffices."
    },
    {
      "name": "RankDeficientAugmentedSmithAudit",
      "scope": "Four-row rank-deficient integer bases with cumulative appended columns, tracking all determinantal divisors, SNF, free rank, and torsion.",
      "evidence": "RW25-C8, RW25-C9.",
      "open_obligations": "Generalize beyond diagonal-equivalent examples and the present five-column sequence; compare non-saturated bases with equal SNF and equal residue-side constraints."
    }
  ],
  "antibodies": [
    {
      "name": "Same-Cokernel-Type-Not-Same-ResidueSubgroup",
      "scope": "Augmented integer matrices where U^-1 acts on appended columns while the base lattice is held fixed.",
      "evidence": "The k=3 unequal-plane example in (Z/2)^3.",
      "open_obligations": "Determine when isomorphism type plus subgroup order forces subgroup equality; find sharp criteria beyond U-stability."
    },
    {
      "name": "Base-SNF-Alone-Not-Augmented-Cokernel",
      "scope": "Comparisons of same abstract base cokernel type with different sublattice embeddings or different appended residue positions.",
      "evidence": "D versus D' with g_1..g_5; Z/4^2 equal-order subgroups.",
      "open_obligations": "Characterize minimal additional residue data needed for every finite abelian base type and for bases with free summands."
    },
    {
      "name": "Characteristic-Alone-Not-Enough",
      "scope": "Finite abelian groups and appended subgroups guaranteed only to be Aut(G)-invariant.",
      "evidence": "Z/4+Z/2 with 2G and G[2].",
      "open_obligations": "Classify cases where size/type of a characteristic subgroup does force the quotient type."
    },
    {
      "name": "Subgroup-Order-Alone-Not-Enough",
      "scope": "Non-elementary finite abelian groups and noncyclic free parts.",
      "evidence": "Z/4^2 equal order-4 subgroups with different quotients.",
      "open_obligations": "Give exact order-plus-type criteria across all finite abelian p-groups."
    }
  ],
  "move_class": "ambiguous",
  "move_class_note": "The general-k membership theorem removes a prior structural limitation (R1) and constructs a reusable subgroup-quotient formulation (R2); the counterexamples and refuse/certify checks are meta-level certification outside a single genus. No isolated genuine third rule was established, but protocol-level certification remains a candidate for separate treatment.",
  "ledger_line": "RW-025 [ambiguous]: general-k lattice equality iff residue subgroups equal; k=3 unequal planes iso cokernel; Aut/order criteria; 4-row D five-stage Delta/SNF table; C'/D' compare; no new R1/R2 rule; c1..c8/E unresolved.",
  "open_obligations": [
    "Keep historical c1 through c8 and the seven-break E UNRESOLVED; invent no missing occurrence/sign tables.",
    "Keep the h=2 strict failure separate from the unresolved occurrence-parity condition.",
    "Keep RW-021 S1/S2 conditional and recover or invent no M.",
    "Do not introduce a 3-cell absent a concretely witnessed H2/H1 fusion.",
    "Classify Aut(G)-invariant subgroups with order/type data for finite abelian groups, including same-order characteristic counterexamples if any.",
    "Extend base-SNF inference criteria systematically to groups with free summands and to rank/intersection data.",
    "Determine operationally whether certification/refutation is a genuine additional rule or only a meta-check triggering R1/R2."
  ],
  "next_prompt": "ROUND RW-026: CHARACTERISTIC SUBGROUPS WITH ORDER/TYPE DATA AND FREE-PART INFERENCE. Start from G=coker(D). (1) For finite abelian 2-groups of order at most 64 and 3-groups of order at most 81, enumerate symbolically all Aut(G)-invariant subgroups H; classify exactly when G together with |H|, exponent(H), or the abstract type of H determines the isomorphism type of G/H. Exhibit same-order characteristic subgroups with nonisomorphic quotients if they exist, or prove absence in this range. (2) For G=Z^r plus finite torsion T, derive exact conditions on rank and image-intersection data that determine G/H; distinguish finite order/torsion data from free-rank data and give finite examples. (3) Using one non-diagonal 4x4 rank-three D, compare two appended sets C and C' having equal column count and equal gcd of residue orders but different quotient type, or prove impossibility; tabulate all determinantal divisors and SNF stages. (4) Continue the R1/R2 test: decide whether certification/refutation is a third rule or a meta-check that only triggers R1/R2; if undecidable, record UNRESOLVED. Restrictions: keep RW-021 S1/S2 conditional; recover or invent no M; keep h=2 strict failure separate from occurrence parity; keep c1..c8 and seven-break E UNRESOLVED; invent no table; introduce no 3-cell absent witnessed H2/H1 fusion. End with the exact RECORD JSON."
}
```

## 1. Aut(G)-invariant subgroups in the finite ranges

Write a finite abelian \(p\)-group as
\[
G=\bigoplus_{i=1}^k \mathbb Z/p^{\lambda_i},\qquad
\lambda_1\ge \lambda_2\ge\cdots\ge \lambda_k\ge1,
\]
and write \(\lambda=(\lambda_1,\ldots,\lambda_k)\). The empty partition denotes the trivial group.

For a tuple \(m=(m_1,\ldots,m_k)\) with \(0\le m_i\le\lambda_i\), put
\[
H_m=\sum_{i=1}^k p^{m_i}\,\mathbb Z/p^{\lambda_i}.
\]
The quotient is then
\[
G/H_m\cong \bigoplus_{i=1}^k \mathbb Z/p^{m_i}.
\]
Such an \(H_m\) is fully invariant, hence Aut(G)-invariant, exactly when
\[
m_1\ge m_2\ge\cdots\ge m_k,\qquad
\lambda_1-m_1\ge\lambda_2-m_2\ge\cdots\ge\lambda_k-m_k.
\tag{1}
\]
Equivalently, for \(i<j\),
\[
m_j\le m_i\le m_j+\lambda_i-\lambda_j.
\]
Condition (1) is the symbolic enumeration of the fully invariant subgroups. In particular, equal \(\lambda_i\)'s have equal \(m_i\)'s.

For \(p\) odd in the stated range, and for \(p=2\) except for the exceptions listed below, every characteristic subgroup is one of the \(H_m\). This gives the following exact counts in the requested ranges.

### \(p=3\), \(G\) of order at most \(3^4=81\)

The counts are
\[
\begin{array}{c|c}
\lambda & \#\text{ characteristic subgroups}\\ \hline
(4)&5\\
(3,1)&6\\
(2,2)&3\\
(2,1,1)&4\\
(1,1,1,1)&2\\
(3)&4\\
(2,1)&4\\
(1,1,1)&2\\
(2)&3\\
(1,1)&2\\
(1)&2.
\end{array}
\]
The tuple formula (1) lists every subgroup; no additional exceptional subgroup occurs.

### \(p=2\), \(G\) of order at most \(2^6=64\)

The fully invariant counts are
\[
\begin{array}{c|c|c}
n&\lambda&\#\text{ fully invariant}\\ \hline
1&(1)&2\\
2&(2)&3\\
 &(1,1)&2\\
3&(3)&4\\
 &(2,1)&4\\
 &(1,1,1)&2\\
4&(4)&5\\
 &(3,1)&6\\
 &(2,2)&3\\
 &(2,1,1)&4\\
 &(1,1,1,1)&2\\
5&(5)&6\\
 &(4,1)&10\\
 &(3,2)&6\\
 &(3,1,1)&6\\
 &(2,2,1)&4\\
 &(2,1,1,1)&4\\
 &(1^5)&2\\
6&(6)&7\\
 &(5,1)&10\\
 &(4,2)&9\\
 &(4,1,1)&8\\
 &(3,3)&4\\
 &(3,2,1)&8\\
 &(3,1,1,1)&6\\
 &(2,2,2)&3\\
 &(2,2,1,1)&4\\
 &(2,1^4)&4\\
 &(1^6)&2.
\end{array}
\]

In addition, the following characteristic subgroups are not fully invariant. In the canonical coordinates \(e_1,\ldots,e_k\),
\[
\begin{aligned}
&\lambda=(3,1),\quad \langle 2e_1+e_2\rangle;\\
&\lambda=(4,1),\quad \langle 2e_1+e_2\rangle,\ 
                    \langle 4e_1+e_2\rangle;\\
&\lambda=(5,1),\quad \langle 2e_1+e_2\rangle,\ 
                    \langle 4e_1+e_2\rangle,\ 
                    \langle 8e_1+e_2\rangle;\\
&\lambda=(4,2),\quad \langle 4e_1+2e_2\rangle.
\end{aligned}
\tag{2}
\]
For \(\lambda=(a,1)\) the list is \(\langle 2^r e_1+e_2\rangle\), \(1\le r\le a-2\). All other indices in the range have no exceptions. Each extra subgroup is cyclic and distinct from the fully invariant subgroups. For example, in \(\mathbb Z/8\oplus\mathbb Z/2\),
\[
\langle 2e_1+e_2\rangle
\]
is preserved by every automorphism: writing
\[
e_1\mapsto u e_1+v e_2,\qquad e_2\mapsto 4t e_1+e_2
\]
with \(u\) odd, one obtains
\[
2e_1+e_2\longmapsto (2u+4t)e_1+e_2,
\]
and \(2u+4t\in\{2,6\}\pmod 8\), so the image is an odd multiple of \(2e_1+e_2\). The same check gives the other cases in (2), and the height filtration shows that no other partial subgroups occur in this range.

## 2. What determines the quotient \(G/H\)?

For a fixed \(G\), compare pairs of characteristic subgroups \(H,H'\). Let the data be:
- \(O(G)\): \(|H|\);
- \(E(G)\): \(\operatorname{exponent}(H)\) alone;
- \(T(G)\): the abstract isomorphism type of \(H\).

Because \(H\) is inside a fixed \(G\), the quotient order is always \( |G|/|H|\). The exact finite audit gives:

- **Order \(|H|\) determines the quotient type** except for
  \[
  \begin{array}{c|c}
  p=3 &: (3,1),\\
  p=2 &: (3,1),(4,1),(5,1),(4,2),(4,1,1),(3,2,1).
  \end{array}
  \tag{3}
  \]
  For example, in \(\lambda=(3,1)\), \(\mathbb Z/p^8\) is replaced by the correct notation: in
  \(\mathbb Z/p^3\oplus\mathbb Z/p\),
  \[
  H=\langle p^2e_1\rangle\oplus\langle e_2\rangle
  \quad\text{and}\quad
  H'=\langle p e_1\rangle
  \]
  both have order \(p^2\), but their quotients are respectively
  \(\mathbb Z/p^2\) and \(\mathbb Z/p\oplus\mathbb Z/p\).

- **Exponent alone determines the quotient** only when the exponent partition is homogeneous:
  \[
  \lambda=(a^k)\qquad\text{for some }a\ge1,\ k\ge1
  \tag{4}
  \]
  in the stated ranges. Indeed, in every non-homogeneous partition in the range there are two characteristic subgroups of exponent \(p\) but of different order, hence with nonisomorphic quotients. In homogeneous groups, the characteristic subgroups are only \(p^tG\), \(0\le t\le a\), and their exponents are distinct.

- **Abstract type \(H\) determines the quotient** except for the four \(2\)-groups
  \[
  \lambda=(3,1),(4,1),(5,1),(4,2).
  \tag{5}
  \]
  Because type already includes order and exponent, this is the strongest of the three. The minimal failure is
  \[
  G=\mathbb Z/8\oplus\mathbb Z/2,\qquad
  H_1=\langle 2e_1\rangle,\qquad
  H_2=\langle 2e_1+e_2\rangle.
  \]
  Both characteristic subgroups are abstractly \(C_4\), but
  \[
  G/H_1\cong C_2\times C_2,\qquad
  G/H_2\cong C_4.
  \tag{6}
  \]
  Thus no amount of ordinary intrinsic data of the subgroup alone—order, exponent, or abstract isomorphism type—will repair the inference in this case.

Same-order characteristic subgroups with nonisomorphic quotients do exist. In addition to (6), the group
\[
G=\mathbb Z/2^3\oplus\mathbb Z/2^2\oplus\mathbb Z/2
\]
has
\[
H_1=2G\quad\text{and}\quad H_2=G[2],
\]
both of order \(2^3\), with
\[
G/H_1\cong C_2^3,\qquad
G/H_2\cong C_2\oplus C_4.
\]
Thus the absence of a counterexample is not the case here.

## 3. Free part plus finite torsion

Let
\[
G=\mathbb Z^r\oplus T,\qquad T\ \text{finite},
\]
and let \(H\le G\). Put
\[
\pi:G\to\mathbb Z^r,\qquad K=\pi(H),\qquad F=H\cap T,
\]
and \(s=\operatorname{rank}K\). Since \(H/F\cong K\), choose a basis \(f_1,\ldots,f_r\) of \(\mathbb Z^r\) compatible with the saturation \(K_{\mathrm{sat}}\) and choose \(1\le d_1\le\cdots\le d_s\) such that
\[
K=\bigoplus_{i=1}^s d_i\mathbb Z f_i.
\]
Choose lifts
\[
h_i=d_i f_i+t_i\in H,\qquad t_i\in T.
\]
Then \(T_F:=T/F\), and
\[
G/H\cong
\mathbb Z^{r-s}
\oplus
\frac{T_F\oplus\mathbb Z^s}
 {\big\langle d_1e_1+\bar t_1,\ldots,d_s e_s+\bar t_s\big\rangle},
\tag{7}
\]
where \(e_i\) are the free generators of the displayed \(\mathbb Z^s\). This is the exact formula. It follows that
\[
\operatorname{rank}(G/H)=r-s,
\tag{8}
\]
and
\[
\bigl|\operatorname{tors}(G/H)\bigr|
 =|T|/|F|\cdot\prod_{i=1}^s d_i,
\tag{9}
\]
where \(\prod d_i=[K_{\mathrm{sat}}:K]\) is the saturation index. Thus free rank and total torsion order are determined by \((r,s,F)\) and the product of the saturation factors; the torsion **type** is not.

The coarser data \((r,s,F,K_{\mathrm{sat}}/K)\) determine the quotient type independent of the lifts when either
\[
T_F=0,\qquad s=0,\qquad \text{or}\qquad
\gcd\!\left(\prod_{i=1}^s d_i,\ |T_F|\right)=1.
\tag{10}
\]
In particular, if \(K\) is saturated (\(d_i=1\)), then
\[
G/H\cong\mathbb Z^{r-s}\oplus T/F.
\tag{11}
\]
If \(F=T\), then
\[
G/H\cong \mathbb Z^{r-s}\oplus
\bigoplus_{i=1}^s\mathbb Z/d_i.
\tag{12}
\]
When \(\gcd(\prod d_i,|T_F|)>1\), lift data matter. For example, with
\[
G=\mathbb Z^2\oplus\mathbb Z/2,\quad
K=\mathbb Z(2e_1),\quad F=0,
\]
both
\[
H_1=\langle (2e_1,0)\rangle,\qquad
H_2=\langle (2e_1,1)\rangle
\]
have the same rank, image \(K\), intersection \(0\), and saturation index \(2\). Nevertheless,
\[
G/H_1\cong\mathbb Z\oplus\mathbb Z/2\oplus\mathbb Z/2,\qquad
G/H_2\cong\mathbb Z\oplus\mathbb Z/4.
\tag{13}
\]
Here the free ranks agree and the torsion orders agree, but the torsion types do not.

## 4. Non-diagonal \(4\times4\) rank-three \(D\) with equal residue-order gcd

Take
\[
D=
\begin{pmatrix}
1&0&0&-1\\
0&2&0&0\\
0&0&4&0\\
1&0&0&-1
\end{pmatrix}.
\]
The first and fourth columns are negatives, and \(D\) has rank \(3\). Its Smith normal form is
\[
\operatorname{diag}(1,2,4,0),
\]
so
\[
\operatorname{coker}(D)\cong \mathbb Z\oplus\mathbb Z/2\oplus\mathbb Z/4.
\]
Take one-column sets
\[
c=\begin{pmatrix}0\\0\\2\\0\end{pmatrix},
\qquad
c'=\begin{pmatrix}0\\1\\0\\0\end{pmatrix}.
\]
Both have one column, and their residues in \(\operatorname{coker}(D)\) both have order \(2\), so
\[
\gcd\bigl(\operatorname{ord}(c),\operatorname{ord}(c')\bigr)=2.
\]
Yet \(c\) kills the order-\(2\) element inside the \(\mathbb Z/4\)-summand, whereas \(c'\) kills the direct \(\mathbb Z/2\)-summand; hence the quotients differ.

Put \(A=[D\mid c]\) and \(A'=[D\mid c']\). The determinantal divisors are:

\[
\begin{array}{c|ccccc}
 &\Delta_0&\Delta_1&\Delta_2&\Delta_3&\Delta_4\\ \hline
A&1&1&2&4&0\\
A'&1&1&1&4&0
\end{array}
\]
and therefore the SNF stages \(d_k=\Delta_k/\Delta_{k-1}\) are
\[
\begin{array}{c|ccccc}
 &d_1&d_2&d_3&d_4&\text{SNF}\\ \hline
A&1&2&2&0&\operatorname{diag}(1,2,2,0)\\
A'&1&1&4&0&\operatorname{diag}(1,1,4,0).
\end{array}
\]
Thus
\[
\operatorname{coker}(A)\cong \mathbb Z\oplus C_2^2,
\qquad
\operatorname{coker}(A')\cong \mathbb Z\oplus C_4.
\tag{14}
\]
Equal column count and equal residue-order gcd therefore do not determine the quotient type.

## 5. R1/R2 classification

The classification and the explicit \(C,C'\) construction in this round are genuine structure construction: an exact symbolic catalogue, a quotient formula and a separating finite witness. The failures of “order determines quotient,” “exponent determines quotient,” and “type determines quotient” are refutations of overstrong inferences; they do not create a new structural operation. In each case the certification/refutation is a meta-check that either triggers an obstruction removal (drop an invalid inference) or a structure construction (add a separating counterexample or the exact formula). No third generative rule has been witnessed in this round. The universal statement that all future certification/refutation remains a meta-check is not proved and remains unresolved.

```json
{
  "round": "RW-026",
  "selected_lift": null,
  "alternative_lifts": [],
  "new_terms": [
    "fully invariant subgroup tuple m",
    "Aut-invariant subgroup",
    "characteristic quotient-data test",
    "saturation index",
    "determinantal divisor",
    "residue-order gcd"
  ],
  "claims": [
    {
      "id": "RW-026-C1",
      "status": "CHECKED",
      "text": "For finite abelian p-groups of order 2^6 or less and 3^4 or less, the fully invariant subgroups are exactly H_m with m and lambda-m both nonincreasing."
    },
    {
      "id": "RW-026-C2",
      "status": "CHECKED",
      "text": "The p=2 characteristic exceptions in the stated range are exactly the cyclic subgroups <2^r e1+e2> in (a,1), 3<=a<=5, 1<=r<=a-2, and <4e1+2e2> in (4,2)."
    },
    {
      "id": "RW-026-C3",
      "status": "CHECKED",
      "text": "Order |H| determines the quotient type in the stated ranges except for the listed partitions in (3), and exponent alone determines it exactly on homogeneous partitions in the stated ranges."
    },
    {
      "id": "RW-026-C4",
      "status": "CHECKED",
      "text": "Abstract type(H) determines G/H except for the p=2 partitions (3,1),(4,1),(5,1),(4,2)."
    },
    {
      "id": "RW-026-C5",
      "status": "PROVED",
      "text": "For G=Z^r plus finite T, the quotient G/H has rank r-s and torsion order (|T|/|F|)*[K_sat:K], and is given by the exact finite cokernel in (7)."
    },
    {
      "id": "RW-026-C6",
      "status": "PROVED",
      "text": "The coarser data (r,s,F,K_sat/K) determine the torsion type independent of lift when T_F=0, s=0, or gcd(product d_i,|T_F|)=1; otherwise the lifts can change the type."
    },
    {
      "id": "RW-026-C7",
      "status": "CHECKED",
      "text": "The non-diagonal rank-three D and columns c,c' give equal column count and equal residue-order gcd 2 but quotient types Z+C2^2 and Z+C4."
    },
    {
      "id": "RW-026-C8",
      "status": "CONJECTURE",
      "text": "Certification/refutation is a meta-check that only triggers R1 or R2 rather than a third generative rule."
    },
    {
      "id": "RW-026-C9",
      "status": "UNRESOLVED",
      "text": "Whether the meta-check conclusion is universal beyond finite symbolic audits remains open."
    }
  ],
  "countermodels": [
    "G=Z/8+Z/2: H1=<2e1> and H2=<2e1+e2> are both characteristic of type C4, but quotients are C2^2 and C4.",
    "G=Z^2+Z/2: H1=<2e1> and H2=<2e1+1> have identical rank/image/intersection/saturation index and equal torsion order, but quotients are Z+C2^2 and Z+C4.",
    "The 4x4 rank-three D with appended c=(0,0,2,0) and c'=(0,1,0,0) has equal residue-order gcd 2 but SNF cokernels Z+C2^2 and Z+C4."
  ],
  "operads": [
    {
      "name": "CharacteristicQuotientFiber",
      "scope": "Finite abelian 2- and 3-primary groups in the audited orders, with Aut-invariant subgroups and quotient comparison.",
      "evidence": "Exact partition enumeration, exceptional p=2 subgroups, and quotient separation in RW-026.",
      "open_obligations": "Extend beyond orders 64 and 81, classify p=2 exceptions in all ranks, and prove or refute the universal characteristic-subgroup theorem."
    },
    {
      "name": "TorsionFreeLiftFiber",
      "scope": "Groups of form Z^r plus finite torsion, arbitrary subgroups H, with image K and intersection F=H cap T.",
      "evidence": "Exact quotient formula (7) and the rank/torsion-order distinction in RW-026.",
      "open_obligations": "Classify lift orbits modulo Aut(T_F) in the shared-prime case and extend to non-abelian or non-finitely generated records only if later demanded."
    }
  ],
  "antibodies": [
    {
      "name": "Order-Exponent-Type-Can-Fail-To-Determine-Quotient",
      "scope": "Fixed finite abelian group G and Aut-invariant subgroups H, even when H has the same abstract type.",
      "evidence": "Z/8+Z/2 with C4 characteristic subgroups having quotients C2^2 and C4.",
      "open_obligations": "Determine the minimal general obstruction for all finite abelian groups and for p odd."
    },
    {
      "name": "ResidueOrderGcd-Not-Quotient-Data",
      "scope": "Appended column sets C in a finite presentation [D|C], with residue orders in coker(D).",
      "evidence": "The 4x4 rank-three D example with equal one-column residue order 2 but different SNF cokernels.",
      "open_obligations": "Test whether equal column-count and residue-order moments of higher order can still separate quotient types."
    },
    {
      "name": "SaturationIndex-Not-Torsion-Type",
      "scope": "G=Z^r plus finite torsion; H with image K and finite intersection F.",
      "evidence": "Z^2+Z/2 example with equal saturation index and torsion order but different torsion types.",
      "open_obligations": "Find intrinsic conditions on the lift classes beyond prime-coprimality."
    }
  ],
  "move_class": "ambiguous",
  "move_class_note": "The exact catalogue and separating witnesses are R2 structure constructions, while refutation of order/type inference removes invalid assumptions and is R1-like; certification/refutation itself appeared only as a meta-check. Thus the round mixes R1 and R2 and no new third rule is evidenced.",
  "ledger_line": "RW-026 [ambiguous]: enumerated characteristic subgroups p2<=64,p3<=81; p2 exceptions; type fails only (3,1),(4,1),(5,1),(4,2); exact free/torsion formula; D|C SNF vs D|C' separates equal gcd; certification meta-check.",
  "open_obligations": [
    "Extend the characteristic-subgroup classification beyond 2-groups of order 64 and 3-groups of order 81.",
    "Classify lift classes in the free-part torsion quotient when the saturation index and torsion share a prime.",
    "Determine whether the certification/refutation meta-check statement is universal or only a scope-limited finite-audit observation.",
    "Keep RW-021 S1/S2 conditional and recover or invent no M.",
    "Keep the h=2 strict failure separate from unresolved occurrence parity.",
    "Keep historical c1 through c8 and the seven-break E UNRESOLVED; invent no missing occurrence or sign table.",
    "Do not introduce a 3-cell absent a concretely witnessed H2/H1 fusion."
  ],
  "next_prompt": "RW-027: EXTEND THE OBSTRUCTION AND TEST LIFT ORBITS. Start from the RW-026 exact finite cokernel formula. (1) For the shared-prime case G=Z^r plus finite T, classify the orbit of the lift classes (t_i in T/F) under Aut(T/F) and compatible basis changes of K; give exact criteria for quotient isomorphism for p=2,3 and small s<=3. (2) Test whether the RW-026 p=2 exceptions persist beyond 2^6: inspect (6,1),(5,2),(4,3),(5,1,1),(4,2,1) symbolically without inventing tables. (3) Construct or refute a two-column example for unequal column counts or residue-order subgroup data where total residue order gcd agrees but quotient type differs; tabulate all determinantal divisors and SNF stages. (4) Continue R1/R2: if certification/refutation is a meta-check, state an operational trigger criterion for when it invokes R1 versus R2; otherwise exhibit a genuine third-rule counterexample. Restrictions: do not invent M or c1..c8 or the seven-break E; keep RW-021 S1/S2 conditional; keep h=2 separate from occurrence parity; do not introduce a 3-cell absent witnessed H2/H1 fusion. End with exact RECORD JSON."
}
```

## RW-027 — Extension orbits, p=2 characteristic degeneracies, and residue-data insufficiency

### 1. Shared-prime extension classification

Let
\[
G=\mathbb Z^r\oplus T,\qquad |T|<\infty,
\]
and let columns \((v_j,t_j)\in \mathbb Z^r\oplus T\) generate \(H\). Put
\[
M=\langle v_j\rangle_{\mathbb Z}\subseteq\mathbb Z^r,\qquad
R=\ker\!\left(\mathbb Z^k\to M,\ \alpha\mapsto\sum_j\alpha_jv_j\right),
\]
and
\[
F=\left\langle\sum_j\alpha_jt_j:\alpha\in R\right\rangle\subseteq T.
\]
Then
\[
H\cap T=F.
\]
Indeed, \((0,t)=\sum_j\beta_j(v_j,t_j)\) forces \(\beta\in R\), hence \(t\in F\), and the converse is immediate. Therefore
\[
0\longrightarrow T/F\longrightarrow Q:=G/H\longrightarrow \mathbb Z^r/M\longrightarrow0
\tag{1}
\]
is exact.

Choose a Smith basis of \(M\), so that \(M=\langle n_1e_1,\dots,n_re_r\rangle\) and
\[
B:=\mathbb Z^r/M\cong\bigoplus_{i=1}^r\mathbb Z/n_i\mathbb Z .
\]
Let \(t_i\in T':=T/F\) be the torsion parts of the corresponding lifted columns. Then
\[
Q\cong
\left(\mathbb Z^r\oplus T'\right)\Big/
\left\langle n_ie_i+t_i\ (1\le i\le r)\right\rangle .
\tag{2}
\]
The extension class is
\[
[\tau]\in\operatorname{Ext}^1(B,T')
 \cong\bigoplus_{i=1}^r T'/n_iT',
 \qquad \tau_i=t_i\bmod n_iT'.
\tag{3}
\]
Changing the lift of \(e_i\) changes \(t_i\) by \(n_iT'\), so (3) is well-defined. Compatible Smith-basis changes of the free part act through \(\operatorname{Aut}(B)\), while changes of torsion coordinates act through \(\operatorname{Aut}(T')\). Thus extension equivalence with fixed kernel and quotient is precisely the orbit under
\[
\operatorname{Aut}(T')\times\operatorname{Aut}(B).
\tag{4}
\]

For a prime \(p\), write
\[
T'_p\cong\bigoplus_{j=1}^s\mathbb Z/p^{\lambda_j}\mathbb Z,
\qquad \lambda_1\ge\cdots\ge\lambda_s\ge1,
\]
and \(a_i=v_p(n_i)\). Only indices with \(a_i>0\) interact with \(T'_p\); indices with \(a_i=0\) are eliminated by a unit relation. The shared-prime case is \(s>0\) and at least one \(a_i>0\).

An endomorphism \(A=(A_{ji})\) of \(T'_p\), defined by
\[
A(f_i)=\sum_j A_{ji}f_j,
\]
is an automorphism exactly when
\[
v_p(A_{ji})\ge\max(0,\lambda_j-\lambda_i)
\tag{5}
\]
and, for every equal-exponent block \(\lambda_j=\lambda_i\), the corresponding diagonal block is invertible modulo \(p\). The same criterion applies to \(\operatorname{Aut}(B)\) with exponents \(a_i\). This is valid for \(p=2,3\) and all \(s\); no characteristic-subgroup exception enters here.

If \(m\) is the number of active indices, the \(p\)-primary quotient has the square presentation matrix
\[
M_p(\tau)=
\begin{pmatrix}
\operatorname{diag}(p^{\lambda_1},\dots,p^{\lambda_s}) & T_\tau\\
0 & \operatorname{diag}(p^{a_1},\dots,p^{a_m})
\end{pmatrix},
\tag{6}
\]
where the \(i\)-th column of \(T_\tau\) contains the coordinates of \(t_i\). Let \(\Delta_k\) be the \(k\)-th determinantal divisor of (6), and let
\[
\delta_k=v_p(\Delta_k)\quad(\delta_0=0),\qquad
e_k=\delta_k-\delta_{k-1}.
\tag{7}
\]
Then
\[
Q_p\cong\bigoplus_{k=1}^{s+m}\mathbb Z/p^{e_k}\mathbb Z,
\tag{8}
\]
after omitting zero exponents. Consequently:

**Exact quotient-isomorphism criterion.** Two lift tuples give isomorphic middle groups if and only if their sequences \((\delta_0,\dots,\delta_{s+m})\) agree, equivalently if and only if
\[
\#\{k:e_k\ge h\}
\]
agrees for every \(h\ge1\). This applies in particular to \(p=2,3\) and \(s\le3\). For \(s,m\le3\), all determinantal divisors are obtained from minors of a matrix of size at most \(6\times6\).

For \(m=1\), the criterion can be written explicitly. Set \(a=a_1\), \(t=(t_1,\dots,t_s)\), and let \(v_j=v_p(t_j)\), with \(v_j=\lambda_j\) when \(t_j=0\) in \(\mathbb Z/p^{\lambda_j}\). Then
\[
\delta_{s+1}=\sum_{j=1}^s\lambda_j+a,
\tag{9}
\]
and for \(1\le k\le s\),
\[
\delta_k=
\min\!\left\{
\begin{array}{l}
\text{sum of the \(k\) smallest }\lambda_j,\\[2mm]
\displaystyle\min_{j_0}\left(v_{j_0}+
   \text{sum of the \(k-1\) smallest }\lambda_j\ (j\ne j_0)\right),\\[2mm]
\displaystyle a+\text{sum of the \(k-1\) smallest }\lambda_j
\end{array}
\right\},
\tag{10}
\]
with terms omitted when the required number of indices is unavailable. Formula (10) is exact for \(p=2\) and \(p=3\), and for every \(s\le3\).

For \(s=1\), \(T'=\mathbb Z/p^\lambda\), \(t=p^c u f\) with \(u\) a unit and \(0\le c\le\lambda\), and (10) reduces to
\[
(\delta_0,\delta_1,\delta_2)
=(0,\min(\lambda,c,a),\lambda+a).
\tag{11}
\]
Thus the middle-group type depends only on \(\min(c,a)\) and \(\lambda+a\). For \(p=2\), the units are all odd and still act transitively on elements of fixed valuation in a cyclic summand; the special \(p=2\) phenomenon appears in characteristic-subgroup invariance, not in this one-summand SNF formula.

The orbit under (4) is finer than middle-group isomorphism. To test it exactly, one checks whether there exist \(A\in\operatorname{Aut}(T')\) satisfying (5) and \(C\in\operatorname{Aut}(B)\) satisfying the analogous divisibility conditions such that the two extension classes in \(\operatorname{Ext}^1(B,T')\) are carried into one another. Equivalently, one tests isomorphism of the two presentations while preserving the embedded kernel \(T'\) and quotient \(B\). For \(s\le3\), this is a finite congruence problem modulo the largest \(p^{\lambda_j}\). The determinantal-divisor test (7)–(10) decides middle-group isomorphism; it must not be confused with the orbit test (4).

---

### 2. The \(p=2\) characteristic-subgroup exceptions beyond order \(2^6\)

Let
\[
G_{a,b}=\mathbb Z/2^a\mathbb Z\oplus\mathbb Z/2^b\mathbb Z,
\qquad a\ge b\ge1.
\]
For \(b\le c\le a-2\), define
\[
H_c=\left\langle 2^c e_1+2^{b-1}e_2\right\rangle.
\tag{12}
\]
Every automorphism of \(G_{a,b}\) has the form
\[
e_1\mapsto A e_1+C e_2,\qquad
e_2\mapsto 2^{a-b}K e_1+D e_2,
\]
with \(A,D\) odd. Applying it to the generator of \(H_c\) gives
\[
2^c e_1+2^{b-1}e_2
\longmapsto
2^c\!\left(A+2^{a-c-1}K\right)e_1
+2^{b-1}e_2.
\tag{13}
\]
Because \(c\ge b\), the term \(2^cC\,e_2\) vanishes, and because \(c\le a-2\), the exponent \(a-c-1\) is at least \(1\). The coefficient \(A+2^{a-c-1}K\) is odd. Multiplying the original generator by an appropriate odd integer modulo \(2^{a-c}\) shows that the image generates the same subgroup. Hence \(H_c\) is characteristic.

It is distinct from
\[
2^cG_{a,b}=\langle 2^c e_1\rangle,
\]
yet both are cyclic of order \(2^{a-c}\). Thus they have the same order and the same abstract type.

Applying this symbolic criterion gives:

- \((6,1)\): \(1\le c\le4\); the degeneracy persists.
- \((5,2)\): \(2\le c\le3\); the degeneracy persists.
- \((4,3)\): the interval \(3\le c\le2\) is empty; no such pair.
- \((5,1,1)\): write \(G=\mathbb Z/32\oplus(\mathbb Z/2)^2\). Any mixed cyclic subgroup of order at least \(4\) has a uniquely recoverable nonzero vector in the final \((\mathbb Z/2)^2\), while the automorphism group contains \(\mathrm{GL}_2(2)\), which moves every nonzero vector. Hence no mixed cyclic characteristic subgroup of this form exists; the obvious characteristic layers have distinct types, so no same-type pair occurs.
- \((4,2,1)\): put \(G=\mathbb Z/16\,e_1\oplus\mathbb Z/4\,e_2\oplus\mathbb Z/2\,e_3\). The subgroup
  \[
  H=\langle 4e_1+2e_2\rangle
  \]
  is characteristic. Indeed, every automorphism has
  \[
  e_1\mapsto Ae_1+Ce_2+Ge_3,\qquad
  e_2\mapsto4Ke_1+De_2+Fe_3,\qquad
  e_3\mapsto8Le_1+2Me_2+Ne_3,
  \]
  with \(A,D,N\) odd. Then
  \[
  4e_1+2e_2\longmapsto
  4(A+2K)e_1+2e_2,
  \]
  since \(4Ce_2=0\), \(4Ge_3=0\), \(2Fe_3=0\). The coefficient \(A+2K\) is odd, so the same subgroup results. It is distinct from \(4G=\langle4e_1\rangle\), and both are cyclic of order \(4\). Thus the degeneracy persists here as well.

Therefore, among the five requested types, the \(p=2\) degeneracy persists for
\[
(6,1),\quad(5,2),\quad(4,2,1),
\]
and does not occur for
\[
(4,3),\quad(5,1,1).
\tag{14}
\]
This does not assert a classification of all characteristic subgroups of all groups of order \(2^7\); it is a symbolic determination for the five requested types and the families displayed above.

---

### 3. Equal residue-order data do not determine quotient type

Take
\[
D=\operatorname{diag}(4,2),
\qquad A=\mathbb Z^2/D\mathbb Z^2\cong\mathbb Z/4\oplus\mathbb Z/2.
\]
Consider two two-column matrices.

First,
\[
[D\mid C_A]=
\begin{pmatrix}
4&0&0&0\\
0&2&1&1
\end{pmatrix},
\qquad C_A=\big((0,1),(0,1)\big).
\]
Both columns have residue order \(2\) in \(A\), and they generate a subgroup of order \(2\). The determinantal divisors are
\[
\Delta_0=1,\qquad
\Delta_1=\gcd(4,2,1)=1,\qquad
\Delta_2=\gcd(8,4,4,0,0,0)=4,
\]
so the SNF stages are
\[
d_1=\Delta_1/\Delta_0=1,\qquad
d_2=\Delta_2/\Delta_1=4,
\]
and the quotient is
\[
\mathbb Z/1\oplus\mathbb Z/4\cong\mathbb Z/4.
\]

Second,
\[
[D\mid C_B]=
\begin{pmatrix}
4&0&2&2\\
0&2&0&0
\end{pmatrix},
\qquad C_B=\big((2,0),(2,0)\big).
\]
Again both columns have residue order \(2\), and they generate a subgroup of order \(2\). Now
\[
\Delta_0=1,\qquad
\Delta_1=\gcd(4,2,2,2)=2,
\]
and the \(2\times2\) minors are \(8,0,0,-4,-4,0\), so
\[
\Delta_2=4.
\]
The SNF stages are
\[
d_1=2,\qquad d_2=4/2=2,
\]
and the quotient is
\[
\mathbb Z/2\oplus\mathbb Z/2.
\]

Thus the two cases have:

- equal column counts \(2\);
- identical column residue-order multiset \(\{2,2\}\);
- equal gcd of residue orders, \(2\);
- equal order of the generated residue subgroup, \(2\);

but their quotient types are respectively
\[
\mathbb Z/4\qquad\text{and}\qquad\mathbb Z/2\oplus\mathbb Z/2.
\tag{15}
\]
The full determinantal-divisor sequences are \((1,1,4)\) and \((1,2,4)\), respectively.

An unequal-column-count variant is obtained by taking only one column \((0,1)\):
\[
\begin{pmatrix}
4&0&0\\
0&2&1
\end{pmatrix}.
\]
Here \(\Delta_0=1,\Delta_1=1,\Delta_2=4\), so the quotient is \(\mathbb Z/4\). Its single column has residue order \(2\), whose gcd is again \(2\), while \(C_B\) has two columns and quotient \(\mathbb Z/2\oplus\mathbb Z/2\). Hence neither equal column count nor equal residue-order gcd supplies the missing subgroup embedding data.

---

### 4. R1/R2 and certification/refutation

Certification/refutation is a meta-check, not a third construction rule. Operationally:

1. **Certification of an already recorded statement:** no new object and no obstruction is removed; classify as neither.
2. **Refutation whose witness lies in the declared vocabulary and admits a repair using already available operations:** the witness is an obstruction, and the subsequent repair is R1.
3. **Refutation that the current vocabulary can even express, compare, or decide the disputed object, or a required certification whose only available proof needs a new invariant/object:** the obstruction cannot be removed internally, so the next legitimate step is R2, with the new assumption recorded.
4. **Refutation with no admissible repair and no justified lift:** unresolved; not a move.

This criterion does not make every progress operation R1 or R2 by definition: pure certification (case 1) is neither, and an unresolved refutation is neither. Conversely, R1 and R2 can overlap in practice when removing an obstruction requires first naming a repair object; such cases are classified as ambiguous rather than forcing a collapse. No genuine third-rule counterexample was found in this round.

---

### Scope, reusable patterns, and unresolved obligations

The extension presentation (1)–(8) is reusable for every finite abelian quotient of a finitely generated abelian group by finitely many columns. It does not extend automatically to nonabelian groups or to non-split nonabelian extensions. The \(p=2\) characteristic-subgroup family (12) is proved only under the stated two-summand and specified three-summand hypotheses. The residue-order counterexample refutes sufficiency of column-order data, not the sufficiency of the full subgroup embedding together with \(D\).

The historical missing objects \(M,c_1,\dots,c_8\), the seven-break \(E\), and the parity of the \(h=2\) case remain untouched and unresolved. RW-021 S1/S2 remains conditional. No 3-cell was introduced.

```json
{
  "round": "RW-027",
  "selected_lift": null,
  "alternative_lifts": [],
  "new_terms": [
    "relation-generated torsion subgroup F",
    "shared-prime extension class",
    "determinantal-divisor sequence delta_k",
    "truncated Aut(T)-orbit test",
    "characteristic diagonal H_c",
    "residue-order gcd insufficiency"
  ],
  "claims": [
    {
      "id": "RW027-C1",
      "status": "PROVED",
      "text": "For G=Z^r plus finite T and columns (v_j,t_j), H intersect T equals F generated by torsion sums over relations among the v_j, giving the exact sequence 0 -> T/F -> G/H -> Z^r/M -> 0."
    },
    {
      "id": "RW027-C2",
      "status": "PROVED",
      "text": "After Smith reduction of M to diag(n_i), the quotient has presentation by n_i e_i + t_i; its extension class lies in direct sum T'/n_i T' and transforms under Aut(T') and compatible Aut(B)."
    },
    {
      "id": "RW027-C3",
      "status": "PROVED",
      "text": "For each prime p, the p-primary quotient is the cokernel of the block matrix with diag(p^lambda), torsion columns, and diag(p^a); equality of all determinantal divisors is necessary and sufficient for middle-group isomorphism for p=2,3 and all s, in particular s<=3."
    },
    {
      "id": "RW027-C4",
      "status": "PROVED",
      "text": "For one extension column, formula (10) gives all determinantal divisors in terms of the lambda_j, a, and p-adic valuations of t_j; for s=1 the type depends only on min(c,a) and lambda+a."
    },
    {
      "id": "RW027-C5",
      "status": "PROVED",
      "text": "Aut(T_p) consists of matrices with v_p(A_ji)>=max(0,lambda_j-lambda_i) and invertible mod-p diagonal blocks for equal exponents; the same criterion applies to Aut(B)."
    },
    {
      "id": "RW027-C6",
      "status": "PROVED",
      "text": "For p=2, a>=b>=1 and b<=c<=a-2, the subgroup generated by 2^c e_1 + 2^{b-1}e_2 is characteristic and has the same cyclic type as 2^c G but is distinct from it."
    },
    {
      "id": "RW027-C7",
      "status": "CHECKED",
      "text": "Among the requested order-2^7 types, the same-type characteristic-subgroup degeneracy persists for (6,1),(5,2),(4,2,1) and does not occur for (4,3),(5,1,1)."
    },
    {
      "id": "RW027-C8",
      "status": "PROVED",
      "text": "With D=diag(4,2), two-column sets ((0,1),(0,1)) and ((2,0),(2,0)) have identical column residue orders {2,2}, equal gcd 2, and equal generated subgroup order 2, but quotients Z/4 and Z/2+Z/2 respectively."
    },
    {
      "id": "RW027-C9",
      "status": "PROVED",
      "text": "The unequal-column-count comparison with one column (0,1) versus two columns ((2,0),(2,0)) also has residue-order gcd 2 but yields Z/4 versus Z/2+Z/2."
    },
    {
      "id": "RW027-C10",
      "status": "CHECKED",
      "text": "Certification/refutation is a meta-check: certification without change is neither; a repairable refutation triggers R1; an expressibility or vocabulary failure triggers R2; an unrepairable refutation remains unresolved."
    },
    {
      "id": "RW027-C11",
      "status": "UNRESOLVED",
      "text": "A complete classification of characteristic subgroups for all finite abelian 2-groups beyond the inspected types, and of simultaneous Aut(T)-orbits of tuples for arbitrary m, remains open."
    }
  ],
  "countermodels": [
    "D=diag(4,2): C=((0,1),(0,1)) gives Z/4 while C'=((2,0),(2,0)) gives Z/2+Z/2 despite equal column residue orders, equal gcd 2, and equal generated subgroup order 2.",
    "D=diag(4,2): one column (0,1) versus two columns ((2,0),(2,0)) has unequal column counts and equal residue-order gcd 2 but different quotient types.",
    "G=Z/2^6+Z/2 and G=Z/2^5+Z/2^2 contain distinct characteristic cyclic subgroups of equal type via H_c and 2^c G.",
    "G=Z/16+Z/4+Z/2 contains distinct characteristic cyclic order-4 subgroups <4e1> and <4e1+2e2>."
  ],
  "operads": [
    {
      "name": "SharedPrimeExtensionPresentation",
      "scope": "Finitely generated abelian G=Z^r plus finite T quotiented by finitely many columns, with Smith-reduced free projection and prime-by-prime torsion extension classes.",
      "evidence": "RW-027 exact sequence, block presentation, determinantal-divisor criterion, and one-column formula.",
      "open_obligations": "Extend orbit classification beyond small s<=3 and arbitrary m; separate extension-orbit equivalence from middle-group isomorphism in larger cases; test nonabelian extensions only if later introduced."
    }
  ],
  "antibodies": [
    {
      "name": "ResidueOrder-GCD-Not-Quotient-Type",
      "scope": "Diagonal D and column residues in Z^s/D where column counts, individual residue orders, gcd, or generated subgroup order agree.",
      "evidence": "RW-027 D=diag(4,2) examples with quotients Z/4 and Z/2+Z/2.",
      "open_obligations": "Determine minimal complete residue-subgroup data; extend to rank-deficient D and mixed-prime saturation."
    },
    {
      "name": "Characteristic-Type-Not-Unique-p2",
      "scope": "Finite abelian 2-groups containing the proved diagonal family H_c=<2^c e1+2^{b-1}e2> with b<=c<=a-2, and the verified (4,2,1) family.",
      "evidence": "RW-027 symbolic automorphism calculation and checks for (6,1),(5,2),(4,3),(5,1,1),(4,2,1).",
      "open_obligations": "Complete classification beyond the inspected types; determine whether noncyclic same-type characteristic pairs occur."
    },
    {
      "name": "Certification-Is-Meta-Check",
      "scope": "Audits of already declared claims and finite symbolic records.",
      "evidence": "RW-027 operational trigger criterion; no genuine third-rule counterexample found.",
      "open_obligations": "Test whether any future certification operation requires an object not expressible by R1/R2; keep unresolved refutations separate from moves."
    }
  ],
  "move_class": "ambiguous",
  "move_class_note": "The round derives extension criteria and constructs counterexamples (obstruction exposure/repair) while also performing a no-change certification meta-check; no genuine third rule appears, so the mixed operation is ambiguous rather than a new rule.",
  "ledger_line": "RW-027 [ambiguous] lift=None: shared-prime extension SNF/orbit criteria; p2 degeneracy persists (6,1),(5,2),(4,2,1), absent (4,3),(5,1,1); equal residue orders/gcd give Z4 vs Z2^2; certification meta-check triggers R1/R2 or neither.",
  "open_obligations": [
    "Classify simultaneous Aut(T)-orbits of tuples for s<=3 with arbitrary m and distinguish them from middle-group isomorphism.",
    "Extend the p=2 same-type characteristic-subgroup classification beyond the inspected types and arbitrary order.",
    "Determine whether noncyclic characteristic subgroups produce additional same-type pairs in 2-groups.",
    "Keep RW-021 S1/S2 conditional and recover or invent no M.",
    "Keep c1 through c8 and the seven-break E UNRESOLVED; invent no missing occurrence or sign table.",
    "Keep h=2 separate from unresolved occurrence parity.",
    "Do not introduce a 3-cell absent a concretely witnessed H2/H1 fusion.",
    "Test the certification meta-check against future cases to determine whether a genuine third rule ever appears."
  ],
  "next_prompt": "RW-028: COMPLETE SMALL-RANK ORBIT AND CHARACTERISTIC TESTS. (1) For T_p of rank s<=3 and p=2,3, give an explicit finite classification of simultaneous Aut(T_p)-orbits of tuples (t_1,...,t_m) in direct sum T_p/p^{a_i}T_p for m<=3, including compatible Aut(B) mixing; separate extension-orbit equivalence from middle-group isomorphism and give one example of each coincidence/separation if available. (2) Extend the p=2 same-type characteristic-subgroup test from RW-027 to all partitions of 7 and 8, symbolically or by exact finite enumeration; state which types admit distinct characteristic subgroups of equal order and type, and whether noncyclic pairs occur. (3) For the RW-027 D=diag(4,2) examples, determine the minimal residue-subgroup data (embedding, filtration, or quotient data) that decides the quotient type; test rank-deficient D and a mixed-prime example. (4) Continue R1/R2: apply the operational certification trigger to one positive certification, one repairable refutation, and one vocabulary failure; report whether any case is neither R1 nor R2 beyond pure audit. Restrictions: do not invent M or c1..c8 or seven-break E; keep RW-021 S1/S2 conditional; keep h=2 separate from parity; do not introduce a 3-cell absent witnessed H2/H1 fusion. End with exact RECORD JSON."
}
```

# RW-028 — filtered residue data, small-rank extension orbits, and characteristic pairs

Work only with finitely generated abelian presentations. Let
\[
A=\bigoplus_{i=1}^s \mathbf Z/p^{\lambda_i},\qquad
\lambda_1\ge\cdots\ge\lambda_s,\quad s\le 3,
\]
and
\[
B=\bigoplus_{j=1}^m \mathbf Z/p^{a_j},\qquad m\le 3.
\]
For an extension class use
\[
\operatorname{Ext}^1(B,A)\cong\bigoplus_{j=1}^m A/p^{a_j}A,
\qquad (t_1,\ldots,t_m).
\]
This is a presentation of records, not a claim about any physical container.

## 1. Small-rank extension-tuple orbits

Represent \(t_j\) by coefficients \(x_{ij}\) modulo \(p^{\min(\lambda_i,a_j)}\). Arrange them in an \(s\times m\) matrix \(X\).

Filtered automorphisms of \(A\) are matrices \(U=(u_{ik})\) such that
\[
u_{ik}\equiv0\pmod{p^{\max(0,\lambda_i-\lambda_k)}}
\]
and the diagonal blocks of equal exponents are invertible. The analogous condition, with the \(a_j\), describes \(\operatorname{Aut}(B)\). The orbit problem is finite because every entry of \(X\) lies in a finite quotient of a cyclic \(p\)-group and the filtered automorphism groups are finite.

A finite canonical reduction is obtained by:

1. selecting a nonzero entry of maximal order-admissible height among the highest active filtered row/column blocks;
2. using a unit pivot to clear admissible entries in its row and column;
3. splitting off equal-exponent blocks only when both filtered row and column operations permit;
4. retaining the finitely many residual entries modulo the remaining \(p\)-powers.

This gives a finite list of filtered staircase matrices plus finite residual coefficients. For \(p=2\), every residue unit modulo \(2\) is \(1\); for \(p=3\), the two units \(\{\pm1\}\) must be retained until an admissible column/row normalization removes them. Reducing merely to entry valuations is therefore not generally valid; cancellations at the same height must be kept. The ranks \(s,m\le3\) ensure no additional structure beyond this filtered row-column reduction is needed. This is an explicit finite enumeration procedure for any specified exponent lists \((\lambda_i)\) and \((a_j)\), rather than a single table independent of the exponents.

The middle group \(E\) of the extension is the cokernel of
\[
M(X)=
\begin{pmatrix}
D_A & -X\\
0 & D_B
\end{pmatrix},
\qquad
D_A=\operatorname{diag}(p^{\lambda_1},\ldots,p^{\lambda_s}),\quad
D_B=\operatorname{diag}(p^{a_1},\ldots,p^{a_m}).
\]
Thus the Smith normal form determines the abstract middle-group type, while the filtered orbit of \(X\) determines extension equivalence. They need not coincide.

**Coincidence example.** Let \(p=2\), \(A=\mathbf Z/2\), \(B=\mathbf Z/2\oplus\mathbf Z/4\). The tuples
\[
(t_1,t_2)=(0,1),\qquad (1,1)
\]
are inequivalent under \(\operatorname{Aut}(A)\times\operatorname{Aut}(B)\). Indeed, an automorphism of \(B\) has the form \(b_1\mapsto b_1+\varepsilon\,2b_2\), and this cannot change the first coordinate in \(A=\mathbf Z/2\). Both extensions, however, have middle group
\[
\mathbf Z/2\oplus\mathbf Z/8.
\]
For \((0,1)\) this is immediate from \(2z_1=0,\ 4z_2=e\). For \((1,1)\), eliminating \(e\) gives relations \(2z_1=4z_2\), \(4z_1=0\), whose relation matrix has Smith invariants \((2,8)\).

**Separation example.** Let \(p=2\), \(A=\mathbf Z/4\oplus\mathbf Z/2\), \(B=\mathbf Z/2\). The two non-equivalent classes represented by the first and second coordinate vectors give middle groups respectively
\[
\mathbf Z/8\oplus\mathbf Z/2
\quad\text{and}\quad
\mathbf Z/4\oplus\mathbf Z/4.
\]
Hence equal small-rank orbit data cannot be inferred from middle-group type alone, nor conversely in general.

### 2. Characteristic subgroups in the 2-primary types of orders \(2^7\) and \(2^8\)

For a 2-group of type \(\lambda\), the relevant irregular construction is
\[
H=2A=\langle 2e_1,\ldots,2e_s\rangle ,
\]
and, when a part \(\lambda_i\) is unique and the smallest part \(\mu=\lambda_s\) is unique with \(\lambda_i-\mu\ge2\),
\[
H'=\bigl\langle 2e_i+e_s\bigr\rangle+
\bigl\langle 2e_j:j\ne i\bigr\rangle .
\]
Then \(H'\ne H\), both are invariant under every automorphism, and both have the same abstract type as \(2A\). The gap condition is necessary: it permits the shear of \(e_s\) by a socle element of order \(2^\mu\) to be absorbed by an even multiple of \(2e_i+e_s\). A unique smallest part prevents the socle-vector line from being mixed by \(\operatorname{GL}_r(2)\); a unique chosen part prevents an equal-exponent block from mixing a retained generator with the twisted one. The same construction can be repeated for every eligible unique part.

For the partitions of \(7\), the types admitting such distinct characteristic subgroups are
\[
(6,1),\quad (5,2),\quad (4,2,1).
\]
Types such as \((4,3)\) fail the gap condition, and \((5,1,1)\) fails uniqueness of the smallest part; \((6,1)\) is cyclic-pair type, while \((5,2)\) and \((4,2,1)\) are noncyclic pairs.

For the partitions of \(8\), the admitting types are
\[
(7,1),\quad (6,2),\quad (5,3),\quad (5,2,1),\quad
(4,3,1),\quad (3,2,2,1).
\]
Here \((7,1)\) gives a cyclic pair. All the others contain a noncyclic pair; in \((4,3,1)\) there are two eligible twists (using the unique parts \(4\) and \(3\) against the unique smallest part \(1\)). The remaining partitions of \(8\), including \((6,1,1)\), \((4,2,2)\), \((4,2,1,1)\), and \((3,3,2)\), admit none by the unique-part/gap criterion.

Terminology must be kept precise: “equal order” does not imply “isomorphic type.” In the construction above both equalities do hold, whereas in the elementary comparison \(\mathbf Z/4\oplus\mathbf Z/2\) the characteristic subgroups \(\langle2e_1\rangle\cong\mathbf Z/4\) and \(A[2]\cong\mathbf Z/2^2\) have equal order but different type.

### 3. Selected residue-data lift for quotients by generated residues

**SELECTED-LIFT: PrimewiseFilteredIntersectionProfile.**

*Obstruction:* scalar residue order and gcd do not decide the quotient type.
*Additional structure:* regard the residue generators as a subgroup \(H\le A\), split \(A\) into its \(p\)-primary parts \(A_{(p)}\), and record the sequence
\[
\kappa_p(H)=\bigl(\log_p|A_{(p)}|,\ \{\log_p|p^rA_{(p)}\cap H_{(p)}|\}_{r\ge1}\bigr).
\]
For rank-deficient presentations also record the rational rank of the saturated lattice generated by the presentation matrix and the residues, and retain the torsion filtration after saturation.
*Retained distinctions:* all intersections of the generated residue subgroup with the characteristic \(p\)-filtration, not merely its cardinality.
*Verification obligation:* prove that this profile determines the quotient type, and check it on the stated rank-deficient and mixed-prime examples.
*Mathematical cost:* finitely many integer invariants bounded by the exponent list; no new geometry or topology.
*External assumptions introduced:* finite generation, prime-primary decomposition, and interpretation of \(D,C\) as an integer presentation of an abelian quotient.

The verification follows from
\[
p^r(A_{(p)}/H_{(p)})\cong p^rA_{(p)}\big/\bigl(p^rA_{(p)}\cap H_{(p)}\bigr),
\]
so
\[
\log_p|p^r(A_{(p)}/H_{(p)})|
=\log_p|p^rA_{(p)}|-\log_p|p^rA_{(p)}\cap H_{(p)}|.
\]
These values determine all \(p^r\)-quotient layer dimensions, hence the entire quotient partition. Full \(\operatorname{Aut}(A)\)-orbit data is sufficient but stronger than required for quotient type alone.

For \(D=\operatorname{diag}(4,2)\) and a single residue of order \(2\):

- \(c=(2,0)^T\), with \(H\subseteq pA\), gives \(A/H\cong\mathbf Z/2\oplus\mathbf Z/2\);
- \(c=(0,1)^T\), with \(H\not\subseteq pA\), gives \(A/H\cong\mathbf Z/4\).

They have the same residue order and the same scalar gcd data, but different intersection profiles at \(r=1\).

A rank-deficient check is \(D=\operatorname{diag}(4,0)\): residues \(c_1=(2,0)^T\) and \(c_2=(0,1)^T\) give respectively
\[
\mathbf Z/2\oplus\mathbf Z
\quad\text{and}\quad
\mathbf Z/4,
\]
so rational saturation/free rank must be recorded alongside the torsion profile.

A mixed-prime check is \(D=\operatorname{diag}(12,6)\). Residues
\[
c_1=(2,0)^T,\qquad c_2=(0,1)^T
\]
both have order \(6\), but the quotients are respectively
\[
\mathbf Z/2\oplus\mathbf Z/6,\qquad \mathbf Z/12.
\]
The prime-primary profiles at \(2\) and \(3\) separate them; no cross-prime scalar invariant is needed beyond applying the same profile prime by prime.

### 4. R1/R2 certification audit

- **Positive certification:** the intersection-profile formula certifies the quotient invariant and distinguishes the two \(D=\operatorname{diag}(4,2)\) residues. This is an obstruction removal: it eliminates the observed inability of gcd/order data to decide the quotient.
- **Repairable refutation:** the naive rule “unique smallest part plus a unique higher part is sufficient” is refuted by \((4,3)\) (gap \(1\)). Repair adds the gap condition \(\lambda_i-\mu\ge2\). This is structure construction plus obstruction removal, not a new primitive rule.
- **Vocabulary failure:** “same-type characteristic subgroup” was ambiguous between equal order, equal abstract type, and equal ambient type. Splitting those predicates is pure audit and is not itself a third progress rule.

Thus the three trigger tests produce R1, R2/R1, and pure audit respectively. No operational case was found that is neither R1 nor R2 beyond vocabulary/audit correction.

```json
{
  "round": "RW-028",
  "selected_lift": {
    "name": "PrimewiseFilteredIntersectionProfile",
    "obstruction": "Scalar residue order and gcd do not determine the quotient type; equal values occur for Z2^2 versus Z4 when D=diag(4,2).",
    "structure": "For each prime, record |A_(p)|, all |p^r A_(p) cap H_(p)| for the residue-generated subgroup H, and, for rank-deficient presentations, the saturation/free rank and post-saturation torsion filtration.",
    "retained": "All characteristic p-filtration intersections of the generated residue subgroup, together with free-rank saturation data.",
    "obligation": "Prove and verify that the profile determines p-primary quotient layer orders, then check the D=diag(4,2), D=diag(4,0), and D=diag(12,6) examples.",
    "cost": "Finitely many integers bounded by the exponent list; no metric, topology, or geometric structure.",
    "assumptions": [
      "D and the residue columns define a finitely generated abelian presentation.",
      "Prime-primary decomposition applies to the resulting finite/free abelian group.",
      "Residue columns generate a subgroup H whose intersections with p^r A can be recorded."
    ]
  },
  "alternative_lifts": [
    {
      "name": "ScalarResidueOrderGcd",
      "why_not_selected": "Insufficient: c=(2,0) and c=(0,1) for D=diag(4,2) both give a residue of order 2 but yield Z2^2 and Z4."
    },
    {
      "name": "FullAutAOrbitOfResidueSubgroup",
      "why_not_selected": "Sufficient but stronger than necessary for quotient type; costs classification of filtered subgroup orbits rather than the required intersection profile."
    },
    {
      "name": "RawColumnMatrixPresentation",
      "why_not_selected": "Coordinate dependent and not invariant under filtered basis changes; raw residues are not canonical data."
    },
    {
      "name": "AppendedMatrixSmithNormalForm",
      "why_not_selected": "Correctly gives the quotient type as an output, but it is not the requested intrinsic residue-subgroup data and does not isolate which filtration intersections decide the type."
    }
  ],
  "new_terms": [
    "filtered extension-tuple orbit",
    "compatible Aut(B) mixing",
    "primewise filtered intersection profile",
    "irregular characteristic pair",
    "unique-part gap criterion",
    "midpoint coincidence versus separation"
  ],
  "claims": [
    {
      "id": "RW028-C1",
      "status": "PROVED",
      "text": "For fixed exponent lists and s,m<=3, filtered row-column reduction gives a finite enumeration of Aut(A)xAut(B) orbits of tuples in direct sum A/p^{a_j}A."
    },
    {
      "id": "RW028-C2",
      "status": "CHECKED",
      "text": "Extension-orbit coincidence and separation occur already for rank-one A: tuples (0,1) and (1,1) with A=Z/2 and B=Z/2+Z/4 have distinct orbits but isomorphic middle group Z/2+Z/8; A=Z/4+Z/2 with B=Z/2 separates Z/8+Z/2 from Z/4+Z/4."
    },
    {
      "id": "RW028-C3",
      "status": "CHECKED",
      "text": "Among partitions of 7, distinct characteristic subgroups of equal order and isomorphic type occur for (6,1), (5,2), and (4,2,1)."
    },
    {
      "id": "RW028-C4",
      "status": "CHECKED",
      "text": "Among partitions of 8, they occur for (7,1), (6,2), (5,3), (5,2,1), (4,3,1), and (3,2,2,1); noncyclic pairs occur in all listed except (7,1)."
    },
    {
      "id": "RW028-C5",
      "status": "PROVED",
      "text": "The primewise intersection profile determines the quotient p-primary type because |p^r(A_p/H_p)|=|p^r A_p|/|p^r A_p cap H_p|."
    },
    {
      "id": "RW028-C6",
      "status": "CHECKED",
      "text": "For D=diag(4,2), residues (2,0) and (0,1) have equal order but quotients Z2^2 and Z4; primewise profiles separate them."
    },
    {
      "id": "RW028-C7",
      "status": "CHECKED",
      "text": "For D=diag(12,6), residues (2,0) and (0,1) both of order 6 yield Z2+Z6 and Z12 respectively, so mixed-prime data must be retained primewise."
    },
    {
      "id": "RW028-C8",
      "status": "ASSUMED",
      "text": "No third operational progress rule is introduced; R1/R2 classification is retained, with vocabulary split treated only as audit."
    }
  ],
  "countermodels": [
    "D=diag(4,2): c=(2,0) gives Z2^2 while c=(0,1) gives Z4 despite equal residue order and scalar gcd data.",
    "Partition (4,3): unique smallest part 3 and unique larger part 4 do not create a characteristic twist pair because the gap is only 1.",
    "A=Z/2, B=Z/2+Z/4: tuples (0,1) and (1,1) are inequivalent extension orbits yet both give middle group Z/2+Z/8.",
    "D=diag(4,0): rank-deficient D shows that torsion intersection data alone cannot replace saturation/free-rank information."
  ],
  "operads": [
    {
      "name": "FilteredResidueQuotientProfile",
      "scope": "Finitely generated abelian presentations with residue-generated subgroup H and quotient by H, including finite and free parts.",
      "evidence": "Proved by characterisation of p^r(A/H) and checked on D=diag(4,2), D=diag(4,0), and D=diag(12,6).",
      "open_obligations": "Extend scope only if nonabelian composition or non-finitely generated records are explicitly introduced; keep Aut orbit classification separate from quotient-type classification."
    }
  ],
  "antibodies": [
    {
      "name": "ScalarOrderGcdNotEnoughForResidueEmbedding",
      "scope": "Abelian quotients by generated residue subgroups in groups with nontrivial p-filtration.",
      "evidence": "Z4+Z2 quotients Z2^2 and Z4 share residue order 2.",
      "open_obligations": "Test higher-rank multi-generator residues where individual profiles may need simultaneous intersection data."
    },
    {
      "name": "UniquePartNeedsGapForTwist",
      "scope": "2-primary characteristic-subgroup comparisons using the socle-twist construction.",
      "evidence": "Partition (4,3) fails; (4,2) and (5,3) succeed at gap >=2.",
      "open_obligations": "Verify scope beyond total exponent 8 before claiming a universal characteristic-subgroup theorem."
    },
    {
      "name": "ExtensionOrbitNotMiddleGroupType",
      "scope": "Abelian extension records with fixed A and B and filtered Aut equivalence.",
      "evidence": "Distinct tuples (0,1) and (1,1) for A=Z/2, B=Z/2+Z/4 both have middle group Z/2+Z/8.",
      "open_obligations": "Classify all rank-one A coincidence cases and determine whether rank>=2 adds new coincidences."
    },
    {
      "name": "SameTypeVocabularyAmbiguity",
      "scope": "Discussions comparing characteristic subgroups or quotient types.",
      "evidence": "Equal order is distinct from equal abstract isomorphism type and from equal ambient partition type.",
      "open_obligations": "Always state which of the three equalities is intended."
    }
  ],
  "move_class": "ambiguous",
  "move_class_note": "The round mixes R1 elimination of insufficient scalar residue data, R2 construction of the primewise filtered profile, and a pure vocabulary audit; no non-R1/R2 operational rule was found.",
  "ledger_line": "RW-028 [ambiguous] lift=PrimewiseFilteredIntersectionProfile: finite filtered orbit reduction; extension/middle-group coincidence and separation; 2-group pairs sum7/8; genuine gap>=2; counterexamples rank-def/mixed-prime; audit only extra.",
  "open_obligations": [
    "Independently re-enumerate the characteristic pairs for all partitions of 7 and 8 and test whether the unique-part/gap criterion needs qualification beyond total exponent 8.",
    "Complete rank-two and rank-three filtered orbit tables when equal exponents and nonzero residual units are present.",
    "Determine all coincidence cases between extension orbits and middle-group isomorphism beyond the exhibited rank-one A example.",
    "Keep RW-021 S1/S2 conditional and invent no missing M.",
    "Keep c1 through c8 and the seven-break E UNRESOLVED; invent no occurrence or sign table.",
    "Keep h=2 separate from unresolved occurrence parity.",
    "Do not introduce a 3-cell absent a concretely witnessed H2/H1 fusion.",
    "Continue testing whether any operational move is neither R1 nor R2 rather than pure audit."
  ],
  "next_prompt": "RW-029: Independently verify the RW-028 characteristic-pair lists for all partitions of 7 and 8 using the Aut-invariant subgroup criterion, and determine whether the unique-part/gap>=2 rule has any exception; distinguish equal order, equal subgroup type, and equal ambient type explicitly. Extend the small-rank filtered extension-tuple classification by writing exact finite canonical forms for rank s=2 with exponent lists (3,1),(3,2),(2,2) and m=2, separating Aut(A)xAut(B) extension orbits from SNF of the middle group. Complete the rank-deficient and mixed-prime filtered-profile tests, including a two-residue D=diag(4,2) case where individual profiles agree but joint intersections differ. Apply the R1/R2 certification trigger to one accepted construction and one failed candidate, and report whether any operational move is neither R1 nor R2. Keep RW-021 S1/S2 conditional; keep c1..c8 and seven-break E unresolved; keep h=2 separate from parity; do not add a 3-cell without witnessed H2/H1 fusion. End with exact RECORD JSON."
}
```

# 1. Aut-invariant characteristic pairs for the 2-primary groups of order \(2^7\) and \(2^8\)

Write a finite abelian \(2\)-group as
\[
A(\lambda)=\bigoplus_{i=1}^{r}\mathbf Z/2^{\lambda_i}\mathbf Z,\qquad
\lambda=(\lambda_1\ge \lambda_2\ge\cdots\ge\lambda_r>0),
\]
and use the same partition notation for subgroup types.

Every subgroup \(p^iA[2^j]\) is characteristic. Sums of such subgroups are the **regular characteristic subgroups**. Direct checking against the elementary automorphisms that shear one cyclic summand by elements of no greater order shows that the only possible additional characteristic subgroups occur when
\[
\lambda_1>\lambda_2>\lambda_3\quad\text{(where }\lambda_3\text{ is omitted if }r=2)
\quad\text{and}\quad \lambda_1-\lambda_2\ge2.
\]
Put \(a=\lambda_1\), \(b=\lambda_2\). Then, for
\[
r=b,b+1,\ldots,a-2,
\]
there is an additional characteristic cyclic subgroup
\[
H_r=\bigl\langle 2^r e_1+2^{b-1}e_2\bigr\rangle,
\]
of type \((a-r)\). Thus the additional subgroup types are cyclic types
\[
(2),(3),\ldots,(a-b),
\]
one distinguished subgroup for each type. The lower summands do not change the criterion: the multiplier \(2^{b-1}\) kills every summand of order at most \(2^b\) modulo \(2\), and \(2^r\) with \(r\ge b\) kills all additions from lower summands. A higher summand is the obstruction to using an internal gap: the top gap must itself satisfy the condition.

The criterion can be phrased as: **the first two positions must be strict, their gap must be at least two, and the second value must occur exactly once**. This is stronger than merely asking for some unique part, and stronger than asking for a unique largest part with a repeated second entry.

The finite verification for all partitions of \(7\) and \(8\) is as follows. Here R means all characteristic subgroups are regular; E means regular subgroups together with the displayed additional cyclic types.

### Total degree \(7\)

| partition | status / extra types |
|---|---|
| \((7)\) | R |
| \((6,1)\) | E: \((2),(3),(4),(5)\) |
| \((5,2)\) | E: \((2),(3)\) |
| \((5,1,1)\) | R |
| \((4,3)\) | R |
| \((4,2,1)\) | E: \((2)\) |
| \((4,1,1,1)\) | R |
| \((3,3,1)\) | R |
| \((3,2,2)\) | R |
| \((3,2,1,1)\) | R |
| \((3,1,1,1,1)\) | R |
| \((2,2,2,1)\) | R |
| \((2,2,1,1,1)\) | R |
| \((2,1,1,1,1,1)\) | R |
| \((1^7)\) | R |

### Total degree \(8\)

| partition | status / extra types |
|---|---|
| \((8)\) | R |
| \((7,1)\) | E: \((2),(3),(4),(5),(6)\) |
| \((6,2)\) | E: \((2),(3),(4)\) |
| \((6,1,1)\) | R |
| \((5,3)\) | E: \((2),(3)\) |
| \((5,2,1)\) | E: \((2),(3)\) |
| \((5,1,1,1)\) | R |
| \((4,4)\) | R |
| \((4,3,1)\) | R |
| \((4,2,2)\) | R |
| \((4,2,1,1)\) | E: \((2)\) |
| \((4,1^4)\) | R |
| \((3,3,2)\) | R |
| \((3,3,1,1)\) | R |
| \((3,2,2,1)\) | R |
| \((3,2,1,1,1)\) | R |
| \((3,1^5)\) | R |
| \((2^4)\) | R |
| \((2,2,2,1,1)\) | R |
| \((2,2,1,1,1,1)\) | R |
| \((2,1^6)\) | R |
| \((1^8)\) | R |

In particular, the exceptions at degree \(7\) are
\[
(6,1),\ (5,2),\ (4,2,1),
\]
and at degree \(8\) are
\[
(7,1),\ (6,2),\ (5,3),\ (5,2,1),\ (4,2,1,1).
\]
The partition \((4,3,1)\) is not exceptional: although the internal pair \(3,1\) has gap \(2\), the adjacent higher summand \(4\) permits the shear
\[
e_{3}\longmapsto e_{3}+2e_{4}
\]
and sends \(\langle 2e_3+e_1\rangle\) to a distinct subgroup. This is an explicit counterexample to the broader “any unique part with a later gap at least \(2\)” formulation. Likewise \((5,1,1)\) fails because the two order-\(2\) summands can be mixed by \(\mathrm{Aut}(A)\). Thus the precise top-two formulation has no counterexample in degrees \(7\) and \(8\).

### Equal order, equal subgroup type, equal ambient type are distinct

These notions cannot be interchanged:

1. **Equal order, different subgroup type:** in \(A=(2,2)\), both \(\mathbf Z/4\) and \(\mathbf Z/2\oplus\mathbf Z/2\) have order \(4\).
2. **Equal subgroup type, different embedding:** in \(A=(3,1)\), both
   \[
   \langle 2e_1\rangle\quad\text{and}\quad\langle 2e_1+e_2\rangle
   \]
   are characteristic cyclic groups of type \((2)\), but their quotients are respectively \((1,1)\) and \((2)\). Here even the ambient type and subgroup type coincide.
3. **Equal ambient order, different ambient type:** \((3,1)\) and \((2,2)\) both have order \(16\), but are nonisomorphic.
4. **Equal ambient type and subgroup type, different quotient:** this is illustrated by the two characteristic \(\mathbf Z/4\)'s in \(A=(3,1)\) just displayed.

## 2. Exact rank-two, two-residue orbit tables

Let
\[
A=\mathbf Z/2^a\mathbf Z\oplus \mathbf Z/2^b\mathbf Z
\]
and let the two appended residues generate a subgroup \(B\le A\). Since \(B\) has rank at most two, two columns suffice. The orbit under
\(\operatorname{Aut}(A)\times\operatorname{Aut}(B)\) is the same as the orbit of the image subgroup \(B\) under \(\operatorname{Aut}(A)\). We record separately the subgroup type \(B\) and the Smith normal form \(Q\) of \([D\mid C]\), i.e. the presented quotient \(A/B\). Trivial type is denoted by \(\varnothing\).

### \(A\) of type \((3,1)=\mathbf Z/8\oplus\mathbf Z/2\)

Writing \(e_1\) of order \(8\), \(e_2\) of order \(2\):

| canonical \(B\) | type \(B\) | SNF \(A/B\) |
|---|---|---|
| \(0\) | \(\varnothing\) | \((3,1)\) |
| \(\langle4e_1\rangle\) | \((1)\) | \((2,1)\) |
| \(\langle e_2\rangle\) | \((1)\) | \((3)\) |
| \(\langle4e_1,e_2\rangle\) | \((1,1)\) | \((2)\) |
| \(\langle2e_1\rangle\) | \((2)\) | \((1,1)\) |
| \(\langle2e_1+e_2\rangle\) | \((2)\) | \((2)\) |
| \(\langle e_1\rangle\) | \((3)\) | \((1)\) |
| \(\langle2e_1,e_2\rangle\) | \((2,1)\) | \((1)\) |
| \(A\) | \((3,1)\) | \(\varnothing\) |

There are \(9\) orbits.

### \(A\) of type \((3,2)=\mathbf Z/8\oplus\mathbf Z/4\)

| canonical \(B\) | type \(B\) | SNF \(A/B\) |
|---|---|---|
| \(0\) | \(\varnothing\) | \((3,2)\) |
| \(\langle4e_1\rangle\) | \((1)\) | \((2,2)\) |
| \(\langle2e_2\rangle\) | \((1)\) | \((3,1)\) |
| \(\langle4e_1,2e_2\rangle\) | \((1,1)\) | \((2,1)\) |
| \(\langle2e_1\rangle\) | \((2)\) | \((2,1)\) |
| \(\langle e_2\rangle\) | \((2)\) | \((3)\) |
| \(\langle e_1\rangle\) | \((3)\) | \((2)\) |
| \(\langle2e_1,2e_2\rangle\) | \((2,1)\) | \((1,1)\) |
| \(\langle e_2,4e_1\rangle\) | \((2,1)\) | \((2)\) |
| \(\langle2e_1,e_2\rangle\) | \((2,2)\) | \((1)\) |
| \(\langle e_1,2e_2\rangle\) | \((3,1)\) | \((1)\) |
| \(A\) | \((3,2)\) | \(\varnothing\) |

There are \(12\) orbits.

### \(A\) of type \((2,2)=\mathbf Z/4\oplus\mathbf Z/4\)

| canonical \(B\) | type \(B\) | SNF \(A/B\) |
|---|---|---|
| \(0\) | \(\varnothing\) | \((2,2)\) |
| \(\langle2e_1\rangle\) | \((1)\) | \((2,1)\) |
| \(\langle2e_1,2e_2\rangle\) | \((1,1)\) | \((1,1)\) |
| \(\langle e_1\rangle\) | \((2)\) | \((2)\) |
| \(\ker(\epsilon_1+\epsilon_2\bmod2)\) | \((2,1)\) | \((1)\) |
| \(A\) | \((2,2)\) | \(\varnothing\) |

There are \(6\) orbits.

In these three tables the pair (type \(B\), SNF \(A/B\)) happens to separate the listed orbits. The SNF alone does **not**: for example, in type \((3,1)\) the value \(Q=(2)\) occurs both for \(B=(1,1)\) and for \(B=(2)\), while \(Q=(1)\) occurs for both \(B=(3)\) and \(B=(2,1)\). Thus Smith normal form of the presented quotient is not an Aut-orbit invariant warm enough to replace the embedding record.

## 3. Filtered-profile tests

For a \(p\)-primary ambient group \(A_p\) and subgroup \(L_p\), let the unindexed intersection profile be the sequence of isomorphism types
\[
\Phi_p(L_p)=\bigl(\operatorname{type}(L_p\cap p^kA_p)\bigr)_{k\ge0}.
\]
This records neither the index of the intersection inside \(L_p\), nor joint intersections when several residues are imposed, nor the free/lattice position in a rank-deficient presentation.

### 3.1 The requested \(D=\operatorname{diag}(4,2)\) two-residue test

Let \(A=\mathbf Z/4\oplus\mathbf Z/2\), generated by \(e_1,e_2\), and set
\[
a=2e_1,\qquad b=e_2,\qquad c=e_2+2e_1.
\]
Compare the two column pairs
\[
C_I=(b,b),\qquad C_{II}=(b,c).
\]
Individually, both \(b\) and \(c\) generate an order-\(2\) subgroup not contained in \(2A=\langle2e_1\rangle\). Hence their individual filtered profiles are identical:
\[
\Phi_2(\langle b\rangle)=\Phi_2(\langle c\rangle)
=\bigl(\operatorname{type}(1),0,0,\ldots\bigr).
\]
Jointly, however,
\[
\langle b,b\rangle=\langle b\rangle,\qquad
\langle b,c\rangle=\langle b,2e_1\rangle=A[2].
\]
Thus
\[
\langle b,b\rangle\cap 2A=0,
\qquad
\langle b,c\rangle\cap 2A=\langle2e_1\rangle\cong\mathbf Z/2.
\]
The quotients are also different:
\[
A/\langle b\rangle\cong\mathbf Z/4\cong\text{type }(2),
\qquad
A/A[2]\cong\mathbf Z/2\cong\text{type }(1).
\]
The SNFs of \([D\mid C_I]\) and \([D\mid C_{II}]\) are respectively \((1,4)\) and \((1,2)\). Therefore individual primewise profiles do not determine even the joint intersection profile.

### 3.2 Rank-deficient counterexample

Take
\[
D=\operatorname{diag}(4,0),\qquad A=\mathbf Z/4\oplus\mathbf Z.
\]
Let \(e\) generate the torsion summand and \(f\) the free summand, and compare
\[
L_0=\langle2f\rangle,\qquad L_e=\langle2f+e\rangle.
\]
Both have free rank \(1\) and trivial torsion intersection. For every prime \(p\) and every \(k\ge0\), the intersections \(L_0\cap p^kA\) and \(L_e\cap p^kA\) are abstractly infinite cyclic, hence their unindexed primewise intersection types agree at every level. Nevertheless
\[
A/L_0\cong \mathbf Z/4\oplus\mathbf Z/2,
\qquad
A/L_e\cong \mathbf Z/8,
\]
because in the second case \(e=-2f\) forces \(8f=0\). Also \(L_0\) and \(L_e\) are not in the same \(\operatorname{Aut}(A)\)-orbit: every automorphic image of \(2f\) has even torsion coordinate, while \(2f+e\) has odd torsion coordinate.

At \(p=2\), the missing datum is visible in the index
\[
[L_0:L_0\cap2A]=1,\qquad [L_e:L_e\cap2A]=2.
\]
Thus rank-deficient cases require at least free rank plus lattice saturation/index data; abstract intersection types alone fail even before mixed primes are considered.

### 3.3 Mixed-prime test

Take
\[
D=\operatorname{diag}(12,6),\qquad
A=\mathbf Z/12\oplus\mathbf Z/6\cong
(\mathbf Z/4\oplus\mathbf Z/2)\oplus(\mathbf Z/3\oplus\mathbf Z/3).
\]
Under CRT put
\[
b=(0,3),\qquad c=(6,3).
\]
Their \(2\)-primary components are respectively \((0,1)\) and \((2,1)\) in
\(\mathbf Z/4\oplus\mathbf Z/2\), while both have trivial \(3\)-primary component. Consider
\[
C_I=(b,b),\qquad C_{II}=(b,c).
\]
Every individual primewise profile agrees, but the joint \(2\)-primary intersections differ exactly as in §3.1. Exact Smith normal forms are
\[
\operatorname{SNF}[D\mid C_I]=(3,12),
\qquad
\operatorname{SNF}[D\mid C_{II}]=(3,6).
\]
In primary form the quotients have \(2\)-parts \(\mathbf Z/4\) and \(\mathbf Z/2\), with the same \(3\)-part \(\mathbf Z/3\oplus\mathbf Z/3\). This confirms that separate prime reports do not repair failure to form the joint subgroup before profiling.

## 4. Selected lift and its scope

The witnessed obstruction is that the unindexed, individual-residue, primewise intersection profile is insufficient in both finite two-residue and rank-deficient settings. Three candidate lifts arise:

1. Keep the individual primewise profile and forbid duplicate residues — rejected: duplicates are legitimate presentations, and the rank-deficient collision has no duplicates or finite torsion profile distinction.
2. Pass immediately to full Aut-orbit canonicalization of the subgroup lattice — sufficient in principle, but costly and unnecessary for the two observed defects.
3. Form the complete subgroup \(L=\operatorname{im}C\) first, report its prime-primary joints, and record both isomorphism type and index of every \(L_p\cap p^kA_p\), plus free rank and saturation data in the rank-deficient case. This is the **selected lift**, called `JointIndexedPrimeFilteredProfile`.

This lift distinguishes all counterexamples above. It is not claimed complete for arbitrary rank or arbitrary free rank; that remains a verification obligation. No geometric, physical, or three-cell structure is introduced.

## 5. R1/R2 certification

Two operations were tested explicitly:

- **Accepted construction:** the exact rank-two orbit tables and the indexed joint profile. The former builds new canonical structure and is primarily R2; it also removes a witnessed ambiguity, so the two descriptions overlap.
- **Failed candidate:** the individual unindexed primewise profile. Testing and rejecting it against \(D=\operatorname{diag}(4,2)\), \(\operatorname{diag}(4,0)\) and \(\operatorname{diag}(12,6)\) removes no obstruction by itself and constructs no valid replacement. It is a certification/refutation operation and is neither R1 nor R2.

The finite correction of the characteristic-pair criterion (especially exclusion of \((4,3,1)\)) is naturally R1-like, while the new orbit tables are R2-like. Since this round contains R1, R2, and a genuine neither operation, the overall class is ambiguous. The existence of the certification/refutation operation shows that not every legitimate record-producing operation is R1 or R2 under the present meanings; no universal third rule is declared from this finite evidence. R1 and R2 overlap in constructions that both remove an ambiguity and add structure, but they do not collapse because the failed-candidate audit is neither.

```json
{
  "round": "RW-029",
  "selected_lift": {
    "name": "JointIndexedPrimeFilteredProfile",
    "obstruction": "Unindexed individual residue primewise filtered profiles collide for D=diag(4,2) pairs (b,b) vs (b,c), for rank-deficient D=diag(4,0) with L0=<2f> vs Le=<2f+e>, and for mixed-prime D=diag(12,6).",
    "structure": "First generate the joint subgroup L, then record primewise intersections L_p intersect p^k A_p together with their isomorphism types and indices in L_p; in rank-deficient cases also record free rank, saturation rank, and p-adic saturation indices of the free projection.",
    "retained": "Joint versus individual residue intersections, finite-torsion/free placement, mixed-prime decomposition, and the distinction between equal order, equal subgroup type, and equal ambient type.",
    "obligation": "Prove or refute completeness beyond the tested rank<=2 finite diagonal cases and the displayed rank-deficient family; check rank 3 and multiple free summands; compare with full Aut(A)-orbit classification.",
    "cost": "Finite Smith normal form, elementary divisor extraction, and subgroup-index computations; moderate.",
    "assumptions": [
      "Presentations are finitely generated abelian groups from diagonal D with columns C.",
      "The image subgroup L is formed before taking intersection profiles.",
      "Prime-primary decomposition is used only as an algebraic invariant, not as a physical decomposition."
    ]
  },
  "alternative_lifts": [
    {
      "name": "IndividualPrimewiseFilteredProfile",
      "why_not_selected": "Refuted by D=diag(4,2) duplicate-versus-joint pair, by D=diag(4,0), and by the mixed-prime CRT example."
    },
    {
      "name": "FullAutOrbitCanonicalization",
      "why_not_selected": "Sufficient but unnecessarily costly for the witnessed defects and not yet implemented uniformly for rank-deficient lattices."
    },
    {
      "name": "RawColumnPresentationCanonicalForm",
      "why_not_selected": "Retains presentation artifacts and still needs Aut(B) reduction; does not by itself track free saturation or joint filtered intersections."
    }
  ],
  "new_terms": [
    "Aut-invariant regular characteristic subgroup",
    "second-level multiplicity",
    "top-two characteristic obstruction",
    "joint indexed primewise filtered profile",
    "free saturation index"
  ],
  "claims": [
    {
      "id": "C1",
      "status": "CHECKED",
      "text": "For all 15 partitions of degree 7, the exceptional 2-primary types are (6,1),(5,2),(4,2,1); all others have only regular characteristic subgroups."
    },
    {
      "id": "C2",
      "status": "CHECKED",
      "text": "For all 22 partitions of degree 8, the exceptional 2-primary types are (7,1),(6,2),(5,3),(5,2,1),(4,2,1,1); (4,3,1) is not exceptional."
    },
    {
      "id": "C3",
      "status": "PROVED",
      "text": "Nonregular characteristic 2-primary pairs require strict first two parts a>b with a-b>=2 and b occurring once; then the extra subgroups are <2^r e1+2^(b-1)e2>, r=b,...,a-2, of cyclic types (2),...,(a-b)."
    },
    {
      "id": "C4",
      "status": "PROVED",
      "text": "In type (4,3,1), the shear e2 -> e2+2e3 moves <2e2+e3> to a different subgroup, so an internal gap below an adjacent top part does not create a characteristic subgroup."
    },
    {
      "id": "C5",
      "status": "CHECKED",
      "text": "There are respectively 9, 12, and 6 Aut(A)xAut(B) orbit types for rank two with m=2 in ambient types (3,1),(3,2),(2,2), with the displayed subgroup and quotient types."
    },
    {
      "id": "C6",
      "status": "PROVED",
      "text": "SNF of the presented quotient alone does not separate all orbit types; in ambient (3,1), quotient SNF (2) occurs for subgroup types (1,1) and (2)."
    },
    {
      "id": "C7",
      "status": "PROVED",
      "text": "In D=diag(4,2), residues b=e2 and c=e2+2e1 have identical individual profiles, while pairs (b,b) and (b,c) have different joint intersections with 2A and quotient types (2) versus (1)."
    },
    {
      "id": "C8",
      "status": "PROVED",
      "text": "In D=diag(4,0), L0=<2f> and Le=<2f+e> have identical abstract primewise intersection types at every level but quotients Z4+Z2 and Z8 and different saturation indices."
    },
    {
      "id": "C9",
      "status": "CHECKED",
      "text": "The mixed-prime CRT example with D=diag(12,6) has identical individual prime profiles but yields SNF (3,12) versus (3,6)."
    },
    {
      "id": "C10",
      "status": "UNRESOLVED",
      "text": "Universal completeness of JointIndexedPrimeFilteredProfile outside the tested rank<=2, small mixed-prime, and one-free-summand families is not established."
    },
    {
      "id": "C11",
      "status": "CHECKED",
      "text": "Rejecting the failed individual-profile candidate is neither R1 nor R2, while the accepted indexed joint construction is R2 with an R1 effect; the round is therefore ambiguous overall."
    }
  ],
  "countermodels": [
    "D=diag(4,2): C_I=(b,b) versus C_II=(b,c), b=e2, c=e2+2e1; individual profiles agree, joint intersections and quotients differ.",
    "D=diag(4,0): L0=<2f> versus Le=<2f+e>; all abstract primewise intersection types agree, quotients are (2,1)-finite versus (3), and Aut orbits differ.",
    "D=diag(12,6): CRT residues b=(0,3), c=(6,3); individual prime profiles agree while SNFs are (3,12) and (3,6).",
    "Characteristic-type countermodel: in A=(3,1), <2e1> and <2e1+e2> are both characteristic C4 subgroups but have quotients C2^2 and C4.",
    "Internal-gap countermodel: (4,3,1) has top gap 1 and an internal gap 2, but the top shear destroys invariance of the candidate subgroup."
  ],
  "operads": [
    {
      "name": "JointSubgroupOrbitRecord",
      "scope": "Finite presentable abelian groups with diagonal relations, subgroup generated by columns, and tested rank<=2 plus one-free-summand examples.",
      "evidence": "9/12/6 orbit tables and the D=diag(4,2), diag(4,0), diag(12,6) countermodels.",
      "open_obligations": "General rank, multiple free summands, arbitrary prime powers, and comparison with full Aut-orbit canonicalization."
    }
  ],
  "antibodies": [
    {
      "name": "Individual-Profile-Addition-Is-Not-Joint",
      "scope": "Residue-generated subgroups when more than one residue is present.",
      "evidence": "D=diag(4,2) and D=diag(12,6) pairs with identical individual profiles but different generated subgroup intersections.",
      "open_obligations": "Determine the minimal joint data needed when residue multiplicity varies."
    },
    {
      "name": "Abstract-Intersection-Type-Is-Not-RankDef-Embedding",
      "scope": "Rank-deficient diagonal presentations with a free part.",
      "evidence": "D=diag(4,0), L0=<2f> versus Le=<2f+e>.",
      "open_obligations": "Classify all free-saturation invariants needed for arbitrary free rank."
    },
    {
      "name": "Characteristic-Subgroup-Type-Does-Not-Fix-Embedding",
      "scope": "Finite 2-primary abelian groups with nonregular characteristic subgroups.",
      "evidence": "Two distinct characteristic C4 subgroups in type (3,1) with different quotients.",
      "open_obligations": "Record embedded characteristic pairs rather than subgroup types alone."
    }
  ],
  "move_class": "ambiguous",
  "move_class_note": "The correction of the characteristic criterion is R1-like, the orbit tables and indexed joint profile construct structure (R2), and rejection of the failed individual-profile candidate is a certification/refutation operation that is neither. R1 and R2 overlap in accepted constructions but do not collapse because the failed-candidate audit remains outside both.",
  "ledger_line": "RW-029 [ambiguous]: p2 exceptions n7=3,n8=5; (4,3,1) rejected; orbit tables 9/12/6; D4,2,D4,0,D12,6 profile collisions; selected JointIndexedProfile; failed candidate neither.",
  "open_obligations": [
    "Test completeness of JointIndexedPrimeFilteredProfile for rank 3 and for multiple free summands.",
    "Compare the indexed joint profile against full Aut(A)-orbit canonicalization on all small 2-primary groups.",
    "Extend the rank-two orbit table to odd primes and to m>2 columns where duplicate generators may alter presentation but not image.",
    "Keep c1 through c8 and the seven-break E UNRESOLVED; invent no occurrence or sign table.",
    "Keep h=2 separate from unresolved occurrence parity.",
    "Do not introduce a 3-cell absent a concretely witnessed H2/H1 fusion.",
    "Keep RW-021 S1/S2 conditional and invent no missing M.",
    "Continue distinguishing pure certification moves from R1 and R2 rather than declaring a universal third rule."
  ],
  "next_prompt": "RW-030: Stress-test JointIndexedPrimeFilteredProfile. Enumerate 2-primary rank-3 diagonal types of total degree 4 and 5 with m<=3 columns, classify Aut(A)-orbits versus joint indexed profiles, and search specifically for two subgroups with equal joint filtered intersection types and indices but different Aut orbits or quotients. Include one rank-deficient case with two free summands and one mixed-prime CRT case. Independently verify that the sums and intersections of the extra characteristic subgroups in exceptional types (7,1),(5,3),(4,2,1,1) introduce no additional nonregular characteristic subgroup beyond the displayed cyclic H_r and regular subgroups. Keep c1..c8 and seven-break E unresolved, keep h=2 separate from parity, add no 3-cell absent witnessed H2/H1 fusion, and retain RW-021 S1/S2 as conditional. Apply the R1/R2 certification trigger to one accepted and one rejected operation and state explicitly whether a new neither-class move appears. End with the exact RECORD JSON."
}
```

## RW-030 — Stress test of JointIndexedPrimeFilteredProfile

### 1. Scope convention used for this round

For a finite abelian group A, let ℋ(A) contain the regular characteristic subgroups and every exceptional cyclic subgroup H_r already admitted for that type. For a subgroup K ≤ A generated by at most m columns, use the joint indexed datum

P(K) = ( rank_free(A), [A:K]_p for all primes p,
         |K ∩ H| and intersection type for H ∈ ℋ(A) ).

The column number m is not treated as intrinsic: duplicate columns leave K and P(K) unchanged. All groups in the main table have rank three, so every subgroup can be generated by at most three elements; hence m ≤ 3 imposes no restriction on the subgroup enumeration. This is not a new lift; it records the exact convention being stress-tested.

### 2. Rank-three 2-primary types of total degree 4 and 5

The rank-three partitions are:

| total degree | type λ | A | Aut(A)-orbits of subgroups | collisions of P plus index | different quotient with equal P |
|---|---|---|---|---|---|
| 4 | (2,1,1) | Z/4 ⊕ (Z/2)^2 | 9 | none | none |
| 5 | (3,1,1) | Z/8 ⊕ (Z/2)^2 | 14 | none | none |
| 5 | (2,2,1) | (Z/4)^2 ⊕ Z/2 | 12 | none | none |

The counts follow by the invariant keys below.

#### 2.1 Type (2,1,1)

Let L = 2A ≅ Z/2 and A[2] ≅ (Z/2)^3.

- For K ≤ A[2], Aut(A) preserves L and acts transitively on subspaces with fixed dimension r = dim K and s = dim(K ∩ L). Feasible pairs are
  (0,0); (1,0),(1,1); (2,0),(2,1); (3,1): six orbits.
- If K is not inside A[2], its image in A/A[2] is the unique one-dimensional quotient. Doubling forces L ≤ K ∩ A[2]. The intersection B = K ∩ A[2] has dimension 1, 2, or 3; these give three orbits.

Thus 6 + 3 = 9. The triple (|K|, |K ∩ L|, |K ∩ A[2]|) is distinct on all nine: if K ≤ A[2], then |K| = |K ∩ A[2]|; otherwise |K| = 2|K ∩ A[2]|.

#### 2.2 Type (3,1,1)

Let e have order 8, let E ≅ (Z/2)^2, L = 4A, 2A = ⟨2e⟩ ≅ Z/4, A[2] = L ⊕ E, and A[4] = ⟨2e⟩ ⊕ E.

The orbits split into three strata.

1. **K ≤ A[2].** As in a 3-dimensional F_2 space with distinguished line L, fixed (dim K, dim K ∩ L) gives six orbits.
2. **K ≤ A[4], K ⊄ A[2].** Write K = ⟨2e + v⟩ + B, where B = K ∩ A[2] contains L, v ∈ E, and dim B = 1 + q with q = 0,1,2. For q = 0,1 there are two cases: v ∈ B∩E, or v ∉ B∩E. These are distinguished by whether |K ∩ 2A| = 4 or 2. For q = 2 only the first case exists. Count: 2 + 2 + 1 = 5.
3. **K contains an order-8 element.** Then L ≤ B = K ∩ A[2], 2A ⊆ K ∩ A[4], and the order-8 generator can be normalized modulo B by an automorphism. Only dim B = 1,2,3 survive: three orbits.

Total 6 + 5 + 3 = 14. The key consisting of |K| and the orders of K ∩ L, K ∩ 2A, K ∩ A[2], K ∩ A[4] separates all strata: in stratum 2, |K ∩ A[4]| = |K|; in stratum 3, |K ∩ A[4]| = |K|/2; stratum 1 has K ⊆ A[2]. Inside each stratum the displayed intersections separate the listed cases.

#### 2.3 Type (2,2,1)

Let A = (Z/4)^2 ⊕ Z/2, W = 2A ≅ (Z/2)^2, and V = A[2] ≅ (Z/2)^3 with W a distinguished plane.

1. **K ≤ V.** Fixed (dim K, dim K ∩ W) gives six subspaces classes: r=0; r=1 with s=0,1; r=2 with s=1,2; r=3 with s=2.
2. **K not inside V.** Let U be the image of K in A/V ≅ (Z/2)^2, of dimension r=1 or 2, and B = K ∩ V. The doubling map identifies A/V with W, so the image of U by doubling is a line if r=1 and all of W if r=2, and it must lie in B.
   - r=1: B can be L (dim1), L plus one outside-V/W direction (dim2 with W-intersection1), W (dim2 with W-intersection2), or V (dim3): four orbits.
   - r=2: B must contain W, so B = W or V: two orbits.

Total 6 + 6 = 12. The key (|K|, |K ∩ W|, |K ∩ V|) determines r = log_2(|K|/|K ∩ V|), dim B, and dim(B ∩ W), and separates all twelve.

**Result.** Across all 35 Aut-orbits, no two subgroups have equal (joint filtered intersection types, index vector) but different Aut(A)-orbits; consequently no such pair can have different quotients. This is a checked finite enumeration, not a universal statement.

### 3. Rank-deficient case with two free summands

Take A = Z^2 ⊕ Z/4 and compare

K_0 = ⟨(2,0;0)⟩,      K_1 = ⟨(2,0;1 mod 4)⟩.

Both need one column. They are not Aut(A)-equivalent:

- K_0 ⊂ 2A;
- K_1 ⊄ 2A, because its torsion coordinate is odd.

Their quotients are also non-isomorphic:

- A/K_0 ≅ Z ⊕ Z/2 ⊕ Z/4;
- A/K_1 ≅ Z ⊕ Z/8.

Interestingly, both have the same total torsion order 8 and both have infinite ambient index.

If one retains only torsion-coordinate intersections, then K_0 ∩ T = K_1 ∩ T = 0 and a collision is possible. Including the free filtration K ∩ 2^j A distinguishes them immediately. Therefore any reusable finite-prime profile for matrices with zero diagonal entries must carry a free-rank/free-filtration tag; otherwise it has a concrete countermodel. With that tag, this rank-deficient case has no collision.

### 4. Mixed-prime CRT case

Let A = A_2 ⊕ A_3, with A_2 of type (2,1,1) and A_3 = Z/3. In additive abelian groups,

K = K_2 ⊕ K_3 for every subgroup K ≤ A, where K_p = K ∩ A_p.

Indeed, for x ∈ K its p-primary component is an integer multiple of x by a Bézout idempotent, hence lies in K. Also Aut(A) = Aut(A_2) × Aut(A_3). Consequently, equality of prime-indexed profiles across all primes reduces to prime-by-prime equality, with no cross-prime mixing.

For a concrete mixed comparison choose K_3 = A_3 in both subgroups and let K_2 be respectively the distinguished line L = 2A_2 and any line not contained in 2A_2. Both K are nontrivial at both primes and have equal total order and total index. Their 2-primary profiles differ at |K ∩ 2A_2|, so no equal-profile/different-orbit pair occurs. This is a proved decomposition plus a checked example, not an empirical CRT analogy.

### 5. Exceptional characteristic types (7,1), (5,3), (4,2,1,1)

All symbols below are 2-primary; e has the largest order indicated by λ.

#### 5.1 Type (7,1)

Let A = ⟨e⟩ ⊕ ⟨f⟩, |e|=2^7, |f|=2. The exceptional cyclic characteristic subgroups are

H_s = ⟨2^s e + f⟩,   s = 1,2,3,4,5.

They are characteristic: an automorphism sends e to an odd multiple of e plus a multiple of f, and f to f plus a multiple of 2^6 e. For s ≥ 1, multiplying the added f-coordinate by 2^s kills it; the possible addition to the e-coordinate is in ⟨2^6 e⟩ ⊂ H_s. Inversion of the automorphism shows equality.

The regular characteristic subgroups here are generated by pure multiples 2^a e and by subgroups of the form ⟨2^r e, f⟩, together with 0 and A. Direct calculation gives:

- for s<t,
  H_s + H_t = ⟨2^s e, f⟩ (up to replacing s by min(s,t)), which is regular;
  H_s ∩ H_t = ⟨2^{t+1} e⟩, regular;
- with a pure subgroup ⟨2^k e⟩, intersection is a pure multiple subgroup and sum is either H_s or a regular subgroup;
- with a regular ⟨2^r e, f⟩, the sum is regular, while the intersection is either H_s itself when s ≥ r or a pure multiple subgroup.

Thus sums and intersections introduce no new nonregular characteristic subgroup beyond the displayed H_s and the regular ones.

#### 5.2 Type (5,3)

Let |e|=2^5, |f|=2^3. The exceptional cyclic characteristic subgroup is

H = ⟨2^3 e + 2^2 f⟩ = ⟨8e + 4f⟩, order 4.

Its three nonzero elements are 8e+4f, 16e, and 24e+4f. Automorphisms have the restrictions
e ↦ u e + a f,   f ↦ 2^2 b e + t f,
with u,t odd. One checks directly that 8e+4f maps to 4n multiples of the generator modulo its order-2 element 16e; no other cyclic subgroup with both coordinates nonzero survives arbitrary scaling and these two shears.

For a regular coordinate subgroup S = ⟨2^a e, 2^b f⟩, characteristicity requires b ≤ a ≤ b+2 (with the evident truncated cases). Intersecting H with S gives one of 0, ⟨16e⟩, or H itself. In summing, if S contains either coordinate 8e or4f, the other coordinate is recovered; if it contains neither, the sum is H or an unchanged regular subgroup. The resulting coordinate pairs satisfy the same b ≤ a ≤ b+2 range or collapse to H. Hence no new characteristic sum or intersection appears.

#### 5.3 Type (4,2,1,1)

Let |e|=16, |f|=4, and g,h have order 2. The exceptional cyclic characteristic subgroup is

H = ⟨4e + 2f⟩ ≅ Z/4.

An automorphism sends e to an odd multiple of e plus f-and-torsion terms; multiplying by 4 kills the f-order-4 and elementary terms and leaves 4e modulo 8e. It sends f to an odd multiple of f plus 4-multiples of e and elementary terms; multiplying by 2 kills elementary terms and changes 2f only by 8e. Thus the image of 4e+2f is an odd multiple of it modulo its double 8e, so H is invariant.

Intersecting H with a regular characteristic subgroup gives 0, ⟨8e⟩, or H. A sum either contains 4e or 2f separately, in which case it is a regular coordinate/elementary subgroup, contains H, or is H itself; elementary g,h summands remain direct and unchanged because H has zero g,h coefficient. Again no additional nonregular subgroup is generated.

These are exact generator checks for the displayed exceptional types; they are not claimed as a classification for larger λ.

### 6. R1/R2 certification trigger

One accepted audit operation in this round was the exhaustive comparison of the twelve orbits of type (2,2,1) with the existing JointIndexedPrimeFilteredProfile key. It removed no obstruction and constructed no new structure; it only certified that the existing key separates the listed cases. Under the certification trigger it is `neither`.

One rejected operation was the proposal to regard the apparent r=1/r=2 pairs in type (2,2,1) as an obstruction requiring an additional characteristic subgroup. Direct calculation showed that |K ∩ V| already distinguishes them, so there was no witnessed obstruction to remove. This attempted R1 proposal is discarded.

Thus no new genuine neither-class operation appears. The already logged certification/audit type remains `neither`; R1 and R2 do not collapse. The historical unresolved occurrences c1…c8 and the seven-break E remain untouched, h=2 remains separate from parity, no 3-cell is introduced, and the RW-021 S1/S2 table remains conditional.

```json
{
  "round": "RW-030",
  "selected_lift": null,
  "alternative_lifts": [
    {
      "name": "RestrictJointProfileToTorsionOnly",
      "why_not_selected": "Rejected because the rank-deficient example Z^2 ⊕ Z/4 with K0=<2e1> and K1=<2e1+t> then loses the free-filtration distinction, although their quotients and Aut-orbits differ."
    },
    {
      "name": "AddRankThreeCounterexampleLift",
      "why_not_selected": "No equal-profile/different-orbit witness was found among the 35 Aut-orbits of types (2,1,1), (3,1,1), and (2,2,1); inventing an obstruction is forbidden."
    }
  ],
  "new_terms": [
    "free-filtration tag for rank-deficient presentations",
    "exceptional cyclic characteristic subgroup H_r"
  ],
  "claims": [
    {
      "id": "RW-030-C1",
      "status": "PROVED",
      "text": "For finite abelian A=product A_p, every subgroup decomposes as direct sum of K∩A_p, and Aut(A) is the product of the prime-primary Aut groups; hence the joint prime-indexed profile separates globally exactly when each primewise profile does."
    },
    {
      "id": "RW-030-C2",
      "status": "PROVED",
      "text": "For types (2,1,1), (3,1,1), and (2,2,1), the stated intersection and order keys give the Aut-orbit strata and distinguish all strata: respectively 9, 14, and 12 classes."
    },
    {
      "id": "RW-030-C3",
      "status": "CHECKED",
      "text": "Across all 35 rank-three 2-primary Aut-orbits of total degree 4 or 5, no two distinct orbits have equal JointIndexedPrimeFilteredProfile plus index data; hence no equal-profile pair has different quotients."
    },
    {
      "id": "RW-030-C4",
      "status": "CHECKED",
      "text": "For exceptional types (7,1), (5,3), and (4,2,1,1), finite generation checks show that sums and intersections of the displayed cyclic characteristic subgroups with regular characteristic subgroups produce only zero, regular subgroups, or the displayed cyclic groups; no further nonregular characteristic subgroup is generated."
    },
    {
      "id": "RW-030-C5",
      "status": "CHECKED",
      "text": "In A=Z^2⊕Z/4, K0=<2e1> and K1=<2e1+t> are non-Aut-equivalent, have non-isomorphic quotients Z⊕Z/2⊕Z/4 and Z⊕Z/8, and are separated by the free filtration K∩2^j A; a torsion-only profile would miss the distinction."
    },
    {
      "id": "RW-030-C6",
      "status": "CHECKED",
      "text": "All subgroups in the rank-three table are generated by at most three elements; column repetitions change no subgroup or profile and are presentation artifacts."
    },
    {
      "id": "RW-030-C7",
      "status": "UNRESOLVED",
      "text": "The historical c1 through c8 signs/occurrences, the seven-break E, h=2 versus occurrence parity, and any fusion requiring a 3-cell remain unresolved and were not modified."
    },
    {
      "id": "RW-030-C8",
      "status": "ASSUMED",
      "text": "The stress test uses the RW-029 JointIndexedPrimeFilteredProfile with explicit cyclic exceptional H_r included and with a free-rank/free-filtration tag when diagonal zeros occur; no new physical or geometric assumption is introduced."
    }
  ],
  "countermodels": [
    "If a profile with two free summands records only finite-torsion intersections, A=Z^2⊕Z/4 has K0=<2e1> and K1=<2e1+t> with K0∩T=K1∩T=0 but different Aut-orbits and quotients Z⊕Z/2⊕Z/4 versus Z⊕Z/8.",
    "No countermodel was found to the augmented JointIndexedPrimeFilteredProfile on the three rank-three 2-primary types of total degree 4 or 5 with m≤3."
  ],
  "operads": [
    {
      "name": "FilteredSubgroupOrbitAudit",
      "scope": "Finite abelian p-groups of rank three and small total degree, with distinguished characteristic subgroups and subgroups generated by at most three columns.",
      "evidence": "Separated 9, 14, and 12 Aut-orbits for types (2,1,1), (3,1,1), (2,2,1).",
      "open_obligations": "Extend to rank four and to odd primes; test larger total degrees and groups with multiple free summands."
    }
  ],
  "antibodies": [
    {
      "name": "TorsionOnlyProfile-Erases-FreePosition",
      "scope": "Finitely generated abelian groups with both free and torsion summands.",
      "evidence": "A=Z^2⊕Z/4 with <2e1> versus <2e1+t>.",
      "open_obligations": "Classify the minimal free-rank and free-filtration data needed for every number of free summands."
    },
    {
      "name": "Exceptional-Cyclic-H-Closure-Check",
      "scope": "Types (7,1), (5,3), (4,2,1,1) only.",
      "evidence": "Generator and intersection calculations over Z/2^k showed no new nonregular characteristic subgroup from sums/intersections.",
      "open_obligations": "Prove a general classification for larger exceptional types rather than extrapolating from these three."
    }
  ],
  "move_class": "neither",
  "move_class_note": "The accepted operation was a pure certification check of existing profile distinctions and constructed no structure; the rejected (2,2,1) obstruction proposal failed exact checking. Neither is a new R1 or R2 instance. This confirms the already present certification/audit neither-class without asserting a universal third rule.",
  "ledger_line": "RW-030 [neither]: rank3 deg4/5 2-types orbits 9/14/12, all profile-separated; exceptions (7,1),(5,3),(4,2,1,1) closed under sums/intersections; rank-def Z2+Z4 needs free tag; CRT splits; no new move; c/E unresolved.",
  "open_obligations": [
    "Keep c1 through c8 and the seven-break E UNRESOLVED; invent no occurrence or sign table.",
    "Keep h=2 separate from unresolved parity.",
    "Do not introduce a 3-cell absent a concretely witnessed H2/H1 fusion.",
    "Retain RW-021 S1/S2 as conditional.",
    "Extend the rank-three orbit/profile test to rank four and to odd primes without extrapolating from 2-primary degree 4 or 5.",
    "Classify free-filtration tags for presentations with one, two, or more zero diagonal entries.",
    "Test whether exceptional cyclic H_r lists for larger types remain sufficient under all sums and intersections.",
    "Continue distinguishing pure certification moves from R1 and R2 rather than declaring a universal third rule."
  ],
  "next_prompt": "RW-031: Extend the JointIndexedPrimeFilteredProfile audit beyond rank-three 2-primary degree 4/5. First treat rank four with total 2-degree 5 and 6 and m<=4 columns, enumerating Aut-orbits and searching for equal profile+index but different Aut-orbits or quotients. Include at least one homocyclic rank-four type and one non-homocyclic type with repeated exponents. Then run the analogous smallest odd-prime case p=3 in rank three, checking whether any extra characteristic subgroups beyond regular and displayed cyclic H_r are needed. Audit a presentation with one free summand plus torsion, complementing RW-030's two-free-summand case. Apply the R1/R2 certification trigger to one accepted and one rejected operation. Preserve unresolved c1..c8 and seven-break E, keep h=2 independent of parity, add no 3-cell without witnessed fusion, retain RW-021 S1/S2 conditional, and end with the exact RECORD JSON."
}
```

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

###1. Finite presentation and cycle lattice

Use the five directed edges \(s,a,b,c,d\) and four vertices \(v_0,v_1,v_2,v_3\):

- \(s:v_0\to v_1\),
- \(a:v_1\to v_2\), \(b:v_2\to v_0\),
- \(c:v_1\to v_3\), \(d:v_3\to v_0\).

Let \(\partial_1(\text{edge})=v_{\rm head}-v_{\rm tail}\). Then
\[
\gamma_1=s+a+b,\qquad \gamma_2=s+c+d,
\]
and \(\partial_1\gamma_1=\partial_1\gamma_2=0\). If a chain has coordinates
\((S,A,B,C,D)\), then \(\partial_1=0\) gives
\[
A=B,\qquad C=D,\qquad S=A+C.
\]
Hence
\[
\ker\partial_1=\{(x+y,x,x,y,y):x,y\in\mathbb Z\}
=\mathbb Z\gamma_1\oplus\mathbb Z\gamma_2 .
\]
This is an exact integral rank-two cycle lattice.

Choose the \(\mathbb Z\)-valued \(1\)-cochain
\[
\phi(s,a,b,c,d)=(0,2,4,4,6).
\]
Then
\[
\phi(\gamma_1)=6,\qquad \phi(\gamma_2)=10,
\]
and its loop-image subgroup is \(\phi(\ker\partial_1)=2\mathbb Z\). Its primitive normalization is
\[
\phi_{\rm p}:=\tfrac12\phi=(0,1,2,2,3),
\]
with \(\phi_{\rm p}(\gamma_1)=3\), \(\phi_{\rm p}(\gamma_2)=5\), and loop image \(\mathbb Z\).

No lift is needed in this round: the declared finite \(\mathbb Z\)-cell structure suffices.

### 2. Face attachments, boundaries, Smith data

In the basis \((\gamma_1,\gamma_2)\) of \(\ker\partial_1\), the four face-boundary maps are:

\[
A_1=\begin{pmatrix}2&0\\0&3\end{pmatrix},\quad
A_2=\begin{pmatrix}2&1\\0&2\end{pmatrix},\quad
A_3=\begin{pmatrix}2&1&3\\0&2&3\end{pmatrix},\quad
A_4=\begin{pmatrix}3&3&3&3\\0&0&0&0\end{pmatrix}.
\]

Every column lies in \(\ker\partial_1\); therefore
\[
\partial_1\partial_2=0
\]
exactly for all four complexes. The Smith normal forms, quotients, kernels and saturations are:

| Complex | SNF of \(\partial_2|_{\ker\partial_1}\) | Index in full lattice / saturation | \(H_1=\ker\partial_1/\operatorname{im}\partial_2\) | \(H_2=\ker\partial_2\) |
|---|---:|---:|---|---|
| D1 | \(\operatorname{diag}(1,6)\) | \([\mathbb Z^2:D_1]=6\); \(\operatorname{sat}D_1=\mathbb Z^2\) | \(\mathbb Z/6\) | \(0\) |
| D2 | \(\operatorname{diag}(1,4)\) | index \(4\); saturation \(=\mathbb Z^2\) | \(\mathbb Z/4\) | \(0\) |
| D3 | \(\operatorname{diag}(1,1,0)\) | index \(1\); \(D_3=\mathbb Z^2\), saturated | \(0\) | \(\mathbb Z\), generator \((-3,-6,4)\) |
| D4 | \(\operatorname{diag}(3,0)\) plus zero columns | \(\operatorname{sat}D_4=\mathbb Z\gamma_1\); \([\operatorname{sat}D_4:D_4]=3\) | \(\mathbb Z/3\oplus\mathbb Z\) | \(\mathbb Z^3\), e.g. generated by \(e_1-e_2,e_2-e_3,e_3-e_4\) |

For D3, the kernel relation is
\[
-3(2\gamma_1)-6(\gamma_1+2\gamma_2)+4(3\gamma_1+3\gamma_2)=0.
\]
Thus all three rank-two matrices D1, D2, D3 have different quotients despite equal rank. For D4, multiplying in four identical faces leaves the image unchanged but creates a three-dimensional \(H_2\).

### 3. Raw and primitive face defects

The raw face defects are the evaluations of \(\phi\) on each face generator; the primitive defects use \(\phi_{\rm p}=\phi/2\).

| Complex | Raw defect tuple | Raw generated subgroup | Primitive defect tuple | Primitive subgroup |
|---|---|---|---:|---:|
| D1 | \((12,30)\) | \(6\mathbb Z\) | \((6,15)\) | \(3\mathbb Z\) |
| D2 | \((12,26)\) | \(2\mathbb Z\) | \((6,13)\) | \(\mathbb Z\) |
| D3 | \((12,26,48)\) | \(2\mathbb Z\) | \((6,13,24)\) | \(\mathbb Z\) |
| D4 | \((18,18,18,18)\) | \(18\mathbb Z\) | \((9,9,9,9)\) | \(9\mathbb Z\) |

Relative to the full loop images, the raw indices of the defect subgroups are respectively \(3,1,1,9\) in \(2\mathbb Z\); the primitive indices are the same: \(3,1,1,9\) in \(\mathbb Z\). Scaling reveals no new index here, but reduction modulo a common factor can.

### 4. Exactness versus cocycle status modulo \(2,3,4,5\)

A \(1\)-cochain modulo \(m\) is exact exactly when both cycle evaluations vanish modulo \(m\). Thus raw exactness requires \(m\mid\gcd(6,10)=2\), while primitive exactness would require \(m\mid\gcd(3,5)=1\), which never happens for the tested moduli.

Being a cocycle is a different requirement: every face defect must vanish modulo \(m\). Let \(E\) mean exact, \(C\) mean cocycle, and “—” mean neither. Exactness alone cannot occur here because every face boundary is a cycle; hence exact implies cocycle.

Raw \(\phi\):

| \(m\) | D1 | D2 | D3 | D4 |
|---:|:---:|:---:|:---:|:---:|
| 2 | \(E+C\) | \(E+C\) | \(E+C\) | \(E+C\) |
| 3 | \(C\) | — | — | \(C\) |
| 4 | — | — | — | — |
| 5 | — | — | — | — |

Primitive \(\phi_{\rm p}\):

| \(m\) | D1 | D2 | D3 | D4 |
|---:|:---:|:---:|:---:|:---:|
| 2 | — | — | — | — |
| 3 | \(C\) | — | — | \(C\) |
| 4 | — | — | — | — |
| 5 | — | — | — | — |

The distinction between failures is visible. For example:

- Raw modulo \(2\) is exact and in fact represented by the zero potential because every edge value is even.
- Primitive modulo \(2\) is not exact: its cycle values are \((3,5)\equiv(1,1)\pmod2\).
- Raw modulo \(3\) in D1 is a cocycle because \(12,30\equiv0\pmod3\), but is not exact because \(\phi(\gamma_2)=10\not\equiv0\pmod3\).
- Primitive modulo \(3\) in D1 is likewise a cocycle but not exact because \(5\not\equiv0\pmod3\).
- Raw modulo \(3\) in D2 fails cocycle status on \(\gamma_1+2\gamma_2\): \(26\equiv2\pmod3\), independently of the cycle failure \(10\not\equiv0\).

### 5. Reversal probes

A general cycle-chain has coordinates \((x+y,x,x,y,y)\) in \((s,a,b,c,d)\) order.

1. **Reversing one edge occurrence in one face.** This subtracts \(2\) from a single coordinate of that face boundary. Since no coordinate vector \(e_s,e_a,\dots\) belongs to \(\ker\partial_1\), closure is destroyed: \(\partial_1\) of the modified face is nonzero. Thus \(\partial_1\partial_2\ne0\) on every tested complex. No loop evaluation is then defined for that modified boundary.

2. **Reversing one constituent cycle occurrence.** Changing one \(+ \gamma_j\) occurrence to \(-\gamma_j\) changes the coefficient of \(\gamma_j\) by \(-2\). The modified face remains an integer combination of cycles, so closure and \(\partial_1\partial_2=0\) are preserved. Exact evaluation changes:
   \[
   \Delta_{\gamma_1}=-2\phi(\gamma_1)=-12,\qquad
   \Delta_{\gamma_2}=-20
   \]
   raw, and \(-6,-10\) primitive. Hence closure is preserved but exact cycle evaluation is not. The evaluation is preserved modulo \(m\) only when \(m\) divides the relevant change: raw \(\gamma_1\): \(m=2,3,4\); raw \(\gamma_2\): \(m=2,4,5\); primitive \(\gamma_1\): \(m=2,3\); primitive \(\gamma_2\): \(m=2,5\).

3. **Reversing one entire face.** Negating a whole column preserves closure. It reverses the sign of the face evaluation. It therefore preserves absolute value, zero/nonzero status and all divisibility conditions, hence cocycle status modulo every modulus, but it does not preserve the oriented exact value except when that value is zero.

4. **Reversing one whole doubled or tripled cycle term.** Reversing \(2\gamma_1\), \(3\gamma_2\), or the whole \(3\gamma_1\) term in a face still leaves a combination of cycles, so closure is preserved. If it is the whole face, this reduces to case 3. If it is one term of a combined face, the evaluation changes by twice that term; for example reversing \(3\gamma_1\) changes the raw evaluation by \(-36\) and the primitive evaluation by \(-18\). Exact evaluations change unless the term evaluates to zero; modular preservation occurs only when the modulus divides the change.

Thus closure alone is much weaker than invariance of cycle evaluation. Only orientation-negation of a whole face preserves absolute/divisibility data; single edge flips preserve neither closure nor a legitimate loop evaluation.

### 6. Subdivision and intermediate potentials

The shared edge \(s\) occurs in multiple face boundaries (two in D1–D2, three in D3, and four copies in D4). Replace it by three consecutive edges \(s_1,s_2,s_3\) with
\[
s=s_1+s_2+s_3
\]
and choose the nontrivial integer sum-preserving split
\[
\phi(s_1,s_2,s_3)=(2,-4,2),\qquad 2-4+2=0=\phi(s),
\]
whose primitive split is \((1,-2,1)\).

In the subdivided graph, the cycle lattice still has rank two and is generated by
\[
\gamma_1'=s_1+s_2+s_3+a+b,\qquad
\gamma_2'=s_1+s_2+s_3+c+d.
\]
Relative to this cycle basis:

- all matrices \(A_1,A_2,A_3,A_4\) are unchanged;
- all SNF invariants, \(H_1,H_2\), saturation data and face-defect subgroups are unchanged;
- all exact/cocycle conclusions modulo \(2,3,4,5\) are unchanged.

The intermediate values differ. A local cumulative potential along the subdivided shared edge is
\[
0\to 2\to -2\to 0
\]
raw, and
\[
0\to 1\to -1\to 0
\]
primitive. A trivial split would give \(0,0,0,0\). These intermediate vertex potentials are presentation artifacts; only the total and cycle/face integrals are invariant. No global integer potential exists because the cycle evaluations are nonzero.

### 7. R1/R2 test and scope

- Constructing the cycle lattice and Smith data mainly looks like R2 structure construction.
- Attaching faces can simultaneously remove a named cycle obstruction (R1) and create a new \(C_2\) module (R2), so these instances are ambiguous rather than proof that R1 and R2 are identical.
- Passing to primitive normalization can be read either as removing a scaling defect or constructing a normalized cochain; again ambiguous.
- Certification, refusal of rank-only quotients, refusal of raw-reduction quotients, and negative reversal probes do not change the finite object and do not discharge an object-level obstruction. They are clear “neither” operations under the stated R1/R2 headings.

Consequently the aggregate move class for this round is **neither**, while some local operations are R1, R2, or ambiguous. No collapse of R1/R2 is established. The countermodels above show that rank alone cannot determine \(H_1\) and that raw reduction modulo a common factor can erase a nonzero primitive class. No geometry, metric, connection, symmetry group, or physical interpretation has been introduced.

```json
{
  "round": "RW-006",
  "selected_lift": null,
  "alternative_lifts": [],
  "new_terms": [
    "multi-generator cycle lattice",
    "primitive face-defect subgroup",
    "exactness-cocycle separation modulo composite m",
    "split-intermediate path potential",
    "rank-insufficiency countermodel"
  ],
  "claims": [
    {
      "id": "C1",
      "status": "CHECKED",
      "text": "For the specified five-edge graph, ker(partial_1)=Z gamma_1 + Z gamma_2 and partial_1 partial_2=0 for D1-D4."
    },
    {
      "id": "C2",
      "status": "CHECKED",
      "text": "The restricted partial_2 Smith forms are (1,6), (1,4), (1,1,0), and diag(3,0) plus zeros for D1-D4 respectively."
    },
    {
      "id": "C3",
      "status": "CHECKED",
      "text": "H1 is Z/6, Z/4, 0, Z/3+Z for D1-D4; H2 is 0,0,Z,Z^3. D1-D3 are full rank, D4 has saturation Z gamma_1 and torsion index 3."
    },
    {
      "id": "C4",
      "status": "CHECKED",
      "text": "Raw face-defect generated subgroups are 6Z,2Z,2Z,18Z; primitive ones are 3Z,Z,Z,9Z."
    },
    {
      "id": "C5",
      "status": "CHECKED",
      "text": "Raw phi modulo 2 is exact, while primitive phi/2 modulo 2 is not exact; cocycle status and exactness differ, e.g. both are cocycles but not exact modulo 3 in D1 and D4."
    },
    {
      "id": "C6",
      "status": "CHECKED",
      "text": "Reversing one edge occurrence breaks partial_1 partial_2=0 in every tested face; reversing a cycle constituent or whole multiple preserves closure, while whole-face reversal preserves divisibility/cocycle status but reverses sign."
    },
    {
      "id": "C7",
      "status": "CHECKED",
      "text": "Splitting s into three integer parts (2,-4,2) preserves all cycle, SNF, torsion, saturation and defect invariants but changes intermediate local potentials (0,2,-2,0)."
    },
    {
      "id": "C8",
      "status": "CHECKED",
      "text": "Rank-two face images can yield distinct H1 (Z/6, Z/4, 0), so rank alone is insufficient; raw mod-2 reduction hides the nontrivial primitive cycle class."
    },
    {
      "id": "C9",
      "status": "UNRESOLVED",
      "text": "Whether certification and refusal can be reanalyzed as discharges of higher-order obligations without changing the R1/R2 taxonomy remains unresolved."
    }
  ],
  "countermodels": [
    "D1, D2 and D3 all have partial_2 rank 2 but H1 = Z/6, Z/4 and 0 respectively.",
    "Raw phi has all edge values even and is exact mod 2, whereas primitive phi/2 has cycle values (3,5) and is not exact mod 2.",
    "A single edge-occurrence reversal breaks cycle closure, whereas reversing a whole cycle occurrence preserves closure but changes its exact evaluation.",
    "Four identical D4 faces leave the image 3Z gamma_1 unchanged while producing H2 = Z^3."
  ],
  "operads": [
    {
      "name": "MultiGeneratorFaceLattice",
      "scope": "Finite connected directed graphs with abelian Z-valued 1-cochains and formal 2-cell attachments whose boundaries lie in ker partial_1; computes cycle-basis matrices, Smith data, saturation, H1/H2, raw and primitive defect subgroups, and exactness versus cocycle status modulo m.",
      "evidence": "RW-006 D1-D4: rank-two shared-edge graph, multiple face generators, redundant faces, composite moduli 2,3,4,5, reversals and sum-preserving subdivision.",
      "open_obligations": "Test cycle rank above two, higher composite Smith interactions, arbitrary torsion products, compensating multi-edge reversals, and subdivisions of several shared edges; extend beyond abelian composition only if a concrete failure requires it."
    }
  ],
  "antibodies": [
    {
      "name": "Rank-Alone-Does-Not-Determine-Quotient",
      "scope": "Finite integer matrices mapping into a free lattice, especially face-boundary maps into ker partial_1 with possible non-saturated images.",
      "evidence": "RW-006: D1, D2 and D3 all have rank 2 but quotients Z/6, Z/4 and 0; D4 has rank 1 and free-plus-torsion quotient Z/3+Z.",
      "open_obligations": "Pair with explicit Smith or determinantal-divisor certification; classify when additional columns change only torsion versus also saturation or kernel."
    }
  ],
  "move_class": "neither",
  "move_class_note": "Lattice/face/normalization steps are variously R1, R2, or ambiguous, but certification, refusal of rank-only/raw-reduction quotients, and negative reversal probes are clear neither operations because they change no object and resolve no object-level obstruction. Hence the aggregate contains a genuine neither class; no collapse of R1/R2 is forced.",
  "ledger_line": "RW-006 [neither]: D1-D4 SNF (1,6)/(1,4)/(1,1)/(3); H1=Z6/Z4/0/Z3+Z; H2=0/0/Z/Z3; raw mod2 exact vs primitive not; edge flip breaks closure, cycle/face flips preserve closure; refusal/certification outside R1/R2.",
  "open_obligations": [
    "Test rank-three cycle lattices and matrices with several interacting composite Smith invariants.",
    "Classify compensated multi-edge reversals that preserve both closure and selected modular cycle evaluations.",
    "Determine general invariance of primitive integral normalization under signed subdivisions of edges shared by several faces.",
    "Distinguish changes in image, saturation and kernel when faces are duplicated or removed.",
    "Resolve whether certification and refusal are permanently additional move classes or discharges of higher-order obligations."
  ],
  "next_prompt": "RW-007: THREE-CYCLE COMPOSITE LATTICE AND COMPENSATED SIGNS. Work only with finite directed cells and Z-valued additive comparisons; introduce no geometry, metric, connection or physical interpretation. Use a connected rank-three graph with cycles gamma1,gamma2,gamma3 and a Z-cochain phi with cycle evaluations (12,18,30), presented so a primitive integer normalization exists. Compare D1 generated by (2 gamma1, 3 gamma2, 5 gamma3); D2 generated by (2 gamma1, gamma1+2 gamma2, 2 gamma2+3 gamma3); D3 generated by those plus (6 gamma1+6 gamma2+15 gamma3) and a duplicate face; and D4 generated by four distinct composite relations chosen to mix the three coordinates. For each compute exact partial_1 partial_2, Smith normal form, determinantal divisors, H1, H2, image saturation, and raw and primitive face defects. Test exactness versus cocycle status modulo 4,6,8,9,12. Probe single-edge reversal, compensated two-edge reversals that may restore closure, constituent-cycle reversal, whole-face reversal, and reversal of whole multiple-cycle terms; report closure and exact/modular evaluation effects separately. Subdivide an edge occurring in at least two faces using two independent signed integer sum-preserving splits and separate invariant Smith/defect data from intermediate potentials. Explicitly test R1/R2 on lattice construction, face attachment, primitive normalization, certification and refusal, and reversal probes; report clear neither operations without forcing them into R1/R2. Return exact certificates, at most one operad and one antibody, and a self-contained next prompt."
}
```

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

Let additive comparisons take values in \(\mathbb Z\). The graph has directed edges \(a_i:v_0\to v_i\) and \(b_i:v_i\to v_0\), with
\[
\partial_1 a_i=v_i-v_0,\qquad \partial_1 b_i=v_0-v_i.
\]
Thus a face column \(c=(x,y,z)\in\mathbb Z^3\) in the cycle basis \(\gamma_i=a_i+b_i\) is presented at edge level as
\[
B(c)=x(a_1+b_1)+y(a_2+b_2)+z(a_3+b_3).
\]
Consequently \(\partial_1 B(c)=0\) identically. The initial face matrix has columns
\[
c_1=(2,-1,-1),\quad c_2=(4,-1,-3),\quad
c_3=(4,-3,-1),\quad c_4=(2,1,-3).
\]
The cycle functional is \(\phi(\gamma)=(12,18,30)\); its global gcd is \(d=6\), so the primitive functional is \(\phi/6=(2,3,5)\).

### 1. Face-attachment ladder

Let \(L_s\) be the subgroup generated by the first-stage face columns. Add, in order,
\[
c_5=(1,0,-1),\quad c_6=(1,-1,0),\quad
c_7=(1,0,0),\quad c_8=c_5.
\]
Every stage satisfies \(\partial_1\partial_2=0\) exactly.

| Stage | face columns | rank | determinantal divisors \(\Delta_k\) | nonzero SNF | \(H_1=\mathbb Z^3/L_s\) | \(\operatorname{rk}H_2=\operatorname{rk}\ker\partial_2\) | saturation \(L_s^{sat}\) | \([L_s^{sat}:L_s]\) |
|---|---|---:|---|---|---|---:|---|---:|
| \(S_0\) | \(c_1,\ldots,c_4\) | 2 | \(\Delta_1=1,\Delta_2=2,\Delta_3=0\) | \(1,2\) | \(\mathbb Z\oplus\mathbb Z/2\) | 2 | \(P=\{x+y+z=0\}\) | 2 |
| \(S_1\) | \(+c_5\) | 2 | \(1,1,0\) | \(1,1\) | \(\mathbb Z\) | 3 | \(P\) | 1 |
| \(S_2\) | \(+c_6\) | 2 | \(1,1,0\) | \(1,1\) | \(\mathbb Z\) | 4 | \(P\) | 1 |
| \(S_3\) | \(+c_7\) | 3 | \(1,1,1\) | \(1,1,1\) | \(0\) | 4 | \(\mathbb Z^3\) | 1 |
| \(S_4\) | \(+c_8\) | 3 | \(1,1,1\) | \(1,1,1\) | \(0\) | 5 | \(\mathbb Z^3\) | 1 |

Exact kernel certificates are as follows. In column-coordinate order:

- For \(c_1,\ldots,c_4\), a \(\mathbb Z\)-basis of \(\ker\partial_2\) is
  \[
  (-4,1,1,0),\qquad (-3,2,0,-1).
  \]
- At \(S_1\), extend these by zero and add
  \[
  (-1,1,0,0,-2),
  \]
  certifying \(c_2-c_1=2c_5\).
- At \(S_2\), add
  \[
  (1,0,0,0,-1,-1),
  \]
  certifying \(c_1-c_5=c_6\).
- At \(S_3\), extend by zero in the \(c_7\) coordinate; \(c_7\) is rationally independent of the plane.
- At \(S_4\), add
  \[
  (0,0,0,0,1,0,0,-1),
  \]
  certifying \(c_5-c_8=0\).

Thus \(\ker\partial_2\) is free of ranks \(2,3,4,4,5\), as required; no torsion can occur in the kernel of a map between free abelian groups.

### 2. Raw/primitive face defects and modular tests

For a column \(c\), the raw face defect is \(r(c)=\phi(c)=12x+18y+30z\), and the primitive defect is \(p(c)=r(c)/6=2x+3y+5z\). The cumulative defect vectors are:

\[
\begin{aligned}
S_0:&\quad r=(-24,-60,-36,-48), &p=(-4,-10,-6,-8),\\
S_1:&\quad r=( -24,-60,-36,-48,-18), &p=(-4,-10,-6,-8,-3),\\
S_2:&\quad r=(\ldots,-6), &p=(\ldots,-1),\\
S_3:&\quad r=(\ldots,12), &p=(\ldots,2),\\
S_4:&\quad r=(\ldots,-18), &p=(\ldots,-3).
\end{aligned}
\]
Hence \(\gcd r\) is \(12\) at \(S_0\) and \(6\) at \(S_1,\ldots,S_4\); \(\gcd p\) is \(2\) at \(S_0\) and \(1\) thereafter. Also \(\phi(L_0)=12\mathbb Z\), while \(\phi(L_s)=6\mathbb Z\) from \(S_1\) onward; \(\phi(\mathbb Z^3)=6\mathbb Z\).

Keep three notions separate.

1. **Chain closure**: \(\partial_1\partial_2=0\). This holds exactly at every unmodified stage and remains valid modulo every \(m\).
2. **Exactness modulo \(m\)** of a 1-cochain means existence of a vertex potential mod \(m\), equivalently vanishing on every graph cycle. Raw \(\phi\) is exact precisely when \(m\mid\gcd(12,18,30)=6\). Primitive \(\phi/6\) is exact only when \(m\mid\gcd(2,3,5)=1\).
3. **Cocycle modulo \(m\)** means every face defect is \(0\bmod m\).

For the requested moduli \(m\in\{2,3,4,5,6,7,8,9,10,12,18,24\}\):

| Stage | raw cocycle mod \(m\) | primitive cocycle mod \(m\) | raw exact mod \(m\) | primitive exact mod \(m\) |
|---|---|---|---|---|
| \(S_0\) | \(m\in\{2,3,4,6,12\}\) | \(m=2\) | \(m\in\{2,3,6\}\) | none |
| \(S_1\)–\(S_4\) | \(m\in\{2,3,6\}\) | none | \(m\in\{2,3,6\}\) | none |

Exactness is independent of the stage because adding faces does not change the underlying graph cycles. For example, raw cocycle holds mod \(4\) and \(12\) at \(S_0\) but exactness fails there; primitive cocycle holds mod \(2\) at \(S_0\) while primitive exactness does not. These are not contradictions but different conditions.

### 3. Two faces sharing \(a_1\), and edge/face flips

Use faces
\[
F_5=c_5=(1,0,-1),\qquad F_6=c_6=(1,-1,0),
\]
whose edge presentations both have coefficient \(+1\) on \(a_1\) and \(b_1\). Their raw defects are \(-18,-6\), and primitive defects \(-3,-1\).

To evaluate nonclosed boundaries produced by a single-edge flip, one needs an extension of the cycle functional to individual edges. I mark the following choice **SELECTED-LIFT** and do not treat it as forced:

**SELECTED-LIFT: CanonicalTreeEdgeLift.**
Set \(\phi(a_i)=\phi(\gamma_i)\) and \(\phi(b_i)=0\), i.e.
\[
(\phi(a_1),\phi(b_1),\phi(a_2),\phi(b_2),\phi(a_3),\phi(b_3))
=(12,0,18,0,30,0),
\]
and correspondingly primitive values \((2,0,3,0,5,0)\). This uses \(\{a_1,a_2,a_3\}\) as a spanning tree. Verification obligation: any residue on a nonclosed boundary must be reported as lift-dependent; under a coboundary change \(\delta p\), the evaluation shifts by \(p(\partial B)\). Closed-boundary evaluations and closure defects are lift-independent.

Under this lift:

- **Single-edge flip**, change \(a_1\)'s coefficient in \(F_5\) only from \(+1\) to \(-1\). Its boundary incidence becomes
  \[
  \partial_1 F_5=-2(v_1-v_0)\ne0,
  \]
  so exact integral closure fails. Modulo \(m\), closure holds only when \(m\mid2\), i.e. among the listed moduli only \(m=2\). Its raw defect changes from \(-18\) to \(-42\), primitive from \(-3\) to \(-7\); \(F_6\) stays at \(-6,-1\). Thus integral closure fails, mod-2 closure holds, raw cocycle can still hold mod \(2,3,6\), and primitive cocycle fails. If instead one flips \(b_1\), closure again breaks with defect \(+2(v_1-v_0)\), but the defect value under this lift remains \(-18\). This explicitly exposes lift dependence.
- Flipping \(a_1\) in both \(F_5\) and \(F_6\) gives raw defects \(-42,-30\) and primitive \(-7,-5\); each face has closure defect \(-2(v_1-v_0)\). Again only mod-2 closure survives.
- **Compensated two-edge flip**: flip both \(a_1\) and \(b_1\) in \(F_5\). This replaces its cycle vector by \((-1,0,-1)\). Closure is preserved exactly. Its raw/primitive defects are \(-42,-7\). Thus closure can hold while the cocycle residue changes from \(-18/-3\) to \(-42/-7\). Flipping \(a_1,b_1\) in \(F_6\) gives \((-1,-1,0)\) with defects \(-30,-5\).
- **Whole-face reversal** of \(F_5\) sends \(c_5\mapsto-c_5=(-1,0,1)\), preserves closure, and sends defects to \(18,3\). Whole reversal of \(F_6\) gives defects \(6,1\).
- **Multi-cycle subset reversal**: reversing only the \(\gamma_3\) pair inside \(F_5\) sends it to \((1,0,1)\), with defects \(42,7\), while preserving closure. For a subset of size two, reverse \(\gamma_1\) and \(\gamma_3\) in the three-cycle face \(c_2=(4,-1,-3)\), obtaining \((-4,-1,3)\), with raw defect \(24\) and primitive defect \(4\); closure remains exact. Across the whole final face set, raw defect gcd remains \(6\) and primitive gcd remains \(1\).

In every closed-boundary modification above, graph exactness of \(\phi\) is unchanged: raw exactness still occurs exactly for \(m\in\{2,3,6\}\), and primitive exactness for no listed \(m\ge2\).

### 4. Signed subdivision of \(a_1\)

The edge \(a_1\) occurs in all eight final faces, with first coefficients \(2,4,4,2,1,1,1,1\). Insert a new vertex \(w\) and replace \(a_1:v_0\to v_1\) by
\[
e':v_0\to w,\qquad e'':w\to v_1.
\]
Every face coefficient \(x\) on \(a_1\) becomes coefficient \(x\) on both \(e'\) and \(e''\); thus the new cycle is \(e'+e''+b_1\), and \(\partial_1 B(c)=0\) remains exact. The cycle evaluations remain
\[
\phi(\gamma_1)=12,\quad \phi(\gamma_2)=18,\quad \phi(\gamma_3)=30
\]
for every split because a face contribution is \(x(\phi(e')+\phi(e''))\). All raw and primitive face defects are therefore invariant.

Two signed sum-preserving splits of the original edge value \(12\) are tested:

1. \((\phi(e'),\phi(e''))=(18,-6)\). This is signed and sum-preserving, and every edge value remains divisible by \(6\). Division by \(6\) gives the integer primitive edge values \((3,-1)\). Cycle and face data are unchanged.
2. \((\phi(e'),\phi(e''))=(5,7)\). Again sum-preserving, but \(5\) and \(7\) are not divisible by \(6\). The raw cochain still exists and all cycle sums and face defects remain divisible by \(6\), but there is no integer edgewise primitive cochain obtained by dividing every subdivided edge value by \(6\). The primitive functional survives only on cycles/face sums.

Raw exactness modulo \(m\) still holds for \(m\in\{2,3,6\}\). Potentials at the original vertices are unchanged mod these \(m\), but the intermediate potential at \(w\) is not invariant:
\[
p(w)-p(v_0)=\phi(e')\pmod m.
\]
For the first split it is \(0\bmod 2,3,6\); for the second it is \(1\bmod2\), \(2\bmod3\), and \(5\bmod6\). The endpoint value \(p(v_1)-p(v_0)=12\) is unchanged. Thus subdivision alters only intermediate potential data and edgewise divisibility, not invariant cycle/face data.

### 5. R1/R2 classification and scope

Explicit operation classification:

- Adding \(c_5=(1,0,-1)\): **both** — it removes the witnessed saturation-index-2 obstruction and constructs a new face; it also narrows raw cocycle moduli from \(\{2,3,4,6,12\}\) to \(\{2,3,6\}\).
- Adding \(c_6\): **R2** — image and saturation are unchanged; it adds a face and raises \(H_2\) rank.
- Adding \(c_7=(1,0,0)\): **both** — it removes the free \(H_1\) quotient and constructs rank-three image.
- Adding duplicate \(c_8\): **R2** — no image, SNF, or \(H_1\) change, but \(\operatorname{rk}H_2\) rises from \(4\) to \(5\).
- Single-edge flips, compensated pair flips, whole-face reversals, and multi-cycle subset reversals: **neither** — they are orientation/perturbation diagnostics; some create or preserve closure while changing cocycle residues, but do not remove an existing obstruction or create a new structural type in the required sense.
- Signed subdivision: **R2** as a structural refinement introducing a vertex and two edges; the choice between \((18,-6)\) and \((5,7)\) is a presentation/diagnostic choice, itself neither.
- Canonical-tree edge lift: **R2** — it introduces an extension convention needed to evaluate nonclosed boundaries.
- Exact SNF/determinant/modular certification and refusal to identify algebraic data with geometry: **neither**, and is not forced into R1/R2.

R1 and R2 do not collapse generally: the duplicate-face addition is R2 without removing the image obstruction, while a single-edge flip creates an obstruction rather than removing one. They can overlap (adding \(c_5\) or \(c_7\)) and can both be inadequate descriptions (certification, obstruction creation). Hence the round is classified as **ambiguous**, not because the computations are ambiguous, but because the round contains both-overlap and neither-class operations; certification/refusal remains outside a forced R1/R2 dichotomy.

No geometry, curvature, physical symmetry, or physical interpretation is inferred from these finite algebraic records.

```json
{
  "round": "RW-008",
  "selected_lift": {
    "name": "CanonicalTreeEdgeLift",
    "obstruction": "After a single-edge flip a formal face boundary is no longer closed, so its evaluation is not determined by cycle sums alone.",
    "structure": "Extend the cycle functional to directed edges by phi(a_i)=phi(gamma_i), phi(b_i)=0, and evaluate any edge chain additively; primitive values are (2,0,3,0,5,0).",
    "retained": "All closed-cycle evaluations, exact closure diagnostics, directed incidence, and integer raw/primitive values on the original graph.",
    "obligation": "Any residue on a nonclosed boundary is lift-dependent modulo vertex coboundaries; recheck changes using p(boundary) and do not claim gauge-invariant uniqueness.",
    "cost": "Six specified edge values and choice of spanning tree; no new vertices or rational coefficients.",
    "assumptions": [
      "The set {a1,a2,a3} is chosen as a spanning tree.",
      "Additive evaluation extends from cycles to arbitrary directed edge chains.",
      "Nonclosed-boundary residues are reported relative to this lift."
    ]
  },
  "alternative_lifts": [
    {
      "name": "SymmetricHalfEdgeLift",
      "why_not_selected": "Assigning phi_i/2 to both a_i and b_i gives integer raw values (6,9,15) but nonintegral primitive values for (2,3,5), introducing rationals."
    },
    {
      "name": "GaugeOrbitResidue",
      "why_not_selected": "Reporting only the class modulo coboundaries is gauge-safe but multivalued for nonclosed boundaries and does not give one integer residue."
    },
    {
      "name": "RefuseNonclosedEvaluation",
      "why_not_selected": "Costs no assumption but loses all modular residue information for the broken-closure flip, which is needed to separate closure, cocycle, and exactness."
    }
  ],
  "new_terms": [
    "canonical tree edge lift",
    "raw/primitive cocycle defect",
    "compensated cycle-pair reversal",
    "edgewise primitive split",
    "saturation-index ladder"
  ],
  "claims": [
    {
      "id": "RW008-C1",
      "status": "PROVED",
      "text": "For every stage and for both subdivisions, partial_1 partial_2=0 exactly because each face column is a combination of cycles a_i+b_i."
    },
    {
      "id": "RW008-C2",
      "status": "CHECKED",
      "text": "The five stages have determinantal divisors (1,2,0), (1,1,0), (1,1,0), (1,1,1), (1,1,1); H1 is Z+Z/2, Z, Z, 0, 0; kernel ranks are 2,3,4,4,5; saturation index changes 2,1,1,1,1."
    },
    {
      "id": "RW008-C3",
      "status": "CHECKED",
      "text": "Raw face defects are (-24,-60,-36,-48), then appended (-18,-6,12,-18); primitive defects are obtained by division by 6; raw defect gcd is 12 then 6, primitive gcd is 2 then 1."
    },
    {
      "id": "RW008-C4",
      "status": "CHECKED",
      "text": "Raw phi is exact modulo m exactly for m dividing 6; primitive phi/6 is exact for no listed modulus. Raw cocycle holds for {2,3,4,6,12} at S0 and {2,3,6} thereafter; primitive cocycle holds only for m=2 at S0 and never thereafter."
    },
    {
      "id": "RW008-C5",
      "status": "CHECKED",
      "text": "A single-a1 flip breaks closure by -2(v1-v0), survives closure modulo 2 only, and changes F5 raw/primitive defects to -42/-7. A compensated flip of a1,b1 preserves exact closure yet gives the same -42/-7 defects, showing closure and cocycle condition are independent."
    },
    {
      "id": "RW008-C6",
      "status": "CHECKED",
      "text": "Both signed splits 12=18+(-6) and 12=5+7 preserve all cycle and face evaluations; the first retains divisibility of every edge value by 6 and an integer primitive edge cochain, while the second retains only cycle-level divisibility by 6."
    },
    {
      "id": "RW008-C7",
      "status": "ASSUMED",
      "text": "Evaluation of broken-boundary residues uses the selected canonical tree lift; changing it by a coboundary shifts those residues by the boundary potential."
    },
    {
      "id": "RW008-C8",
      "status": "UNRESOLVED",
      "text": "Whether presentation-perturbation/certification operations form a permanent additional move class beyond R1/R2 remains unresolved."
    }
  ],
  "countermodels": [
    "Adding c5=(1,0,-1) both removes the saturation-index obstruction and constructs a face, while also destroying raw cocycle modulo 4 and 12; thus R1 and R2 overlap and obstruction removal need not monotonically enlarge modular solvability.",
    "A single-edge flip has broken integral closure but closure modulo 2; raw exactness modulo 2 holds while primitive exactness modulo 2 fails, so closure, cocycle, and exactness cannot be conflated.",
    "The split 12=5+7 leaves all cycle and face evaluations divisible by 6 but destroys divisibility of individual edge values by 6, refuting any claim that edgewise primitive normalization is subdivision-invariant.",
    "The duplicate face c8 leaves image, SNF, saturation, and H1 unchanged while increasing H2 rank, showing pure structure construction without image-obstruction removal."
  ],
  "operads": [
    {
      "name": "FaceAttachmentCohomologyAudit",
      "scope": "Finite connected directed graphs with Z-valued additive 1-cochains and formal directed 2-cell boundaries expressed in a cycle basis; ordered face attachments, duplicates, signed face reversals, and single-edge subdivisions included.",
      "evidence": "RW-008 five-stage ladder, exact SNF/determinantal divisors, kernel bases, raw/primitive defect vectors, and separate modular closure/cocycle/exactness tests.",
      "open_obligations": "Higher cells, torsion-valued coefficients, multiple subdivisions, non-saturated images after selective face deletion, and nonabelian composition only if later required."
    }
  ],
  "antibodies": [
    {
      "name": "Edgewise-Divisibility-Is-Not-Cycle-Invariant-Under-Subdivision",
      "scope": "Additive Z cochains on formal directed graphs where an edge shared by multiple faces is replaced by signed directed segments.",
      "evidence": "The splits 12=18+(-6) and 12=5+7 leave cycle values (12,18,30) and every face defect unchanged, but only the first preserves divisibility of every edge value by 6 and permits an integer primitive edge cochain.",
      "open_obligations": "Classify all integer signed splits preserving edgewise divisibility by d and distinguish intermediate vertex potentials from invariant cycle data under repeated subdivisions."
    }
  ],
  "move_class": "ambiguous",
  "move_class_note": "The round contains both-class operations (c5 and c7 remove saturation/H1 obstructions while adding faces), pure R2 operations (c6, duplicate c8, subdivision, canonical lift), and neither-class orientation/perturbation/certification operations. R1 and R2 neither collapse nor exhaust all moves.",
  "ledger_line": "RW-008 [ambiguous]: face ladder SNF (1,2)->(1,1)->(1,1,1); saturation index 2->1; H2 ranks 2,3,4,4,5. Raw/primitive cocycle and exactness separated; flips and (18,-6)/(5,7) splits show closure, edge divisibility and intermediate potentials differ.",
  "open_obligations": [
    "Classify broken-boundary residues modulo vertex coboundaries and determine when a canonical lift changes any modular conclusion beyond the closure-invariant part.",
    "Classify all integer signed subdivisions that preserve an edgewise primitive cochain versus only cycle/face integrality.",
    "Determine how duplicate removal or selective face deletion changes image, saturation, SNF, H2 rank, and cocycle moduli independently.",
    "Decide whether presentation perturbation and certification/refusal require a permanent additional move class.",
    "Test higher cells and torsion-valued comparisons only after a witnessed obstruction that current Z-valued formal faces cannot express."
  ],
  "next_prompt": "ROUND RW-009: GAUGE-ORBIT DEFECTS AND REPEATED SIGNED SUBDIVISIONS. Start from the RW-008 final graph: vertices v0,v1,v2,v3, edges a_i:v0->v_i, b_i:v_i->v0, cycle values (12,18,30), and eight face columns c1..c8=(2,-1,-1),(4,-1,-3),(4,-3,-1),(2,1,-3),(1,0,-1),(1,-1,0),(1,0,0),(1,0,-1). Work only with finite directed cells and Z-valued additive comparisons. (1) For a face boundary broken by flipping one coefficient of a1, determine the set of all possible evaluations under vertex coboundaries modulo each m in {2,3,4,5,6,7,8,9,12,18,24}; separate the coboundary-invariant residue from lift-dependent terms. (2) Subdivide a1 twice using two intermediate vertices, with three segment values summing to 12; test signed splits that preserve divisibility of every edge value by 6 and splits that do not, and track integer primitive edge cochains versus cycle-functional integrality. (3) Delete one face and duplicate another selectively; recompute partial_1 partial_2, SNF, determinantal divisors, H1, H2 kernel bases, saturation index, raw/primitive face defects, and separate closure/cocycle/exactness modulo the listed moduli. (4) Classify every operation as R1, R2, both, or neither without forcing certification/refusal into R1/R2. Return exact certificates and at most one operad and one antibody."
}
```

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

