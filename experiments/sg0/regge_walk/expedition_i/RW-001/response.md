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