# What does a forgotten color cost?

## Statement

In the nine-point affine-plane example in *Witnessed-Difference Erasure* §3.2, remove two of the twelve lines. Assign a bit to each point and require that both colors occur on each surviving line. The source reports the number of ways to extend each coloring of the **first** removed line. Keeping one color from **each** removed line reveals the relation between them. This is a local application of Jeremy H. Carroll’s *Projection Obstruction for Factorized States*, v6.9.26, §§7.4–7.6 (CC-BY-4.0). The affine-plane construction and its one-line census come from the erasure manuscript. [Projection paper](../../../../atlas/archive/080_projection_obstruction/010_projection_obstruction/projection_obstruction.md) · [Erasure manuscript, §3.2](../../witnessed_difference_erasure/paper.md) · [Original census](../../witnessed_difference_erasure/evidence/erasure_census.json)

## Holds On (Terms)

Use all nine labeled points of the affine plane over the three-element field, all 512 two-colorings, and ordinary natural-number counting. Each of the two removed lines has one color in every legal extension. The replay establishes this by checking that every coloring violates at least two of the original twelve constraints. The retained report specifies which boundary colors the reader receives. A reader given the line identities can also recover which geometry was used. AuthorityEffect None.

## Discharges / Extends

| Geometry of deleted lines | Number of deletion pairs | Extensions at 00 | At 01 | At 10 | At 11 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Intersect in one point | 54 | 1 | 0 | 0 | 1 |
| Parallel | 12 | 0 | 6 | 6 | 0 |

At an intersection the shared point forces the line colors to agree. On two parallel rows colored alike, every point of the third row would have to take the opposite color to keep its transversal mixed. Then that third row violates its own constraint. With opposite colors on the deleted rows, every transversal is already mixed. The third row has eight colorings, of which six are mixed. This proves the parallel multiplicities. Enumeration establishes the unique extension in each legal intersecting case.

Give the reader just the first color and ask whether a completion exists. Both geometries give exactly the same yes/no answer for either color. Give the same reader the same bit and ask for the second color, allowing either geometry but withholding its identity. On first color 0 the correct answers are 0 and 1 respectively. No deterministic decoder can answer both. Supplying the intersection/parallel bit suffices. Supplying the exact first-color **count** also distinguishes these two cases, since the counts are 1 and 6. This illustrates why a DAG edge should identify which report and which later question it serves. [Continuation](cmp-008.md) · [Erasure](cmp-009.md) · [Counting](cmp-018.md)

## Counterexamples / Excluded Scope

The two reconstruction manuscripts make further uses of projection where the choice of record matters.

- **Model count.** Erasure §11 states its marginal theorem over the listed eliminated variables. For the single constraint “both colors occur on (0,0,1),” two assignments of ports 0 and 1 work. Declaring an additional unused port 2 gives four assignments. A report list cannot specify the number of isolated ports. The Lean theorem explicitly sums over `d.elimVars`. [Marginal sum and theorem](../../../../fm/lean/math/Computation/CountDerivLowerBounds.lean)
- **Input cost.** The reconstruction §3.2 quotes a sparse-compiler size using variable and literal counts. The erasure manuscript §14 also charges the number of clauses. Fix one declared variable and give the compiler a list of $m$ empty clauses. Their literal count is zero. The source emits four fixed reference clauses and one signed report per empty clause. The exact output size is $31(4+m)$ monotone reports. Erasing clause boundaries from the size measure hides unbounded output for that fixed variable count. [Sparse compiler](../../../../fm/lean/math/Computation/SparseCountingCompiler.lean)
- **Binary width.** Reconstruction §1.3 attributes the legacy extra bit to DER-184. The central theorem gives a fixed-width letter code exactly when $N\le 2^w$. Four letters fit in two bits. For arbitrary strings over a one-letter alphabet the block width must still be positive to retain length. [Binary coding](../../../../fm/lean/math/Computation/BinaryCoding.lean)
- **QFT.** Reconstruction §§4.7 and 9 disagree about general-width gate synthesis. The eight-module package audit contains 484 public declarations with recorded axiom lists, 98 empty, compared with 387 and 92 in the opening. The compiled list has $n(n+1)/2+\lfloor n/2\rfloor$ indexed gates. Its equality to the DFT uses the package’s cyclotomic and scaling conventions. Approximating all indexed rotations over one fixed gate alphabet and accounting for readout and cost remain separate tasks. [Reconstruction manuscript](../../from_u0_to_computation/paper.md) · [QFT terms and exact theorem](qft_encoding.md)
- **What the manuscripts cover.** The reconstruction passes from a supplied distinction through relative names, rewriting, a machine and verifier on specified encodings, finite multiway histories, Rule 90 shortcuts and algebraic quantum circuits. Its finite equivalences and checks supply no general time bound for finding a shortcut or law on infinite histories. The erasure manuscript also treats flip symmetry and sections, move barriers, oracle models, counting grammars and boundary aggregation. Its comparisons use specified interfaces and cost models. OWE-51 remains open. [Stage 29 index](stage_29_review.md) · [Projection and computation](projection_obstruction.md)

## Lean / Rust / Receipt Pointers

The local Lean proof checks the parallel-row condition and proves the first-color obstruction. The Rust replay constructs all twelve lines from the determinant over the three-element field and checks all 66 deletion pairs against every coloring. The archive supplies the historical single-boundary census. These checks cover the finite example and its stated Boolean consequence. [Lean](../../lean/ComputationReview/ErasedLineBoundary.lean) · [Rust](../../rust/src/erased_line_boundary.rs) · [Receipt](erased_line_boundary.json)
