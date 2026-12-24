# Native follow-up for the 14 open grade-two rows

The source statements and the original replay links are in the [Agent 6 worksheet](../grade_two_agent_6/README.md). This follow-up uses the exact Rust fixtures already listed there. The proof receipts beside this worksheet give the Lean declarations and their axiom dependencies.

## OWE-4816

**Native discharge.** Repair the cochain on the supplied coherently oriented cycle. Compare all rational vertex potentials of the supplied coordinate dimension, charging the sum of nonnegative edge weights times coordinatewise absolute residuals. Summing a coboundary around the cycle gives zero. In each coordinate, the triangle inequality bounds the residual mass below by the magnitude of the circulation. Multiplying by the least edge weight gives the bound. Prefix sums of the cochain after subtracting the circulation at a least-weight edge attain the bound on all coordinates at once. The exact triangle fixture attains 4.

For the matrix norm, compare all nonzero rational inputs with positive input weights and nonnegative output weights. The least uniform bound on weighted output norm divided by weighted input norm is the largest weighted column sum divided by its input weight. The sum inequality proves sufficiency and each coordinate basis vector tests necessity. The two-by-three fixture attains 2 in column 1 using zero-based indexing. [Lean](../../../../fm/lean/Math/Reasoning/GradeTwo/RationalRepair.lean) · [Rust replay](../../../../code/rust/src/tfqm_import/examples/grade_two_agent_six/wdp.rs)

## OWE-4841

**Native discharge.** The task is to repair a rational data vector. Compare all rational potentials for the supplied matrix and charge the weighted absolute residual sum. Adding an image vector to the input and translating the potential leaves each residual unchanged. Subtracting the same potential gives the reverse reindexing and hence equality of the whole cost sets. For the exhibited line and plane with weights (1,2,3), the fixed third residual costs 6 and suitable potentials cancel the two other coordinates. The quotient coordinates `(x+y,z)` and `z` have sections and identify exactly the corresponding image classes, giving cokernel dimensions 2 and 1. [Lean](../../../../fm/lean/Math/Reasoning/GradeTwo/RationalRepair.lean) · [Rust replay](../../../../code/rust/src/tfqm_import/examples/grade_two_agent_six/wdp.rs)

## OWE-4817

**Native discharge on the supplied source-25 transition table.** The zero-depth signature is the present mark and balance, with optional status and price probes. At positive depth the signature adds the status and price, occurrence count, and previous-depth class of each available child. Lean proves equality of these signatures exactly when the corresponding continuation observations agree. It also proves nested refinement and preservation of equality by interning the distinct keys. The existing Rust replay supplies and checks both horizon-two partitions on the bounded source-25 carrier.

The clipped counts retain their signs and the normal mark gives their signed total. With total count at most four, if two states with the same clipped counts differ at a capped entry, one of those entries exceeds two. That state's other counts sum to at most one, so clipping fixes them exactly. The signed total then forces the disputed count as well. The native decoder equations handle either sign for a unique capped entry. At total count five, the two positive count lists `(3,2)` and `(2,3)` have the same clipped counts and signed total. [Lean](../../../../fm/lean/Math/Reasoning/GradeTwo/Source25Future.lean) · [Rust table and decoder](../../../../code/rust/src/tfqm_import/wdp/genesis_future_compression.rs)

## OWE-4713

**Open on the native axiom terms.** The first task is to repair the cochain toward a gradient. Compare vertex potentials on the named unit-weight graphs, charging absolute residual mass. Every C4 residual sums to 4. The zero potential and `(0,-3,-2,-1)` attain this bound with uniform and concentrated residuals, which give loads `(2,2,2,2)` and `(4,4,0,0)`.

For the spectral minimum, compare nonzero vectors by the quadratic energy of the loaded cycle Laplacian divided by squared Euclidean norm. The uniform load has ground value 2 with a constant witness. In the concentrated case the scaled energy difference at `3-r` is an exact sum of squares for the positive root `r²=5`, and `(1,1,2+r,2+r)` attains equality. The repository's constructive ordered field supplies the positive root. The algebraic inequality also applies over real scalars. For the triangle, the Laplacian has value 3 on the zero-sum subspace and the load expression is 6/7. For the `(3,0,0)` cochain, the squared-mass minimum over potentials occurs uniquely at residual `(1,1,1)`, whose absolute mass also attains the lower bound 3. The Lean calculation checks, and its current algebra and order tactics introduce `Classical.choice`. Choice-free proofs of the scaled energy identity and its ordered consequences are the remaining terms for native registration. [Lean inequalities](../../../../fm/lean/Math/Reasoning/GradeTwo/CycleSpectrum.lean) · [Exact root and attainment](../../../../fm/lean/Math/Reasoning/GradeTwo/CycleSpectrumExact.lean)

## OWE-4710

**Open.** Lean now proves interval membership is constant inside a gap, the `4|X|−1` arithmetic bound for endpoint and gap cells, and exact equivalence of robust pair separation with strictly disjoint closed intervals. The remaining proof must identify the Rust endpoint/midpoint enumeration with all realizable signatures and prove that its repeat-free recursion minimizes worst-branch summed prices over the feasible adaptive trees for the finite interval product. [Lean](../../../../fm/lean/Math/Reasoning/GradeTwo/IntervalBounds.lean) · [Rust owner](../../../../code/rust/src/tfqm_import/wdp/calibrated_reports.rs)

## OWE-4748

**Open.** Lean now proves rational left-null certificate soundness for arbitrary rectangular matrices and invariance under reversible row addition. The exact Rust suite checks the named kernel, inverse, and determinant fixtures. The remaining native term is the pivot-and-rank induction that produces the full returned kernel and inverse over arbitrary dimensions, together with arbitrary-size determinant multiplication in that matrix model. [Lean](../../../../fm/lean/Math/Reasoning/GradeTwo/MatrixSteps.lean) · [Rust owner](../../../../code/rust/math/linear_algebra/exact_field/elimination.rs)

## OWE-4758

**Open.** Lean proves the scalar pivot clears the selected entry, the shear is reversible, and the zero-diagonal branch creates diagonal value 2 by multiplying a nonzero off-diagonal entry by its inverse and adding its conjugate. The remaining term is the arbitrary-size Hermitian block induction composing those shears and permutations into an invertible congruence whose replay agrees with the Rust certificate. [Lean](../../../../fm/lean/Math/Reasoning/GradeTwo/MatrixSteps.lean) · [Rust owner](../../../../code/rust/math/linear_algebra/exact_field/congruence.rs)

## OWE-4722

**Open.** The exact coefficients and remainder multipliers have already been replayed. The needed term is a native real trigonometric Taylor theorem with the sixth and seventh derivative bounds for the two-frequency functions on `[-δ,δ]`. The scoped Lean core package has no such real trigonometric development. [Prior calculation and replay](../grade_two_agent_6/README.md#owe-4722)

## OWE-4725

**Open.** The Rust replay verifies the negative pairings for both specific synthetic matrices. A native proof must construct the actual order-24 cyclotomic block entries and both vectors, then evaluate the conjugate products and regularized trace in that field. A rank-one PSD theorem alone supplies only the witness shape. [Prior matrix replay](../grade_two_agent_6/README.md#owe-4725)

## OWE-4882

**Native discharge on the pinned trees.** Executing the 19L57G1 generator rebuilt the 38 reading-R trees and produced the archived detailed JSON byte for byte after decompression. The task is to identify the target pair. Compare the supplied legal one- or two-item replies, charging item count with the stated tie handling for each measure. The projection checks every tree key and the changed-profile lists on the accepted edges. Lean aligns the 38 counts with the accepted-edge totals in the existing census and checks 208 changed-profile edges out of 288. [Lean count](../../../../lean4/Reasoning/GradeThree/ThirdPartyCensus.lean) · [Projection](third_party/verify_projection.py) · [Source rules and bounds](../grade_three_identification/README.md)

## OWE-4883

**Native discharge on the pinned trees.** The same run regenerated all 38 reading-P trees, each with one terminal root and zero edges. The upstream `DER-26213` proof already checks those exact inputs under the standing requirements and two-item policy. This row now shares that proof owner with OWE-6213. [Native census](../grade_three_identification/README.md#owe-6213) · [Historical replay and standing-separation reduction](../grade_two_agent_6/README.md#owe-4883)

## OWE-4887

**Open.** Lean checks the bounded Möbius/divisor-sum census with 54 diverse rows and 29 refusals, including `[2,-1,-1]` at order 3. The earlier exact comparison checked all 1,830 entries against the pinned cyclotomic code. The missing native term is the bridge from the sum over units in the cyclotomic model to the divisor formula, including the partition of roots by exact order. [Lean census](../../../../fm/lean/Math/Reasoning/GradeTwo/V6Census.lean) · [Prior cyclotomic comparison](../grade_two_agent_6/README.md#owe-4887)

OWE-07 remains priced on the autonomous update term. The finite historical calculations use their supplied carriers and operations.

## OWE-6359

**Historical replay open.** Following the local PFP test history back to import `f4a9f27fe` reaches the already-fixed source. The imported ancestry supplies neither the old judge nor the identified 46-case roster. Those exact bytes and ordered inputs are the missing terms for the reported 28/46. The available large-instance checks still require the verified open-leg witness. [Historical and current scopes](../grade_two_agent_6/README.md#owe-6359)

## OWE-6363

**Historical replay open.** The local PFP history starts with the already-fixed completeness tests. A historical execution needs the two pre-fix checker implementations and exact case input. The current false-empty truth control still exhibits the separate input term required by the caller-supplied truth route. [Historical scope and counterexample inputs](../grade_two_agent_6/README.md#owe-6363)

## Reproduction

The fresh historical replay was run from a Git archive of `code/derivation` and `research/identification_dual` at `217130a61a1c591d42f746f7508ffa27b6f7b03b`. Run `python research/identification_dual/run_dual.py --out replay-summary.json --full replay-full.json.gz` from the extracted copy. The SHA-256 of the decompressed detailed JSON is `ce6254c38fd5bf7613ed21d9b876fef17e57f433ff1aba53e499dc3d71090f4b`. The fresh summary also agrees with the archived summary as JSON.

Run `check_primitive_difference --module Reasoning.GradeTwo.<module> --verify-receipt` for `RationalRepair`, `Source25Future`, `IntervalBounds`, `MatrixSteps`, and `V6Census`. The two spectral receipts record their classical dependencies outside the native inventory. To build those two proofs, run `lake -f dag/derivations/integration/grade_two_native_follow_up/lakefile.toml build Reasoning.GradeTwo.CycleSpectrumExact`.

For the identification counts, run `python -X utf8 dag/derivations/integration/grade_three_identification/replay.py <19L57G1-checkout>` and `python -X utf8 dag/derivations/integration/grade_two_native_follow_up/third_party/verify_projection.py <19L57G1-checkout>`. Verify the receipt for `Reasoning.GradeThree.ThirdPartyCensus`. UTF-8 mode makes Windows read the inherited Lean table with the same encoding as its projection.

The correspondence generator reused four successful computational executions and 675 inherited gate classifications after checking the source bindings, registered owners, and unchanged gate inputs. Lean rejected a changed lower bound of 5 on the minimum-4 fixture. The source-25 module checks the mass-five clipping collision explicitly.
