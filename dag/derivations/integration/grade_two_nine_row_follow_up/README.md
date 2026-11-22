# Follow-up for the nine remaining Grade 2 rows

The [source worksheet](../grade_two_agent_6/README.md) contains the recovered statements, sources, and replay inputs. The [first native follow-up](../grade_two_native_follow_up/README.md) records the preceding proof terms. This pass starts from the post-merge obligations and retains the original statements and receipts.

## OWE-4713

**Native discharge.** The task is to repair the supplied cycle cochains by a gradient. The comparison class is all vertex potentials on the named cycles. The unit-weight L1 cost is the sum of absolute edge residuals. The sums of residuals on the four- and three-cycles are respectively 4 and 3 for every potential. Lean checks the absolute-mass lower bounds, the attaining residuals, and the induced vertex loads. For the three-cycle with initial cochain `(3,0,0)`, Lean also proves that the unique residual minimizing the squared mass is `(1,1,1)`. The same residual attains the absolute-mass lower bound.

For spectral selection the task is to minimize the quadratic energy of the loaded Laplacian. Compare all nonzero four-vectors, charging quadratic energy divided by squared norm. The uniform load reaches 2 on `(1,1,1,1)`. For the concentrated load, the positive scale `2(2+r)` makes the energy difference at `3-r` a sum of squares when `r²=5`. All squares vanish on `(1,1,2+r,2+r)`, whose squared norm is positive. The ordered argument takes decidable comparison as a term. The existing exact positive root in `F_sqrt5` supplies the concrete instance. On the triangle, the zero-sum Laplacian identity has coefficient 3, the uniform vertex loads are `(2,2,2)`, and the rational load expression evaluates to `6/7` in `Q`.

The earlier statements and receipts remain in their original files. The new code uses the same energy and load definitions, explicit additive cancellation and distributivity for the polynomial identities, and ordered-ring implications for the inequalities. The checker verified 43 declarations with dependencies contained in `propext` and `Quot.sound`. [Lean proof](../../../../lean4/Reasoning/GradeTwo/CycleSpectrumConstructive.lean) · [Receipt](CycleSpectrumConstructive.json)

## OWE-4710

**Open for native registration.** The task is to recover the answer on each starting visible fiber. For fixed sets of channels, compare subsets and charge summed prices. A conflicting pair is indistinguishable on a subset exactly when every selected channel admits a common reading for that pair. One such reading can be selected in each interval overlap independently in the supplied product. Thus the masks that separate every conflicting pair are precisely the feasible fixed sets.

For adaptive separation compare feasible decision trees and charge the maximum summed price along a realizable path. With candidates `C` and unused channels `U`, a common answer permits a leaf of cost zero. For a query `i ∈ U`, the nonempty intersections of `C` with its report signatures are the realizable children. Every feasible query node costs its price plus at least the maximum of the child optima. Choosing optimal subtrees and a least feasible root query attains that bound, by induction on `U`. A repeated query can be removed by following the already observed signature. Each candidate still admits that signature and the prices are nonnegative. This gives the mathematical recurrence on the complete finite alphabet.

The Rust endpoint-overlap replay passed again. Lean now constructs a listed endpoint or adjacent-gap midpoint for every nonempty signature on the strictly sorted endpoint list. The open native term is the feasible-tree and exact-price adapter to the Rust recurrence. The existing Bellman proof orders residual families by rank, whereas an interval report can keep every candidate and still consume a channel. The adapted state must include the unused-channel set and account for the rational prices. [Lean coverage](../../../../lean4/Reasoning/GradeTwo/EndpointCoverage.lean) · [Existing Bellman proof](../../../../lean4/WitnessedDifference/CommonActionBellman.lean) · [Rust alphabet and optimizer](../../../../code/rust/src/tfqm_import/wdp/calibrated_reports.rs)

## OWE-4722

**Open.** The exact replay again checked the two remainder multipliers at radii `0`, `1/2`, and `1`, and refused `-1/100` and `101/100`. On `[-δ,δ]`, the absolute sixth derivative of `2 cos(s)+cos(2s)` is bounded by `2+2⁶`, and the seventh derivative of `2 sin(s)-sin(2s)` is bounded by `2+2⁷`, using the absolute bounds for sine and cosine. The required native term is the real analytic Taylor remainder on that closed interval, instantiated with those derivatives. The exact rational coefficients and evaluations do not provide that term. [Exact fixture](../../../../code/rust/src/tfqm_import/examples/grade_two_agent_six/mub.rs) · [Source and expansion](../grade_two_agent_6/README.md#owe-4722)

## OWE-4725

**Open.** The exact Rust replay again reconstructed the two supplied matrices, independently formed all entries of `vv*`, and checked the quadratic pairing against each matrix. Adding `I/n` to the witness increases the pairing by 1 because the input Gramian has unit diagonal. The strict witness still gives a negative pairing on both inputs. The required Lean terms are the actual order-24 cyclotomic computations for the source Gram blocks, both vectors and their pairings, and the connection between those computed scalars and the PSD predicate. [Exact fixture](../../../../code/rust/src/tfqm_import/examples/grade_two_agent_six/mub.rs) · [Source scope](../grade_two_agent_6/README.md#owe-4725)

## OWE-4748

**Open with a new native reduction.** On the supplied `3 × 4` rational matrix, Lean checks that the third row is the sum of the first two. The first two rows determine coordinates 0 and 2 from free coordinates 1 and 3. Every pair of free coordinates gives a kernel vector, every kernel vector is recovered in those coordinates, and the coordinates determine the representative uniquely. The two unit parameter choices give `(-2,1,0,0)` and `(-3,0,-4,1)`.

The native left-null refutation is already covered by `MatrixSteps`. The existing Gaussian rational solver also proves left and right inversion for an injective square input. The remaining native terms are the correspondence of the general rectangular Rust pivot and rank replay with its returned data, and the determinant product law for that exact matrix representation at arbitrary size. [Lean fixture](../../../../lean4/Reasoning/GradeTwo/MatrixFixtures.lean) · [Existing inversion](../../../../lean4/WitnessedDifference/DiscreteSchrodingerRefinement.lean#L1389) · [Rust matrix replay](../../../../code/rust/src/linear_algebra/src/exact_field/elimination.rs#L780)

## OWE-4758

**Open with a new native reduction.** For the imaginary off-diagonal input `[[0,-i],[i,0]]`, Lean multiplies the Gaussian rational matrices from the Rust shear. The column `e₀+i e₁` has pivot 2, and its elimination gives `S* A S = diag(2,-1/2)`. Both products with the given inverse of `S` are the identity. This checks the actual two-dimensional factor and every resulting entry. The remaining native term is induction over arbitrary Hermitian trailing blocks, composing the swaps and shears with every checked entry of the Rust factor. [Lean fixture](../../../../lean4/Reasoning/GradeTwo/MatrixFixtures.lean) · [Rust congruence replay](../../../../code/rust/src/linear_algebra/src/exact_field/congruence.rs#L494)

## OWE-4887

**Open with a new native reduction.** Lean builds the monic factor for each order and checks that it multiplies back with the proper factors to `X^n - 1`. For each residue it compares the exact coprime-power coefficients with the representative at `gcd(n,a)` and checks a polynomial identity of the form `powerSum = q Φ_n + c` against the divisor-formula constant `c`. Kernel checking passed for orders 1 through 10. Executing the same comparison for all orders 1 through 60 checked 1,830 coefficients and returned `(true, 54, 29)` with the census. The existing Rust and archived replays agree. The kernel check for orders 11 through 60 did not finish in this pass. The remaining native term is that larger bounded proof or a general exact-order sum identity supplying it. [Lean comparison](../../../../lean4/Reasoning/GradeTwo/V6Cyclotomic.lean) · [Prefix receipt](v6/V6Cyclotomic.json) · [Legacy replay](../grade_two_agent_6/README.md#owe-4887)

## OWE-6359

**Historical replay open.** Searched all available PFP refs for the exact audit path variants. The earliest available import `f4a9f27fe` is dated 2026-10-26 and already contains the fixed test. The archived docstring at `8050c66900899771766f33e8f5fdd200b7dd9120` records the old result. The pre-2026-09-28 judge and the ordered 46-case roster remain the exact missing inputs. The current archive comparison at `b81d9270c2145d3f77cbfb7ae2444c1c623bcd80` covers a 45-case roster, including 23 larger inputs, with the large refusals requiring the checked open-leg witness. [Archived audit and current replay](../grade_two_agent_6/archive_replay.json)

## OWE-6363

**Historical replay open.** The earliest path history again reaches the already-fixed import. The recorded pre-fix result needs both original checkers and the exact `n=9,10` requests with ground truth omitted. The current archive replay distinguishes the path that computes truth internally from the path that accepts caller-supplied truth. The false-empty caller truth control still supplies the counterexample for the latter on its stated terms. [Archived audit and current replay](../grade_two_agent_6/archive_replay.json)

## Verification

The ten exact checks in the existing `grade_two_agent_six` Rust example and the 44 exact-field elimination and congruence tests passed. The two current PFP audit files passed all 24 tests at the archived current revision. The Lean controls rejected a changed polynomial shift in the concentrated energy witness.

The correspondence audit reused four successful computational executions after comparing their source and import bindings. It reused 676 gate classifications from the current base after checking that their registered owners and inputs were preserved.

Use `check_primitive_difference --module <module> --verify-receipt` for `Reasoning.GradeTwo.CycleSpectrumConstructive`, `Reasoning.GradeTwo.MatrixFixtures`, `Reasoning.GradeTwo.EndpointCoverage`, and `Reasoning.GradeTwo.V6Cyclotomic`. The scoped Lake configurations build these modules with the pinned toolchain and the existing dependency cache. With `V6Cyclotomic` imported, `#eval (Reasoning.GradeTwo.V6Cyclotomic.checkBlock 1 60, Reasoning.GradeTwo.V6Census.census 1 60)` reproduces the executable V6 comparison.
