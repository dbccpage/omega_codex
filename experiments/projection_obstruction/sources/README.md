# Projection obstruction experiments

Start with [PO-014](014_finite_and_infinite_as_observer_relative_regimes_of_obstruction). On a triangle, its solver can return a larger residual than another legal repair. The example below gives the input, both answers, and a way to tell which is optimal.

These eleven numbered packages come from CODA University’s `002_projection_obstruction` collection. The review started with 27 local folders and 845 files. It compared file contents, passages and proposed tests against [atlas band 003](../../../atlas/archive/003_projection_obstruction) at [the reviewed revision](https://github.com/dbccpage/omega_codex/tree/4ea441ae72c08c9b7fa1dfd06607e1f017a9bf17/atlas/archive/003_projection_obstruction), then checked related computation and sign-problem work. The 328 imported files retain the source directories, papers, ledgers and companions as supplied. The notes below distinguish what was replayed from what is still a proposal.

## First experiment · Which repair minimizes the largest edge error?

Orient the three edges in a cycle. Give them defects $(1,0,0)$ and weights $(1,2,2)$. Subtracting vertex differences leaves the sum of the three residuals equal to one. Every residual vector with that sum is attainable by such a repair.

The [source solver](014_finite_and_infinite_as_observer_relative_regimes_of_obstruction/code/finite_infinite_witness_quotient_toy.py) fits weighted **squared** errors, then reports the **largest** weighted error. It returns residuals approximately $(2/3,1/6,1/6)$ and reports $2/3$. Try $(1/2,1/4,1/4)$ instead. Each weighted error is now $1/2$. If the largest weighted error is $M$, the sum of the residuals is at most $M(1+1/2+1/2)=2M$. Thus $1/2$ is attainable and optimal. All six supplied tests passed alongside this counterexample. Comparing other positive weights against that exact cycle bound is a useful regression experiment. Changing only the stored resolution floor leaves the supplied optimizer’s inputs unchanged.

To reproduce the observed result, run the following Python from the numbered PO-014 folder with NumPy available.

```python
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path("code").resolve()))
from finite_infinite_witness_quotient_toy import WitnessFamily, WitnessQuotientToy

toy = WitnessQuotientToy(3)
witness = WitnessFamily("unequal weights", 0, [1, 2, 2])
score, residual = toy.compute_infimal_quotient_residual(np.array([1., 0., 0.]), witness)
print(score, residual)
```

## Other comparisons worth running

| Source | Question, control and evidence |
| --- | --- |
| [002 · Dashboard blindness](002_projection_residuals_ai_governance/projection_residuals_ai_governance.md) | Hold both one-node marginals at one half. Change the joint distribution. The paper’s exact-arithmetic block gave edge residuals $(1,-1,-1,1)/8$, an absolute sum of $1/2$, and total variation $1/4$. The product distribution gives zero. A next test is to let two dashboards use different edge weights and check whether the retained vector explains their differing totals. |
| [004 · Extensive correlation](004_extensive_correlation_information/extensive_correlation_information.md) | The atlas supplies a local edge bound. This paper asks what may be summed over **disjoint** edges. Enumerate matchings on a short path and a star before summing. The supplied Lean skeleton’s numeric inequality bounds a number divided by another number. It has no matching as an input or output. Construction of an actual matching is the first receipt owed. |
| [005 · Memory under retraction](005_projection_memory_curvature/projection_memory_curvature.md) | Band 003 already derives the mixed coefficient in [Proposition 6.2](../../../atlas/archive/003_projection_obstruction/070_higher_cell_cochain_projection_and_retraction_dynamics/higher_cell_cochain_projection_and_retraction_dynamics.md). This source gives a two-step remainder claim and a parabola under rotation. For equal steps of size 0.01 and 0.0001, the direct-minus-split difference divided by the step squared changed from about $(−3.005,−6.129)$ to $(−3.00005,−6.00130)$. The proposed coefficient is $(−3,−6)$. Vary the two step sizes independently to test the remainder away from the diagonal. |
| [010 · Predictive coding on a triangle](010_sheaf_predictive_coding_and_quantum_monotone_metrics/sheaf_predictive_coding_and_quantum_monotone_metrics.md) | Example 4.1 calls $(1,1,-2)$ non-exact. With identity restrictions and edges oriented cyclically, these are exactly the differences of vertex values $(0,1,2)$. The control $(1,1,1)$ has circulation three and cannot be such a difference. Require explicit restrictions and orientations before interpreting either result as prediction error. |
| [017 · Retraction and homotopy](017_retraction_obstruction_calculus/retraction_obstruction_calculus.md) | Project away a two-term summand over the rationals. Give it the identity differential in one case and zero differential in another. The same split projection exists in both. Try to solve $dh+hd=1$ on each discarded summand and retain the witness or the inconsistent equation. |
| [018 · Changing coefficients](018_presentation_change_calculus/presentation_change_calculus.md) | Apply the same one-by-one matrix `[2]` over the integers and the rationals. Does 1 have a preimage? The integer cokernel retains a class of order two. The rational cokernel is zero. Record the coefficient change beside any report that the obstruction vanished. |
| [020 · Truncation leakage](020_finite_hilbert_lift_adequacy/finite_hilbert_lift_adequacy.md) | Project onto the first coordinate and let an operator swap the two basis vectors. The compressed operator vanishes, yet the discarded component of the image of the first basis vector has norm one. Compare with the zero operator, which has the same compression. This tests the leakage term on a specified input. |
| [021 · Indefinite metric and projection](021_dewitt_superspace_case_study/dewitt_superspace_case_study.md) | In the plane with metric `diag(1,−1)`, compare the line spanned by $(1,1)$ with the line spanned by $(1,0)$. Only the latter splits the plane together with its orthogonal complement. The source cites a Regge script that is absent from the supplied folder. This plane test is a proposed finite control. The superspace claim needs its own geometric evidence. |
| [022 · Finite presentation machine](022_finite_presentation_calculus_for_computation/finite_presentation_calculus_for_computation.md) and [023 · Halting as a quotient](023_halting_as_a_non_faithful_quotient/halting_as_a_non_faithful_quotient.md) | Borrow the [existing computation experiments](../../../atlas/archive/007_computation_and_information/000_from_u0_to_computation/README.md) as a comparison. Feed a completed and a refused run to the same stop-bit reader. Can a second reader recover the two dispositions from their receipts? A cyclic/productive comparison additionally needs a witnessed cycle or an extension law. A finite prefix alone leaves that question open. |

The small `PaperEvaluator` programs in 002, 004, 005 and 010 return a fixed `EVALUATED_PASS` string. The 002 figure above came from the arithmetic in the manuscript. The 005 numbers came from evaluating the rotation and retraction. The source packages are preserved here for study. Their recorded status labels supply no additional check.

## How the other folders were treated

| Local numbers | Reason |
| --- | --- |
| 000, 001, 003, 006–009 | Band 003 already contains the anchor, covering-edge descent, higher-cell cochains, vector observers, both gauge classifications and coordinate additivity. The published editions use different numbers and sometimes different titles. [Archive directory](../../../atlas/archive/003_projection_obstruction) |
| 011, 012 | The [anchor’s TDVP treatment](../../../atlas/archive/003_projection_obstruction/010_projection_obstruction/projection_obstruction.md) supplies a stronger starting point for 011. Before using 012 as a growth experiment, specify a restricted repair set or a defect outside the image of the coboundary. Its displayed starting choice $\omega=d_0s$ already has the repair $s$ if all vertex cochains are allowed. [Existing growth-filtration treatment](../../../atlas/archive/006_quantum_mechanics_and_gravity/000_general_relativity/spectral_sequences_growth_filtration.md) |
| 015, 016 | 015 collects several directions. The focused retraction and leakage packages above give concrete separating inputs. The central test in 016 asks whether two inputs can have the same report and different target answers. The [existing participation experiment](../../../atlas/archive/000_genesis/000_u0_eschaton/participation/README.md) already exercises that test with specified observations. |
| 024–028 | Meron cancellation and finite fermion-sign classification have [existing quantum packages](../../../atlas/archive/006_quantum_mechanics_and_gravity) and a [meron experiment](../../finite_to_continuum/meron_wilsonian_bridge.py). The complexity drafts would need a specified growing input family, a reduction and a cost model. Finite sign cancellation by itself cannot establish NP-hardness. |
