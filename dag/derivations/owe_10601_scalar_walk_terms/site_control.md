# OWE-10601 · Can the periodic walk address one component at site zero?

**Rank 16.** The independent periodic-evolution source contains a matrix that can negate a named coordinate. Applied to the upper component at site 0, its exact action on the two-step return prepares the proposed flip. The source uses this matrix to normalize a pivot during inversion. Its evolution interface exposes a global Cayley step. Even arbitrary finite interleavings of those global steps with the coin walk and its inverse cannot produce the flip. OWE-10601 remains open. [Lean derivation](../../../fm/lean/Math/WitnessedDifference/WalkSiteControl.lean)

## Trace of the controls

Checked against revision `34910544298f5798ba48bbb7c90ab14c186c427c`.

| Source | What the declaration supplies | Where the selection enters |
| --- | --- | --- |
| `OWE-01 → OWE-10601` (`supplies_terms`) | The only recorded incoming edge supplies the Lean host. | The host supports definitions of selectors. This edge carries no five-site experiment or operation. [Source DAG](https://github.com/dbccpage/omega_codex/blob/34910544298f5798ba48bbb7c90ab14c186c427c/dag/derivation_dag.json) |
| `OWE-10601 → DER-12602` and `→ DER-14702` (both `supplies_terms`) | DER-14702's `deltaSpinor 5` prepares upper amplitude 1 at residue 0. `spinorWalk` applies the same coin everywhere and shifts the outputs. `adjSpinorWalk` supplies the mathematical inverse. | Residue 0 and the upper component are named by the **preparation**. The step takes a state and has no row, component or mask control argument. These edges point away from OWE-10601. [Coin and preparation](https://github.com/dbccpage/omega_codex/blob/34910544298f5798ba48bbb7c90ab14c186c427c/lean4/WitnessedDifference/ScalarWalkStepCohomology.lean#L763) |
| `OWE-01 → DER-15000` (`supplies_terms`), `DER-9123, DER-9124 → DER-15000` (`derives`) | The ordered-field and rational owners support a constructive periodic Laplacian, its resolvent and `cayleyStep hN L τ`. One scalar amplitude occupies each `Fin N` coordinate. | The user of this evolution chooses the lattice parameters and time step. The Laplacian couples both periodic neighbors with one common coefficient. This independent route has no edge into OWE-10601. [Laplacian](https://github.com/dbccpage/omega_codex/blob/34910544298f5798ba48bbb7c90ab14c186c427c/lean4/WitnessedDifference/DiscreteSchrodingerRefinement.lean#L1645) · [Evolution](https://github.com/dbccpage/omega_codex/blob/34910544298f5798ba48bbb7c90ab14c186c427c/lean4/WitnessedDifference/DiscreteSchrodingerRefinement.lean#L1812) |
| DER-15000's `elemScaleMat N r c` | The elementary diagonal matrix scales row `r : Fin N` by the supplied Gaussian rational `c`. `elemScale_action` derives its effect on an arbitrary vector from the owner's matrix multiplication lemma. | During inversion the routine sets `r` to the pivot column and `c` to the inverse pivot value. To use it here, the experiment must authorize applying it as a separate instruction after preparation, select upper over lower, and supply `r=0, c=−1`. [Matrix declaration](https://github.com/dbccpage/omega_codex/blob/34910544298f5798ba48bbb7c90ab14c186c427c/lean4/WitnessedDifference/DiscreteSchrodingerRefinement.lean#L956) · [Pivot use](https://github.com/dbccpage/omega_codex/blob/34910544298f5798ba48bbb7c90ab14c186c427c/lean4/WitnessedDifference/DiscreteSchrodingerRefinement.lean#L1337) |

## What the two operations do

For each component, sum its five complex amplitudes. Call the sums U and D and set `Z = |U|² + |D|²`. The walk rotates the pair (U,D) by its coin. The periodic Laplacian sums to zero because its two cyclic neighbor maps each permute all sites. Hence the scalar Cayley step preserves its **complex amplitude sum** for every positive lattice size, length parameter and time step. This follows by taking sums on both sides of the owner's resolvent equation. Even granting an independent Cayley evolution on each component preserves Z. The mixed-path theorem allows each Cayley letter to change both components' parameters, with agreement on every one of the ten sampled coordinates. Whenever a coin word follows, its input must be five-periodic. [Cayley sum and mixed-path proofs](../../../fm/lean/Math/WitnessedDifference/WalkSiteControl.lean) · [Coin invariant](reachable_observations.md)

The positive comparison grants one explicit operation. Sample each integer-site state at residues 0 through 4 to obtain a pair of five-entry vectors. Apply `elemScaleMat 5 0 (gneg gone)` to the upper vector and pass the lower vector through. `row_control_matches` proves agreement with the pointwise integer-site mask on all ten coordinates for either component and every selectable row. `row0_prepares_flip` gives an exact three-operation path on these expanded terms from the original point preparation — two forward steps and one upper-row operation. The matrix requires no new amplitude or state preparation. The remaining term is permission to invoke this row action on the chosen component during the walk. [Coordinate and preparation proofs](../../../fm/lean/Math/WitnessedDifference/WalkSiteControl.lean)

| Action on the same two-step return | Z after the action | Site-1 mass one forward step later |
| --- | ---: | ---: |
| Read the unchanged return | 1 | 10512/15625 |
| Upper component, row 0 | 1201/625 | 1296/15625 |
| Upper component, row 2 | 1201/625 | 10512/15625 |
| Lower component, row 0 | 49/625 | 1296/15625 |
| Both components, row 0 | 1 | 10512/15625 |

The unchanged return has Z = 1. The wrong upper row gives the same value of Z as the target flip. It fails the next site-1 reading. The lower sign at row 0 passes that reading and fails the invariant check. A sign on both components at row 0 passes neither check. Thus an observed change of the invariant alone cannot identify the intended intervention. The equality on all ten coordinates supplies the positive preparation result when the upper-row operation is granted. [Exact controls](../../../fm/lean/Math/WitnessedDifference/WalkSiteControl.lean)

## Replay

Under the pinned Lean 4.33.0 toolchain all twelve printed results use only `propext` and `Quot.sound`. The checker reduces the rational entries in the table exactly.

```sh
lake env lean fm/lean/Math/WitnessedDifference/WalkSiteControl.lean
```
