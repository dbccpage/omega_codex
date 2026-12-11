# Aleph

Active modules are flat. Import a dotted stem as a single component, for example `import Aleph.«0.0.0.0.4.Refinement»`. The aggregate is `Aleph`.

## Mark presentation and empty carrier

| Module | Name | Type | Role |
| --- | --- | --- | --- |
| `Aleph.«0.0.0.0.0.Mark»` | `Aleph.Mark.Presentation` | `Unit` | Inhabited one-token presentation. One element, `token`. |
| `Aleph.«0.0.0.0.0.Mark»` | `Aleph.EmptyCarrier.Presentation` | `Empty` | Empty carrier. No inhabitants. |

`presentation_not_empty_carrier` states that the two types differ. They are not substituted for each other.

`Aleph.Teaching` in `0.0.0.0.6.TeachingInterface.lean` is one comparison and one sameness. It does not replace `Aleph.Obstruction.O` or `RelWitness`.

`no_two_cases` is the mark-presentation fact: the token does not supply two distinct cases. `subsingleton_source_no_obstruction` is the demand-side refusal on a subsingleton source. It does not use the equal-report conjunct. `mark_source_no_obstruction` is that refusal at `Aleph.Mark.Presentation`. `O_blocks_factors` and `occasion_obstruction` use `pi a = pi b`.

`Aleph.Relation.Witnessed` stores an irreflexive relation and a related pair. `Aleph.Obstruction.Cert` stores the report, the demand, and the pair. `ExistsPair` is only the proposition that a pair exists.

## Names aligned with the statements

| Old name | Current name | What the statement says |
| --- | --- | --- |
| `act` | `extractWitness` | Returns the input sheet on every branch. |
| `act_improves_on_wrong` | `extract_witness_on_wrong` | A wrong answer supplies a `Mistake` witness. The sheet is not an output. |
| `d1` | `period` | Sum of the three edge values on the cycle. |
| `d1_comp_d0_zero` | `period_comp_d0_zero` | `period (d0 f) = 0`. |
| `nonExactCocycle_h1_nonzero` | `nonzero_period_not_exact` | The chosen cochain has nonzero period and is not exact. |

`exact_iff_period_zero` says `IsExact g ↔ period g = 0` for the maps in `Aleph.CyclePeriod`. That file does not state an H¹ class.

`Aleph.BilateralRecordChecker` checks stored record fields (`scopeOk`, `collisionResolved`, lengths, `cocycleSum`, `authority`). Those flags are not bound there to a report, a demand, a witness, or a repair.

## Maximum under deletion

The list example stays in `fm/lean/nf/NormalFormsCore.lean`.

- `scalar_max_fails_quotient_descent_witness_is_O`: `[10, 9]` and `[10, 2]` are an `O` witness for `maxL` and one deletion.
- `extremum2Cochain_is_joint`: `extremum2Cochain` is `Joint` of `maxL` and that one-deletion demand.
- `two_deletion_obstruction`: `[10, 9, 8]` and `[10, 9, 2]` are an `O` witness for `extremum2Cochain` and `twoDeletionDemand`. That pair is not the one-deletion pair.
- `two_deletion_misses_one_deletion_pair`: on `[10, 9]` and `[10, 2]`, `twoDeletionDemand` agrees and `maxL` after one `eraseMax` does not.

`O` is `Aleph.Obstruction.O`. `Joint` is `Aleph.Refinement.Joint`.

## Projection obstruction and coordinate-wise gauges

These modules restate finite cores from
`atlas/papers/003_projection_obstruction/010_projection_obstruction` and
`atlas/papers/003_projection_obstruction/020_coordinate_wise_additivity`.
They use the existing obstruction, report, and three-edge cycle vocabulary.
Absolute values are stated on `Int` and `Rat`. The real `Fin k → ℝ` theorem
already stands in `fm/lean/Math/Imported/CoordinateWiseAdditivity/Gs003CoordinateL1.lean`
and imports Mathlib, so Aleph does not import it. The Init bridge is
`fm/lean/Math/ProjectionObstruction/AlephBridge.lean`.

| Module | Statement |
| --- | --- |
| `Aleph.«0.4.1.3.0.CoordinateWiseGauge»` | An opaque natural-number gauge with disjoint-support additivity and one-coordinate homogeneity equals the weighted coordinate sum. A shared basis value gives one scalar. The pair `(7,3)` and `(3,7)` is an `O` witness for the unweighted report and the weight-`(1,2)` demand. |
| `Aleph.«0.4.1.4.0.ReplicaAdditivity»` | Additivity on disjoint Boolean masks decomposes each mask into one-hot values. A supplied gauge-one vector makes the natural-number aggregator linear. |
| `Aleph.«0.4.1.5.0.ProjectionVisibility»` | The integer defect moves by at most `(1 + L) * ε`. On the three-edge cycle a positive raw tally occurs for an exact cochain and for a cochain that is not exact. At scale `lam` the three-axis observer sums are zero and the raw total is `6 * lam`. |
| `Aleph.«0.4.1.6.0.SignedCoordinateGauge»` | Absolute homogeneity on `Int` gives `Σ \|x_i\| ν(e_i)`. Swaps equate basis weights. The two-coordinate form is stated on `Rat`. |
| `Aleph.«0.4.1.7.0.GraphAutomorphisms»` | The path `0 → 1 → 2` has a vertex flip that swaps the edges. Invariance under that flip equates the edge weights and yields one absolute-value sum. |
| `Aleph.«0.4.1.8.0.AlternatingRing»` | The square has no 3-cycle. Face signs are `±1`. The rational prefactors are `1/8` and `-1/32`. |
| `Aleph.«0.4.1.9.0.QuotientDistance»` | The quotient distance of `(1, -1)` is 2. |
| `Aleph.«0.4.2.3.0.SignedCutProducts»` | Agreement of integer sign products on the supplied pieces gives agreement on their concatenation. |
| `Aleph.«0.4.2.4.0.LipschitzDefect»` | A 2-Lipschitz map transfers its defect with constant 3. |
| `Aleph.«0.4.2.5.0.ContractiveObservers»` | A contractive reading is at most the raw sum. |
| `Aleph.«0.4.2.6.0.ChartAffine»` | A nonzero second difference blocks an affine chart sample. |
| `Aleph.«0.4.2.7.0.SpectralSchatten»` | The singular-value 1-norm adds on orthogonal concatenation. The square sum of `(3)` and `(4)` is 25. |
| `Aleph.«0.4.2.8.0.ShortTimeFactors»` | The factors `2kg` and `4k(k+1)g²` specialise to `2g`, `4g`, `8g²`, and `24g²`. The product-rule sum is 48. |
| `Aleph.«0.4.2.9.0.JordanQuaternion»` | On integer quaternions, `ij ≠ ji`, and the commutator loop has curvature defect 2. |

## Conditional density and dual-witness alignment (paper 080)

The [paper's v2.0.5 Lean source](https://github.com/dbccpage/omega_codex/blob/44746988644ef01f2de7b4817b543d75a67b66e5/atlas/papers/002_finite_obstruction_calculus/080_conditional_density_lift_and_dual_witness_xi_functional/lean4/Xi.lean)
is the source for this port (blob `c08951ebefb27495c382d4e45f97074bbfa03b5a`). The deposited package is unchanged.

| Module | Scope |
| --- | --- |
| [`0.4.1.10.0.XiArithmetic`](0.4.1.10.0.XiArithmetic.lean) | Namespaced port of the integer and rational normalization, Cauchy gap, slackness, and staged acceptance-policy proofs. |
| [`0.4.1.10.1.ConditionalDensityLift`](0.4.1.10.1.ConditionalDensityLift.lean) | Exact signed-radical coordinates and projector entries for nonzero integer vectors; symmetric entries, diagonal weights, and normalized trace. Zero mass is refused. |
| [`0.4.1.10.2.DualWitnessXi`](0.4.1.10.2.DualWitnessXi.lean) | Finite saturation receipt, coordinatewise signs, witness-mass bounds, symbolic squared Xi, and a squared ray-distance evaluator for supplied integer amplitudes. |
| [`0.4.1.10.3.ConditionalDensityChecks`](0.4.1.10.3.ConditionalDensityChecks.lean) | Exact regression controls and a separate axiom census; not imported into the public aggregate. |

For the saturated integer pair the terms are matching lengths, `linfOk` for the
witness, and exact equality of the witness–residual pairing with residual mass.
Positive residual mass is a separate term for the radical expression.
Saturation forces agreement on every nonzero residual coordinate, so the
overlap uses only nonnegative terms. Squaring the overlap contributes `1/N`
from its diagonal and two copies of each cross term, where `N` is witness mass.
The strict squared upper bound is proved for a supplied nonnegative root
interpretation. No square root is approximated.

The receipt does not check membership of a residual in an affine class or
annihilation of an operator image. The real PSD, rank, and idempotence claims,
the analytic trace-norm identity, the general real Xi bound and zero-distance
characterization, and compactness and coordinate-order selection are not claimed
as Lean results here. A supplied zero-mass scalar convention is not a lift.

From `fm/lean`:

```sh
lake build Aleph
lake env lean Aleph/0.4.1.10.3.ConditionalDensityChecks.lean
```

The census reports only Lean's standard `propext`, `Quot.sound`, and
`Classical.choice` where used. [Woland](Woland/README.md) is reserved for future
swarm Lean files and is not part of this port.
