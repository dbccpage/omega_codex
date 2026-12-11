# Aleph

Active modules are flat. Import a dotted stem as a single component, for example `import Aleph.«0.0.0.0.4.Refinement»`. The aggregate is `Aleph`.

## Mark presentation and empty carrier

| Module | Name | Type | Role |
| --- | --- | --- | --- |
| `Aleph.«0.0.0.0.0.Mark»` | `Aleph.Mark.Presentation` | `Unit` | Inhabited one-token presentation. One element, `token`. |
| `Aleph.«0.0.0.0.0.Mark»` | `Aleph.EmptyCarrier.Presentation` | `Empty` | Empty carrier. No inhabitants. |

`presentation_not_empty_carrier` states that the two types differ. They are not substituted for each other.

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
They do not formalize real seminorms, Banach charts, or quantum dynamics.

| Module | Statement |
| --- | --- |
| `Aleph.«0.4.1.3.0.CoordinateWiseGauge»` | An opaque natural-number gauge with disjoint-support additivity and one-coordinate homogeneity equals the weighted coordinate sum. A shared basis value gives one scalar. The pair `(7,3)` and `(3,7)` is an `O` witness for the unweighted report and the weight-`(1,2)` demand. |
| `Aleph.«0.4.1.4.0.ReplicaAdditivity»` | Additivity on disjoint Boolean masks decomposes each mask into one-hot values. A supplied gauge-one vector makes the natural-number aggregator linear. |
| `Aleph.«0.4.1.5.0.ProjectionVisibility»` | The integer defect moves by at most `(1 + L) * ε`. On the three-edge cycle a positive raw tally occurs for an exact cochain and for a cochain that is not exact. At scale `lam` the three-axis observer sums are zero and the raw total is `6 * lam`. |
| `Aleph.«0.4.2.3.0.SignedCutProducts»` | Agreement of integer sign products on the supplied pieces gives agreement on their concatenation. |
