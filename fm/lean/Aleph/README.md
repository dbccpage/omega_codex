# Aleph

Active modules are flat. Import a dotted stem as a single component, for example `import Aleph.«0.0.0.0.4.Refinement»`. The aggregate is `Aleph`.

## Research and LGGR modules

The `Research*` modules retain the unnamed-structure development, including its
orientation, apartness, presentation, local-difference and quantum-fork results.
`LggrVIII` retains the streaming and gluing development; `WorldLGGRWitness`
retains the witness classes over the shared primitive-difference kernel. These
modules keep their original declaration namespaces and state their existing
assumptions; their names are not a claim that their results follow from the
Aleph starting modules alone. The Aleph aggregate imports them.

## CognitiveWarfare integration

The numbered `0.1.6`, `0.2.4`, `0.3.5`, `0.4.4` and `0.8.5` modules
retain, respectively, finite budgets, report and decision boundaries,
institutional and witness studies, gluing, and source-bound replay records.
They preserve the original statements and namespaces; the finite capability
decoder now uses Aleph's existing report lookup. The source records state their
own scope and do not claim empirical performance or authorization.

## Restrictions and bounded horizons

`0.2.3.3.0.RestrictionTransport` checks that a supplied map commuting with
both report and demand preserves an `O` pair exactly on its image. Its
Bool/Unit example shows why an obstruction outside that image need not lift.
Adding the demand itself as a `Joint` coordinate admits a decoder and leaves
no `O` for that same demand.

`0.3.6.0.0.HorizonCertificates` uses the original GenesisAtlas Ch04
`horizonSys` to construct an `O` certificate for the first-bit demand against
all unit-action trajectories through depth `d ≤ T`. Ch04's separate strategy
at depth `T + 1` distinguishes the pair. These finite statements do not by
themselves supply a sheaf, a repair-cost law, or an arithmetic or physical
implementation. See the [MSSN crosswalk](../../../atlas/papers/000_anomalon_cosmos/ANA-002-MSSN/paper.md#aleph-crosswalk-and-limits).

## Cosmos provenance

Lean 4.33.0 checked all 130 public theorem signatures of the former `Anomalon.lean` against the six modules below. Each proof uses a subset of the axioms used by its original. Import `Aleph` to use the `Anomalon` names. Shared report and stage contracts use the existing Aleph types.

| Subject | Lean owner |
| --- | --- |
| Local refusal, exact relation labels, directed and symmetric collapse | [RelationLabels](0.0.2.1.4.RelationLabels.lean) |
| Report descent on a quotient or supplied section, observation budgets, minimum report widths 2 for one edge and 3 for the five-cycle | [FiniteReportWidth](0.2.1.3.0.FiniteReportWidth.lean) |
| Lawful lifts, a zero-glyph information gain, unbounded words over one glyph, and the distinct frugal and greedy schedules | [StageCapacityControls](0.1.5.5.1.StageCapacityControls.lean) |
| Deterministic interaction with finite fuel. Sound exhaustion by depth `D` is possible exactly when every permitted live address is below `D`. | [FiniteExhaustion](0.3.6.1.0.FiniteExhaustion.lean) |
| Triangle boundaries, signed chains, partial addresses and Boolean edge replay | [BoundaryAndEdgeExamples](0.4.2.0.1.BoundaryAndEdgeExamples.lean) |
| Conditional integer bit bounds, quadratic readouts, modular descent and the finite lookup price | [QuadraticAndModularReadouts](0.7.2.3.0.QuadraticAndModularReadouts.lean) reuses `OmegaCodex.Recovery`, `Bridge` and `ReadoutDescent` |

Run the [independent finite checks](0.8.3.4.0.CosmosChecks.py) with `python fm/lean/Aleph/0.8.3.4.0.CosmosChecks.py` from the repository root.

The Markdown monograph, TeX and PDF editions, Genesis condensation, toolchain pin and original verification JSON are available in the [source revision](https://github.com/dbccpage/omega_codex/tree/4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4/atlas/papers/000_anomalon_cosmos/provenance/cosmos). The JSON records 41 theorems of an earlier `GenesisExamples.lean`. Its source digest identifies that earlier run. The monograph also records open questions about occurrence licensing, unbounded continuation and the general carrying-map criterion.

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
