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

## U0, U1 and authorization sources

The numbered Aleph modules retain the migrated U0, U1 and AuthIncompleteness sources.
The Init aggregate imports the buildable core modules. The `Finite` module at
`0.4.4.0.48` and its downstream GenesisOngoing files require Mathlib's `Finset`
and remain available as separate sources. The earlier files and their verification
records are available at the [pre-migration revision](https://github.com/dbccpage/omega_codex/tree/c7464b282badec2a864e24a96971114639ff4371/fm/lean/AnomalonCosmos).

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

The [PO-000 and GS-000 claim coverage](../Math/ProjectionObstruction/ClaimCoverage.md)
links the papers' registered claims to Lean declarations and records the
remaining proof obligations. The Math bridge package also builds selected
deposited proofs and the real coordinate and derivative results.
The [Ising ring proof](0.4.1.8.1.IsingRingPurity.lean) checks the square and
hexagon purity contractions at `θ = π/8`.

These modules restate finite cores from
`atlas/papers/003_projection_obstruction/010_projection_obstruction` and
`atlas/papers/003_projection_obstruction/020_coordinate_wise_additivity`.
They use the existing obstruction, report, and three-edge cycle vocabulary.
Absolute values are stated on `Int` and `Rat`. The real `Fin k → ℝ` theorem
already stands in `fm/lean/Math/Imported/CoordinateWiseAdditivity/Gs003CoordinateL1.lean`
and imports Mathlib, so Aleph does not import it. The Init bridge is
`fm/lean/Math/ProjectionObstruction/AlephBridge.lean`. The Mathlib bridge is
`fm/lean/Math/ProjectionObstruction/AlephMathlibBridge.lean`.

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

## M-compatible and SO(k) gauge classification (papers 030 and 040)

Papers `030_m_compatible_gauge_classification` and
`040_so_k_invariant_gauge_classification` keep their deposited Lean under
`atlas/papers/.../lean4`. Those files import Mathlib. The finite cores below
build with Init. `0.4.1.3.0.CoordinateWiseGauge` already supplies weighted
coordinate sums, orbit collapse, and finite arithmetic counterexamples. Real normed spaces,
Hahn–Banach, and the cofinal density step stay in
`fm/lean/Math/ProjectionObstruction/GaugeClassificationMathlib.lean`.
The Init bridge is `fm/lean/Math/ProjectionObstruction/AlephBridge.lean`.
The integer-to-real cycle comparison lives in
[`GaugeCycleBridge.lean`](../Math/ProjectionObstruction/GaugeCycleBridge.lean)
and builds with the `GaugeClassificationMathlib` Lake target.

| Module | Statement |
| --- | --- |
| `Aleph.«0.4.1.11.0.MaximalGaugeEndpoint»` | A supplied norming contraction equates gauge values on units. A radial split then gives `j x = j u0 * norm x`. One orbit and invariance give one weight. `(0, 1)` is not a scale of the only unit of `p.1 + 2 p.2`. |
| `Aleph.«0.4.1.11.1.GaugeIndependenceWitnesses»` | `max` fails additivity, the zero diagnostic fails faithfulness, and `x + 2y` separates the two square-sum units. The single-weight failure is `ce2`. |
| `Aleph.«0.4.1.12.0.TriangleSeparation»` | The separable cost is 2, its square is 4, and the squared Euclidean cost is 2. |
| `Aleph.«0.4.1.12.1.PlanarRotationGauge»` | Invariance under a unit-joining relation is constancy. An integer matrix with `a² + b² = 1` acts on the integer circle and preserves the square sum. |
| `Aleph.«0.4.1.12.2.CycleQuotient»` | Absolute mass is at least the absolute circulation, and one edge attains it. The weighted bound is the minimum weight times that value. The real `IsGLB` companion is `GaugeClassificationMathlib.normalized_cycle_quotient`. |
| `Aleph.«0.4.1.12.3.EdgeDecomposition»` | Prefix splitting sums the diagnostic into singleton edges. |
| `Aleph.«0.4.1.12.4.ClosureDualBound»` | `d1 ∘ d0 = 0` leaves `d1` fixed under an exact repair. A divergence-free witness is fixed under that repair. A minimizer passes a lower bound to the primal value. |
| `Aleph.«0.4.1.12.5.AnchoredCycle»` | Circulation zero is an anchored tail. Equal circulation is an anchored difference. |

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

## Legacy top-level and loose files

These modules absorb `fm/lean/AnomalonCosmos/Imported/LegacyTopLevel` and `fm/lean/AnomalonCosmos/loose_files` into the Init aggregate. The source files stay on disk. `fm/lean/Math/FiniteToContinuum/DyadicDualThreads.lean` now imports `Aleph.«1.1.0.0.13.DyadicPresentation»`, which is the current owner of `WitnessedDifference.DyadicPresentation`.

| Source | Result | Module | Headline |
| --- | --- | --- | --- |
| `fm/lean/AnomalonCosmos/Imported/LegacyTopLevel/LGGR.lean` | absorbed | `Aleph.«1.2.0.0.0.LGGR»` | `PaperAE004.local_green_global_red_counterexample` |
| `fm/lean/AnomalonCosmos/Imported/LegacyTopLevel/LggrNonFactorization.lean` | absorbed | `Aleph.«1.2.0.0.1.LggrNonFactorization»` | `LggrFiniteConsequences.lggr_minimal_delta` |
| `fm/lean/AnomalonCosmos/Imported/LegacyTopLevel/ShadowBoundary.lean` | absorbed | `Aleph.«1.2.0.0.2.ShadowBoundary»` | `SnPacketGame.shadow_value_descends_iff_fiber_invariant` |
| `fm/lean/AnomalonCosmos/loose_files/AcceptanceLawCollision.lean` | absorbed | `Aleph.«1.2.0.0.3.AcceptanceLawCollision»` | `OmegaCodex.Cosmos.AcceptanceLawCollision.law_nonnegative` |
| `fm/lean/AnomalonCosmos/loose_files/AttestationControls.lean` | absorbed | `Aleph.«1.2.0.0.4.AttestationControls»` | `OmegaCodex.Cosmos.AttestationControls.restriction_changes_warrant` |
| `fm/lean/AnomalonCosmos/loose_files/AutonomousStepping.lean` | absorbed | `Aleph.«1.2.0.0.5.AutonomousStepping»` | `G015AutonomousStepping.inert_history_quiescent` |
| `fm/lean/AnomalonCosmos/loose_files/BinaryChannel.lean` | absorbed | `Aleph.«1.2.0.0.6.BinaryChannel»` | `OmegaCodex.Cosmos.BinaryChannel.law` |
| `fm/lean/AnomalonCosmos/loose_files/BinaryCoordinates.lean` | absorbed | `Aleph.«1.2.0.0.7.BinaryCoordinates»` | `OAI.BinPackingGames.Integration.BinaryCoordinates.pack_get` |
| `fm/lean/AnomalonCosmos/loose_files/BinaryLawDistinction.lean` | absorbed | `Aleph.«1.2.0.0.8.BinaryLawDistinction»` | `OmegaCodex.Cosmos.BinaryLawDistinction.output_difference` |
| `fm/lean/AnomalonCosmos/loose_files/BinaryVariation.lean` | absorbed | `Aleph.«1.2.0.0.9.BinaryVariation»` | `OmegaCodex.Cosmos.BinaryVariation.binaryTV_eq` |
| `fm/lean/AnomalonCosmos/loose_files/BoundaryReceipt.lean` | absorbed | `Aleph.«1.2.0.0.10.BoundaryReceipt»` | `WitnessedDifference.BoundaryReceipt.receive_exact` |
| `fm/lean/AnomalonCosmos/loose_files/CarrierDependentInterpretation.lean` | absorbed | `Aleph.«1.2.0.0.11.CarrierDependentInterpretation»` | `WTFATA.no_carrier_independent_interpretation` |
| `fm/lean/AnomalonCosmos/loose_files/ContextParityCertificates.lean` | absorbed | `Aleph.«1.2.0.0.12.ContextParityCertificates»` | `WitnessedDifference.ContextParityCertificates.sum_flatten` |
| `fm/lean/AnomalonCosmos/loose_files/CorrectionCensus.lean` | absorbed | `Aleph.«1.2.0.0.13.CorrectionCensus»` | `#guard` census on 576 windows |
| `fm/lean/AnomalonCosmos/loose_files/CorrectionOrigins.lean` | absorbed | `Aleph.«1.2.0.0.14.CorrectionOrigins»` | `OmegaCodex.Cosmos.CorrectionOrigins.spliced_attack` |
| `fm/lean/AnomalonCosmos/loose_files/CountingCost.lean` | absorbed | `Aleph.«1.2.0.0.15.CountingCost»` | `WitnessedDifference.CountingCost.iabs_nonneg` |
| `fm/lean/AnomalonCosmos/loose_files/CoupledRelationalProjectors.lean` | absorbed | `Aleph.«1.2.0.0.16.CoupledRelationalProjectors»` | `CoupledRelationalProjectors.stage1_survivor_tower_and_retraction_eq` |
| `fm/lean/AnomalonCosmos/loose_files/DyadicThreadTopologyPrices.lean` | absorbed | `Aleph.«1.2.0.0.17.DyadicThreadTopologyPrices»` | `WitnessedDifference.DyadicThreadTopologyPrices.Thread.ext` |
| `fm/lean/AnomalonCosmos/loose_files/EdgeWithoutNodes.lean` | absorbed | `Aleph.«1.2.0.0.18.EdgeWithoutNodes»` | `WitnessedDifference.EdgeWithoutNodes.exchange_preserves_answer` |
| `fm/lean/AnomalonCosmos/loose_files/EmpiricalModel.lean` | absorbed | `Aleph.«1.2.0.0.19.EmpiricalModel»` | `WitnessedDifference.EmpiricalModel.marginal_global` |
| `fm/lean/AnomalonCosmos/loose_files/EmpiricalRepair.lean` | absorbed | `Aleph.«1.2.0.0.20.EmpiricalRepair»` | `WitnessedDifference.EmpiricalRepair.sum_add` |
| `fm/lean/AnomalonCosmos/loose_files/EncounterAttestation.lean` | absorbed | `Aleph.«1.2.0.0.21.EncounterAttestation»` | `OmegaCodex.Cosmos.EncounterAttestation.witness_on_extension` |
| `fm/lean/AnomalonCosmos/loose_files/EncounterPerformance.lean` | absorbed | `Aleph.«1.2.0.0.22.EncounterPerformance»` | `OmegaCodex.Cosmos.EncounterPerformance.warrantsAt_iff` |
| `fm/lean/AnomalonCosmos/loose_files/FClassDistinctness.lean` | absorbed | `Aleph.«1.2.0.0.23.FClassDistinctness»` | `FClassDistinctness.isoDiagF'_exists` |
| `fm/lean/AnomalonCosmos/loose_files/FamilyClosureNaturality.lean` | absorbed | `Aleph.«1.2.0.0.24.FamilyClosureNaturality»` | `WitnessedDifference.FamilyClosureNaturality.zeroRel_transport` |
| `fm/lean/AnomalonCosmos/loose_files/FamilyKnowledge.lean` | absorbed | `Aleph.«1.2.0.0.25.FamilyKnowledge»` | `WitnessedDifference.FamilyKnowledge.sigEq_iff_sig` |
| `fm/lean/AnomalonCosmos/loose_files/FixedReader.lean` | absorbed | `Aleph.«1.2.0.0.26.FixedReader»` | `OmegaCodex.Cosmos.EncounterPerformance.ReaderWarrantsAt.warrantsAt` |
| `fm/lean/AnomalonCosmos/loose_files/GeneralBoundaryCancellation.lean` | absorbed | `Aleph.«1.2.0.0.27.GeneralBoundaryCancellation»` | `WitnessedDifference.GeneralBoundaryCancellation.sumTo_const_zero` |
| `fm/lean/AnomalonCosmos/loose_files/Ignition.lean` | absorbed | `Aleph.«1.2.0.0.28.Ignition»` | `Ignition.inert_history` |
| `fm/lean/AnomalonCosmos/loose_files/IncidenceIdentity.lean` | absorbed | `Aleph.«1.2.0.0.29.IncidenceIdentity»` | `OmegaCodex.IncidenceIdentity.local_identity_iff` |
| `fm/lean/AnomalonCosmos/loose_files/LocalCompatibility.lean` | absorbed | `Aleph.«1.2.0.0.30.LocalCompatibility»` | `WitnessedDifference.LocalCompatibility.decoder_iff` |
| `fm/lean/AnomalonCosmos/loose_files/LocalReuse.lean` | absorbed | `Aleph.«1.2.0.0.31.LocalReuse»` | `LocalReuse.replayE_suffix` |
| `fm/lean/AnomalonCosmos/loose_files/LocalStrategyCapacity.lean` | absorbed | `Aleph.«1.2.0.0.32.LocalStrategyCapacity»` | `OmegaCodex.LocalStrategyCapacity.collision_of_lt` |
| `fm/lean/AnomalonCosmos/loose_files/LocalToGlobalConfluence.lean` | absorbed | `Aleph.«1.2.0.0.33.LocalToGlobalConfluence»` | `WitnessedDifference.LocalToGlobalConfluence.reflTransStep_single` |
| `fm/lean/AnomalonCosmos/loose_files/MirrorNonIdentification.lean` | absorbed | `Aleph.«1.2.0.0.34.MirrorNonIdentification»` | `OmegaCodex.MirrorNonIdentification.one_referent_assignment` |
| `fm/lean/AnomalonCosmos/loose_files/OccasionNameBinding.lean` | absorbed | `Aleph.«1.2.0.0.35.OccasionNameBinding»` | `OmegaCodex.Cosmos.OccasionNameBinding.warrants_binding_iff` |
| `fm/lean/AnomalonCosmos/loose_files/OccasionNameVerdict.lean` | absorbed | `Aleph.«1.2.0.0.36.OccasionNameVerdict»` | `OmegaCodex.Cosmos.OccasionNameVerdict.warrants_refutation_iff` |
| `fm/lean/AnomalonCosmos/loose_files/PartnerNameWarrant.lean` | absorbed | `Aleph.«1.2.0.0.37.PartnerNameWarrant»` | `OmegaCodex.Cosmos.PartnerNameWarrant.accepted_and_licensed` |
| `fm/lean/AnomalonCosmos/loose_files/PartnerOrbitCoverage.lean` | absorbed | `Aleph.«1.2.0.0.38.PartnerOrbitCoverage»` | `OmegaCodex.Cosmos.PartnerOrbitCoverage.walk_parity` |
| `fm/lean/AnomalonCosmos/loose_files/ReaderCorpusReuse.lean` | absorbed | `Aleph.«1.2.0.0.39.ReaderCorpusReuse»` | `OmegaCodex.Cosmos.ReaderCorpusReuse.packed_reader_iff` |
| `fm/lean/AnomalonCosmos/loose_files/RegimeAndColon.lean` | absorbed | `Aleph.«1.2.0.0.40.RegimeAndColon»` | `SpineBridgeWitness.selective_wf` |
| `fm/lean/AnomalonCosmos/loose_files/ReportDescent.lean` | absorbed | `Aleph.«1.2.0.0.41.ReportDescent»` | `OmegaCodex.Reasoning.ReportDescent.pigeon` |
| `fm/lean/AnomalonCosmos/loose_files/ReportReader.lean` | absorbed | `Aleph.«1.2.0.0.42.ReportReader»` | `OmegaCodex.Cosmos.ReaderCorpusReuse.reader_factors_iff` |
| `fm/lean/AnomalonCosmos/loose_files/RetentionAndRefusal.lean` | absorbed | `Aleph.«1.2.0.0.43.RetentionAndRefusal»` | `OmegaCodex.RetentionAndRefusal.silent_eq_metaMarker` |
| `fm/lean/AnomalonCosmos/loose_files/RulerTransport.lean` | absorbed | `Aleph.«1.2.0.0.44.RulerTransport»` | `WitnessedDifference.RulerTransport.plaq_onsite` |
| `fm/lean/AnomalonCosmos/loose_files/SituatedInquiry.lean` | absorbed | `Aleph.«1.2.0.0.45.SituatedInquiry»` | `SituatedInquiry.enacted_coupling_breaks_static_readout` |
| `fm/lean/AnomalonCosmos/loose_files/SummarySufficiency.lean` | absorbed | `Aleph.«1.2.0.0.46.SummarySufficiency»` | `OmegaCodex.Reasoning.SummarySufficiency.find_some_mem_and_pred` |
| `fm/lean/AnomalonCosmos/loose_files/TorsorAndOperations.lean` | absorbed | `Aleph.«1.2.0.0.47.TorsorAndOperations»` | `OmegaCodex.TorsorAndOperations.offdiag_nonempty_iff` |
| `fm/lean/AnomalonCosmos/loose_files/TwoSidedCorrection.lean` | absorbed | `Aleph.«1.2.0.0.48.TwoSidedCorrection»` | `OmegaCodex.Cosmos.TwoSidedCorrection.alignment_terms` |
| `fm/lean/AnomalonCosmos/loose_files/TwoSidedCorrectionControls.lean` | absorbed | `Aleph.«1.2.0.0.49.TwoSidedCorrectionControls»` | `OmegaCodex.Cosmos.CorrectionReview.opposite_pulses_test_stationary` |
| `fm/lean/AnomalonCosmos/loose_files/VerdictMinimum.lean` | absorbed | `Aleph.«1.2.0.0.50.VerdictMinimum»` | `OmegaCodex.Cosmos.VerdictMinimum.same_report_same_warrant` |
| `fm/lean/AnomalonCosmos/loose_files/WarrantHistories.lean` | absorbed | `Aleph.«1.2.0.0.51.WarrantHistories»` | `OmegaCodex.Cosmos.EncounterPerformance.warrantsAt_pullback` |
| `fm/lean/AnomalonCosmos/loose_files/WitnessedComparison.lean` | absorbed | `Aleph.«1.2.0.0.52.WitnessedComparison»` | `OmegaCodex.Cosmos.WitnessedComparison.detects_iff_no_zero_witness` |
| `fm/lean/AnomalonCosmos/ProfilePreorderAndGenerator.lean` | bridge | `Aleph.«1.2.0.0.53.ProfilePreorderBridge»` | `OmegaCodex.ProfilePreorderAndGenerator.pigeonhole_inj_le` |
| `fm/lean/AnomalonCosmos/loose_files/Checkpoint.lean` | skipped |  | Import-only aggregator. No declarations. |
| `fm/lean/AnomalonCosmos/loose_files/ComplexDimensionAndRungSymmetry.lean` | already | `Aleph.«1.1.0.0.178.WdpBatch10»` | Same `WitnessedDifference.WdpBatch10` declarations. |
| `fm/lean/AnomalonCosmos/loose_files/CoherentPreparations.lean` | skipped |  | `RationalQubitCarrier` imports a `FiniteStateEffectReadout` path that is not a module of this package. |
| `fm/lean/AnomalonCosmos/loose_files/DiagonalErasure.lean` | skipped |  | Depends on `CoherentPreparations` and `WeightedFlipChannel`. |
| `fm/lean/AnomalonCosmos/loose_files/DiagonalTrace.lean` | skipped |  | Depends on `RationalQubitCarrier` through the same missing import. |

`Aleph.«1.2.0.0.0.LGGR»` reuses `b2i`, `localProduct`, `deltaEval`, and `local_green_global_red_counterexample` from `WitnessedDifference.LggrIFiveTraceSource` and adds the dashboard and sheaf comparison. Shadow examples use the in-package primitive-difference kernel. The atlas tower step law and S-level packetization are not imported.

`1.2.0.1.0.LooseFileAxioms` prints one axiom line for each headline. Of those lines, 24 use no axioms, 15 use `propext` and `Quot.sound`, 8 use `propext`, 1 uses `Quot.sound`, and 4 use `propext`, `Classical.choice`, and `Quot.sound`: `law_nonnegative`, `BinaryChannel.law`, `output_difference`, and `binaryTV_eq`. There is no `sorry` and no `native_decide`.

