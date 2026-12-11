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

## Supplied-field local calculus

These three modules keep the native epsilon-delta development. A decidably
linearly ordered field is supplied. `MeanValueOn` is a hypothesis. The real
mean-value theorem stays in the Mathlib host
`fm/lean/AnomalonCosmos/ExternalHosts/ActivationReal.lean`. The Math paths
`fm/lean/Math/WitnessedDifference/LocalCalculus.lean`,
`ActivationScore.lean`, and `SingleCrossing.lean` re-export these modules.

| Module | Statement |
| --- | --- |
| `Aleph.«0.6.3.0.0.LocalCalculus»` | Punctured limits and difference quotients on a supplied ordered field, including the product rule and the interior maximum condition. |
| `Aleph.«0.6.3.0.1.ActivationScore»` | The product score `C (1 - D)` differentiates by the product rule. The rational peak, bowl, and cusp separate a maximum, a non-maximum, and a maximum with no derivative. |
| `Aleph.«0.6.3.0.2.SingleCrossing»` | A supplied mean-value witness and a strict sign change give a strict interior maximum. The rational peak meets the hypotheses. An endpoint spike does not. |

`Aleph.«0.8.4.0.0.BoundedMachineEvaluation»` remains the bounded evaluator.
`fm/lean/AnomalonCosmos/ExternalHosts/FixedInterpreter.lean` keeps the Mathlib
machine and states `bounded_evaluation_agrees` from `interpreter_accepts_iff`.

## Loose top-level AnomalonCosmos files

The modules below absorb Init-only material that was still a loose file directly under `fm/lean/AnomalonCosmos/`. Source files stay in place. The aggregate imports them through `1.9.0.0.0.AbsorbedInit`. None of these modules imports Mathlib. Checked theorems use only `propext` and `Quot.sound`, or no axioms.

| Module | Source | Headline |
| --- | --- | --- |
| [`1.2.0.0.0.AntimorphicInvolution`](1.2.0.0.0.AntimorphicInvolution.lean) | `AntimorphicInvolution.lean` | `edge_involution_law`, `path_concatenation_contravariant_nil` |
| [`1.2.0.0.1.Demo3Protocol`](1.2.0.0.1.Demo3Protocol.lean) | `Demo3ProtocolInvariants.lean` | `fuel_strictly_decreases`, `execution_bounded_by_fuel`, `toy_hash_has_collision` |
| [`1.2.0.0.2.SymbolGrammarCeiling`](1.2.0.0.2.SymbolGrammarCeiling.lean) | `Expressivity.lean`, `Family.lean`, `GrammarCeiling.lean` | `expressivity_norm_le_grammar_ceiling` |
| [`1.2.0.0.3.TokenFrontier`](1.2.0.0.3.TokenFrontier.lean) | `TokenFrontier.lean` | `support_partition_conservation` |
| [`1.2.0.0.4.OntologyBasic`](1.2.0.0.4.OntologyBasic.lean) | `OntologyBasic.lean` | `no_authority_without_descent` |
| [`1.2.0.0.5.OntologyPrimitiveBridge`](1.2.0.0.5.OntologyPrimitiveBridge.lean) | `OntologyPrimitiveBridge.lean` | `primitive_claim_no_authority_without_descent` |
| [`1.2.0.0.6.NoOutside`](1.2.0.0.6.NoOutside.lean) | `NoOutside.lean` | `effectual_outside_dichotomy` |
| [`1.2.0.0.8.ObsDescent`](1.2.0.0.8.ObsDescent.lean) | `ObsDescent.lean` | `obsQuotient_exact`, `collapseAllObs_no_view_descend` |
| [`1.2.0.0.9.PrimitiveCats`](1.2.0.0.9.PrimitiveCats.lean) | `PrimitiveCats.lean` | `d2_initial`, `initials_iso` |
| [`1.2.0.0.10.PrimitiveContact`](1.2.0.0.10.PrimitiveContact.lean) | `PrimitiveContact.lean` | `native_kernel_initial`. `native_interface_not_representable` stays in the source because `ContactBridge` does not elaborate. |
| [`1.2.0.0.11.RuleCoverageBlindness`](1.2.0.0.11.RuleCoverageBlindness.lean) | `RuleCoverageBlindness.lean` | `full_coverage_no_rule_separation` |
| [`1.2.0.0.12.Regime4Renaming`](1.2.0.0.12.Regime4Renaming.lean) | `Regime4Renaming.lean` | `collapsed4_iso4` |
| [`1.2.0.0.13.ObservationIdentity`](1.2.0.0.13.ObservationIdentity.lean) | `ObservationIdentity.lean` | `count_le_bound` |
| [`1.2.0.0.14.TerminalizerPolicy`](1.2.0.0.14.TerminalizerPolicy.lean) | `TerminalizerPolicy.lean` | `terminalizer_total`, `certificate_implies_every_gate` |
| [`1.2.0.0.15.TriangleSpineChecks`](1.2.0.0.15.TriangleSpineChecks.lean) | `CosmosSpineChecks.lean` | `d1_comp_d0_eq_zero`, `u1_bypass_running_pair` |

`Demo3Protocol` drops the source `import Std.Tactic`. `TerminalizerPolicy` drops the Mathlib `Fintype` instances; finiteness is `validator_report_exhaustive`. `SymbolGrammarCeiling` carries the norm and the ceiling bound. `Lib.lean` only imports those sources and declares nothing. `TriangleSpineChecks` keeps the integer triangle and the U1 bypass pair. The source receipt, Čech, and `#eval` lines call `WitnessedDifference` and stay in the source file.

`NoOutsideFidelity.lean` is not in the aggregate. Its names `TranslationAttempt` and `FaithfulCommonDescent` live in `0.4.4.0.97.PresentationDescent`, whose import chain reaches `0.4.4.0.19.ContactBridge`. That module does not elaborate: the header records unresolved `ObsDescent`, `Apartness`, and `PrimitivePassage` imports, and the body still uses those names. `loose_files/ReaderCorpusReuse.lean` imports `1.2.0.0.8.ObsDescent` so the aggregate does not also load the loose `ObsDescent.lean`.

Left in place, and not copied into Aleph:

- Mathlib: `GenesisComputation.lean`, `GenesisCompTM.lean`, `GenesisCompUniv.lean`, `GenesisContextDecision.lean`, `LpWeakDuality_legacy.lean`, `ExternalHosts/ActivationReal.lean`. `LpWeakDuality_legacy.lean` repeats `Archive/LpWeakDuality.lean`. No Init core was split out of the Turing files or out of the real square-root and mean-value proofs. `ActivationReal.lean` stays the Mathlib host and imports `0.6.3.0.2.SingleCrossing`.
- Broken or excluded imports: `FiniteConsequences.lean`, `LiftPatchSemantics.lean`, `OperationTreeFold.lean`, `RuntimeLimits.lean`, `Sweeper.lean`, `TriggerNotLicense.lean`, `TypedPacketShadow.lean` (`SLevel` or `Imported/LegacyTopLevel`), `OccurrenceLadder.lean`, `ProfilePreorderAndGenerator.lean`, `PencilReleaseTest.lean`, `RungSuccessionAndReachability.lean` (`loose_files`), `ExternalHosts/FixedInterpreter.lean` (Mathlib universal machine; it also imports `GenesisCompUniv` and `ExternalHosts.KleeneEvaluation`, so it stays out of this aggregate). `bounded_evaluation_agrees` calls `0.8.4.0.0.BoundedMachineEvaluation`. `WorldObserverDirectedColimitNoGo.lean` (`import PrimitiveDifference` does not resolve).
- Historical copies: `PrimitiveDifference_legacy_8b0bfec5.lean`, `PrimitiveDifference_sharedkernel_c90fbc22.lean`, `PrimitiveDifference_tfqm_c10d4792.lean`, `LGGRPrimitiveDifference.lean`. Aleph already has `0.0.2.1.0.PrimitiveDifference` and `WorldLGGRWitness`. A second copy of that kernel in the aggregate would repeat `ZeroRel` and the quotient. `1.0.0.0.24`, `1.0.0.0.36`, and `1.0.0.0.38` still import the tfqm file by its loose name and are outside `AbsorbedInit`. `WdpReasoning/` is no longer in the tree; its Init modules are `1.1.3.0.0` through `1.1.3.0.3`.

Already covered, so not copied again:

| Source | Owner |
| --- | --- |
| `PrimitiveWitnessCompat.lean` | `0.2.4.0.13.PrimitiveWitnessCompat` |
| `WorldLGGRWitness.lean` | `WorldLGGRWitness.lean` |
| `RungRegimesAndSectorWeights.lean` | `1.1.0.0.189.WdpBatch9` |
| `StagingRecovery.lean` | `fm/lean/Math/OmegaCodex/Recovery.lean` |
| `StagingBridge.lean` | `fm/lean/Math/OmegaCodex/Bridge.lean` |

`Expressivity.lean`'s norm is also in `fm/lean/Math/Tfqm/Expressivity.lean`, which adds append and negation. The grammar ceiling was not there.
