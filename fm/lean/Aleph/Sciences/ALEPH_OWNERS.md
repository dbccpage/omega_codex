# Aleph owners — inventory at current main (Slice B)

- Repo: `dbccpage/omega_codex` (private), pinned main
  `5eb6fab6adefea30ec142e2a336baf157911a226`
  ("006 sheaf/Born/causal crosswalk: refuted bridges + Lean finite core (#1420)",
  2026-12-15T11:18:41Z).
- Method: sequential `get_file_contents` only (20 calls: `list_commits` pin +
  listings of `fm/lean`, `fm/lean/Aleph`, `Aleph/{AlephExternal,Education,Woland,
  Woland/Operads}`, `Sciences`, `Sciences/Physics{,/Quantum,/Relativity}`,
  `verification`; files `Aleph.lean`, `Aleph/README.md`,
  `Aleph/check_import_boundary.py`, `lean-toolchain`, `lakefile.toml`,
  `lake-manifest.json`, `verification/aleph_discovery_crosswalk.tsv`,
  `Sciences/README.md`). No 429 encountered; nothing pushed.
  `AuthorityEffect: None`.
- Owner map below is **module-level, name/README/crosswalk-evidenced**. Individual
  module bodies were not fetched, so declaration-level ownership inside a module
  is not verified here (except where README/aggregate doc name declarations).

## 1. Module census

### `fm/lean/` top level
`Aleph.lean` (aggregate, 27,532 B), `Aleph/`, `Derivations/`, `External/`,
`Math/`, `NormalForms/`, `ProofChecks/`, `Sciences/`, `verification/`,
`_licenses/`, `lakefile.toml` (34,109 B), `lake-manifest.json`,
`lean-toolchain`, `SourceTaxonomy.md`, `SourceTaxonomy.tsv` (3.2 MB),
`.gitattributes`. No `AnomalonCosmos/` directory at this pin (see §4 fence).

### `fm/lean/Aleph/` — flat, numbered reading addresses
- 804 files at top level: **798 `.lean`** (12,227,886 B total) + 6 non-Lean
  (`README.md`, `_aleph_tree.json`, `check_import_boundary.py`,
  `0.8.3.4.0.CosmosChecks.py`, `0.8.3.5.1.CosmosLadderWitness.py`,
  `0.8.3.5.2.CosmosLadderReceipts.json`).
- Only 2 plain-named Lean files: `FiniteDistinctionAlephCheck.lean`,
  `LGGRPrimitiveDifference.lean`. The rest are
  `<a>.<b>.<c>.<d>.<e>.<Name>.lean`, imported as a single quoted component,
  e.g. `import Aleph.«0.0.0.0.4.Refinement»` (README).
- First-two-component census (798): `1.1` 214, `0.4` 208, `1.2` 89, `0.2` 82,
  `0.8` 45, `0.3` 43, `0.0` 36, `1.0` 24, `0.6` 19, `0.1` 26, `0.7` 5,
  `0.5` 2, `0.9` 2, `1.9` 1, plain 2. (Second component = display "rung"
  bucket, explicitly *not* a dependence proof — README.)
- 3 subdirectories, no others — **there is no `Discovery/` directory at this pin**:
  - `AlephExternal/` — 99 files, all `.lean`, numbered (`0.4.4.0.*`,
    `0.4.5.0.*` Compare/Rename/State/Step/Cost/Reach/Answers families).
    Excluded from the boundary-checker seeds and a forbidden import namespace
    (§4); README notes e.g. `0.4.4.0.48.Finite` + downstream require Mathlib
    `Finset` and "remain available as separate sources".
  - `Education/` — `AlephWords.lean` (in module graph, *not* imported by Lake
    root `Aleph`), `aleph_dag.json` (module graph of `Aleph.lean` + every Lean
    file under `Aleph/`; rebuild/check via `build_aleph_dag.py`),
    `build_aleph_dag.py`, `validate_taxonomy.py`.
  - `Woland/` — `AdditiveRepair`, `DirectedSystem`, `GradedFactorization`,
    `Operads`, `ProjectionCertificate`, `RetinueRun` (.lean) + `README.md` +
    `Operads/` (`AxiomAudit`, `Colours`, `Planar`, `Polarized`, `Subcolours`,
    `WolandSwarm`). README: Woland is imported by the aggregate; `RetinueRun`
    records W-RUN string gates; executable schedule is `src/omega_engine/woland`.
- Total Lean files under `Aleph/`: 798 + 99 + 1 + 6 + 6 = **910**.

### Aggregate `fm/lean/Aleph.lean`
- **467 imports, all `Aleph.*`**, no other namespace: 462 top-level numbered
  modules + 5 `Aleph.Woland.*` (AdditiveRepair, DirectedSystem,
  GradedFactorization, ProjectionCertificate, RetinueRun — not `Operads`).
- Hence **336 of 798 top-level Lean files are not in the aggregate** (compat
  shims, checks, source-bound/loose absorptions, some non-elaborating modules —
  README names e.g. `0.4.4.0.149.NoOutsideFidelity`/`0.4.4.0.19.ContactBridge`
  chain as not elaborating; do not read non-aggregate as "broken" wholesale).
- Doc header: five integers = reading address; core = singleton mark, relations,
  reports, witnessed obstruction, joint refinement; other modules supply their
  own carriers/functions/enumerations. 45-row module→Cosmos-DAG-section table.

### Toolchain / lakefile pins
- `fm/lean/lean-toolchain`: **`leanprover/lean4:v4.33.0`** (only line).
- `lake-manifest.json`: name `Eschaton`, `packages: []`, `fixedToolchain: false`.
- `lakefile.toml`: package `Eschaton` v0.1.0; **56 `[[lean_lib]]`, 0 `lean_exe`,
  0 `[[require]]`** (no Mathlib/Batteries dependency at package level; the 2
  "Mathlib" mentions are in comments/roots context, not requires).
  `defaultTargets = [CosmosCheckpoint, SpineReplays, U1Foundations,
  GenesisFoundations, GenesisPrototype, U1ContactChecks, LegacyU1Imports]`.
- `Aleph` lib: `srcDir = "."`, `roots = ["Aleph"]` (the aggregate only).
  Other Aleph-adjacent libs include `AlephWolandOperads`
  (root `Aleph.Woland.Operads`), `AlephAbsorbedInit`
  (`1.9.0.0.0.AbsorbedInit`), `FiniteDistinctionAlephCheck`,
  `UnaryGrammarOwner`, `NativePassageSources`, plus many checkpoint/cosmos
  libs rooting numbered Aleph modules directly, and Math/Sciences libs
  (`QuantumPhysics`, `GleasonContinuum`, `MajoranaQuantum`,
  `AlephQubitMatrixSource`→`FiniteQM`, `AlephReggeSource`, `ReportFiberDescent`,
  `AlephProjectionBridge`, …). Several libs root outside `fm/lean`
  (atlas paper `lean4/` dirs) — lakefile is a whole-estate build graph, not
  Aleph-only.

## 2. Discovery: dissolved into numbered owners

README (verbatim substance): "Active modules are flat… The 29 former Discovery
implementations are the numbered owners in
`../verification/aleph_discovery_crosswalk.tsv`. Declaration namespaces are
unchanged. The forwarding directory has been removed."
`verification/check_aleph_preservation.py --check-history` checks the 29 owners,
**1,145 public theorem names**, ledgers, pinned blobs. Historical
declaration-owner table retained byte-for-byte at
`verification/aleph_declaration_owners_0a869c16.tsv` (outside active tree);
retired `LEDGER.tsv`/`DeclarationOwners.tsv`/`CampaignRecord.md`/
`TfqmWdpDisposition.tsv` live on revision `0a869c16…`.

The 29 crosswalk owners (legacy → owner, namespace retained):
`TransformationDescent→0.2.3.1.1`, `ObservationalAdequacy→0.2.3.1.2`,
`FiberDescent→0.2.3.1.3`, `SixPredicates→0.2.3.1.4`,
`FiberWidth→0.2.1.3.1`, `PartitionAppendObstruction→0.8.1.0.8`
(ns `Aleph.FiniteReport.IR`), `GaugeCountermodels→0.4.1.11.3`,
`MCompatibleGauge→0.4.1.11.4`, `CoveringDescent→0.4.1.13.0`,
`HigherCellOnset→0.4.1.13.1`, `CertifiedHolonomy→0.4.1.13.2`,
`Cogops/RefineOrCreate→0.6.4.0.0`, `Cogops/PricedRefinement→0.6.4.0.1`,
`Cogops/HandoffRetention→0.6.4.0.2`, `Cogops/WarrantMandate→0.6.4.1.0`,
`Cogops/StoppingDisclosure→0.6.4.1.1`, `Cogops/Darkening→0.6.4.2.0`,
`Cogops/LpBell→0.6.4.2.1`, `Cogops/CarrierTransport→0.6.4.2.2`,
`Pfp/ProposalFidelityCore→0.8.6.0.0`, `Pfp/ReentryScopeFuel→0.8.6.0.1`,
`Pfp/DetectorCustody→0.8.6.0.2`, `Pfp/AuthorityFirewall→0.8.6.0.3`,
`Pfp/OperadicInterface→0.8.6.1.0`, `Pfp/ChannelsFrontier→0.8.6.1.1`,
`Pfp/FutureFaithfulCompression→0.2.3.1.5`, `Pfp/Diagnostics→0.2.3.1.6`,
`Pfp/Gluing→0.4.1.13.3`, `Pfp/FiniteObstruction→0.4.1.13.4`.
Namespaces mostly `Aleph.Discovery.*` / `Aleph.Discovery.Cogops*` /
`Aleph.Discovery.Pfp` — **namespace ≠ path** now; import by numbered stem.

`fm/lean/verification/` (27 entries): the crosswalk/disposition/babel/relation
contract TSVs, `check_aleph_preservation.py`, `check_lean_statements.py`,
`checkpoint_axioms.txt`, replay/check Lean files, and `cogops/`, `pfp/`,
`priced_features/`, `projection_obstruction/` control dirs.

## 3. Declaration-owner map (module level)

Canonical = earliest/core owner per aggregate doc + README; later modules are
specializations/readings, not replacements, unless noted.

| Concept | Canonical owner(s) | Other / specialized owners |
|---|---|---|
| Mark / carrier | `0.0.0.0.0.Mark` (`Aleph.Mark.Presentation=Unit`, `Aleph.EmptyCarrier.Presentation=Empty`) | `0.0.1.0.0.PointedRelations`, `0.0.2.5.*` UnnamedStructure branch (ApartFirst, ApartnessFibres, Presentations, Reflective, ReflectionBridges, Yardstick, Rebuild, OrientationPrice) |
| Relation / apartness / difference | `0.0.0.0.1.Relation` (`ofComparison`, `Irrefl`, `Witnessed`), `0.0.2.1.0.PrimitiveDifference`, `0.0.1.2.0.Apartness` | `0.0.2.1.4.RelationLabels`, `0.0.1.1.0.BooleanDifference`, `1.1.0.0.11.Difference`, `1.2.0.0.54.LocalDifference`, plain `LGGRPrimitiveDifference` (historical copy — README: do not re-add to aggregate) |
| Reports / demand | `0.0.0.0.2.Reports` (`Report`, `Demand`) | 32 `*Report*` modules incl. `0.2.1.3.0.FiniteReportWidth`, `0.3.2.3.0.JointReports`, `0.8.1.0.0.FiniteReportIR`, `1.2.0.0.41.ReportDescent`; demand named only in `0.3.5.0.6.SupplyAndDemand`, `1.1.0.0.152.RungDemandAndClassCount`, `1.1.0.0.166.StakeDemandInertia` |
| **Obstruction** | **`0.0.0.0.3.Obstruction`** (`Aleph.Obstruction.O`, `Factors`, `Cert`, empty-source counterexample; `0.0.0.0.6.TeachingInterface` is a one-comparison specialization, *not* a replacement) | 14 `*Obstruction*`: `0.4.1.13.4.FiniteObstruction` (Discovery/Pfp, integer primal/dual certs), `0.4.1.13.9.PairwiseGlobalObstruction`, `1.1.0.0.114.LocalGlobalObstructionSchema`, `1.1.0.0.5.CarryingMapObstruction`, `0.1.2.0.0.TwoPointIndexObstruction`, `0.8.1.0.8.PartitionAppendObstruction`, `1.1.2.0.0.Obstruction` (second plain-Obstruction stem — check namespace before citing), `0.2.4.0.21.TransportObstruction` (not in aggregate), `1.0.0.0.19.PointedObstructionClassifier` (not in aggregate) |
| **Refinement** | **`0.0.0.0.4.Refinement`** (`Aleph.Refinement.Joint` = report+demanded answer; joint refinement is the least distinguishing refinement per prior reconciliation) | `0.6.4.0.1.PricedRefinement` (Discovery/Cogops, cost+profile counting), `0.6.4.0.0.RefineOrCreate`, `1.1.3.0.3.RefinementAxioms`, `1.1.0.0.148.ResidueRefinement`, `0.2.4.0.19.StageRefinementCompat`, `1.0.0.0.18.IntegralRefinementC3C6` (not in aggregate) |
| Criterion | `0.0.0.0.7.CriterionRetention` (only `*Criterion*` module; analysis-free bridge for towers) | — |
| **Fiber / fibre** | `0.2.3.1.3.FiberDescent` (Discovery; report fibers + image decoders), `0.2.1.3.1.FiberWidth` (Discovery; exact width) | `0.2.4.4.0.ReportFibers` **and** `0.2.4.16.0.ReportFibers` (duplicate stem at two addresses — disambiguate by full address), `0.2.4.18.0.WholeFiberAcceptance`, `0.6.4.2.5.FiberMinimax`, `0.0.2.5.2.ApartnessFibres`. Math-side: `ReportFiberDescent` lib (`Math/InformationTheory`) |
| **Descent** | `0.2.3.1.0.QuotientDescent`, `0.2.3.1.3.FiberDescent`, `0.2.3.1.1.TransformationDescent` (Discovery trio) | 11 `*Descent*`: `0.4.1.13.0.CoveringDescent` (Discovery), `1.2.0.0.8.ObsDescent`, `1.2.0.0.41.ReportDescent`, `0.4.4.0.97.PresentationDescent` (not in aggregate; chain via non-elaborating ContactBridge), `1.1.0.0.161.ShadowPhaseBlindDescent`, `0.0.2.4.1.UnaryDescent`, `0.4.4.0.61.HistogramDescent`, `0.2.4.0.5.ObsDescentBridge` |
| **Adequacy** | `0.2.3.1.2.ObservationalAdequacy` (Discovery; single-step iteration, finite stabilization) | `0.2.4.0.0.CapabilityAdequacy` (only other `*Adequacy*`) |
| **Counting / width / capacity** | `0.1.1.0.0.GeneratedCounting`, `0.4.4.0.27.Counting` (not in aggregate), `0.2.1.3.0.FiniteReportWidth` + `0.2.1.3.1.FiberWidth` (width), `0.1.5.0.0.ReportCapacity` | `1.2.0.0.15.CountingCost`, `0.4.4.0.26.CountTransport`, `0.4.4.0.11.CapacityBound`, `0.1.5.5.1.StageCapacityControls`, rung-count family `1.1.0.0.152/154/155`, H3Account family (many `1.1.0.0.3x–5x`) |
| **Gluing** | `0.4.1.13.3.Gluing` (Discovery/Pfp; local compatibility, finite gluing); README: `0.4.4` family "retain[s]… gluing", `1.1.0.0.201.LggrVIII` "retains the streaming and gluing development" | 8 `*Gluing*`: `0.4.1.13.6.FiniteSupportGluing`, `0.4.4.0.0.ProbabilisticGluing`, `1.1.0.0.125.OccurrenceChartGluing`, `1.1.0.0.157.SeatCoverGluing`, `1.1.0.0.171.TraceAndGluing`, `1.1.0.0.21.EvaluatorGluingDefect`, `0.8.5.1.0.SourceGluingCycleRepairNotes` |
| **Gauge** | `0.4.1.3.0.CoordinateWiseGauge` (weighted coordinate sum; PO/GS finite core), `0.4.1.6.0.SignedCoordinateGauge` (Int/Rat) | 10 `*Gauge*`: Discovery pair `0.4.1.11.3.GaugeCountermodels`, `0.4.1.11.4.MCompatibleGauge`; `0.4.1.11.0.MaximalGaugeEndpoint`, `0.4.1.11.1.GaugeIndependenceWitnesses`, `0.4.1.12.1.PlanarRotationGauge`, `1.1.0.0.116.MarkedGaugeTransport`, `1.1.0.0.149.RootGaugeNormalization`, `1.1.0.0.33.GaugeCostDistance`. Real/Mathlib gauge classification is **outside** Aleph: `Math/ProjectionObstruction/GaugeClassificationMathlib.lean`, bridges `AlephBridge.lean` / `AlephMathlibBridge.lean` |
| **Holonomy / covering / cocycle** | `0.4.1.13.2.CertifiedHolonomy` (Discovery; diagonal examples, triangle circulation), `0.4.1.13.0.CoveringDescent` (scalar diamonds, covering curvature), `0.4.1.13.1.HigherCellOnset` (cochain defects) | `1.1.0.0.6.CechToHolonomyBridge` (only Čech-named bridge; no `*Sheaf*` module), `0.4.0.0.0.CyclePeriod` (`Aleph.CyclePeriod`, `exact_iff_period_zero`; README: does not state an H¹ class), `0.4.1.13.8.ContextGraphBoundary`, `0.4.1.13.10.CochainBoundary`, homology trio `0.4.4.0.59/62/139` |
| Restriction / transport | `0.2.3.3.0.RestrictionTransport` (only `*Restriction*`; README bounded statement) | 16 `*Transport*` incl. `0.6.4.2.2.CarrierTransport` (Discovery/Cogops), `0.4.3.0.0.PresentationTransport`, `1.1.0.0.116.MarkedGaugeTransport` |
| Lift / completion / collapse | `0.4.1.10.1.ConditionalDensityLift`, `0.4.4.0.57.GlobalLift`, `0.4.4.0.16.Completion`, `0.4.4.0.69.IsoCollapse` (several not in aggregate) | `1.0.0.0.29.T2MarkedFreeLift`, `0.1.5.2.0.BalanceCompletion`, `1.1.0.0.203.AdditiveTensorCompletion`, `0.4.4.0.54.FreeAbelian`; lift/forget universal-property work is largely in the `1.0/1.1` numbered families, not a single owner |
| Operads / Woland | `Aleph/Woland/Operads.lean` + `Woland/Operads/{Colours,Subcolours,Planar,Polarized,WolandSwarm,AxiomAudit}` (lib `AlephWolandOperads`, **not** in aggregate imports) | `0.8.6.1.0.OperadicInterface` (Discovery/Pfp), `0.8.6.0.3.AuthorityFirewall`, `Woland/RetinueRun` (in aggregate) |
| LGGR | `1.1.0.0.201.LggrVIII` (429,590 B — largest top file), `1.1.0.0.202.WorldLGGRWitness`, `0.0.2.1.0.PrimitiveDifference` kernel | `1.1.0.0.9x–1.1.0.0.11x` LggrI family (quotients, kernel, metric, normal forms, signed balance) |

### Science-adjacent owners **inside** Aleph (name search over 798 stems)
Present but thin/scattered — Aleph is not where the science estate lives:
- Quantum-ish: `1.1.0.0.199.QuantumFork` (imports UnnamedStructure root +
  ShadowPhaseBlindDescent), `1.1.0.0.34.GaussianIntQuantumReadout`,
  `0.5.0.0.0.QubitReadout`, `1.1.0.0.165.SpinMeasurementComparison`,
  `1.1.0.0.164.SpinAreaReadings`, `0.4.1.8.1.IsingRingPurity`,
  `0.6.4.2.1.LpBell` + `0.6.4.2.3.Paper003Bell`, `0.3.5.0.0.Paper001Contextual`,
  `1.1.0.0.117.Measurement`, `0.5.1.0.0.TorusReadoutCost`,
  `1.1.0.0.145.ReggeRenormalizationGate`, `0.4.1.2.0.RelativeClocks`,
  `1.1.0.0.8.ClockComparison`, `0.4.2.7.0.SpectralSchatten`,
  `0.4.1.10.1.ConditionalDensityLift` (density = Xi/conditional-density paper
  port, not measure theory), `0.4.4.0.0.ProbabilisticGluing`.
- **Absent by name in Aleph top level (0 hits):** Physics, QM, Sheaf, Causal,
  Born, Dynamics, Thermo*, Entropy, Hamilton*, Lagrang*, Gravity, Gleason,
  Probability, Stochastic, Markov, Bayesian, Information, Cohomology,
  NoSignalling, Entangl*, MUB, Eigen*, Matrix, Equilibrium, Wave, Particle,
  Energy, Noether, Anomaly, Curvature, Connection. (Name absence ≠ concept
  absence inside bodies — unfetched — but there is no named owner to cite.)

### Science owners **outside** Aleph: `fm/lean/Sciences/`
`Sciences/` = `README.md` + `Physics/` only at this pin (README table lists
Biology/Chemistry/Economics/MachineLearning/Physics following
`code/rust/sciences/`, but only Physics exists in the Lean tree).
- `Sciences/Physics/Quantum/` — 91 files + 4 dirs (`FermionSign`, `Gauge`,
  `JordanQubit`, `Majorana`). This is the Born/QM/causal/dynamics home:
  Born family (`BornGaussian*` ×5, `BornHermitian*` ×2, `BornPairingBoundary`,
  `GleasonBornCompletion`, `PromptBornBoundaries`), Gleason
  (`GleasonRationalPlane`, `GleasonContinuum{Development,Shadow}`,
  `HilbertWalkGleason*` ×4), `FiniteQM`, `ComponentQuantum`,
  `AmplitudeBridge`, `NoSignallingCore`, `CausalPriceList`,
  `ContinuousTimeLocalityLimit`, `DiscreteDynamicsStone`, `DynamicsDichotomy`,
  `EntropyDefs`, `CptpChannelsStinespring`, `CHSHNormAdmission`,
  `ContextualityThresholds`, `CabelloVertexData`, `FiniteHilbertBoundary`,
  `HeisenbergRepresentationUniqueness`, `WeylCcrResidual`,
  `LatticeGaugeManybodyBenchmark`, `FiniteQcdColorWilsonLoops`,
  `FiniteQedElectroweakShadow`, `DerivationDagQMClosure`, `PrimToQmSelection`,
  `RefinementSubsystemTower`, `TowerTopologicalCompletion`, etc.
- `Sciences/Physics/Relativity/` — 16 files: `BoxReggeAction`,
  `BoxSubdivision`, `HappyMincut`, `ReggeWdwCore`, `FiniteQFTAndGravity`,
  `GravityProxyVsReggeSum`, `Gauge{BlackHoleRegularity,GravityMeasurement,
  GroupGravity,ConnectionMetric,CosmologyWorldline}*`, `PatchInterval`,
  `FieldEquationConstraintReplay`, `CosmologicalCouplingReplay`,
  `LossLedgerAssociativity`, `VarietyGraphLean`.
- Note the pin commit itself is the "006 sheaf/Born/causal crosswalk" — sheaf/
  Born/causal bridging claims were being *refuted/bounded* at this revision;
  no `*Sheaf*` owner exists in Aleph or Sciences/Physics listings fetched.

## 4. Import-boundary checker

Location: `fm/lean/Aleph/check_import_boundary.py` (3,593 B).
Rules, from source:
- **Seeds:** `fm/lean/Aleph.lean` + every tracked `.lean` under `fm/lean/Aleph/`
  **except** `Aleph/AlephExternal/` (so Education + Woland + Operads are seeds).
- **Forbidden import namespaces** (violation anywhere in the transitive local
  closure): `AlephExternal`, `Mathlib`, `Batteries`, `Aesop`, `Qq`,
  `ProofWidgets`, `Plausible`, `LeanSearchClient`, `ImportGraph`.
- Header imports parsed respecting nested block comments; `module`/`prelude`,
  `public|private|meta import`, `import all` handled.
- Resolution roots: `fm/lean/{AnomalonCosmos,Math,ProofChecks}` plus every
  `lean_lib` `srcDir` from `fm/lean/lakefile.toml` **and** repo-root
  `lakefile.toml`; quoted dotted stems resolved as single path components.
- Unresolved imports: `Init`/`Lean`/`Std` silently allowed; unresolved
  `Aleph.*` = violation ("missing …"); other unresolved namespaces are only
  *reported* ("unavailable imports outside the checked local graph"), not
  violations. Exit code = bool(violations). Prints
  "Checked N Aleph sources and M local dependencies."
- Fences: (a) it checks import *names/closure only* — not axioms, `sorry`,
  floats, or declaration ownership; (b) `fm/lean/AnomalonCosmos` is a hardcoded
  resolution root but that directory does not exist at this pin (harmless:
  intersected with tracked files); (c) because lakefile `srcDir`s include
  `Math`, `Sciences/Physics/Quantum`, atlas dirs etc., Aleph seeds may legally
  import local `Math.*`/Sciences modules — boundary is "no external packages",
  not "Aleph-only" (aggregate itself happens to import only `Aleph.*`);
  (d) not run here (no checkout) — pass/fail at this pin unverified by me.

## 5. Local staged material (stale vs this pin)

- `~/workspace/discovery_po/stage/fm/lean/Aleph/Discovery/*.lean`
  (2026-12-13) — pre-dissolution Discovery layout; **stale**: those modules are
  now the numbered owners in §2, forwarding dir removed upstream.
- `~/workspace/aleph_review_20261215/staged/fm/lean/Aleph/Discovery/`
  (`DiagonalFlip.lean`, `CodaPrimitiveAxiomatics.lean`, review md;
  2026-12-15) — staged against an older main (`d97c6593` era / PR #1418 under
  [`_ow/arlo/…`](https://github.com/dbccpage/omega_codex/tree/ac170518b585fd29e5b1bf38f7f1ce369fdd08aa/_ow/arlo/aleph-math-pullin-review-20261215)); its intended `Discovery/` home no longer exists upstream, so
  any landing needs a numbered address + crosswalk/README update.
- `~/workspace/lggr_aleph/` (2026-12-11) — LGGR mining/assembly, stale vs pin.
- `~/workspace/sciences_aleph/{raw,sources}` — sibling-slice Sciences fetch
  material already present; not used as evidence here (re-fetched at pin).

## 6. Fences

- Module-level only: no Aleph module bodies fetched; declaration ownership,
  axiom/sorry status, and buildability at `5eb6fab6` are **not** verified here.
  README itself flags some non-aggregate modules as non-elaborating.
- Duplicate stems exist (`ReportFibers` ×2 addresses, `Obstruction` at
  `0.0.0.0.3` and `1.1.2.0.0`, `PrimitiveCore` at `0.0.2.3.1`/`0.4.4.0.101`,
  `DiffInterface`, `Passage`, `Contact*` families) — always cite full
  five-integer address.
- Namespace ≠ path for the 29 Discovery owners and other absorbed families;
  grep by declaration namespace and by numbered stem, both.
- Science claims should cite `Sciences/Physics/{Quantum,Relativity}` owners,
  not Aleph, unless the specific Aleph module above is the finite core; the
  pin commit refutes/bounds sheaf/Born/causal bridges — check it before
  asserting any such bridge.
