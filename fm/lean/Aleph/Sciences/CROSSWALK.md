# Sciences → Aleph owner crosswalk (Slice D)

- Pin: `5eb6fab6adefea30ec142e2a336baf157911a226` both trees.
  Sciences: 166 Lean, Physics-only; 75 files import Mathlib directly.
  Aleph: flat numbered owners, Discovery dissolved into numbered owners,
  import boundary = no Mathlib/Batteries/etc. in transitive closure
  (`ALEPH_OWNERS.md`, `SCIENCES_INVENTORY.md`, `SCIENCES_CENSUS.json`).
- `AuthorityEffect: None`. Nothing pushed, nothing built, nothing deleted.
- **Relationship** and **verification status** are separate columns
  throughout. A name match is never treated as equivalence.

## Method (sampled, stated)

Census is huge (166 files, 3,442 theorems, 1,766 defs), so this is a
theme/declaration-cluster crosswalk, not a per-declaration one.

1. Full census + filename/namespace/theme clustering over all 166 files
   (keyword clusters counted below; declaration names from census appendix).
2. **Statement-compared** = actual Sciences statements read in source for:
   the 4 Aleph-importing files (all), and top duplicate candidates
   `AmplitudeBridge`, `ComponentQuantum`, `FiniteQM`,
   `RefinementSubsystemTower`, `NoSignallingCore`,
   `Gauge/GaugeChargePhaseDescent`, `Gauge/GaugeTorsorOriginObstruction`,
   `Gauge/GaugePhaseInformationLoss`,
   `Gauge/GaugeDeterminantInformationLoss`,
   `Gauge/GaugeAuthorForcingCore`, `FermionSign/FermionSignCore`,
   `Majorana/ReadoutObstructions`, `JordanQubit/QubitModel`,
   `Relativity/BoxReggeAction` (headers + leading statements).
3. **Name-only** = cluster assigned from filename/namespace/declaration
   names + Aleph owner descriptions in `ALEPH_OWNERS.md`. Aleph module
   bodies were not fetched in Slice B, so even "statement-compared" means
   *Sciences statement vs. Aleph owner description*, not vs. Aleph statement
   text. No row is `compiled`: no build was run in any slice.
4. Mathlib classification is import-level, recomputed from source and
   reconciled to census (75 = 27 + 39 + 9; see §7).

Relationship vocabulary: `duplicate` (same statement/carrier, one owner
should win), `extension` (Sciences specialises/applies an Aleph owner;
keep both, Sciences downstream), `namesake` (shared word, different
statement — do not merge), `no-owner-residue` (no Aleph owner; Sciences
is the owner), `Mathlib-bridge-only` (statement essentially needs Mathlib
types; belongs outside the Aleph boundary, §7).

Headline: **no Sciences↔Aleph duplicate is established.** Every apparent
match sampled is namesake or extension. The real duplicates are
*inside* Sciences (§6). Aleph's science-adjacent owners are thin
(`0.5.0.0.0.QubitReadout`, `1.1.0.0.199.QuantumFork`,
`0.6.4.2.1.LpBell`, `1.1.0.0.145.ReggeRenormalizationGate`, …) and
Aleph has no named Born/Gleason/dynamics/entropy/anomaly/curvature/
NoSignalling owner at all — most of Sciences is residue by design, not
by oversight.

## 1. The 4 files already importing Aleph (statement-compared, all)

| Sciences file | Aleph import | What the statements actually do | Relationship | Verification |
|---|---|---|---|---|
| `Quantum/WeightedFlipChannel` | `1.2.0.0.6.BinaryChannel` | Rational Hermitian carrier (via `RationalQubitCarrier`); `weighted_positive`, `weighted_trace`, `channel_diagonal`: diagonal states act as binary symmetric channel, proved by unfolding `BinaryChannel.output`/`BinaryChannel.law` | **extension** — genuine downstream consumer; the only one of the four that uses Aleph content in proofs | statement-compared |
| `Quantum/WilsonSpeciesCount` | `1.0.0.0.18.IntegralRefinementC3C6` | Wilson corner counting `wilsonSpeciesCount4D`, anticommutation fences; header explicitly: C₃→C₆ charge refinement "is not a stand-in for this lattice Dirac obstruction", with named non-equivalence fence theorems | **namesake/fence** — import exists to *refute* identification with `0.0.0.0.4.Refinement`-family refinement | statement-compared |
| `Quantum/QuantumReadouts` | `1.2.0.0.16.CoupledRelationalProjectors` | Re-exports `type_of%` of DerivationDagQMClosure theorems (`diamond_and_gate`, `observer_ranks` sparse-matrix rank fixtures by `decide +kernel`) | **extension (thin)** — custody/replay consumer; no Aleph statement restated | statement-compared |
| `FermionSign/FermionSignAll` | `1.0.0.0.7.GenesisFspBridge` | Aggregator: 24 imports (14 unresolved outside Sciences), one `packageStatus` string + `rfl` | **namesake** — import-graph glue only; no statement uses the Aleph module | statement-compared |

Consequence: the existing Sciences→Aleph edge is 1 real extension,
1 thin replay, 1 explicit non-equivalence fence, 1 aggregator. There is
no hidden large-scale duplication behind it.

## 2. Quantum (90 direct files)

Theme clusters by filename (overlaps allowed): Born/Gleason 17,
channel/readout 5, tower/continuum/completion 8, obstruction 2,
gauge-named 3, no-signalling/contextual/CHSH 3, phase/U1 3,
dynamics 2, braiding/anyon 2, entropy 1, causal 1, tensor 1,
refinement 1, qubit 1. No file named holonomy/gluing/fiber/adequacy.

| Cluster (representative files) | Aleph owner candidate | Relationship | Verification |
|---|---|---|---|
| Born/Gleason: `BornGaussian*` (5, incl. 8,595-line `BornGaussianTomographyReduction`), `BornHermitian*`, `Gleason*`, `HilbertWalkGleason*` (4), `PromptBornBoundaries` | none (no Born/Gleason owner in Aleph) | **no-owner-residue**; frame-function/no-colouring shape is obstruction-*like* vs `0.0.0.0.3.Obstruction` (`Factors`/`Cert`) but carriers are Gaussian-rational frames, not reports/demands | name-only (statements of frame obstruction sampled via census names: `parity_class_function_is_third`, `no_zero_one_frame_function`) |
| `AmplitudeBridge` (`holonomy_gauge_invariant`, `walk_holonomy_gauge_invariant`, `gauge_invariance_does_not_select_the_readout`, `exponentiation_obstruction`) | `0.4.1.13.2.CertifiedHolonomy`, gauge pair `0.4.1.11.3/11.4`, `0.4.1.3.0.CoordinateWiseGauge` | **namesake/extension-candidate**: phase-blind readouts + walk holonomy over denominator-aware `GaussRat`; Aleph holonomy is triangle circulation/diagonal examples, Aleph gauge is coordinate-weighted sums and M-compatible countermodels. Same words, different carriers | statement-compared (Sciences side) |
| `ComponentQuantum`, `FiniteQM` (1,874 lines, 80 abbrevs), `RationalQubitCarrier` | `0.5.0.0.0.QubitReadout`, `1.1.0.0.34.GaussianIntQuantumReadout`, `1.1.0.0.199.QuantumFork` | **extension/residue**: finite matrix/rational-qubit carriers are far larger than Aleph's thin readout owners; Sciences is de facto owner | statement-compared |
| `NoSignallingCore`, `CHSHNormAdmission`, `ContextualityThresholds`, `CabelloVertexData` | `0.6.4.2.1.LpBell`, `0.6.4.2.3.Paper003Bell`, `0.3.5.0.0.Paper001Contextual` | **extension-candidate**: integer-table no-signalling/PR-box (`coinTable_noSignalling_not_product`, CHSH 8 vs 6) vs Aleph Lp/paper Bell owners — plausibly same finite core at different generality, *not* shown equivalent | statement-compared (Sciences side) |
| `RefinementSubsystemTower` | `0.0.0.0.4.Refinement` | **namesake, refuted as duplicate**: statements are Nat divisibility (`dyadic_step_divides : 2^k ∣ 2^(k+1)`) + arrow-class inductives; no reports, no joint refinement, no least-distinguishing content | statement-compared |
| `DerivationDagQMClosure` (2,078 lines), `HilbertWalk*` thread files, `HW*Thread` | none named; nearest `0.2.3.1.2.ObservationalAdequacy`, `0.2.3.1.3.FiberDescent` by theme only | **no-owner-residue**; also 133 unresolved-import lines in Quantum direct (HWKernel ×12 etc.) — transitive owner unknown, fence before any move | name-only |
| Dynamics/continuum: `DiscreteDynamicsStone`, `DynamicsDichotomy`, `ContinuousTimeLocalityLimit`, `Continuum*`, `TowerTopologicalCompletion`, `GleasonContinuum*` | `0.0.0.0.7.CriterionRetention` (tower bridge), `0.4.4.0.16.Completion` | **namesake/residue**: continuum-limit and Stone-type content has no Aleph owner; do not identify with criterion retention | name-only |
| Channels: `CptpChannelsStinespring`, `WeightedFlipChannel` (§1), `QuantumReadouts` (§1) | `1.2.0.0.6.BinaryChannel`, `1.2.0.0.16.CoupledRelationalProjectors` | **extension** (WeightedFlipChannel proven; CPTP/Stinespring residue) | statement-compared / name-only |
| `EntropyDefs`, `CausalPriceList`, `TensorCommutingCorrelationFrontier`, `U1PhaseSynthesis`, `U1SelectorBoundary`, `HeisenbergRepresentationUniqueness`, `WeylCcrResidual`, `FiniteHilbertBoundary`, `OperationalAxiomSelection`, `PrimToQmSelection`, `World*` (4), `Prompt*` (6), TFQ-ledger files (§6) | none (no entropy/causal/dynamics/U1 owner; `0.4.1.2.0.RelativeClocks`/`1.1.0.0.8.ClockComparison` are clock owners, not these) | **no-owner-residue**; `Prompt*`/`World*` are boundary/fence inventories, keep as fences | name-only |
| `BooleanValuationVsSimplex`, `BuildabilitySetS`, `CarrierTests`, `FiniteOperationalClosureContract`, `IntervalMeasurementEvidence`, `L1ResidualSectorWeights`, `TerminalPriceList`, `HigherDimConductorBounds`, `EmbeddingRelativity`, `GroupParameter`, `FiniteGroupoidConvolutionAlgebra`, `QuaternionQ8*`, `RibbonCategoryCatalog`, `AnyonRibbonRacahGauge`, `Su3GribovDiamond`, `ColorTwinCoverage`, `ConfK5TorsionReadings`, `MesonColorChannels`, `DiquarkAntitripletChannel`, `FiniteQcd*`, `FiniteQed*`, `LatticeDiracDoubling`, `LatticeGaugeManybodyBenchmark`, `ChiralSuperconductorCore`, `ClassicalActionCounterexamples`, `FermionGinCore`, `QcSelfObstruction` | gauge pair / `0.4.1.13.0.CoveringDescent` / `0.4.1.13.3.Gluing` by word only (gauge, diamond, convolution, catalogue) | **namesake or residue**; none sampled shows report-fiber descent, covering curvature, or local-compatibility gluing statements. Gluing/fiber/adequacy have **zero** filename hits in all of Sciences | name-only |

## 3. FermionSign (19)

| Cluster | Aleph candidate | Relationship | Verification |
|---|---|---|---|
| Determinant-reality: `FermionSign{ImaginaryMuRealDet,Su2AdjointRealDet,QcdChemicalPotentialDet,WilsonDiracGamma5,HubbardProtected,ThetaTermComplexWeight,U1WilsonAction}` | none (no determinant/anomaly owner) | **no-owner-residue**, mostly Mathlib-bridge-only (§7: 8 substantive + 1 shim of 19) | name-only |
| `FermionSignCore` (`Setting` = irreflexive relation, `swap_invariant_blind : P D2 ↔ P D2_rev`) | `0.0.0.0.1.Relation` (`Irrefl`, `Witnessed`), `0.0.2.1.0.PrimitiveDifference` | **extension-candidate / near-duplicate at the root**: a second irreflexive-relation carrier + swap-blindness. Smallest, most Aleph-shaped file in Sciences; candidate to re-base on `0.0.0.0.1` — but equivalence of `Setting` with Aleph `Relation` is *not* shown | statement-compared |
| Anomaly/braiding: `FermionSignLattice{AnomalyInflow,WessZuminoSusy}`, `BfLinkedFluxBraiding`, `FoliatedFracton2Gauge`, `Meron{Character,ClusterInvolution}`, `KitaevSectorBlock`, `LaughlinRootAmbiguity`, `MajoranaCliffordParity`, `FermionSignOrbits` | `0.4.1.13.1.HigherCellOnset` (cochain defects), `0.4.1.13.10.CochainBoundary` by theme | **residue**; braiding/anomaly have no Aleph owner | name-only |
| `FermionSignAll` | `1.0.0.0.7.GenesisFspBridge` | namesake aggregator (§1) | statement-compared |

## 4. Gauge (25) — densest Mathlib, most namesake risk

24/25 gauge-named; 10 obstruction-named; 4 spectral; 23/25 import
Mathlib (142 lines). Aleph gauge owners are finite-coordinate
(`0.4.1.3.0`, `0.4.1.6.0`) + Discovery countermodels
(`0.4.1.11.3.GaugeCountermodels`, `0.4.1.11.4.MCompatibleGauge`);
real/Mathlib gauge classification already lives *outside* Aleph
(`Math/ProjectionObstruction/GaugeClassificationMathlib` + bridges).
Sciences Gauge is the same pattern at larger scale: manuscript-refutation
checks against Nielsen-style claims, in Mathlib types.

| Cluster | Aleph candidate | Relationship | Verification |
|---|---|---|---|
| `GaugeChargePhaseDescent` (`no_half_charge_descent`, `charge_descends_iff_integer` over Mathlib `Circle`) | `0.2.3.1.3.FiberDescent`, `0.4.1.13.0.CoveringDescent`, `0.2.3.1.0.QuotientDescent` | **namesake**: genuine descent statement, but quotient is ℝ→Circle, charge integrality; no report fibers, no covering curvature. Mathlib-bridge-only | statement-compared |
| `GaugeTorsorOriginObstruction` (`no_translation_invariant_origin` over Mathlib `AddTorsor`) | `0.0.0.0.3.Obstruction`, `0.4.1.13.4.FiniteObstruction` | **namesake**: no `Factors`/`Cert`, no integer primal/dual certificate; a torsor fact Mathlib nearly proves itself. Mathlib-bridge-only | statement-compared |
| `GaugePhaseInformationLoss`, `GaugeDeterminantInformationLoss` (outer-product phase invariance; `det` not injective on SU(2)) | `0.2.3.1.3.FiberDescent` / `0.2.1.3.1.FiberWidth` (information loss ≈ fiber size, by theme) | **namesake/extension-candidate**: loss is exhibited by explicit collision (`-I ≠ 1`, same det), not by fiber-width counting | statement-compared |
| `GaugeAuthorForcingCore` (core-only; `HolonomySetup`, `trivial_holonomy_admits_all`, `MiniRing`) | `0.4.1.13.2.CertifiedHolonomy` | **namesake**: abstract Charge/Phase/Loop setup with admissibility predicate; no circulation, no triangle, no certificate. One of only 2 Gauge files with no Mathlib | statement-compared |
| Spectral/determinant: `GaugeSpectral{DeterminantObstruction,FoundationChecks,ReductionObstructions}`, `GaugeTorusSpectralChecks`, `GaugeTorsionQuadraticObstruction` | `0.4.2.7.0.SpectralSchatten` | **namesake/residue** | name-only |
| Obstruction checks: `Gauge{DarkSector,FiveSphere,FlavorPhase,NeutrinoMode,RegularizationAnomaly,RenormalizationPrediction}*Obstructions` | `0.0.0.0.3.Obstruction` by word | **namesake** (presumed; pattern of sampled siblings) + Mathlib-bridge-only | name-only |
| Foundation/action/prequantization/Bayes/calibration/introduction checks (9 `*Checks`), `GaugeRightActionEquivariance`, `RaveraDfmFiniteToContinuum` (core-only) | gauge pair `0.4.1.11.3/11.4` | **residue**; `RaveraDfmFiniteToContinuum` is finite→continuum, keep with Sciences | name-only |

## 5. JordanQubit (7), Majorana (9), Relativity (16)

| Subdir / cluster | Aleph candidate | Relationship | Verification |
|---|---|---|---|
| JordanQubit: `QubitModel` (Bloch ball, `axisEffect`, `frame_bound : m ≤ 2`), `Catalogue{Geometry,Applications}`, `SupportedJordanCatalogue`, `ConcreteJordanProducts`, `JordanConeSquares`, `ClassicalModel` | `0.5.0.0.0.QubitReadout` | **residue/extension**: real affine/convex geometry (3 substantive-Mathlib files; `QubitModel` itself imports only internal `CatalogueGeometry` but opens Mathlib-typed `Space 3`/`inner` transitively — fence). No Jordan owner in Aleph | statement-compared (`QubitModel`) |
| Majorana: `Core`, `GinAndKitaev`, `ExactWitnesses`, `QcLimitsSchedules`, `TorusDistance`, `EvaluatorControls`, `TetronHomology` | `0.5.1.0.0.TorusReadoutCost` (torus word only) | **no-owner-residue**; lightest Mathlib (2/9, tactic-only) — most portable subdir | name-only |
| Majorana: `ReadoutObstructions` (GF(2) torus cochain `d1∘d0=0`, 32 closed/8 coboundaries/4 classes, DETECTOR_INADEQUATE, Pfaffian parity), `ReadoutControls` | `0.4.1.13.10.CochainBoundary`, homology trio `0.4.4.0.59/62/139`, `0.2.3.1.2.ObservationalAdequacy` (detector inadequacy ≈ adequacy failure, by theme) | **extension-candidate**: finite cochain + adequacy-shaped statements in core-only Lean; closest Majorana→Aleph bridge, equivalence not shown | statement-compared |
| Relativity: `BoxReggeAction`, `BoxSubdivision`, `ReggeWdwCore`, `GravityProxyVsReggeSum`, `HappyMincut`, `VarietyGraphLean`, `PatchInterval` (5 lines, empty) | `1.1.0.0.145.ReggeRenormalizationGate`, `0.4.1.13.2.CertifiedHolonomy` (deficit-as-holonomy cited in header, DER-11301) | **extension/residue**: exact integer variational Regge (`stationary_iff`, `per_zone_weaker`); Aleph gate is thin. `PatchInterval` is an empty shell | statement-compared (`BoxReggeAction`) |
| Relativity: `FiniteQFTAndGravity` (638 lines, core-only), `LossLedgerAssociativity`, `CosmologicalCouplingReplay`, `FieldEquationConstraintReplay` | none | **residue** | name-only |
| Relativity gauge: `Gauge{BlackHoleRegularity,ConnectionMetricChoices,CosmologyWorldline,GravityMeasurement,GroupGravity}*` | gauge pair by word | **namesake** + Mathlib-bridge-only (incl. 1 full-`Mathlib` import) | name-only |

## 6. Duplicate clusters (the real ones are intra-Sciences)

Counted in source, statement-shape sampled; none is an Aleph duplicate.

| Cluster | Count | Evidence | Disposition |
|---|---:|---|---|
| `GaussRat` structure redefined | 6 files | AmplitudeBridge (denominator-aware), BornGaussianTomographyReduction, FoliatedFracton2Gauge, FiniteQM, FiniteQedElectroweakShadow, RaveraDfmFiniteToContinuum; `normSq` in 4 | intra-Sciences duplicate candidate — one carrier owner inside Sciences before any Aleph move; variants may differ (denominator field), so **not** proven identical |
| `GaussInt` structure | 5 files | DiscreteDynamicsStone, FiniteGroupoidConvolutionAlgebra, LatticeDiracDoubling, QuaternionQ8GaugeShadow, WilsonSpeciesCount | same |
| `Mat2*` 2×2 matrix structures | 14 files | incl. ComponentQuantum `M2`, ContinuumLiftBoundary, DerivationDagQMClosure, WeylCcrResidual, Su3GribovDiamond… | same; largest carrier-duplication cluster |
| `QPhi` (golden-ratio ring) | 2 files | AnyonRibbonRacahGauge, RibbonCategoryCatalog | same |
| TFQ scope-ledger pattern (`*ScopeLedger` + ~10 theorems + fence theorems) | 19–20 files | AnyonRibbonRacahGauge, BooleanValuationVsSimplex, ColorTwinCoverage, RibbonCategoryCatalog, WilsonSpeciesCount… | template duplication, not statement duplication; ledger shape could be one owner, contents differ per file |
| `int_ring` macro | ≥2 files | AmplitudeBridge, ComponentQuantum (near-identical) | trivial duplicate |
| Irreflexive-relation root | 1 Sciences vs Aleph | FermionSignCore `Setting` vs `0.0.0.0.1.Relation` | only cross-tree near-duplicate candidate; statement-compared, equivalence unshown |
| Obstruction/descent/gauge/holonomy words | 16 / 1 / 33 / 0 filename hits | §2–§5 sampled | namesake, **not** duplicate |

## 7. Mathlib: bridge-external vs fence

Recomputed from imports, reconciled to census 75/166:

| Class | Files | By subdir | Rule |
|---|---:|---|---|
| No direct Mathlib | 91 | Quantum 62, FermionSign 9, Gauge 2, JordanQubit 4, Majorana 7, Relativity 7 | Aleph-eligible *only after* transitive check: 29 files import 77 unresolved bare modules (151 lines), so direct-import absence does not certify Mathlib-freedom |
| Tactic/`Rat.Defs`-only (`Mathlib.Tactic.*`, `Mathlib.Data.Rat.Defs`) | 27 | Quantum 21, Relativity 3, Majorana 2, FermionSign 1 | **fence**: statements are (presumably) core-shaped; port by replacing `ring`/`linarith`/`norm_num` (×47/40/50) or keep fenced outside Aleph aggregate until ported. Not bridge material — no Mathlib types to bridge |
| Substantive Mathlib types in statements (Analysis/Topology/LinearAlgebra/Probability/Lie/…) | 39 | Gauge 16, FermionSign 8, Quantum 7, Relativity 5, JordanQubit 3 | **bridge-external** (AlephExternal pattern): live outside the boundary checker seeds, may import Aleph finite core + Mathlib, never imported by Aleph. Precedent: `AlephExternal/` (99 files, forbidden namespace) and `Math/ProjectionObstruction/GaugeClassificationMathlib` + `AlephMathlibBridge` |
| Full `Mathlib` or `Mathlib.Basic.*` shim | 9 | Gauge 7, FermionSign 1, Relativity 1 | **fence-unresolved**: `Mathlib.Basic.Real.Basic`/`Complex.Basic` are not standard Mathlib paths (local shim, owner unfetched); full-`Mathlib` files (`GaugeRegularizationAnomalyObstructions`, `GaugeBlackHoleRegularityObstructions`) cannot be classified until shim/full import is resolved. Do not bridge on assumption |

Bridge-external 39, fence 36 (27 tactic-only + 9 unresolved), no-direct
91 with transitive fence on the unresolved-import subset. Note the
parent package declares zero `require`s, so as pinned the 75
Mathlib files do not build under `fm/lean` at all — bridge/fence is
also a build-graph repair, not only a taxonomy.

## 8. Residue themes (no Aleph owner, Sciences keeps)

Born/Gleason frame theory; fermion-sign determinant reality + anomaly
inflow; gauge spectral/anomaly/regularization checks; Jordan-algebra
qubit catalogue; Majorana/Kitaev/tetron readout + homology; Regge/
gravity variational core; no-signalling/CHSH/contextuality tables;
CPTP/Stinespring; entropy/causal/tensor frontiers; U1 phase synthesis;
continuum-limit/tower completions; TFQ scope-ledger fences. Aleph
owners that Sciences genuinely extends: `1.2.0.0.6.BinaryChannel`
(proven), plausibly `0.0.0.0.1.Relation` (FermionSignCore),
`0.4.1.13.10.CochainBoundary`/adequacy (Majorana readout),
`0.6.4.2.1.LpBell` (NoSignallingCore), `1.1.0.0.145.ReggeRenormalizationGate`
(BoxReggeAction) — each needs Aleph-body statement comparison before
any merge claim. `0.0.0.0.3.Obstruction`, `0.0.0.0.4.Refinement`,
`0.2.3.1.3.FiberDescent`, `0.2.3.1.2.ObservationalAdequacy`,
`0.4.1.13.0.CoveringDescent`, `0.4.1.13.3.Gluing`, gauge pair,
`0.4.1.13.2.CertifiedHolonomy`: **no Sciences duplicate or proven
extension found**; all sampled contacts are namesake/fence.
