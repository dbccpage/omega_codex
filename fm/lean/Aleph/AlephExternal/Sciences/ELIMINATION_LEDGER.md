# Eliminating `fm/lean/Sciences` — ledger

Pin main `abc966fa44fc3cbb13e1eb610407f4512f3e7779`. AuthorityEffect: None.
Jeremy: no shims; AlephExternal gets most files. Nothing pushed by this staging.

## Census (168 files, accounted exactly once)

| route | count |
|---|---:|
| forwarding shim, already annexed `Aleph/Sciences` (PR #1428) → delete, no copy staged | 58 |
| residue `.lean` → `Aleph/AlephExternal/Sciences/…` (staged here) | 108 |
| README → `Aleph/AlephExternal/Sciences/…` (staged here) | 2 |
| Aleph core-only as written | 0 |
| Math as written | 0 |
| **total** | **168** |

Residue subroutes: aleph-external-full-or-basic-shim-fence 9, aleph-external-substantive-mathlib 39, aleph-external-tactic-only-fence 27, aleph-external-transitive-taint-only 11, aleph-external-unresolved-bare-imports 22, documentation-relocate 2.
The annex already took the entire as-written core-only closure; every residue
file is Mathlib-direct (75), unresolved-bare-importing, or transitively tainted.
Secondary port candidates (24 tactic-only closure-clean) stay in AlephExternal
until ported and compiled core-only; see routing census in staging workpapers.

Staged bodies are verbatim from pin (110/110 byte-identical to local copies
verified against listing blob SHAs; 58 shims are the only diffs) except:
provenance banner after the import block, and 59 import rewrites
(45 residue→`AlephExternal.Sciences.…`, 14 annex→`Aleph.Sciences.…`).
Mathlib imports unchanged. 77 unresolved bare modules (151 import
lines) left as-is and fenced below — they resolved nowhere in Sciences/Aleph
before the move either.

Relativity overlap: 9 residue Relativity files are also in the separately
running Relativity absorption staging (4 tactic-only files staged there into
`Aleph/Sciences/Relativity/`). Do not land both copies; parent reconciles.
This staging routes all 9 to AlephExternal per Jeremy's AlephExternal direction.

## Importers outside the folder

Observed (search, pin): no Lean `import Sciences…` anywhere; Sciences modules
were imported bare. Bare-name consumers and full path-reference list are
429-fenced (pagination unseen: 25/55, 251/281, 66/96) — re-run path-scoped
searches after cooldown before deletion. Known non-Lean references needing
path updates: `fm/code/check_effect_tomography_sources.py`
(`SCIENCE = Path("fm/lean/Sciences/Physics/Quantum")`),
`code/rust/sciences/…/gleason_checks/shadow.rs` (receipt path/hash),
Majorana paper READMEs/DAG docs, `dag/derivations/tfqm/…` note.
Bodies unfetched (429), so these edits are ledgered, not staged.

## Unresolved bare modules (77)

`BilinearProduct`, `BoostComposition`, `BornEffectValuation`, `BornGaussRat`, `BornGaussianFiniteModel`, `BornHermitianPsdDecomposition`, `BornLinearExtension`, `BornRedundancy`, `BqnfSignPacket`, `CausalOrder`, `ChiralAnomalyInflow`, `ClassicalActionWave`, `Cobordism5dAnomaly`, `CollapseDilations`, `CommutingObservables`, `Complexification`, `ContextualityObstruction`, `ContinuousDynamicsFork`, `DilationCount`, `EntropyDichotomy`, `ExactRat`, `FibonacciAnyonBraiding`, `FinitePresentedCarrier`, `FiniteStateEffectReadout`, `FqhLaughlinBraiding`, `FrameAdditivity`, `FreeLinearization`, `FrustratedSpectrumObstruction`, `GleasonGaussianBridge`, `HWKernel`, `HaltingQuotient`, `Higher2GroupBraiding`, `HilbertWalkChannel`, `HilbertWalkDensity`, `HilbertWalkEnvelope`, `HilbertWalkGleasonFin`, `HilbertWalkHadamard`, `HilbertWalkInterface`, `HilbertWalkPhaseBlindPresentation`, `HilbertWalkRationals`, `HilbertWalkSameContract`, `HilbertWalkScale`, `InnerProductAdmission`, `InstantonDyonGas`, `InterferenceNonDescent`, `IrreversibleFork`, `IsingMajoranaBraiding`, `LorentzBoost`, `MatrixFiniteRecovery`, `NoSignalling`, `NonAbelianBfBraiding`, `NonAbelianGaugeSigns`, `NormalFormLaws`, `OperatorAlgebraShadow`, `PermutationUnitary`, `PhaseFiber`, `ProbabilitySimplex`, `QcConcatenation`, `QcEntropySink`, `QcRepairQueue`, `QuantumCorrelation`, `ReconstructionArithmetic`, `ReconstructionGeometry`, `ReggePachnerWdw`, `ReportDynamics`, `ReversibilityGate`, `RotationGroups`, `ShadowBoundary`, `TensorCompositionBoundary`, `U1CauchyCircleCompletion`, `U1CayleyProjectiveCircle`, `U1ChebyshevCauchyBridge`, `U1CyclotomicTorsionTower`, `U1PowerMapInjectivity`, `U1PythagoreanObstruction`, `U1QuadraticTowerAndCayleyStone`, `WorldFiniteReconstruction`

## Per-file map

| from | to | subroute | import edits | unresolved |
|---|---|---|---:|---:|
| `fm/lean/Sciences/Physics/Quantum/AnyonRibbonRacahGauge.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/AnyonRibbonRacahGauge.lean` | aleph-external-tactic-only-fence | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/BooleanValuationVsSimplex.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/BooleanValuationVsSimplex.lean` | aleph-external-tactic-only-fence | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/BornGaussianFrameRays.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/BornGaussianFrameRays.lean` | aleph-external-transitive-taint-only | 1 | 0 |
| `fm/lean/Sciences/Physics/Quantum/BornGaussianParallelogramRigidity.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/BornGaussianParallelogramRigidity.lean` | aleph-external-transitive-taint-only | 1 | 0 |
| `fm/lean/Sciences/Physics/Quantum/BornGaussianRationalFrameObstruction.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/BornGaussianRationalFrameObstruction.lean` | aleph-external-tactic-only-fence | 0 | 1 |
| `fm/lean/Sciences/Physics/Quantum/BornGaussianRationalNoColouring.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/BornGaussianRationalNoColouring.lean` | aleph-external-transitive-taint-only | 1 | 0 |
| `fm/lean/Sciences/Physics/Quantum/BornGaussianTomographyReduction.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/BornGaussianTomographyReduction.lean` | aleph-external-tactic-only-fence | 1 | 0 |
| `fm/lean/Sciences/Physics/Quantum/BornHermitianCarrier.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/BornHermitianCarrier.lean` | aleph-external-substantive-mathlib | 0 | 2 |
| `fm/lean/Sciences/Physics/Quantum/BornHermitianTraceRepresentation.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/BornHermitianTraceRepresentation.lean` | aleph-external-unresolved-bare-imports | 1 | 2 |
| `fm/lean/Sciences/Physics/Quantum/BornPairingBoundary.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/BornPairingBoundary.lean` | aleph-external-unresolved-bare-imports | 0 | 2 |
| `fm/lean/Sciences/Physics/Quantum/CHSHNormAdmission.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/CHSHNormAdmission.lean` | aleph-external-substantive-mathlib | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/CarrierTests.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/CarrierTests.lean` | aleph-external-unresolved-bare-imports | 0 | 2 |
| `fm/lean/Sciences/Physics/Quantum/CausalPriceList.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/CausalPriceList.lean` | aleph-external-unresolved-bare-imports | 1 | 8 |
| `fm/lean/Sciences/Physics/Quantum/ClassicalActionCounterexamples.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/ClassicalActionCounterexamples.lean` | aleph-external-unresolved-bare-imports | 0 | 1 |
| `fm/lean/Sciences/Physics/Quantum/ColorTwinCoverage.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/ColorTwinCoverage.lean` | aleph-external-tactic-only-fence | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/ConfK5TorsionReadings.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/ConfK5TorsionReadings.lean` | aleph-external-tactic-only-fence | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/ContinuumDerivationSpine.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/ContinuumDerivationSpine.lean` | aleph-external-transitive-taint-only | 1 | 0 |
| `fm/lean/Sciences/Physics/Quantum/ContinuumVolumeInterfaceInventory.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/ContinuumVolumeInterfaceInventory.lean` | aleph-external-tactic-only-fence | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/DiquarkAntitripletChannel.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/DiquarkAntitripletChannel.lean` | aleph-external-substantive-mathlib | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/FermionSign/FermionSignAll.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/FermionSign/FermionSignAll.lean` | aleph-external-unresolved-bare-imports | 9 | 14 |
| `fm/lean/Sciences/Physics/Quantum/FermionSign/FermionSignHubbardProtected.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/FermionSign/FermionSignHubbardProtected.lean` | aleph-external-substantive-mathlib | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/FermionSign/FermionSignImaginaryMuRealDet.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/FermionSign/FermionSignImaginaryMuRealDet.lean` | aleph-external-substantive-mathlib | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/FermionSign/FermionSignLatticeAnomalyInflow.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/FermionSign/FermionSignLatticeAnomalyInflow.lean` | aleph-external-substantive-mathlib | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/FermionSign/FermionSignLatticeWessZuminoSusy.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/FermionSign/FermionSignLatticeWessZuminoSusy.lean` | aleph-external-substantive-mathlib | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/FermionSign/FermionSignQcdChemicalPotentialDet.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/FermionSign/FermionSignQcdChemicalPotentialDet.lean` | aleph-external-substantive-mathlib | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/FermionSign/FermionSignSu2AdjointRealDet.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/FermionSign/FermionSignSu2AdjointRealDet.lean` | aleph-external-substantive-mathlib | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/FermionSign/FermionSignU1WilsonAction.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/FermionSign/FermionSignU1WilsonAction.lean` | aleph-external-substantive-mathlib | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/FermionSign/FermionSignWilsonDiracGamma5.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/FermionSign/FermionSignWilsonDiracGamma5.lean` | aleph-external-full-or-basic-shim-fence | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/FermionSign/FoliatedFracton2Gauge.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/FermionSign/FoliatedFracton2Gauge.lean` | aleph-external-tactic-only-fence | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/FermionSign/MajoranaCliffordParity.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/FermionSign/MajoranaCliffordParity.lean` | aleph-external-substantive-mathlib | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/FiniteGroupoidConvolutionAlgebra.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/FiniteGroupoidConvolutionAlgebra.lean` | aleph-external-tactic-only-fence | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/FiniteHilbertBoundary.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/FiniteHilbertBoundary.lean` | aleph-external-unresolved-bare-imports | 2 | 11 |
| `fm/lean/Sciences/Physics/Quantum/FiniteQcdColorWilsonLoops.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/FiniteQcdColorWilsonLoops.lean` | aleph-external-tactic-only-fence | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/FiniteQedElectroweakShadow.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/FiniteQedElectroweakShadow.lean` | aleph-external-tactic-only-fence | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/Gauge/GaugeActionFoundationChecks.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/Gauge/GaugeActionFoundationChecks.lean` | aleph-external-substantive-mathlib | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/Gauge/GaugeActionInteractionChecks.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/Gauge/GaugeActionInteractionChecks.lean` | aleph-external-full-or-basic-shim-fence | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/Gauge/GaugeCalibrationAppendixChecks.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/Gauge/GaugeCalibrationAppendixChecks.lean` | aleph-external-substantive-mathlib | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/Gauge/GaugeChargePhaseDescent.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/Gauge/GaugeChargePhaseDescent.lean` | aleph-external-substantive-mathlib | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/Gauge/GaugeDarkSectorObstructions.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/Gauge/GaugeDarkSectorObstructions.lean` | aleph-external-substantive-mathlib | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/Gauge/GaugeDeterminantInformationLoss.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/Gauge/GaugeDeterminantInformationLoss.lean` | aleph-external-substantive-mathlib | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/Gauge/GaugeFiveSphereObstructions.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/Gauge/GaugeFiveSphereObstructions.lean` | aleph-external-substantive-mathlib | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/Gauge/GaugeFlavorPhaseObstructions.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/Gauge/GaugeFlavorPhaseObstructions.lean` | aleph-external-substantive-mathlib | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/Gauge/GaugeFormalBayesChecks.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/Gauge/GaugeFormalBayesChecks.lean` | aleph-external-substantive-mathlib | 1 | 0 |
| `fm/lean/Sciences/Physics/Quantum/Gauge/GaugeFoundationChecks.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/Gauge/GaugeFoundationChecks.lean` | aleph-external-substantive-mathlib | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/Gauge/GaugeIntroductionChecks.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/Gauge/GaugeIntroductionChecks.lean` | aleph-external-full-or-basic-shim-fence | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/Gauge/GaugeNeutrinoModeObstructions.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/Gauge/GaugeNeutrinoModeObstructions.lean` | aleph-external-substantive-mathlib | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/Gauge/GaugePhaseInformationLoss.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/Gauge/GaugePhaseInformationLoss.lean` | aleph-external-substantive-mathlib | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/Gauge/GaugePrequantizationChecks.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/Gauge/GaugePrequantizationChecks.lean` | aleph-external-full-or-basic-shim-fence | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/Gauge/GaugeRegularizationAnomalyObstructions.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/Gauge/GaugeRegularizationAnomalyObstructions.lean` | aleph-external-full-or-basic-shim-fence | 1 | 0 |
| `fm/lean/Sciences/Physics/Quantum/Gauge/GaugeRenormalizationPredictionObstructions.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/Gauge/GaugeRenormalizationPredictionObstructions.lean` | aleph-external-substantive-mathlib | 1 | 0 |
| `fm/lean/Sciences/Physics/Quantum/Gauge/GaugeRightActionEquivariance.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/Gauge/GaugeRightActionEquivariance.lean` | aleph-external-full-or-basic-shim-fence | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/Gauge/GaugeSpectralDeterminantObstruction.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/Gauge/GaugeSpectralDeterminantObstruction.lean` | aleph-external-substantive-mathlib | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/Gauge/GaugeSpectralFoundationChecks.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/Gauge/GaugeSpectralFoundationChecks.lean` | aleph-external-substantive-mathlib | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/Gauge/GaugeSpectralReductionObstructions.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/Gauge/GaugeSpectralReductionObstructions.lean` | aleph-external-full-or-basic-shim-fence | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/Gauge/GaugeTorsionQuadraticObstruction.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/Gauge/GaugeTorsionQuadraticObstruction.lean` | aleph-external-full-or-basic-shim-fence | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/Gauge/GaugeTorsorOriginObstruction.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/Gauge/GaugeTorsorOriginObstruction.lean` | aleph-external-substantive-mathlib | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/Gauge/GaugeTorusSpectralChecks.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/Gauge/GaugeTorusSpectralChecks.lean` | aleph-external-substantive-mathlib | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/GleasonBornCompletion.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/GleasonBornCompletion.lean` | aleph-external-substantive-mathlib | 0 | 1 |
| `fm/lean/Sciences/Physics/Quantum/GleasonContinuumDevelopment.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/GleasonContinuumDevelopment.lean` | aleph-external-transitive-taint-only | 1 | 0 |
| `fm/lean/Sciences/Physics/Quantum/GleasonContinuumShadow.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/GleasonContinuumShadow.lean` | aleph-external-unresolved-bare-imports | 0 | 1 |
| `fm/lean/Sciences/Physics/Quantum/HWCarrierThread.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/HWCarrierThread.lean` | aleph-external-unresolved-bare-imports | 0 | 8 |
| `fm/lean/Sciences/Physics/Quantum/HWFullThread.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/HWFullThread.lean` | aleph-external-unresolved-bare-imports | 3 | 14 |
| `fm/lean/Sciences/Physics/Quantum/HWThread.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/HWThread.lean` | aleph-external-unresolved-bare-imports | 0 | 6 |
| `fm/lean/Sciences/Physics/Quantum/HilbertWalkAll.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/HilbertWalkAll.lean` | aleph-external-unresolved-bare-imports | 11 | 30 |
| `fm/lean/Sciences/Physics/Quantum/HilbertWalkCircle.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/HilbertWalkCircle.lean` | aleph-external-unresolved-bare-imports | 1 | 2 |
| `fm/lean/Sciences/Physics/Quantum/HilbertWalkGleason.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/HilbertWalkGleason.lean` | aleph-external-unresolved-bare-imports | 1 | 4 |
| `fm/lean/Sciences/Physics/Quantum/HilbertWalkGleasonExtras.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/HilbertWalkGleasonExtras.lean` | aleph-external-unresolved-bare-imports | 2 | 10 |
| `fm/lean/Sciences/Physics/Quantum/HilbertWalkGleasonExtrasDropOne.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/HilbertWalkGleasonExtrasDropOne.lean` | aleph-external-unresolved-bare-imports | 1 | 3 |
| `fm/lean/Sciences/Physics/Quantum/HilbertWalkGleasonFinish.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/HilbertWalkGleasonFinish.lean` | aleph-external-unresolved-bare-imports | 5 | 9 |
| `fm/lean/Sciences/Physics/Quantum/IntervalMeasurementEvidence.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/IntervalMeasurementEvidence.lean` | aleph-external-tactic-only-fence | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/JordanQubit/CatalogueApplications.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/JordanQubit/CatalogueApplications.lean` | aleph-external-transitive-taint-only | 2 | 0 |
| `fm/lean/Sciences/Physics/Quantum/JordanQubit/CatalogueGeometry.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/JordanQubit/CatalogueGeometry.lean` | aleph-external-substantive-mathlib | 0 | 1 |
| `fm/lean/Sciences/Physics/Quantum/JordanQubit/ClassicalModel.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/JordanQubit/ClassicalModel.lean` | aleph-external-substantive-mathlib | 1 | 0 |
| `fm/lean/Sciences/Physics/Quantum/JordanQubit/ConcreteJordanProducts.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/JordanQubit/ConcreteJordanProducts.lean` | aleph-external-substantive-mathlib | 0 | 1 |
| `fm/lean/Sciences/Physics/Quantum/JordanQubit/JordanConeSquares.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/JordanQubit/JordanConeSquares.lean` | aleph-external-transitive-taint-only | 1 | 0 |
| `fm/lean/Sciences/Physics/Quantum/JordanQubit/QubitModel.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/JordanQubit/QubitModel.lean` | aleph-external-transitive-taint-only | 1 | 0 |
| `fm/lean/Sciences/Physics/Quantum/JordanQubit/SupportedJordanCatalogue.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/JordanQubit/SupportedJordanCatalogue.lean` | aleph-external-transitive-taint-only | 3 | 0 |
| `fm/lean/Sciences/Physics/Quantum/LatticeDiracDoubling.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/LatticeDiracDoubling.lean` | aleph-external-tactic-only-fence | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/Majorana/EvaluatorControls.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/Majorana/EvaluatorControls.lean` | aleph-external-tactic-only-fence | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/Majorana/TetronHomology.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/Majorana/TetronHomology.lean` | aleph-external-tactic-only-fence | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/MesonColorChannels.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/MesonColorChannels.lean` | aleph-external-tactic-only-fence | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/PromptBornBoundaries.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/PromptBornBoundaries.lean` | aleph-external-substantive-mathlib | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/PromptBoundaries.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/PromptBoundaries.lean` | aleph-external-substantive-mathlib | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/PromptDeclaredInterface.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/PromptDeclaredInterface.lean` | aleph-external-tactic-only-fence | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/PromptL1Imports.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/PromptL1Imports.lean` | aleph-external-tactic-only-fence | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/PromptPhaseScope.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/PromptPhaseScope.lean` | aleph-external-tactic-only-fence | 1 | 2 |
| `fm/lean/Sciences/Physics/Quantum/PromptResources.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/PromptResources.lean` | aleph-external-substantive-mathlib | 1 | 0 |
| `fm/lean/Sciences/Physics/Quantum/QcSelfObstruction.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/QcSelfObstruction.lean` | aleph-external-unresolved-bare-imports | 0 | 3 |
| `fm/lean/Sciences/Physics/Quantum/QuaternionQ8GaugeShadow.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/QuaternionQ8GaugeShadow.lean` | aleph-external-tactic-only-fence | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/QuaternionQ8InSU2.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/QuaternionQ8InSU2.lean` | aleph-external-tactic-only-fence | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/README.md` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/README.md` | documentation-relocate | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/RationalQubitCarrier.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/RationalQubitCarrier.lean` | aleph-external-unresolved-bare-imports | 0 | 1 |
| `fm/lean/Sciences/Physics/Quantum/RibbonCategoryCatalog.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/RibbonCategoryCatalog.lean` | aleph-external-tactic-only-fence | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/Su3GribovDiamond.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/Su3GribovDiamond.lean` | aleph-external-tactic-only-fence | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/U1PhaseSynthesis.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/U1PhaseSynthesis.lean` | aleph-external-unresolved-bare-imports | 0 | 7 |
| `fm/lean/Sciences/Physics/Quantum/U1SelectorBoundary.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/U1SelectorBoundary.lean` | aleph-external-unresolved-bare-imports | 0 | 2 |
| `fm/lean/Sciences/Physics/Quantum/WeightedFlipChannel.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/WeightedFlipChannel.lean` | aleph-external-transitive-taint-only | 1 | 0 |
| `fm/lean/Sciences/Physics/Quantum/WilsonSpeciesCount.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/WilsonSpeciesCount.lean` | aleph-external-tactic-only-fence | 0 | 0 |
| `fm/lean/Sciences/Physics/Quantum/WorldReconstructionRetraction.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/WorldReconstructionRetraction.lean` | aleph-external-unresolved-bare-imports | 0 | 1 |
| `fm/lean/Sciences/Physics/Quantum/WorldWGOCSealedRefusal.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Quantum/WorldWGOCSealedRefusal.lean` | aleph-external-transitive-taint-only | 1 | 0 |
| `fm/lean/Sciences/Physics/Relativity/CosmologicalCouplingReplay.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Relativity/CosmologicalCouplingReplay.lean` | aleph-external-tactic-only-fence | 0 | 0 |
| `fm/lean/Sciences/Physics/Relativity/FieldEquationConstraintReplay.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Relativity/FieldEquationConstraintReplay.lean` | aleph-external-tactic-only-fence | 0 | 0 |
| `fm/lean/Sciences/Physics/Relativity/GaugeBlackHoleRegularityObstructions.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Relativity/GaugeBlackHoleRegularityObstructions.lean` | aleph-external-full-or-basic-shim-fence | 0 | 2 |
| `fm/lean/Sciences/Physics/Relativity/GaugeConnectionMetricChoices.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Relativity/GaugeConnectionMetricChoices.lean` | aleph-external-substantive-mathlib | 0 | 0 |
| `fm/lean/Sciences/Physics/Relativity/GaugeCosmologyWorldlineObstructions.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Relativity/GaugeCosmologyWorldlineObstructions.lean` | aleph-external-substantive-mathlib | 0 | 0 |
| `fm/lean/Sciences/Physics/Relativity/GaugeGravityMeasurementObstructions.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Relativity/GaugeGravityMeasurementObstructions.lean` | aleph-external-substantive-mathlib | 0 | 0 |
| `fm/lean/Sciences/Physics/Relativity/GaugeGroupGravityChecks.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Relativity/GaugeGroupGravityChecks.lean` | aleph-external-substantive-mathlib | 0 | 0 |
| `fm/lean/Sciences/Physics/Relativity/GravityProxyVsReggeSum.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Relativity/GravityProxyVsReggeSum.lean` | aleph-external-tactic-only-fence | 1 | 0 |
| `fm/lean/Sciences/Physics/Relativity/LossLedgerAssociativity.lean` | `fm/lean/Aleph/AlephExternal/Sciences/Physics/Relativity/LossLedgerAssociativity.lean` | aleph-external-substantive-mathlib | 0 | 0 |
| `fm/lean/Sciences/README.md` | `fm/lean/Aleph/AlephExternal/Sciences/README.md` | documentation-relocate | 0 | 0 |
