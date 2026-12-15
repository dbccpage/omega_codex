# Sciences inventory — `fm/lean/Sciences`

- Repo: `dbccpage/omega_codex` (private, via GitHub connector `get_file_contents`, sequential, listings first)
- Pinned main SHA (from listing `ref=` URLs, uniform across all listings incl. parent `fm/lean`): `5eb6fab6adefea30ec142e2a336baf157911a226`
- AuthorityEffect: None. No push, no build run.
- Sources saved mirroring paths under `sources/Sciences/`; parent context (`lean-toolchain`, `lake-manifest.json`, `lakefile.toml`) under `sources/_context_fm_lean/`; raw listings/fetch log under `raw/`; machine census in `SCIENCES_CENSUS.json`.
- Fetch completeness: **all** listed files fetched (tree < 200 files, so no sampling). Every fetched body byte-length equals its listing size (168/168, 0 mismatches, 0 fences). No real HTTP 429 occurred. (Local note: an early script substring-matched `429` inside SHAs on an `ok:true` Quantum listing and halted locally; detector was corrected to structured errors only and that listing was re-fetched — no rate-limit response was ever received.)

## Counts

| metric | value |
|---|---|
| directories visited (incl. root) | 8 |
| subdirectories listed | 7 |
| files | 168 |
| `.lean` | 166 |
| `.md` | 2 |
| total bytes | 2,447,320 |
| total lines | 53,087 |
| Lean lines | 53,050 |

| directory (rel. `Sciences/`) | files | lean | bytes | lines |
|---|---:|---:|---:|---:|
| `.` | 1 | 0 | 671 | 11 |
| `Physics/Quantum` | 91 | 90 | 1,778,689 | 37,498 |
| `Physics/Quantum/FermionSign` | 19 | 19 | 175,930 | 3,996 |
| `Physics/Quantum/Gauge` | 25 | 25 | 176,197 | 4,116 |
| `Physics/Quantum/JordanQubit` | 7 | 7 | 29,879 | 676 |
| `Physics/Quantum/Majorana` | 9 | 9 | 100,410 | 2,512 |
| `Physics/Relativity` | 16 | 16 | 185,544 | 4,278 |

Tree shape: only `Physics/` exists under `Sciences/` (no direct files in `Physics/`), split into `Physics/Quantum/` (90 lean + README, with `FermionSign/` 19, `Gauge/` 25, `JordanQubit/` 7, `Majorana/` 9) and `Physics/Relativity/` (16), plus root `README.md`. Root README links Biology/Chemistry/Economics/MachineLearning directories that are **absent** from the listing at this SHA.

Largest files: `Physics/Quantum/BornGaussianTomographyReduction.lean` (428,003 B, 8,595 lines); `Physics/Quantum/GleasonContinuumDevelopment.lean` (173,991 B, 3,218 lines); `Physics/Quantum/DerivationDagQMClosure.lean` (106,184 B, 2,078 lines); `Physics/Quantum/CHSHNormAdmission.lean` (104,996 B, 2,205 lines); `Physics/Quantum/FiniteQM.lean` (72,769 B, 1,874 lines).

## Toolchain / lakefile context

- No `lean-toolchain`, `lakefile.*`, or `lake-manifest.json` inside `Sciences/` itself.
- Parent `fm/lean/lean-toolchain`: `leanprover/lean4:v4.33.0`.
- Parent `fm/lean/lake-manifest.json`: package `Eschaton`, `"packages": []` — no external dependencies pinned.
- Parent `fm/lean/lakefile.toml` (34,109 B, 56 `[[lean_lib]]` blocks): **zero `require` lines**; the only two `Mathlib` mentions are comments claiming other slices are core-only/no-Mathlib. Six libraries have a `Sciences/…` srcDir, covering only 18 root modules:

| lake lib | srcDir | roots |
|---|---|---|
| QuantumPhysics | Sciences/Physics/Quantum | AmplitudeBridge, ComponentQuantum, GleasonRationalPlane, NoSignallingCore |
| GleasonContinuum | Sciences/Physics/Quantum | GleasonContinuumDevelopment, GleasonContinuumShadow |
| MajoranaQuantum | Sciences/Physics/Quantum | Majorana.Core, Majorana.GinAndKitaev, Majorana.ReadoutControls, Majorana.ReadoutObstructions, Majorana.TorusDistance, Majorana.ExactWitnesses, Majorana.QcLimitsSchedules |
| AlephCochainConsumerSources | Sciences/Physics/Quantum | DerivationDagQMClosure |
| AlephQubitMatrixSource | Sciences/Physics/Quantum | FiniteQM |
| AlephReggeSource | Sciences/Physics/Relativity | BoxReggeAction, BoxSubdivision, HappyMincut |

So most Sciences files are not lake roots in `fm/lean`; module names are bare (`import FiniteQM`, `import Majorana.GinAndKitaev`), consistent with srcDir-flattened libraries, not `Sciences.Physics.…` paths (zero `Sciences.`-prefixed imports). Quantum README states the Gleason continuum modules are instead built from `lean4/TfqmBornReadout` (Lean 4.35.0 + pinned Mathlib) — that package is outside this slice and was not fetched/verified.

## Import profile

Total import lines: 621 across 166 Lean files; 54 files have no imports; 236 distinct modules. Classification: `Mathlib*` / `Aleph*` by prefix; Sciences-internal = module resolves to a fetched Sciences file under bare-name or Quantum/Relativity srcDir roots; core/Std = `Init.*`/`Std`; other = bare/dotted name not in the Sciences tree (owner not fetched in this slice — likely `fm/lean/Math`, Derivations, or another srcDir library; **unresolved here, not asserted missing from repo**).

| class | import lines | files | distinct modules |
|---|---:|---:|---:|
| Mathlib | 400 | 75 | 109 |
| other/unresolved-in-Sciences | 151 | 29 | 77 |
| Sciences-internal (resolved in tree) | 61 | 32 | 44 |
| core/Std/other-package | 5 | 5 | 2 |
| Aleph | 4 | 4 | 4 |

| subdir | lean files | files importing Mathlib | Mathlib lines | internal lines | other lines | Aleph lines | core/Std lines |
|---|---:|---:|---:|---:|---:|---:|---:|
| Physics/Quantum (direct) | 90 | 28 | 121 | 39 | 133 | 3 | 3 |
| …/FermionSign | 19 | 10 | 74 | 9 | 14 | 1 | 2 |
| …/Gauge | 25 | 23 | 142 | 3 | 0 | 0 | 0 |
| …/JordanQubit | 7 | 3 | 8 | 8 | 2 | 0 | 0 |
| …/Majorana | 9 | 2 | 8 | 0 | 0 | 0 | 0 |
| Physics/Relativity | 16 | 9 | 47 | 2 | 2 | 0 | 0 |

Top imported modules: `Mathlib.Tactic.NormNum`×50, `Mathlib.Tactic.Ring`×47, `Mathlib.Tactic.Linarith`×40, `Mathlib.Data.Rat.Defs`×23, `Mathlib.Tactic.FieldSimp`×15, `Mathlib.Tactic`×14, `HWKernel`×12, `Mathlib.LinearAlgebra.Matrix.Notation`×12, `Mathlib.Tactic.FinCases`×12, `Mathlib.LinearAlgebra.Matrix.Determinant.Basic`×9, `Mathlib.LinearAlgebra.Matrix.Trace`×8, `Mathlib.LinearAlgebra.Matrix.ConjTranspose`×8, `ReversibilityGate`×7, `FreeLinearization`×7, `InterferenceNonDescent`×7, `Mathlib.Tactic.LinearCombination`×6, `HilbertWalkPhaseBlindPresentation`×6, `Mathlib.Analysis.Complex.Basic`×6, `TensorCompositionBoundary`×6, `ContinuousDynamicsFork`×6, `Mathlib.Tactic.Positivity`×5, `Mathlib.LinearAlgebra.Matrix.Block`×5, `Mathlib.LinearAlgebra.Matrix.PosDef`×5, `Mathlib.Algebra.BigOperators.Group.Finset.Basic`×5, `Mathlib.Analysis.Complex.Circle`×5.

Aleph imports (4 files, 1 each): `Physics/Quantum/FermionSign/FermionSignAll.lean` → `Aleph.«1.0.0.0.7.GenesisFspBridge»`; `Physics/Quantum/QuantumReadouts.lean` → `Aleph.«1.2.0.0.16.CoupledRelationalProjectors»`; `Physics/Quantum/WeightedFlipChannel.lean` → `Aleph.«1.2.0.0.6.BinaryChannel»`; `Physics/Quantum/WilsonSpeciesCount.lean` → `Aleph.«1.0.0.0.18.IntegralRefinementC3C6»`.

Sciences-internal modules imported (44 distinct): `BornPairingBoundary`, `HilbertWalkCircle`, `HilbertWalkGleason`, `HilbertWalkGleasonExtras`, `BornGaussianRationalFrameObstruction`, `CatalogueGeometry`, `ConcreteJordanProducts`, `HWCarrierThread`, `HWThread`, `HilbertWalkGleasonExtrasDropOne`, `U1SelectorBoundary`, `BfLinkedFluxBraiding`, `BornGaussianFrameRays`, `BornGaussianTomographyReduction`, `BornHermitianCarrier`, `BuildabilitySetS`, `ChiralSuperconductorCore`, `ClassicalModel`, `Core`, `DerivationDagQMClosure`, `FermionGinCore`, `FermionSignCore`, `FiniteHilbertBoundary`, `FiniteQFTAndGravity`, `FoliatedFracton2Gauge`, `GaugeAuthorForcingCore`, `GaugeDarkSectorObstructions`, `GaugeNeutrinoModeObstructions`, `GleasonContinuumDevelopment`, `GleasonContinuumShadow`, `GleasonRationalPlane`, `GroupParameter`, `HWFullThread`, `HappyMincut`, `HilbertWalkGleasonFinish`, `JordanConeSquares`, `Majorana.GinAndKitaev`, `MeronCharacter`, `MeronClusterInvolution`, `QubitModel`, `RationalQubitCarrier`, `ReggeWdwCore`, `SupportedJordanCatalogue`, `WorldReconstructionRetraction`.

Other/unresolved-in-Sciences modules (77 distinct, 151 lines, 29 files; counts = importing files): `HWKernel`×12, `FreeLinearization`×7, `InterferenceNonDescent`×7, `ReversibilityGate`×7, `ContinuousDynamicsFork`×6, `HilbertWalkPhaseBlindPresentation`×6, `TensorCompositionBoundary`×6, `InnerProductAdmission`×5, `IrreversibleFork`×5, `FinitePresentedCarrier`×4, `PermutationUnitary`×4, `ReportDynamics`×4, `HilbertWalkInterface`×3, `PhaseFiber`×3, `BornGaussRat`×2, `Complexification`×2, `DilationCount`×2, `HilbertWalkGleasonFin`×2, `HilbertWalkSameContract`×2, `MatrixFiniteRecovery`×2, `NoSignalling`×2, `OperatorAlgebraShadow`×2, `ProbabilitySimplex`×2, `BilinearProduct`×1, `BoostComposition`×1, `BornEffectValuation`×1, `BornGaussianFiniteModel`×1, `BornHermitianPsdDecomposition`×1, `BornLinearExtension`×1, `BornRedundancy`×1, `BqnfSignPacket`×1, `CausalOrder`×1, `ChiralAnomalyInflow`×1, `ClassicalActionWave`×1, `Cobordism5dAnomaly`×1, `CollapseDilations`×1, `CommutingObservables`×1, `ContextualityObstruction`×1, `EntropyDichotomy`×1, `ExactRat`×1, `FibonacciAnyonBraiding`×1, `FiniteStateEffectReadout`×1, `FqhLaughlinBraiding`×1, `FrameAdditivity`×1, `FrustratedSpectrumObstruction`×1, `GleasonGaussianBridge`×1, `HaltingQuotient`×1, `Higher2GroupBraiding`×1, `HilbertWalkChannel`×1, `HilbertWalkDensity`×1, `HilbertWalkEnvelope`×1, `HilbertWalkHadamard`×1, `HilbertWalkRationals`×1, `HilbertWalkScale`×1, `InstantonDyonGas`×1, `IsingMajoranaBraiding`×1, `LorentzBoost`×1, `NonAbelianBfBraiding`×1, `NonAbelianGaugeSigns`×1, `NormalFormLaws`×1, `QcConcatenation`×1, `QcEntropySink`×1, `QcRepairQueue`×1, `QuantumCorrelation`×1, `ReconstructionArithmetic`×1, `ReconstructionGeometry`×1, `ReggePachnerWdw`×1, `RotationGroups`×1, `ShadowBoundary`×1, `U1CauchyCircleCompletion`×1, `U1CayleyProjectiveCircle`×1, `U1ChebyshevCauchyBridge`×1, `U1CyclotomicTorsionTower`×1, `U1PowerMapInjectivity`×1, `U1PythagoreanObstruction`×1, `U1QuadraticTowerAndCayleyStone`×1, `WorldFiniteReconstruction`×1.

Core/Std: `Std`×3 (FermionSign/KitaevSectorBlock, FermionSign/LaughlinRootAmbiguity, RationalQubitCarrier), `Init.Omega`×2 (PromptBornBoundaries, PromptL1Imports). Full-`Mathlib` imports: Gauge/GaugeRegularizationAnomalyObstructions, Relativity/GaugeBlackHoleRegularityObstructions. `Mathlib.Tactic` (whole tactic bundle): 14 lines. Anomalous prefix `Mathlib.Basic.Real.Basic`×4 / `Mathlib.Basic.Complex.Basic`×3 — not standard Mathlib paths; possibly a local shim, owner not fetched, fenced.

### Mathlib dependence verdict

**Sciences is heavily Mathlib-dependent as written, and that dependence is not declared in its parent package.** 75/166 Lean files directly import Mathlib (400 import lines, 109 distinct Mathlib modules, incl. analysis/topology/linear-algebra, not just tactics: e.g. `Mathlib.Analysis.Complex.Basic`, `Mathlib.LinearAlgebra.Matrix.PosDef`, `Mathlib.Probability.Distributions.Gaussian.Real`). Gauge is the densest (23/25 files, 142 lines); Majorana the lightest (2/9 files, 8 lines — EvaluatorControls, TetronHomology). The other 91 files have no *direct* Mathlib import, but 29 files import unresolved bare modules whose transitive Mathlib status is unknown in this slice, so a Mathlib-free subset cannot be certified from direct imports alone. Meanwhile `fm/lean` pins Lean v4.33.0 with zero `require`s and an empty manifest, so the Mathlib-importing files cannot build under that package as-is; they presumably belong to another package/edition (Quantum README names `lean4/TfqmBornReadout`, 4.35.0 + pinned Mathlib, for the Gleason continuum pair). No build was run; this is a source-level verdict.

## Declaration census (aggregate)

Method: line-anchored regex over comment/string-stripped source, allowing `private/protected/noncomputable/partial/unsafe/scoped/local/public` modifiers. Counts are census-grade, not elaborator-grade (e.g. declarations generated by macros/`mutual` internals may be missed; one raw-grep `theorem` in a comment is correctly excluded).

| kind | count |
|---|---:|
| def | 1766 |
| theorem | 3442 |
| lemma | 143 |
| structure | 198 |
| class | 0 |
| instance | 40 |
| abbrev | 212 |
| inductive | 100 |
| axiom | 0 |
| opaque | 0 |
| example | 1 |

Namespaces: 200 `namespace` declarations, 188 distinct names; only 4 Lean files have none (`Physics/Quantum/L1ResidualSectorWeights.lean`, `Physics/Quantum/Majorana/Core.lean`, `Physics/Quantum/PrimToQmSelection.lean`, `Physics/Relativity/PatchInterval.lean`). No `class` declarations at all (40 `instance`s, so instances target core/Mathlib/other classes).

## sorry / admit / axiom / native_decide / Float

| token | in stripped code | raw (incl. comments) | verdict |
|---|---:|---:|---|
| sorry | 0 | 6 | raw hits are all prose claims of absence (ContinuumDerivationSpine:57; Majorana ExactWitnesses/QcLimitsSchedules/ReadoutObstructions/TorusDistance headers) |
| admit | 3 | 6 | code hits are the `PreGenOp.admit` inductive constructor in DerivationDagQMClosure:754,761,765 — **not** the `admit` tactic; other raw hits are English prose |
| axiom | 0 | 2 | no axiom declarations; raw hits are prose |
| native_decide | 0 | 5 | raw hits are prose claims of absence in Majorana headers |
| Float | 0 | 3 | raw hits are doc-comment fence titles (ColorTwinCoverage, FiniteQcdColorWilsonLoops, GravityProxyVsReggeSum) |
| sorryAx | 0 | 0 | — |

Caveat: token absence in stripped source is not an axiom audit — `#print axioms` was not run, and Mathlib/unresolved imports can bring in `Classical.choice`/`propext`/`Quot.sound` transitively.

## Per-file table

Imports column: M=Mathlib, A=Aleph, I=Sciences-internal, O=other/unresolved, C=core/Std (line counts). Decl: d=def, t=theorem, l=lemma, s=structure, c=class, i=instance, a=abbrev, ind=inductive.

| file (rel. Sciences/) | bytes | lines | imports M/A/I/O/C | namespaces | decl d/t/l/s/c/i/a/ind |
|---|---:|---:|---|---|---|
| `Physics/Quantum/AmplitudeBridge.lean` | 27,275 | 659 | 0/0/0/0/0 | WitnessedDifference.AmplitudeBridge, GaussRat, RatQ, RatQuot | 28/48/0/2/0/10/3/0 |
| `Physics/Quantum/AnyonRibbonRacahGauge.lean` | 14,906 | 298 | 4/0/0/0/0 | AnyonRibbonRacahGauge | 27/10/0/2/0/0/0/0 |
| `Physics/Quantum/BooleanValuationVsSimplex.lean` | 12,847 | 240 | 4/0/0/0/0 | BooleanValuationVsSimplex | 11/10/0/2/0/0/0/2 |
| `Physics/Quantum/BornGaussianFrameRays.lean` | 4,430 | 99 | 0/0/1/0/0 | BornFinite.GaussianFrames | 0/4/0/0/0/0/0/0 |
| `Physics/Quantum/BornGaussianParallelogramRigidity.lean` | 22,685 | 444 | 0/0/1/0/0 | BornFinite.GaussianTomography | 2/21/0/0/0/0/0/0 |
| `Physics/Quantum/BornGaussianRationalFrameObstruction.lean` | 10,361 | 201 | 3/0/0/1/0 | BornFinite.GaussianFrames, GVec | 7/12/0/1/0/0/0/0 |
| `Physics/Quantum/BornGaussianRationalNoColouring.lean` | 57,730 | 553 | 0/0/1/0/0 | BornFinite.GaussianFrames.NoColouring | 0/3/0/0/0/0/0/0 |
| `Physics/Quantum/BornGaussianTomographyReduction.lean` | 428,003 | 8595 | 1/0/1/0/0 | BornFinite.GaussianTomography, GaussRatSqrt3, GVecSqrt3 | 148/556/0/5/0/6/1/0 |
| `Physics/Quantum/BornHermitianCarrier.lean` | 23,022 | 508 | 15/0/0/2/0 | BornFinite.HermitianCarrier | 6/42/0/0/0/0/0/0 |
| `Physics/Quantum/BornHermitianTraceRepresentation.lean` | 14,375 | 314 | 0/0/1/2/0 | BornFinite.HermitianCarrier | 6/30/0/0/0/0/0/0 |
| `Physics/Quantum/BornPairingBoundary.lean` | 4,655 | 148 | 0/0/0/2/0 | HilbertWalk.BornPairingBoundary | 9/10/0/2/0/0/0/0 |
| `Physics/Quantum/BuildabilitySetS.lean` | 3,256 | 99 | 0/0/0/0/0 | InterferenceNonL1Resource | 9/10/0/1/0/0/0/0 |
| `Physics/Quantum/CHSHNormAdmission.lean` | 104,996 | 2205 | 3/0/0/0/0 | CHSHNormAdmission, HexagonPlane | 43/101/13/1/0/11/1/0 |
| `Physics/Quantum/CabelloVertexData.lean` | 14,397 | 27 | 0/0/0/0/0 | QuantumMechanics.CabelloVertexData | 7/0/0/0/0/0/0/0 |
| `Physics/Quantum/CarrierTests.lean` | 8,296 | 216 | 0/0/0/2/0 | QuantumCarrierTests | 19/19/0/2/0/0/0/0 |
| `Physics/Quantum/CausalPriceList.lean` | 9,607 | 270 | 0/0/1/8/0 | CausalPriceList | 36/11/0/3/0/0/0/3 |
| `Physics/Quantum/ChiralSuperconductorCore.lean` | 3,313 | 112 | 0/0/0/0/0 | ChiralSuperconductorCore | 4/11/0/1/0/0/0/3 |
| `Physics/Quantum/ClassicalActionCounterexamples.lean` | 13,199 | 279 | 0/0/0/1/0 | ClassicalActionCounterexamples | 0/11/0/0/0/0/0/0 |
| `Physics/Quantum/ColorTwinCoverage.lean` | 12,740 | 263 | 4/0/0/0/0 | ColorTwinCoverage | 16/10/0/3/0/0/0/4 |
| `Physics/Quantum/ComponentQuantum.lean` | 15,147 | 419 | 0/0/0/0/0 | WitnessedDifference.ComponentQuantum, M2 | 32/33/0/1/0/1/1/0 |
| `Physics/Quantum/ConfK5TorsionReadings.lean` | 11,869 | 237 | 4/0/0/0/0 | ConfK5TorsionReadings | 14/10/0/3/0/0/0/3 |
| `Physics/Quantum/ContextualityThresholds.lean` | 2,911 | 99 | 0/0/0/0/0 | HilbertWalk.ContextualityThresholds | 16/11/0/0/0/0/0/1 |
| `Physics/Quantum/ContinuousTimeLocalityLimit.lean` | 3,297 | 102 | 0/0/0/0/0 | HilbertWalk.ContinuousTimeLocalityLimit | 4/9/0/1/0/0/0/2 |
| `Physics/Quantum/ContinuumDerivationSpine.lean` | 46,037 | 833 | 0/0/1/0/0 | BornFinite.ContinuumDerivationSpine | 9/41/2/0/0/0/0/0 |
| `Physics/Quantum/ContinuumLiftBoundary.lean` | 3,644 | 113 | 0/0/0/0/0 | HilbertWalk.ContinuumLiftBoundary, Mat2Z | 12/8/0/1/0/0/0/1 |
| `Physics/Quantum/ContinuumVolumeInterfaceInventory.lean` | 13,203 | 251 | 4/0/0/0/0 | ContinuumVolumeInterfaceInventory | 10/10/0/3/0/0/0/0 |
| `Physics/Quantum/CptpChannelsStinespring.lean` | 3,481 | 121 | 0/0/0/0/0 | HilbertWalk.CptpChannelsStinespring | 10/12/0/2/0/0/0/1 |
| `Physics/Quantum/DerivationDagQMClosure.lean` | 106,184 | 2078 | 0/0/0/0/0 | QuantumMechanics.DerivationDagQMClosure | 57/122/0/6/0/0/0/2 |
| `Physics/Quantum/DiquarkAntitripletChannel.lean` | 11,450 | 233 | 5/0/0/0/0 | DiquarkAntitripletChannel | 15/10/0/1/0/0/0/0 |
| `Physics/Quantum/DiscreteDynamicsStone.lean` | 4,840 | 160 | 0/0/0/0/0 | HilbertWalk.DiscreteDynamicsStone | 11/8/0/4/0/0/0/1 |
| `Physics/Quantum/DynamicsDichotomy.lean` | 2,965 | 92 | 0/0/0/0/0 | HilbertWalk.DynamicsDichotomy | 6/8/0/2/0/0/0/0 |
| `Physics/Quantum/EmbeddingRelativity.lean` | 4,299 | 136 | 0/0/0/0/0 | HilbertWalk.EmbeddingRelativity, QSqrt5 | 14/14/0/3/0/0/0/0 |
| `Physics/Quantum/EntropyDefs.lean` | 4,429 | 153 | 0/0/0/0/0 | FiniteQm.C750.B01, RatFrac, RationalDensity, LinearFormInLogarithms | 17/6/0/3/0/0/0/0 |
| `Physics/Quantum/FermionGinCore.lean` | 2,208 | 82 | 0/0/0/0/0 | FermionGinCore | 3/6/0/2/0/0/1/1 |
| `Physics/Quantum/FermionSign/BfLinkedFluxBraiding.lean` | 1,503 | 62 | 0/0/0/0/0 | BfLinkedFluxBraiding | 3/7/0/2/0/0/1/0 |
| `Physics/Quantum/FermionSign/FermionSignAll.lean` | 1,057 | 35 | 0/1/9/14/0 | FermionSignAll | 1/1/0/0/0/0/0/0 |
| `Physics/Quantum/FermionSign/FermionSignCore.lean` | 2,442 | 96 | 0/0/0/0/0 | FermionSignTower | 7/10/0/2/0/3/0/0 |
| `Physics/Quantum/FermionSign/FermionSignHubbardProtected.lean` | 9,931 | 214 | 7/0/0/0/0 | FermionSignHubbardProtected | 3/15/0/1/0/0/0/0 |
| `Physics/Quantum/FermionSign/FermionSignImaginaryMuRealDet.lean` | 7,510 | 171 | 6/0/0/0/0 | FermionSignImaginaryMuRealDet | 5/16/0/0/0/0/0/0 |
| `Physics/Quantum/FermionSign/FermionSignLatticeAnomalyInflow.lean` | 9,643 | 220 | 2/0/0/0/0 | FermionSignLatticeAnomalyInflow | 14/18/0/0/0/0/1/0 |
| `Physics/Quantum/FermionSign/FermionSignLatticeWessZuminoSusy.lean` | 20,630 | 382 | 11/0/0/0/0 | FermionSignLatticeWessZuminoSusy | 9/27/0/0/0/0/0/0 |
| `Physics/Quantum/FermionSign/FermionSignOrbits.lean` | 4,131 | 111 | 0/0/0/0/0 | FermionSignOrbits | 3/8/0/1/0/0/0/0 |
| `Physics/Quantum/FermionSign/FermionSignQcdChemicalPotentialDet.lean` | 18,634 | 344 | 11/0/0/0/0 | FermionSignQcdChemicalPotentialDet | 6/18/2/0/0/0/0/0 |
| `Physics/Quantum/FermionSign/FermionSignSu2AdjointRealDet.lean` | 27,962 | 585 | 10/0/0/0/0 | FermionSignSu2AdjointRealDet | 18/29/26/0/0/0/1/0 |
| `Physics/Quantum/FermionSign/FermionSignThetaTermComplexWeight.lean` | 2,663 | 89 | 0/0/0/0/0 | FermionSignThetaTermComplexWeight | 4/25/0/0/0/0/0/0 |
| `Physics/Quantum/FermionSign/FermionSignU1WilsonAction.lean` | 13,123 | 322 | 6/0/0/0/0 | FermionSignU1WilsonAction | 12/19/0/1/0/0/2/0 |
| `Physics/Quantum/FermionSign/FermionSignWilsonDiracGamma5.lean` | 15,801 | 372 | 13/0/0/0/0 | FermionSignWilsonDiracGamma5 | 13/3/36/1/0/0/0/0 |
| `Physics/Quantum/FermionSign/FoliatedFracton2Gauge.lean` | 21,327 | 491 | 3/0/0/0/0 | FoliatedFracton2Gauge, GaussRat, Mat2x2Q | 31/27/0/6/0/0/0/8 |
| `Physics/Quantum/FermionSign/KitaevSectorBlock.lean` | 1,572 | 37 | 0/0/0/0/1 | KitaevSectorBlock | 4/7/0/0/0/0/1/0 |
| `Physics/Quantum/FermionSign/LaughlinRootAmbiguity.lean` | 1,238 | 26 | 0/0/0/0/1 | LaughlinRootAmbiguity | 1/3/0/0/0/0/0/0 |
| `Physics/Quantum/FermionSign/MajoranaCliffordParity.lean` | 12,385 | 306 | 5/0/0/0/0 | MajoranaCliffordParity, CARFamily | 8/31/0/1/0/0/0/0 |
| `Physics/Quantum/FermionSign/MeronCharacter.lean` | 1,941 | 61 | 0/0/0/0/0 | MeronCharacter | 2/6/0/0/0/0/0/0 |
| `Physics/Quantum/FermionSign/MeronClusterInvolution.lean` | 2,437 | 72 | 0/0/0/0/0 | MeronClusterInvolution | 2/8/0/2/0/0/0/1 |
| `Physics/Quantum/FiniteGroupoidConvolutionAlgebra.lean` | 13,473 | 266 | 4/0/0/0/0 | FiniteGroupoidConvolutionAlgebra | 17/10/0/3/0/0/0/0 |
| `Physics/Quantum/FiniteHilbertBoundary.lean` | 13,917 | 332 | 0/0/2/11/0 | HilbertWalk.FiniteHilbertBoundary, HilbertWalk.FiniteHilbertBoundary | 9/13/0/1/0/0/0/0 |
| `Physics/Quantum/FiniteOperationalClosureContract.lean` | 3,104 | 70 | 0/0/0/0/0 | HilbertWalk.FiniteOperationalClosureContract | 4/6/0/0/0/0/0/3 |
| `Physics/Quantum/FiniteQM.lean` | 72,769 | 1874 | 0/0/0/0/0 | FiniteQM, QZeta12, Mat2Rat, GaussRat | 6/88/0/4/0/0/80/1 |
| `Physics/Quantum/FiniteQcdColorWilsonLoops.lean` | 12,954 | 255 | 4/0/0/0/0 | FiniteQcdColorWilsonLoops | 16/10/0/1/0/0/0/4 |
| `Physics/Quantum/FiniteQedElectroweakShadow.lean` | 17,156 | 357 | 4/0/0/0/0 | FiniteQedElectroweakShadow | 29/10/0/4/0/0/0/2 |
| `Physics/Quantum/Gauge/GaugeActionFoundationChecks.lean` | 5,607 | 129 | 9/0/0/0/0 | GaugeActionFoundationChecks | 2/12/0/0/0/1/0/0 |
| `Physics/Quantum/Gauge/GaugeActionInteractionChecks.lean` | 8,090 | 190 | 6/0/0/0/0 | GaugeActionInteractionChecks | 3/16/0/0/0/0/0/0 |
| `Physics/Quantum/Gauge/GaugeAuthorForcingCore.lean` | 7,056 | 170 | 0/0/0/0/0 | TUFT | 4/7/0/6/0/0/0/0 |
| `Physics/Quantum/Gauge/GaugeCalibrationAppendixChecks.lean` | 3,821 | 98 | 7/0/0/0/0 | GaugeCalibrationAppendixChecks | 2/10/0/0/0/0/0/0 |
| `Physics/Quantum/Gauge/GaugeChargePhaseDescent.lean` | 2,255 | 54 | 2/0/0/0/0 | GaugeChargePhaseDescent | 0/4/0/0/0/0/0/0 |
| `Physics/Quantum/Gauge/GaugeDarkSectorObstructions.lean` | 12,026 | 269 | 5/0/0/0/0 | GaugeDarkSectorObstructions | 14/30/0/0/0/0/1/0 |
| `Physics/Quantum/Gauge/GaugeDeterminantInformationLoss.lean` | 2,158 | 55 | 3/0/0/0/0 | GaugeDeterminantInformationLoss | 1/4/0/0/0/0/2/0 |
| `Physics/Quantum/Gauge/GaugeFiveSphereObstructions.lean` | 11,209 | 249 | 12/0/0/0/0 | GaugeFiveSphereObstructions | 3/20/0/0/0/0/0/0 |
| `Physics/Quantum/Gauge/GaugeFlavorPhaseObstructions.lean` | 15,068 | 320 | 13/0/0/0/0 | GaugeFlavorPhaseObstructions | 6/30/0/0/0/0/1/0 |
| `Physics/Quantum/Gauge/GaugeFormalBayesChecks.lean` | 7,549 | 192 | 7/0/1/0/0 | GaugeFormalBayesChecks | 5/22/0/0/0/0/0/0 |
| `Physics/Quantum/Gauge/GaugeFoundationChecks.lean` | 8,217 | 213 | 13/0/0/0/0 | GaugeFoundationChecks | 7/18/0/0/0/0/2/0 |
| `Physics/Quantum/Gauge/GaugeIntroductionChecks.lean` | 2,254 | 66 | 4/0/0/0/0 | GaugeIntroductionChecks | 0/4/0/0/0/0/0/0 |
| `Physics/Quantum/Gauge/GaugeNeutrinoModeObstructions.lean` | 6,635 | 140 | 7/0/0/0/0 | GaugeNeutrinoModeObstructions | 0/16/0/0/0/0/0/0 |
| `Physics/Quantum/Gauge/GaugePhaseInformationLoss.lean` | 2,655 | 63 | 4/0/0/0/0 | GaugePhaseInformationLoss | 0/5/0/0/0/0/0/0 |
| `Physics/Quantum/Gauge/GaugePrequantizationChecks.lean` | 8,989 | 220 | 5/0/0/0/0 | GaugePrequantizationChecks | 12/25/0/0/0/0/2/0 |
| `Physics/Quantum/Gauge/GaugeRegularizationAnomalyObstructions.lean` | 14,130 | 321 | 1/0/1/0/0 | GaugeRegularizationAnomalyObstructions | 6/41/0/0/0/0/0/0 |
| `Physics/Quantum/Gauge/GaugeRenormalizationPredictionObstructions.lean` | 9,961 | 220 | 4/0/1/0/0 | GaugeRenormalizationPredictionObstructions | 8/23/0/0/0/0/0/0 |
| `Physics/Quantum/Gauge/GaugeRightActionEquivariance.lean` | 1,739 | 48 | 5/0/0/0/0 | GaugeRightActionEquivariance | 4/3/0/0/0/0/1/0 |
| `Physics/Quantum/Gauge/GaugeSpectralDeterminantObstruction.lean` | 2,432 | 59 | 7/0/0/0/0 | GaugeSpectralDeterminantObstruction | 2/5/0/0/0/0/1/0 |
| `Physics/Quantum/Gauge/GaugeSpectralFoundationChecks.lean` | 4,645 | 104 | 4/0/0/0/0 | GaugeSpectralFoundationChecks | 0/10/0/0/0/0/0/0 |
| `Physics/Quantum/Gauge/GaugeSpectralReductionObstructions.lean` | 3,704 | 85 | 6/0/0/0/0 | GaugeSpectralReductionObstructions | 1/8/0/0/0/0/0/0 |
| `Physics/Quantum/Gauge/GaugeTorsionQuadraticObstruction.lean` | 4,235 | 95 | 6/0/0/0/0 | GaugeTorsionQuadraticObstruction | 2/10/0/0/0/0/1/0 |
| `Physics/Quantum/Gauge/GaugeTorsorOriginObstruction.lean` | 1,982 | 47 | 1/0/0/0/0 | GaugeTorsorOriginObstruction | 0/4/0/0/0/0/0/0 |
| `Physics/Quantum/Gauge/GaugeTorusSpectralChecks.lean` | 13,344 | 302 | 11/0/0/0/0 | GaugeTorusSpectralChecks | 3/21/0/0/0/0/0/0 |
| `Physics/Quantum/Gauge/RaveraDfmFiniteToContinuum.lean` | 16,436 | 407 | 0/0/0/0/0 | RaveraDfmFiniteToContinuum, Mat2Rat, GaussRat | 1/18/0/2/0/0/34/0 |
| `Physics/Quantum/GleasonBornCompletion.lean` | 19,910 | 380 | 2/0/0/1/0 | BornFinite.BornCompletion | 3/8/19/0/0/0/0/0 |
| `Physics/Quantum/GleasonContinuumDevelopment.lean` | 173,991 | 3218 | 0/0/1/0/0 | BornFinite.ContinuumDevelopment, GleasonReal, GleasonComplex, BornFinite.ContinuumDevelopment | 38/132/42/6/0/0/2/0 |
| `Physics/Quantum/GleasonContinuumShadow.lean` | 47,774 | 939 | 0/0/0/1/0 | BornFinite.ContinuumShadow | 17/60/3/0/0/0/1/0 |
| `Physics/Quantum/GleasonRationalPlane.lean` | 2,796 | 68 | 0/0/0/0/0 | FiniteQm.GleasonRationalPlane | 2/5/0/0/0/0/0/0 |
| `Physics/Quantum/GroupParameter.lean` | 7,935 | 217 | 0/0/0/0/0 | GroupParameter | 11/13/0/1/0/0/0/2 |
| `Physics/Quantum/HWCarrierThread.lean` | 5,349 | 160 | 0/0/0/8/0 | HilbertWalk.HWCarrierThread | 3/12/0/0/0/0/0/0 |
| `Physics/Quantum/HWFullThread.lean` | 10,113 | 254 | 0/0/3/14/0 | HilbertWalk.HWFullThread | 2/12/0/0/0/0/0/0 |
| `Physics/Quantum/HWThread.lean` | 1,568 | 51 | 0/0/0/6/0 | HilbertWalk.HWThread | 1/2/0/0/0/0/0/0 |
| `Physics/Quantum/HeisenbergRepresentationUniqueness.lean` | 4,395 | 134 | 0/0/0/0/0 | HilbertWalk.HeisenbergRepresentationUniqueness | 8/12/0/2/0/1/0/2 |
| `Physics/Quantum/HigherDimConductorBounds.lean` | 3,872 | 103 | 0/0/0/0/0 | HilbertWalk.HigherDimConductorBounds | 2/23/0/1/0/0/0/0 |
| `Physics/Quantum/HilbertWalkAll.lean` | 17,401 | 417 | 0/0/11/30/0 | HilbertWalk | 1/24/0/0/0/0/0/0 |
| `Physics/Quantum/HilbertWalkCircle.lean` | 4,818 | 155 | 0/0/1/2/0 | HilbertWalk.Circle | 7/10/0/1/0/0/0/0 |
| `Physics/Quantum/HilbertWalkGleason.lean` | 3,459 | 96 | 0/0/1/4/0 | HilbertWalk.Gleason | 2/6/0/0/0/0/0/0 |
| `Physics/Quantum/HilbertWalkGleasonExtras.lean` | 15,006 | 429 | 0/0/2/10/0 | HilbertWalk.GleasonExtras | 5/17/0/0/0/0/0/0 |
| `Physics/Quantum/HilbertWalkGleasonExtrasDropOne.lean` | 6,369 | 203 | 0/0/1/3/0 | HilbertWalk.GleasonExtrasDropOne | 5/18/0/0/0/0/0/2 |
| `Physics/Quantum/HilbertWalkGleasonFinish.lean` | 9,267 | 241 | 0/0/5/9/0 | HilbertWalk.GleasonFinish | 3/14/0/0/0/0/0/2 |
| `Physics/Quantum/IntervalMeasurementEvidence.lean` | 11,872 | 231 | 4/0/0/0/0 | IntervalMeasurementEvidence | 8/10/0/2/0/0/0/5 |
| `Physics/Quantum/JordanQubit/CatalogueApplications.lean` | 2,131 | 40 | 0/0/2/0/0 | FiniteQM.CatalogueApplications | 0/3/0/0/0/0/0/0 |
| `Physics/Quantum/JordanQubit/CatalogueGeometry.lean` | 3,087 | 68 | 4/0/0/1/0 | FiniteQM.CatalogueGeometry | 0/4/0/0/0/0/0/0 |
| `Physics/Quantum/JordanQubit/ClassicalModel.lean` | 5,945 | 138 | 1/0/1/0/0 | FiniteQM.ClassicalModel | 4/15/0/0/0/0/0/0 |
| `Physics/Quantum/JordanQubit/ConcreteJordanProducts.lean` | 5,662 | 131 | 3/0/0/1/0 | FiniteQM.ConcreteJordanProducts | 9/16/0/0/0/0/1/0 |
| `Physics/Quantum/JordanQubit/JordanConeSquares.lean` | 2,518 | 60 | 0/0/1/0/0 | FiniteQM.JordanConeSquares | 0/2/0/0/0/0/0/0 |
| `Physics/Quantum/JordanQubit/QubitModel.lean` | 5,375 | 121 | 0/0/1/0/0 | FiniteQM.QubitModel | 3/11/0/0/0/0/0/0 |
| `Physics/Quantum/JordanQubit/SupportedJordanCatalogue.lean` | 5,161 | 118 | 0/0/3/0/0 | FiniteQM.SupportedJordanCatalogue | 8/7/0/1/0/0/0/0 |
| `Physics/Quantum/L1ResidualSectorWeights.lean` | 712 | 26 | 0/0/0/0/0 | — | 3/4/0/0/0/0/0/0 |
| `Physics/Quantum/LatticeDiracDoubling.lean` | 12,783 | 276 | 4/0/0/0/0 | LatticeDiracDoubling | 23/10/0/3/0/0/0/0 |
| `Physics/Quantum/LatticeGaugeManybodyBenchmark.lean` | 3,142 | 79 | 0/0/0/0/0 | HilbertWalk.LatticeGaugeManybodyBenchmark | 11/8/0/0/0/0/1/1 |
| `Physics/Quantum/Majorana/Core.lean` | 13,157 | 373 | 0/0/0/0/0 | — | 21/39/0/9/0/0/0/4 |
| `Physics/Quantum/Majorana/EvaluatorControls.lean` | 12,657 | 242 | 4/0/0/0/0 | MajoranaEvaluatorControls | 7/10/0/2/0/0/0/5 |
| `Physics/Quantum/Majorana/ExactWitnesses.lean` | 11,636 | 308 | 0/0/0/0/0 | MajoranaExactWitnesses, Z16 | 26/13/0/2/0/0/0/0 |
| `Physics/Quantum/Majorana/GinAndKitaev.lean` | 7,857 | 221 | 0/0/0/0/0 | MajoranaGinCore, KitaevHoneycombCore | 11/19/0/2/0/0/1/5 |
| `Physics/Quantum/Majorana/QcLimitsSchedules.lean` | 8,266 | 273 | 0/0/0/0/0 | QcLimitsSchedules | 32/33/0/2/0/0/0/0 |
| `Physics/Quantum/Majorana/ReadoutControls.lean` | 4,945 | 117 | 0/0/0/0/0 | MajoranaCosetWeightImport, MajoranaLegacyCarrierRetraction, MajoranaOpenEvidenceAdequacy, MajoranaOpenLindbladTransferEnvelope, TetronFourModeCounts | 26/28/0/0/0/0/1/0 |
| `Physics/Quantum/Majorana/ReadoutObstructions.lean` | 26,787 | 643 | 0/0/0/0/0 | MajoranaReadoutObstructions | 21/30/0/3/0/0/0/0 |
| `Physics/Quantum/Majorana/TetronHomology.lean` | 11,526 | 224 | 4/0/0/0/0 | TetronGf2Homology | 5/10/0/3/0/0/0/2 |
| `Physics/Quantum/Majorana/TorusDistance.lean` | 3,579 | 111 | 0/0/0/0/0 | MajoranaTorusDistance | 9/7/0/2/0/0/0/0 |
| `Physics/Quantum/MesonColorChannels.lean` | 12,636 | 247 | 4/0/0/0/0 | MesonColorChannels | 12/10/0/1/0/0/0/0 |
| `Physics/Quantum/NoSignallingCore.lean` | 12,359 | 274 | 0/0/0/0/0 | WitnessedDifference.NoSignallingCore | 12/14/0/1/0/0/0/0 |
| `Physics/Quantum/OperationalAxiomSelection.lean` | 2,806 | 90 | 0/0/0/0/0 | HilbertWalk.OperationalAxiomSelection | 8/6/0/0/0/0/0/2 |
| `Physics/Quantum/PrimToQmSelection.lean` | 1,180 | 39 | 0/0/0/0/0 | — | 8/4/0/0/0/0/0/0 |
| `Physics/Quantum/PromptBornBoundaries.lean` | 5,211 | 123 | 5/0/0/0/1 | QuantumMechanics.PromptBornBoundaries | 0/40/0/0/0/0/0/0 |
| `Physics/Quantum/PromptBoundaries.lean` | 13,872 | 310 | 8/0/0/0/0 | QuantumMechanics.PromptBoundaries | 16/47/0/1/0/1/0/0 |
| `Physics/Quantum/PromptDeclaredInterface.lean` | 2,016 | 39 | 1/0/0/0/0 | QuantumMechanics.PromptDeclaredInterface | 0/5/0/1/0/0/0/0 |
| `Physics/Quantum/PromptL1Imports.lean` | 5,585 | 138 | 4/0/0/0/1 | QuantumMechanics.PromptL1Imports | 1/40/0/0/0/0/0/0 |
| `Physics/Quantum/PromptPhaseScope.lean` | 4,707 | 108 | 3/0/1/2/0 | QuantumMechanics.PromptPhaseScope | 0/22/0/0/0/0/0/0 |
| `Physics/Quantum/PromptResources.lean` | 9,655 | 208 | 7/0/1/0/0 | QuantumMechanics.PromptResources | 1/38/0/0/0/0/0/0 |
| `Physics/Quantum/QcSelfObstruction.lean` | 12,579 | 290 | 0/0/0/3/0 | QcSelfObstruction | 0/10/0/0/0/0/0/0 |
| `Physics/Quantum/QuantumReadouts.lean` | 11,989 | 285 | 0/1/1/0/0 | Reasoning.GradeTwo.QuantumReadouts | 20/23/0/0/0/0/1/0 |
| `Physics/Quantum/QuaternionQ8GaugeShadow.lean` | 13,712 | 336 | 4/0/0/0/0 | QuaternionQ8GaugeShadow | 19/10/0/3/0/0/0/1 |
| `Physics/Quantum/QuaternionQ8InSU2.lean` | 13,180 | 264 | 4/0/0/0/0 | QuaternionQ8InSU2 | 13/10/0/3/0/0/0/0 |
| `Physics/Quantum/README.md` | 5,207 | 26 | — | — | — |
| `Physics/Quantum/RationalQubitCarrier.lean` | 5,845 | 144 | 0/0/0/1/1 | OmegaCodex.Cosmos.RationalQubitCarrier | 10/16/0/3/0/0/0/0 |
| `Physics/Quantum/RefinementSubsystemTower.lean` | 2,859 | 94 | 0/0/0/0/0 | HilbertWalk.RefinementSubsystemTower | 2/10/0/0/0/0/0/3 |
| `Physics/Quantum/RibbonCategoryCatalog.lean` | 14,531 | 269 | 4/0/0/0/0 | RibbonCategoryCatalog | 21/10/0/3/0/0/0/1 |
| `Physics/Quantum/Su3GribovDiamond.lean` | 12,659 | 265 | 4/0/0/0/0 | Su3GribovDiamond | 14/10/0/5/0/0/0/1 |
| `Physics/Quantum/TensorCommutingCorrelationFrontier.lean` | 2,634 | 96 | 0/0/0/0/0 | HilbertWalk.TensorCommutingCorrelationFrontier | 8/9/0/0/0/0/0/3 |
| `Physics/Quantum/TerminalPriceList.lean` | 2,729 | 73 | 0/0/0/0/0 | HilbertWalk.TerminalPriceList | 6/7/0/1/0/0/0/2 |
| `Physics/Quantum/TowerTopologicalCompletion.lean` | 3,962 | 114 | 0/0/0/0/0 | HilbertWalk.TowerTopologicalCompletion | 4/12/0/0/0/0/0/3 |
| `Physics/Quantum/U1PhaseSynthesis.lean` | 15,872 | 262 | 0/0/0/7/0 | U1Finite.PhaseSynthesis | 0/9/0/0/0/0/0/0 |
| `Physics/Quantum/U1SelectorBoundary.lean` | 2,468 | 77 | 0/0/0/2/0 | HilbertWalk.U1SelectorBoundary | 3/6/0/1/0/0/0/0 |
| `Physics/Quantum/WeightedFlipChannel.lean` | 4,178 | 107 | 0/1/1/0/0 | OmegaCodex.Cosmos.WeightedFlipChannel | 6/10/0/0/0/0/0/0 |
| `Physics/Quantum/WeylCcrResidual.lean` | 8,173 | 280 | 0/0/0/0/0 | HilbertWalk.WeylCcrResidual | 35/16/0/5/0/5/0/0 |
| `Physics/Quantum/WilsonSpeciesCount.lean` | 14,719 | 308 | 4/1/0/0/0 | WilsonSpeciesCount | 24/10/0/3/0/0/0/0 |
| `Physics/Quantum/WorldCovariantWignerYanase.lean` | 9,865 | 347 | 0/0/0/0/0 | ObserverWorld, WignerYanaseQ10 | 31/15/0/3/0/0/2/3 |
| `Physics/Quantum/WorldRebitHiddenDirection.lean` | 9,126 | 257 | 0/0/0/0/0 | ObserverWorld, RebitQ9 | 20/11/0/2/0/0/2/4 |
| `Physics/Quantum/WorldReconstructionRetraction.lean` | 12,743 | 348 | 0/0/0/1/0 | ObserverWorld, ReconstructionQ12 | 17/20/0/2/0/0/1/0 |
| `Physics/Quantum/WorldWGOCSealedRefusal.lean` | 7,670 | 210 | 0/0/1/0/0 | ObserverWorld, WGOCSealedRefusal | 8/11/0/3/0/0/1/1 |
| `Physics/Relativity/BoxReggeAction.lean` | 15,979 | 363 | 0/0/0/0/0 | WitnessedDifference.BoxReggeAction | 19/23/0/4/0/0/1/0 |
| `Physics/Relativity/BoxSubdivision.lean` | 1,595 | 38 | 0/0/0/0/0 | WitnessedDifference.BoxSubdivision | 6/3/0/0/0/0/2/0 |
| `Physics/Relativity/CosmologicalCouplingReplay.lean` | 15,067 | 279 | 5/0/0/0/0 | CosmologicalCouplingReplay | 10/12/0/0/0/0/0/0 |
| `Physics/Relativity/FieldEquationConstraintReplay.lean` | 15,388 | 288 | 5/0/0/0/0 | FieldEquationConstraintReplay | 12/10/0/0/0/0/0/0 |
| `Physics/Relativity/FiniteQFTAndGravity.lean` | 21,479 | 638 | 0/0/0/0/0 | FiniteQFTAndGravity, Mat4Rat, GRat, GMat2 | 3/64/0/0/0/0/54/0 |
| `Physics/Relativity/GaugeBlackHoleRegularityObstructions.lean` | 13,255 | 293 | 1/0/0/2/0 | GaugeBlackHoleRegularityObstructions | 7/33/0/0/0/0/0/0 |
| `Physics/Relativity/GaugeConnectionMetricChoices.lean` | 9,684 | 260 | 5/0/0/0/0 | GaugeConnectionMetricChoices | 6/32/0/0/0/0/1/0 |
| `Physics/Relativity/GaugeCosmologyWorldlineObstructions.lean` | 11,359 | 259 | 8/0/0/0/0 | GaugeCosmologyWorldlineObstructions | 16/27/0/0/0/0/1/0 |
| `Physics/Relativity/GaugeGravityMeasurementObstructions.lean` | 11,373 | 248 | 7/0/0/0/0 | GaugeGravityMeasurementObstructions | 10/28/0/0/0/0/0/0 |
| `Physics/Relativity/GaugeGroupGravityChecks.lean` | 3,768 | 99 | 8/0/0/0/0 | GaugeGroupGravityChecks | 1/7/0/0/0/0/1/0 |
| `Physics/Relativity/GravityProxyVsReggeSum.lean` | 14,801 | 271 | 1/0/1/0/0 | GravityProxyVsReggeSum | 12/10/0/1/0/0/0/0 |
| `Physics/Relativity/HappyMincut.lean` | 7,316 | 164 | 0/0/0/0/0 | BlackHoles.HappyMincut | 17/2/0/0/0/0/0/0 |
| `Physics/Relativity/LossLedgerAssociativity.lean` | 13,333 | 252 | 7/0/0/0/0 | LossLedgerAssociativity | 10/10/0/2/0/0/0/0 |
| `Physics/Relativity/PatchInterval.lean` | 290 | 5 | 0/0/1/0/0 | — | 0/0/0/0/0/0/0/0 |
| `Physics/Relativity/ReggeWdwCore.lean` | 19,071 | 557 | 0/0/0/0/0 | PhysicsNormalForms | 51/49/0/12/0/0/0/3 |
| `Physics/Relativity/VarietyGraphLean.lean` | 11,786 | 264 | 0/0/0/0/0 | VarietyGraph | 9/16/0/1/0/1/0/0 |
| `README.md` | 671 | 11 | — | — | — |

## Appendix: declaration names per file

Names as written (unqualified; namespace context in per-file table / census JSON with line numbers). `(anonymous)` = instance/example without a name.

### `Physics/Quantum/AmplitudeBridge.lean`
- imports: (none)
- namespaces: `WitnessedDifference.AmplitudeBridge`, `GaussRat`, `RatQ`, `RatQuot`
- def (28): `zero`, `one`, `I`, `add`, `neg`, `sub`, `mul`, `conj`, `normSq`, `denSq`, `star`, `eqRat`, `isPhase`, `npow`, `zpow`, `quadReadout`, `quarticReadout`, `phaseU`, `walkLast`, `amp`, `add`, `eqRatQ`, `one`, `half`, `mk`, `add`, `one`, `half`
- theorem (48): `int_mul_pos`, `int_eq_of_pos_mul_eq`, `eqRat_refl`, `eqRat_symm`, `eqRat_trans`, `eqRat_mul`, `eqRat_star`, `normSq_mul`, `denSq_mul`, `star_mul_self`, `mul_one`, `one_mul`, `mul_assoc`, `mul_comm`, `star_mul`, `isPhase_one`, `isPhase_star`, `isPhase_mul`, `isPhase_iff`, `mul_star_self_eqRat_one`, `npow_isPhase`, `zpow_isPhase`, `zpow_step`, `zpow_pred`, `zpow_add_ofNat`, `zpow_add_negSucc`, `zpow_add`, `quadReadout_phaseBlind`, `quarticReadout_phaseBlind`, `gauge_invariance_does_not_select_the_readout`, `phaseU_unit_norm`, `zpow_phaseU_isPhase`, `zpow_phaseU_add`, `holonomy_gauge_invariant`, `mul_four_rearrange`, `amp_gauge`, `walk_holonomy_gauge_invariant`, `npow_phaseU_mod5_witness`, `npow_star_phaseU_mod5_witness`, `phaseU_zpow_ne_one`, `nat_mul_five_sq`, `nat_sq_mod_five_decomp`, `nat_sq_ne_five_mul_sq`, `int_sq_ne_five_mul_sq`, `phaseU_no_square_root`, `half_add_half`, `no_rational_exponentiation`, `exponentiation_obstruction`
- structure (2): `GaussRat`, `RatQ`
- instance (10): `(anonymous)`, `(anonymous)`, `(anonymous)`, `(anonymous)`, `(anonymous)`, `(anonymous)`, `(anonymous)`, `setoid`, `(anonymous)`, `(anonymous)`
- abbrev (3): `G`, `N`, `RatQuot`

### `Physics/Quantum/AnyonRibbonRacahGauge.lean`
- imports: `Mathlib.Data.Rat.Defs`, `Mathlib.Tactic.Ring`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.NormNum`
- namespaces: `AnyonRibbonRacahGauge`
- def (27): `su2MaxLevel`, `su2LevelRank`, `su2RootOrder`, `su2CentralCharge`, `su2Admissible`, `qphiZero`, `qphiOne`, `qphiPhi`, `qphiPhiInv`, `qphiAdd`, `qphiSub`, `qphiNeg`, `qphiMul`, `racahF00`, `racahF02`, `racahF20`, `racahF22`, `treeWeight0`, `treeWeight2`, `su3ColorCasimirCF`, `su3ColorCasimirCA`, `su3LevelRank`, `su2DualLabel`, `su3DualWeight`, `su2LevelBudgetAdmitted`, `cyclotomicFieldAdmitsSu2Level`, `tfq0044RepoLedger`
- theorem (10): `su2_level_rank_and_root_order_bounds`, `su2_level_central_charge_and_level3_fibonacci_subring`, `qphi_golden_ratio_identities`, `racah_level3_fibonacci_f_matrix_not_euclidean_orthonormal`, `racah_level3_fibonacci_f_matrix_weighted_metric_unitarity`, `su2_level_quantum_dimensions_not_su3_casimirs_fence`, `su2_weight_lattice_rank1_not_su3_rank2_color_fusion_fence`, `su2_vs_su3_level_simple_object_count_separation`, `su2_level_budget_and_field_refusal_predicates`, `tfq0044_su2_level_scope_ledger_fence`
- structure (2): `QPhi`, `Tfq0044ScopeLedger`

### `Physics/Quantum/BooleanValuationVsSimplex.lean`
- imports: `Mathlib.Data.Rat.Defs`, `Mathlib.Tactic.Ring`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.NormNum`
- namespaces: `BooleanValuationVsSimplex`
- def (11): `singletonExtFirst`, `singletonExtLast`, `canStandInForProbabilitySimplex`, `admittedByBooleanValuation`, `admittedByFinNSimplex`, `isOrdinaryRationalSimplex`, `finiteValuationContract`, `signedRepresentationContract`, `probabilitySimplexContract`, `marginalCompatibilityContract`, `tfq0171RepoLedger`
- theorem (10): `boolean_valuation_empty_carrier_and_unnormalized_mass`, `boolean_valuation_disjoint_additivity_and_atom_reconstruction`, `scaled_integer_simplex_grid_vs_rational_simplex_separation`, `signed_valuation_negativity_and_expectation_bound`, `marginal_compatibility_and_local_deterministic_normalization`, `unnormalized_valuation_cannot_stand_in_for_probability_simplex_fence`, `empty_carrier_valuation_rejected_by_fin_n_and_simplex_fence`, `scaled_integer_grid_not_ordinary_rational_simplex_fence`, `sibling_modules_distinct_carrier_contracts_fence`, `tfq0171_unnormalized_valuation_and_simplex_scope_ledger_fence`
- structure (2): `SiblingModuleContract`, `Tfq0171ScopeLedger`
- inductive (2): `FiniteMassCarrierKind`, `SimplexCarrierModel`

### `Physics/Quantum/BornGaussianFrameRays.lean`
- imports: `BornGaussianRationalFrameObstruction`
- namespaces: `BornFinite.GaussianFrames`
- theorem (4): `inner_smul_left`, `nonZero_smul`, `exists_frame_completion`, `frameFunction_smul`

### `Physics/Quantum/BornGaussianParallelogramRigidity.lean`
- imports: `BornGaussianTomographyReduction`
- namespaces: `BornFinite.GaussianTomography`
- def (2): `swapXY`, `cycXYZ`
- theorem (21): `orthoParallelogramZero_add_eq_neg_sub`, `zero_on_plane_partners`, `tomo_e2_eq`, `tomo_e3_eq`, `tomo_e23_eq`, `tomo_e23i_eq`, `plane_x_zero_of_orthoParallelogram`, `zeroWeight_comp_perm`, `orthoParallelogramZero_comp_perm`, `swapXY_nonZero`, `cycXYZ_nonZero`, `swapXY_inner`, `cycXYZ_inner`, `swapXY_add`, `swapXY_sub`, `cycXYZ_add`, `cycXYZ_sub`, `plane_y_zero_of_orthoParallelogram`, `plane_z_zero_of_orthoParallelogram`, `zero_of_orthoParallelogramZero_and_vanishesOnNineRays`, `signed_rigidity_of_orthoParallelogramZero_residual`

### `Physics/Quantum/BornGaussianRationalFrameObstruction.lean`
- imports: `BornGaussRat`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.Ring`
- namespaces: `BornFinite.GaussianFrames`, `GVec`
- def (7): `inner`, `NonZero`, `smul`, `IsFrame`, `IsFrameFunction`, `gv`, `ParityDetermined`
- theorem (12): `nonZero_of_x`, `nonZero_of_y`, `nonZero_of_z`, `frame_e3_110`, `frame_e1_011`, `frame_e2_101`, `frame_111_110`, `frame_tri_110`, `frame_tri_101`, `frame_tri_011`, `class_value`, `parity_class_function_is_third`
- structure (1): `GVec`

### `Physics/Quantum/BornGaussianRationalNoColouring.lean`
- imports: `BornGaussianRationalFrameObstruction`
- namespaces: `BornFinite.GaussianFrames.NoColouring`
- theorem (3): `binary_nonneg`, `orthogonal_pair_bound`, `no_zero_one_frame_function`

### `Physics/Quantum/BornGaussianTomographyReduction.lean`
- imports: `BornGaussianFrameRays`, `Mathlib.Tactic.LinearCombination`
- namespaces: `BornFinite.GaussianTomography`, `GaussRatSqrt3`, `GVecSqrt3`
- def (148): `HermForm3.tr`, `HermForm3.coeffNorm`, `HermForm3.entry12`, `HermForm3.entry13`, `HermForm3.entry23`, `HermForm3.applyVec`, `quadNum`, `normSqVec`, `quadRay`, `rotVec`, `swapXYVec`, `tomo_e1`, `tomo_e2`, `tomo_e3`, `tomo_e12`, `tomo_e13`, `tomo_e23`, `tomo_e12i`, `tomo_e13i`, `tomo_e23i`, `tomographyForm`, `IsZeroWeightFrameFunction`, `VanishesOnNineRays`, `residual`, `IsNonnegFrameFunction`, `IsBoundedOnRays`, `normalizeAtZero`, `HermForm3.zero`, `HermForm3.id`, `HermForm3.add`, `HermForm3.sub`, `HermForm3.smul`, `traceInner`, `rayProj`, `v3NatAux`, `p3PartNatAux`, `v3Nat`, `p3PartNat`, `v3Rat`, `u3Rat`, `detGVec`, `isLead3Coord`, `coordSign3`, `s3`, `witness_111`, `witness_div_four_shell`, `witness_div_eight_shell`, `exoticQi3`, `distSqVec`, `IsArchimedeanContinuousAt`, `perturbPosInt`, `perturbNegInt`, `perturbPosRay`, `perturbNegRay`, `zero`, `one`, `invSqrt3`, `ofGaussRat`, `add`, `mul`, `conj`, `ofGVec`, `smul`, `inner`, `normSqRat`, `NonZero`, `IsFrameSqrt3`, `IsZeroWeightFrameFunctionSqrt3`, `witness_111_unit_sqrt3`, `witness_111_sqrt3`, `frameSqrt3_p`, `frameSqrt3_q`, `GaussRatSqrt3.invSqrtP`, `GaussRatSqrt3.mulP`, `GVecSqrt3.smulP`, `GVecSqrt3.innerP`, `GVecSqrt3.normSqRatP`, `IsFrameSqrtP`, `fourSquarePartnerP`, `fourSquarePartnerQ`, `witness_p7`, `witness_p7_v0`, `witness_p7_w0`, `frameSqrt7_p`, `frameSqrt7_q`, `IsLinearOnHermForm3`, `FactorsThroughRayProjLinear`, `v7NatAux`, `p7PartNatAux`, `v7Nat`, `p7PartNat`, `isQrMod7`, `chi7Nat`, `v7Rat`, `u7Rat`, `isLead7Coord`, `coordSign7`, `s7`, `exoticQi7`, `combResidual37`, `perturb7PosInt`, `perturb7NegInt`, `perturb7PosRay`, `perturb7NegRay`, `IsZeroWeightFrameFunctionSqrtP`, `exoticComb37`, `vpNatAux`, `ppPartNatAux`, `vpNat`, `ppPartNat`, `chiPNat`, `vpRat`, `upRat`, `isLeadPCoord`, `coordSignP`, `sp`, `isQrModP`, `witness_p11`, `combResidual3_7_11`, `witness_p11_v0`, `witness_p11_w0`, `frameSqrt11_p`, `frameSqrt11_q`, `finCombResidual`, `finL1Norm`, `finExoticComb`, `inertSystem37`, `GVec.add`, `GVec.sub`, `rotPairU`, `rotPairV`, `SatisfiesOrthoParallelogramZero`, `IsCoordSignSymmetric`, `hermCross`, `eqWitness3`, `eqWitness3Neg`, `eqWitness7`, `eqWitness7Neg`, `eqWitness11`, `eqWitness11Neg`, `eqOrtho`, `pironStep`, `pironPartner`, `meridianOrtho`, `pythagEqRot`, `IsArchimedeanContinuousEverywhere`, `eqTangentStep`, `kelvinEq`
- theorem (556): `HermForm3.ext`, `inner_applyVec_im_zero`, `inner_applyVec_re_eq_quadNum`, `inner_self_eq_normSqVec`, `normSqVec_nonneg`, `normSqVec_pos_of_nonZero`, `normSqVec_ne_zero_of_nonZero`, `quadNum_smul`, `normSqVec_smul`, `quadRay_smul`, `inner_rotVec`, `inner_swapXYVec`, `inner_eq_zero_symm`, `u_adjG_ud_diag`, `u_adjG_ud_offdiag`, `inner_applyVec_orthogonal_weighted_sum`, `quadNum_orthogonal_weighted_sum`, `quadRay_frame_sum`, `quadRay_isFrameFunction`, `frame_tomo_std`, `tomo_e1_nonZero`, `tomo_e2_nonZero`, `tomo_e3_nonZero`, `tomo_e12_nonZero`, `tomo_e13_nonZero`, `tomo_e23_nonZero`, `tomo_e12i_nonZero`, `tomo_e13i_nonZero`, `tomo_e23i_nonZero`, `quadRay_tomo_e1`, `quadRay_tomo_e2`, `quadRay_tomo_e3`, `quadRay_tomo_e12`, `quadRay_tomo_e13`, `quadRay_tomo_e23`, `quadRay_tomo_e12i`, `quadRay_tomo_e13i`, `quadRay_tomo_e23i`, `tomography_matches_nine_rays`, `tomography_trace_one`, `tomography_isFrameFunction`, `tomography_unique`, `tomographyForm_quadRay`, `zeroWeight_smul`, `residual_is_zero_weight`, `residual_vanishes_on_nine_rays`, `tomographyForm_eq_zero_of_vanishes`, `signed_rigidity_iff_zero_residual`, `nonneg_frameFunction_bounds`, `abs_two_mul_le_sum_sq`, `abs_two_re_inner_le`, `abs_two_im_inner_le`, `abs_mul_nonneg_le`, `abs_two_coeff_mul_le`, `abs_quadNum_le`, `abs_quadRay_le`, `coeffNorm_nonneg`, `nonneg_residual_is_bounded`, `one_sided_lower_bound_implies_upper_bound`, `nonneg_rigidity_iff_bounded_zero_residual`, `gaussian_norm_div_four_witness`, `gaussian_norm_eight_primitive_witness`, `sq_emod_four`, `sq_add_sq_emod_four`, `sq_add_sq_emod_two`, `gaussian_coord_norm_mod_four`, `primitive_gaussian_norm_mod_four_iff`, `normSqVec_zero`, `quadNum_zero`, `quadRay_zero`, `normalizeAtZero_zero`, `normalizeAtZero_of_nonZero`, `normalizeAtZero_isFrameFunction`, `eq_quadRay_all_of_zero_at_zero`, `traceInner_comm`, `traceInner_add_right`, `traceInner_sub_left`, `traceInner_smul_right`, `traceInner_id_right`, `traceInner_self_nonneg`, `traceInner_self_eq_zero_iff`, `traceInner_ext`, `traceInner_rayProj`, `rayProj_smul`, `rayProj_tr`, `rayProj_frame_sum`, `rayProj_nine_rays_span_hermForm3`, `v3NatAux_spec`, `v3Nat_spec`, `p3PartNatAux_mod_three_ne_zero`, `p3PartNat_mod_three_ne_zero`, `p3PartNat_pos`, `pow_three_mul_unique`, `v3Nat_p3PartNat_eq_of_pow_mul`, `mul_mod_three_ne_zero`, `sq_mod_three_eq_one`, `mod_three_eq_of_mul_eq`, `v3Nat_p3PartNat_mul`, `v3Nat_add_of_lt`, `v3Nat_add_gt_imp_eq_and_mod_three`, `v3Nat_add_ge_min`, `sq_add_sq_mod_three_eq_zero_iff`, `v3Nat_sq_add_sq_even`, `rat_pos_eq_natAbs_div_den`, `v3Rat_u3Rat_of_nat_div`, `v3Rat_natCast`, `u3Rat_natCast`, `u3Rat_values_of_pos`, `u3Rat_sq_of_pos`, `u3Rat_ne_zero_of_pos`, `v3Rat_mul`, `u3Rat_mul`, `v3Rat_add_of_lt`, `v3Rat_add_gt_imp_eq_and_u3Rat_cancel`, `v3Rat_add_ge_min`, `rat_sq_eq_natAbs_sq_div_den_sq`, `v3Rat_normSq_even`, `four_term_v3Rat_cancel`, `detGVec_normSq_of_frame`, `frame_v3Rat_sum_even`, `ortho_coord_identity_x`, `normSqVec_rotVec`, `pos_of_v3Rat_mod_two_ne_zero`, `v3Rat_add_gt_of_nonneg`, `exists_lead3Coord_of_odd`, `lead3Coord_x_ortho_imp`, `lead3Coord_x_ortho_iff`, `isLead3Coord_rotVec_x`, `coordSign3_rotVec_x`, `isLead3Coord_rotVec_y`, `coordSign3_rotVec_y`, `lead3Coord_y_ortho_imp`, `lead3Coord_y_ortho_iff`, `lead3Coord_z_ortho_imp`, `s3_orthogonal_odd_cancel`, `s3_eq_zero_of_even`, `s3_isZeroWeightFrameFunction`, `zeroWeightFrameFunction_smul`, `s3_smul`, `coordSign3_values`, `s3_values`, `s3_abs_le_one`, `s3_isBoundedOnRays`, `s3_eq_zero_of_normSqVec_natCast`, `s3_eq_of_lead3Coord_x`, `s3_vanishes_on_nine_rays`, `witness_111_primitive`, `witness_111_nonZero`, `witness_111_normSq`, `s3_witness_111`, `witness_div_four_shell_primitive`, `witness_div_four_shell_nonZero`, `witness_div_four_shell_normSq`, `s3_witness_div_four_shell`, `witness_div_eight_shell_primitive`, `witness_div_eight_shell_nonZero`, `witness_div_eight_shell_normSq`, `s3_witness_div_eight_shell`, `exists_nonzero_bounded_zero_residual`, `not_signed_quadratic_rigidity`, `not_nonneg_quadratic_rigidity`, `exoticQi3_values`, `exoticQi3_bounds`, `exoticQi3_isFrameFunction`, `exoticQi3_isNonnegFrameFunction`, `exoticQi3_not_quadratic`, `rayProj_witness_111_decomp`, `quadRay_witness_111_kernel_relation`, `s3_witness_111_kernel_separation`, `v3Nat_nine_mul_sq_add_three`, `v3Nat_nine_mul_sq_ge_two`, `s3_eq_of_lead3Coord_y`, `perturbPosRay_nonZero`, `perturbNegRay_nonZero`, `GVec_ext`, `three_mul_gaussRat_ne_zero`, `smul_three_mul_perturbPosRay`, `smul_three_mul_perturbNegRay`, `s3_perturbPosInt`, `s3_perturbNegInt`, `s3_perturbPosRay`, `s3_perturbNegRay`, `exoticQi3_perturbPosRay`, `exoticQi3_perturbNegRay`, `distSqVec_perturbPosRay_tomo_e1`, `distSqVec_perturbNegRay_tomo_e1`, `exists_nat_pos_inv_three_sq_lt`, `s3_oscillates_near_tomo_e1`, `not_archimedeanContinuousAt_s3_tomo_e1`, `not_archimedeanContinuousAt_exoticQi3_tomo_e1`, `s3_coeff_zero_of_archimedeanContinuousAt_tomo_e1`, `distSqVec_tomo_e1_eq`, `normSqVec_add_distSqVec_tomo_e1_ge_half`, `y_z_normSq_le_distSqVec_tomo_e1`, `mul_abs_two_mul_le_weighted_sq`, `mul_abs_two_re_inner_le_weighted`, `mul_abs_two_im_inner_le_weighted`, `abs_quadNum_sub_d1_mul_normSqVec_le`, `archimedeanContinuousAt_quadRay_tomo_e1`, `quadRay_add_smul_s3_archimedeanContinuousAt_tomo_e1_iff`, `no_unit_norm_smul_witness_111_in_qi3`, `witness_111_unit_sqrt3_normSq`, `isFrameSqrt3_witness_111_even_norms`, `zero_on_witness_111_of_sqrt3_even_v3_vanishing`, `no_s3_even_v3_extension_to_sqrt3`, `unit_norm_in_sqrtP_of_normSqVec_eq`, `fourSquarePartner_ortho_and_normSqRatP`, `isFrameSqrt7_witness_p7_norms`, `quadRay_factorsThroughRayProjLinear`, `zero_of_vanishesOnNineRays_and_factorsThroughRayProjLinear`, `not_factorsThroughRayProjLinear_s3`, `quadratic_rigidity_iff_factorsThroughRayProjLinear`, `v7NatAux_spec`, `v7Nat_spec`, `p7PartNatAux_mod_seven_ne_zero`, `p7PartNat_mod_seven_ne_zero`, `p7PartNat_pos`, `pow_seven_mul_unique`, `v7Nat_p7PartNat_eq_of_pow_mul`, `mul_mod_seven_ne_zero`, `chi7Nat_mod_seven`, `chi7Nat_values`, `chi7Nat_sq`, `chi7Nat_mul`, `chi7Nat_eq_of_mul_eq`, `chi7Nat_add_cancel`, `v7Nat_p7PartNat_mul`, `v7Nat_add_of_lt`, `v7Nat_add_gt_imp_eq_and_mod_seven`, `v7Nat_add_ge_min`, `sq_add_sq_mod_seven_eq_zero_iff`, `v7Nat_sq_add_sq_even`, `v7Rat_u7Rat_of_nat_div`, `v7Rat_natCast`, `u7Rat_natCast`, `u7Rat_values_of_pos`, `u7Rat_sq_of_pos`, `v7Rat_mul`, `u7Rat_mul`, `v7Rat_add_of_lt`, `v7Rat_add_gt_imp_eq_and_u7Rat_cancel`, `v7Rat_add_ge_min`, `v7Rat_normSq_even`, `four_term_v7Rat_cancel`, `frame_v7Rat_sum_even`, `pos_of_v7Rat_mod_two_ne_zero`, `v7Rat_add_gt_of_nonneg`, `exists_lead7Coord_of_odd`, `lead7Coord_x_ortho_imp`, `lead7Coord_x_ortho_iff`, `isLead7Coord_rotVec_x`, `coordSign7_rotVec_x`, `isLead7Coord_rotVec_y`, `coordSign7_rotVec_y`, `lead7Coord_y_ortho_imp`, `lead7Coord_y_ortho_iff`, `lead7Coord_z_ortho_imp`, `s7_orthogonal_odd_cancel`, `s7_eq_zero_of_even`, `s7_isZeroWeightFrameFunction`, `s7_smul`, `coordSign7_values`, `s7_values`, `s7_abs_le_one`, `s7_isBoundedOnRays`, `s7_eq_zero_of_normSqVec_natCast`, `s7_eq_of_lead7Coord_x`, `s7_eq_of_lead7Coord_y`, `s7_vanishes_on_nine_rays`, `witness_p7_primitive`, `witness_p7_nonZero`, `witness_p7_normSq`, `s7_witness_111`, `s3_witness_p7`, `s7_witness_p7`, `s3_s7_dual_on_witnesses`, `exoticQi7_values`, `exoticQi7_bounds`, `exoticQi7_isFrameFunction`, `exoticQi7_isNonnegFrameFunction`, `exoticQi7_not_quadratic`, `combResidual37_isZeroWeightFrameFunction`, `combResidual37_vanishes_on_nine_rays`, `combResidual37_isBoundedOnRays`, `combResidual37_witness_111`, `combResidual37_witness_p7`, `s3_s7_linearIndependent`, `perturb7PosRay_nonZero`, `perturb7NegRay_nonZero`, `seven_mul_gaussRat_ne_zero`, `smul_seven_mul_perturb7PosRay`, `smul_seven_mul_perturb7NegRay`, `v7Nat_forty_nine_mul_sq_add_seven`, `v7Nat_forty_nine_mul_sq_ge_two`, `s7_perturb7PosInt`, `s7_perturb7NegInt`, `s7_perturb7PosRay`, `s7_perturb7NegRay`, `forty_nine_mul_sq_add_seven_mod_three_ne_zero`, `v3Nat_forty_nine_mul_sq_add_seven`, `s3_perturb7PosInt`, `s3_perturb7NegInt`, `s3_perturb7PosRay`, `s3_perturb7NegRay`, `v7Nat_nine_mul_seven_mul_sq_add_three`, `s7_perturbPosInt_seven_mul`, `s7_perturbNegInt_seven_mul`, `s7_perturbPosRay_seven_mul`, `s7_perturbNegRay_seven_mul`, `distSqVec_perturb7PosRay_tomo_e1`, `distSqVec_perturb7NegRay_tomo_e1`, `s3_s7_selective_oscillation_near_tomo_e1`, `not_archimedeanContinuousAt_s7_tomo_e1`, `not_archimedeanContinuousAt_exoticQi7_tomo_e1`, `combResidual37_coeffs_zero_of_archimedeanContinuousAt_tomo_e1`, `quadRay_add_combResidual37_archimedeanContinuousAt_tomo_e1_iff`, `no_unit_norm_smul_witness_p7_in_qi3`, `zero_on_witness_p7_of_sqrt7_even_v7_vanishing`, `no_s7_even_v7_extension_to_sqrt7`, `joint_sqrt3_sqrt7_even_valuation_eliminates_combResidual37`, `not_factorsThroughRayProjLinear_s7`, `factorsThroughRayProjLinear_combResidual37_iff`, `rayProj_witness_p7_decomp`, `quadRay_witness_p7_kernel_relation`, `s7_witness_p7_kernel_separation`, `cross_prime_frame_partner_norm_valuations_even`, `exoticComb37_isFrameFunction`, `abs_combResidual37_le`, `exoticComb37_isNonnegFrameFunction`, `exoticComb37_quadratic_iff`, `exoticComb37_archimedeanContinuousAt_tomo_e1_iff`, `vpNatAux_three`, `ppPartNatAux_three`, `vpNat_three`, `ppPartNat_three`, `vpNatAux_seven`, `ppPartNatAux_seven`, `vpNat_seven`, `ppPartNat_seven`, `chiPNat_three`, `chiPNat_seven`, `vpRat_three`, `upRat_three`, `vpRat_seven`, `upRat_seven`, `isLeadPCoord_three`, `coordSignP_three`, `isLeadPCoord_seven`, `coordSignP_seven`, `sp_three_eq_s3`, `sp_seven_eq_s7`, `chiPNat_values`, `upRat_values`, `coordSignP_values`, `sp_values`, `sp_abs_le_one`, `sp_isBoundedOnRays`, `vpNat_one_of_ge_two`, `ppPartNat_one_of_ge_two`, `vpNat_two_of_ge_three`, `vpRat_natCast`, `upRat_natCast`, `sp_eq_zero_of_even`, `sp_eq_zero_of_normSqVec_natCast`, `sp_eq_of_leadPCoord_x`, `sp_vanishes_on_nine_rays`, `isQrModP_mod`, `chiPNat_eq_ite_isQrModP`, `chiPNat_mod_p`, `inertPrimeSpec_three`, `inertPrimeSpec_seven`, `inertPrimeSpec_eleven`, `inertPrimeSpec_pos`, `inertPrimeSpec_ge_two`, `vpNatAux_spec`, `vpNat_spec`, `ppPartNatAux_mod_p_ne_zero`, `ppPartNat_mod_p_ne_zero`, `ppPartNat_pos`, `pow_p_mul_unique`, `vpNat_ppPartNat_eq_of_pow_mul`, `mul_mod_p_ne_zero`, `chiPNat_sq`, `chiPNat_mul`, `chiPNat_eq_of_mul_eq`, `chiPNat_add_cancel`, `vpNat_ppPartNat_mul`, `vpNat_add_of_lt`, `vpNat_add_gt_imp_eq_and_mod_p`, `vpNat_add_ge_min`, `sq_add_sq_mod_p_eq_zero_iff`, `vpNat_sq_add_sq_even`, `vpRat_upRat_of_nat_div`, `upRat_values_of_pos`, `upRat_sq_of_pos`, `vpRat_mul`, `upRat_mul`, `vpRat_add_of_lt`, `vpRat_add_gt_imp_eq_and_upRat_cancel`, `vpRat_add_ge_min`, `vpRat_normSq_even`, `four_term_vpRat_cancel`, `frame_vpRat_sum_even`, `pos_of_vpRat_mod_two_ne_zero`, `vpRat_add_gt_of_nonneg`, `exists_leadPCoord_of_odd`, `leadPCoord_x_ortho_imp`, `leadPCoord_x_ortho_iff`, `isLeadPCoord_rotVec_x`, `coordSignP_rotVec_x`, `isLeadPCoord_rotVec_y`, `coordSignP_rotVec_y`, `leadPCoord_y_ortho_imp`, `leadPCoord_y_ortho_iff`, `leadPCoord_z_ortho_imp`, `sp_orthogonal_odd_cancel`, `sp_isZeroWeightFrameFunction`, `sp_smul`, `sp11_isZeroWeightFrameFunction`, `witness_p11_primitive`, `witness_p11_nonZero`, `witness_p11_normSq`, `s3_witness_p11`, `s7_witness_p11`, `sp11_witness_111`, `sp11_witness_p7`, `sp11_witness_p11`, `s3_s7_sp11_dual_on_three_witnesses`, `combResidual3_7_11_isZeroWeightFrameFunction`, `combResidual3_7_11_vanishes_on_nine_rays`, `s3_s7_sp11_linearIndependent`, `factorsThroughRayProjLinear_combResidual3_7_11_iff`, `rayProj_witness_p11_decomp`, `quadRay_witness_p11_kernel_relation`, `sp11_witness_p11_kernel_separation`, `isFrameSqrt11_witness_p11_norms`, `three_prime_frame_partner_norm_valuations_even`, `finL1Norm_nonneg`, `finCombResidual_eq_zero_of_all_zero`, `finCombResidual_eq_zero_of_coeffs_zero`, `finCombResidual_smul_coeffs`, `finCombResidual_eq_coeff_of_single_one`, `finCombResidual_isZeroWeightFrameFunction`, `finCombResidual_vanishes_on_nine_rays`, `abs_finCombResidual_le_finL1Norm`, `finCombResidual_isBoundedOnRays`, `finExoticComb_isFrameFunction`, `finExoticComb_isNonnegFrameFunction`, `finCombResidual_witness`, `inertPrimeResidualSystem_linearIndependent`, `finExoticComb_quadratic_iff`, `finCombResidual_coeffs_zero_of_archimedeanContinuousAt_tomo_e1`, `quadRay_add_finCombResidual_archimedeanContinuousAt_tomo_e1_iff`, `finExoticComb_archimedeanContinuousAt_tomo_e1_iff`, `factorsThroughRayProjLinear_finCombResidual_iff`, `joint_field_extension_eliminates_finCombResidual`, `finCombResidual_inertSystem37_eq_combResidual37`, `inner_add_left`, `inner_add_right`, `inner_sub_left`, `inner_sub_right`, `inner_smul_right`, `gvec_eq_zero_of_not_nonZero`, `nonZero_of_normSqVec_pos`, `gaussRat_normSq_pos_of_ne_zero`, `gaussRat_normSq_star`, `gaussRat_normSq_neg`, `inner_rotPairU_rotPairV_eq_zero`, `normSqVec_add_eq_normSqVec_sub_of_ortho`, `normSqVec_rotPairU`, `normSqVec_rotPairV`, `isFrame_rotPair`, `frameFunction_rotPair_sum`, `zeroWeight_rotPair_sum`, `quadNum_add_quadNum_sub`, `normSqVec_mul_quadRay`, `rayProj_ortho_add_sub`, `factorsThroughRayProjLinear_ortho_add_sub`, `factorsThroughRayProjLinear_smul`, `satisfiesOrthoParallelogramZero_of_factorsThroughRayProjLinear`, `sp_eq_of_coord_normSq_eq`, `sp_isCoordSignSymmetric`, `s3_isCoordSignSymmetric`, `s7_isCoordSignSymmetric`, `sp_vanishes_on_coord_axes`, `zero_of_coordSignSymmetric_and_orthoParallelogram`, `s3_not_satisfiesOrthoParallelogramZero`, `s7_not_satisfiesOrthoParallelogramZero`, `sp11_not_satisfiesOrthoParallelogramZero`, `inner_hermCross_left`, `inner_hermCross_right`, `normSqVec_hermCross_of_ortho`, `isFrame_hermCross`, `nonneg_eq_zero_on_perp_of_pole_one`, `sp_eq_of_x_zero_leadPCoord_y`, `eqWitness_nonZero`, `quadRay_rayProj_tomo_e1_of_x_zero`, `quadRay_rayProj_tomo_e1_isNonnegFrameFunction`, `sp_eqWitness_values`, `pure_pole_e1_nonneg_eliminates_combResidual3_7_11`, `inner_tomo_e1_of_x_zero`, `normSqVec_eqOrtho_of_x_zero`, `inner_eqOrtho_self`, `normSqVec_add_tomo_e1_of_x_zero`, `isFrame_piron_base`, `pironStep_eq_rotPairU`, `pironPartner_eq_rotPairV`, `piron_frame_sum_identity`, `piron_descent_le_of_pole_one`, `meridian_complement_of_pole_one`, `pythagEqRot_x_zero`, `normSqVec_pythagEqRot`, `quadRay_rayProj_e1_pythagEqRot`, `distSqVec_pironStep_inv_nat`, `exists_pironStep_within_delta`, `zero_of_nonneg_zeroWeightFrameFunction`, `archimedeanContinuousAt_const`, `archimedeanContinuousAt_smul_pos`, `archimedeanContinuousAt_add`, `archimedeanContinuousAt_sub`, `nonneg_continuous_rigidity_iff_continuous_bounded_zero_residual`, `smul_rat_smul_rat`, `eqOrtho_smul_rat`, `eqOrtho_eqOrtho_of_x_zero`, `pythagEqRot_one_eq_eqOrtho`, `pythagEqRot_one_twice_of_x_zero`, `pironStep_eq_add_eqTangentStep`, `eqTangentStep_x_zero`, `normSqVec_eqTangentStep_of_x_zero`, `eqTangentStep_nonZero_of_x_zero`, `eqOrtho_eqTangentStep_of_x_zero`, `eqTangentStep_comp_of_x_zero`, `eqTangentStep_cancel_of_x_zero`, `eqTangentStep_one_one_of_x_zero`, `piron_radial_scale_le_of_pole_one`, `piron_two_step_eqOrtho_le_of_pole_one`, `frameFunction_smul`, `kelvinEq_x_zero`, `normSqVec_kelvinEq`, `kelvinEq_nonZero`, `smul_meridianOrtho_eq_add_kelvinEq`, `meridian_kelvin_complement_of_pole_one`, `piron_radial_inv_scale_ge_of_pole_one`, `pythagEqRot_eq_eqTangentStep_of_two_le`, `eqTangentStep_pythagEqRot_neg_of_x_zero`, `pythagEqRot_sandwich_of_pole_one`, `distSqVec_radial_scale`, `exists_pythagEqRot_radial_within_delta`, `pythagEqRot_archimedean_squeeze_of_pole_one`, `sp_e1_add_eq_of_normSqVec_eq`, `sp_e1_add_pythagEqRot_eq`, `s3_pythagEqRot_invariant_tomo_e23`, `s7_pythagEqRot_invariant_v7`, `sp11_pythagEqRot_invariant_v11`, `orthoParallelogram_at_e1_iff_zero_of_pythagEqRot_one_invariant`, `nonneg_pole_perturbation_vanishes_on_equator`
- structure (5): `HermForm3`, `GaussRatSqrt3`, `GVecSqrt3`, `InertPrimeSpec`, `InertPrimeResidualSystem`
- instance (6): `(anonymous)`, `(anonymous)`, `(anonymous)`, `(anonymous)`, `(anonymous)`, `(anonymous)`
- abbrev (1): `IsOnePlusIPrimitive`

### `Physics/Quantum/BornHermitianCarrier.lean`
- imports: `BornEffectValuation`, `BornGaussRat`, `Mathlib.Data.Matrix.Basic`, `Mathlib.Data.Matrix.Mul`, `Mathlib.Data.Matrix.Basis`, `Mathlib.LinearAlgebra.Matrix.Trace`, `Mathlib.LinearAlgebra.Matrix.ConjTranspose`, `Mathlib.Algebra.Star.Pi`, `Mathlib.Algebra.Order.BigOperators.Ring.Finset`, `Mathlib.Algebra.Order.Ring.Unbundled.Basic`, `Mathlib.Algebra.Order.Floor.Semiring`, `Mathlib.Data.Rat.Floor`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.Positivity`, `Mathlib.Tactic.FieldSimp`, `Mathlib.Tactic.Ring`, `Mathlib.Tactic.Abel`
- namespaces: `BornFinite.HermitianCarrier`
- def (6): `vnorm`, `hf`, `PsdH`, `space`, `P`, `repMatrix`
- theorem (42): `vnorm_nonneg`, `vnorm_eq_zero_iff`, `vnorm_zero`, `vnorm_pos`, `normSq_le_vnorm`, `hf_add`, `hf_sub`, `hf_neg`, `hf_smul`, `hf_zero`, `hf_one`, `hf_eq_sum_sum`, `space_le`, `space_u`, `effect_iff`, `effect_iff'`, `re_star_mul_mul_le`, `abs_hf_le`, `order_unit`, `star_dot_eq_sum`, `dot_vecMulVec_star`, `hf_vecMulVec_star`, `normSq_dot_le`, `hf_rankOne`, `rankOne_effect`, `repMatrix_apply`, `repMatrix_re`, `repMatrix_im`, `trace_mul_eq_sum`, `re_trace_mul`, `single_eq_smul_add_smul`, `trace_rep`, `re_trace_mul_single_one`, `re_trace_mul_single_I`, `rep_unique`, `dot_eq_trace`, `hf_eq_re_trace`, `star_dot_mulVec`, `hf_conjTranspose`, `re_trace_mul_conjTranspose`, `hf_eq_zero_of_skew`, `skew_le_zero_and_ge`

### `Physics/Quantum/BornHermitianTraceRepresentation.lean`
- imports: `BornLinearExtension`, `BornHermitianCarrier`, `BornHermitianPsdDecomposition`
- namespaces: `BornFinite.HermitianCarrier`
- def (6): `ext`, `density`, `traceWith`, `ofState`, `bornValuation`, `pureZero`
- theorem (30): `space_isOrderUnit`, `ext_effect`, `ext_one`, `ext_nonneg`, `ext_eq_re_trace`, `density_effect`, `density_re_trace`, `density_psd`, `ext_skew_zero`, `single_conjTranspose`, `single_neg_eq`, `skew_single_sub`, `skew_single_I_add`, `density_hermitian`, `density_trace`, `traceWith_apply`, `density_unique`, `born_representation`, `density_is_state`, `born_rule`, `ofState_density`, `re_trace_mul_nonneg_of_effect`, `bornValuation_apply`, `bornValuation_density`, `state_valuation_correspondence`, `density_hasGram`, `re_trace_single_zero_mul`, `re_apply_zero_zero_eq_hf`, `pureZero_apply`, `pureZero_density`

### `Physics/Quantum/BornPairingBoundary.lean`
- imports: `HWKernel`, `HilbertWalkPhaseBlindPresentation`
- namespaces: `HilbertWalk.BornPairingBoundary`
- def (9): `pair`, `indicator`, `quartic`, `psi21`, `UniquenessDischarged`, `hostSupplies`, `bornNonUniquenessHost`, `BornNonUniquenessDischarged`, `l5aProvenance`
- theorem (10): `pairing_exists`, `quartic_nonneg`, `quartic_rival`, `pair_linear_effect`, `pair_linear_state`, `weights_pinned`, `quartic_not_proportional`, `uniqueness_not_discharged`, `born_nonuniqueness_open`, `born_pairing_boundary`
- structure (2): `GleasonPack`, `BornNonUniquenessPack`

### `Physics/Quantum/BuildabilitySetS.lean`
- imports: (none)
- namespaces: `InterferenceNonL1Resource`
- def (9): `satisfies_Set_S`, `is_useful_quantum_computer`, `eval_set_s`, `canonical_model`, `witness_drop_s1`, `witness_drop_s2`, `witness_drop_s3`, `witness_drop_s4`, `l5aProvenance`
- theorem (10): `useful_qc_iff_set_S`, `setS_satisfiable`, `s1_necessary`, `s2_necessary`, `s3_necessary`, `s4_necessary`, `drop_s1_witness_audit`, `drop_s2_witness_audit`, `drop_s3_witness_audit`, `drop_s4_witness_audit`
- structure (1): `DeviceModel`

### `Physics/Quantum/CHSHNormAdmission.lean`
- imports: `Mathlib.Analysis.InnerProductSpace.OfNorm`, `Mathlib.Analysis.Normed.Lp.ProdLp`, `Mathlib.Tactic`
- namespaces: `CHSHNormAdmission`, `HexagonPlane`
- def (43): `UnitEffect`, `continuousEffect`, `chsh`, `Parallelogram`, `reconstructedInnerProduct`, `probability`, `Sign`, `effect`, `UpperParallelogram`, `BitSymmetry`, `PtolemyInequality`, `reconstructedInnerProduct_of_upperParallelogram`, `SO2PlaneInvariant`, `RadialAxisHomogeneous`, `SO2TwoModeReversibility`, `reconstructedInnerProduct_of_so2TwoModeReversibility`, `BirkhoffJamesOrthogonal`, `BirkhoffJamesSymmetry`, `spinFactorProd`, `spinFactorTraceNormSq`, `jordanHermitianDim`, `InformationCausalityQuadratic`, `ApolloniusIdentity`, `schoenbergFourPointForm`, `FrechetIdentity`, `PositiveOrthant2D`, `qsqrt2Eval`, `qsqrt2ConjEval`, `qsqrt2BornReadout`, `qsqrt2ConjReadout`, `qsqrt2ConvexReadout`, `qsqrt2HadamardPlus`, `qsqrt2HadamardMinus`, `cayleyMengerFourPointDet`, `polarizedOverlap`, `IsSelfAdjointReflection`, `FickenSymmetry`, `hexagonNorm`, `hexagonRot`, `hexagonBJ`, `equivProd`, `addGroupNorm`, `qsqrt2GeneralReadout`
- theorem (101): `unitEffect_iff_dual_bound`, `correlator_bound`, `dual_sum_difference_bound`, `algebraic_bound`, `chsh_sq_le_eight`, `chsh_le_two_sqrt_two`, `reconstructed_polarization`, `inner_product_implies_parallelogram`, `probability_nonnegative`, `probability_normalized`, `marginal_alice`, `marginal_bob`, `probability_recovers_correlator`, `deterministic_local_bound`, `positive_mixture_bound`, `l1_effect_plus`, `l1_effect_minus`, `l1_pr_witness`, `l1_fails_parallelogram`, `linfty_effect_first`, `linfty_effect_second`, `linfty_pr_witness`, `l2_effect`, `l2_norm_sq`, `l2_parallelogram`, `l2_upper_bound`, `l2_witness_effects`, `l2_attainment`, `bitSymmetry_of_normedSpace`, `parallelogram_of_upperParallelogram`, `reconstructed_polarization_of_upperParallelogram`, `chsh_le_two_sqrt_two_of_upperParallelogram`, `l2_upper_parallelogram`, `l2_bit_symmetry`, `l1_fails_upper_parallelogram`, `l1_fails_ptolemy`, `linfty_fails_ptolemy`, `polar_so2_alignment`, `so2_invariant_norm_sq_eq_euclidean`, `upperParallelogram_of_so2TwoModeReversibility`, `parallelogram_of_so2TwoModeReversibility`, `chsh_le_two_sqrt_two_of_so2TwoModeReversibility`, `l2_so2_norm_sq_invariant`, `l2_so2TwoModeReversibility`, `l1_fails_so2TwoModeReversibility`, `l1_fails_birkhoff_james_symmetry`, `holder_self_dual_iff_p_eq_two`, `spinFactor_comm`, `spinFactor_jordan_identity`, `spinFactor_trace_parallelogram`, `jordanHermitianDim_bipartite_defect`, `localTomography_iff_d_eq_two`, `chsh_sq_le_four_mul_sum_sq`, `chsh_sq_le_eight_of_informationCausality`, `local_box_informationCausality`, `pr_box_violates_informationCausality`, `chsh_le_two_sqrt_two_of_informationCausality`, `rac_quadratic_bound_of_parallelogram`, `informationCausality_of_parallelogram`, `birkhoff_james_iff_inner_eq_zero_of_parallelogram`, `birkhoff_james_symm_of_parallelogram`, `l2_birkhoff_james_iff_inner_eq_zero`, `l2_birkhoff_james_symmetry`, `apollonius_iff_parallelogram`, `l1_fails_apollonius`, `l2_schoenberg_four_point_negative_type`, `l1_fails_schoenberg_four_point_negative_type`, `frechet_iff_parallelogram`, `l1_fails_frechet`, `ficken_symm_of_parallelogram`, `l1_fails_ficken_symm`, `isosceles_iff_pythagorean_of_parallelogram`, `l1_isosceles_without_pythagorean`, `euler_four_square_identity`, `hopf_fibration_bloch_norm_identity`, `schur_complement_gram_psd_iff_tsirelson`, `positive_orthant_self_dual`, `qsqrt2_galois_conjugate_hadamard_conservation`, `qsqrt2_galois_conjugate_state_divergence`, `quartic_rival_breaks_hadamard_conservation`, `l2_cayley_menger_four_point_zero`, `l1_fails_cayley_menger_four_point`, `schur_hadamard_product_psd`, `l1_cosine_gram_fails_psd`, `landau_chsh_sq_commutator_identity`, `selfAdjointReflection_norm_le`, `landau_chsh_operator_norm_sq_le_eight`, `ficken_symm_implies_birkhoff_james_symm`, `ficken_symm_implies_homogeneous_isosceles`, `hexagon_radon_reciprocity_without_ficken_reaches_three`, `hexagon_norm_laws`, `hexagonBJ_symm`, `hexagon_birkhoff_james_symmetry`, `qsqrt2_hadamard_quadratic_family_and_monotonicity_squeeze`, `qsqrt2_hadamard_family_positive_squeeze_selects_sqrt2`, `three_sector_norm_conservation_implies_quadratic_additivity`, `three_sector_norm_conservation_nonneg_normalized_implies_born`, `hadamard_conservation_implies_sqrt2_scaling_and_parallelogram`, `pell_conjugate_amplification_and_sqrt2_homogeneity`, `householder_three_fifths_four_fifths_exchange`, `two_sector_circle_conservation_pythagorean_multipliers`
- lemma (13): `hexagonNorm_nonneg`, `hexagonNorm_zero`, `hexagonNorm_eq_zero_iff`, `hexagonNorm_neg`, `hexagonNorm_add_le`, `hexagonNorm_smul`, `hexagonNorm_rot`, `hexagonBJ_rot_iff`, `hexagonBJ_vertex`, `hexagonBJ_edge`, `hexagonBJ_cone`, `val_injective`, `norm_def`
- structure (1): `HexagonPlane`
- instance (11): `(anonymous)`, `(anonymous)`, `(anonymous)`, `(anonymous)`, `(anonymous)`, `(anonymous)`, `(anonymous)`, `(anonymous)`, `(anonymous)`, `(anonymous)`, `(anonymous)`
- abbrev (1): `Plane`

### `Physics/Quantum/CabelloVertexData.lean`
- imports: (none)
- namespaces: `QuantumMechanics.CabelloVertexData`
- def (7): `raysData`, `contextsData`, `weightsData`, `matrixData`, `denominatorData`, `vectorData`, `negativeData`

### `Physics/Quantum/CarrierTests.lean`
- imports: `ExactRat`, `ShadowBoundary`
- namespaces: `QuantumCarrierTests`
- def (19): `psi`, `populations`, `rotate`, `future`, `sign`, `chsh`, `mass`, `score`, `bellNumerators`, `correlate`, `bellScore`, `marginal`, `contextScore`, `alice`, `bob`, `bellNumerator`, `ExtendsBell`, `centralMass`, `l5aProvenance`
- theorem (19): `states_normalized`, `control_orthogonal`, `report_collision`, `future_answers`, `future_separates`, `no_population_decoder`, `present_question_descends`, `vertex_bound`, `weighted_chsh_bound`, `bell_table_positive_normalized`, `bell_score_exact`, `bell_has_no_positive_joint_score`, `context_score_from_marginals`, `score_from_contexts`, `bell_has_no_positive_joint_extension`, `pure_marginal_central_endpoint`, `central_mixture_has_no_pure_extension`, `fair_sector_mixture_obstructed`, `pure_sector_control`
- structure (2): `Assignment`, `PureBlock`

### `Physics/Quantum/CausalPriceList.lean`
- imports: `CausalOrder`, `NoSignalling`, `RotationGroups`, `LorentzBoost`, `BoostComposition`, `QuantumCorrelation`, `ContextualityObstruction`, `CommutingObservables`, `GroupParameter`
- namespaces: `CausalPriceList`
- def (36): `totalRowCount`, `admissionCount`, `importedStructureCount`, `externalParameterCount`, `fieldExtensionCount`, `admissionCausalOrder`, `admissionCompositionRule`, `admissions_have_own_rows`, `extOctahedral`, `extIcosahedral`, `extBoostDilation`, `extBoostComposition`, `extTsirelsonSqrt2`, `extCabelloComplex`, `extFiniteMicrocausality`, `fieldExtensions`, `clause1`, `clause2`, `clause3`, `clause4`, `clause5`, `clause6`, `clause7`, `clause8`, `clause9`, `clause10`, `fqmr1AdjudicationTable`, `clausesDischargedCount`, `clausesOpenCount`, `parametersUntypedCount`, `structuralSentenceSupported`, `campaignTerminal`, `terminalOutcome`, `extensionPrice`, `totalExtensionPrice`, `l5aProvenance`
- theorem (11): `price_list_row_partition`, `admissions_distinct`, `admissions_have_own_rows_true`, `extension_count_eq_seven`, `all_ten_clauses_discharged`, `structural_sentence_holds`, `campaign_terminal_correct`, `extension_price_is_the_sum`, `icosahedral_dearer_than_octahedral`, `quadratic_extensions_need_larger_conductor`, `extension_ids_unique`
- structure (3): `PriceListRow`, `FieldExtensionRecord`, `ClauseAdjudication`
- inductive (3): `ItemKind`, `PriceStatus`, `ClauseStatus`

### `Physics/Quantum/ChiralSuperconductorCore.lean`
- imports: (none)
- namespaces: `ChiralSuperconductorCore`
- def (4): `chirality_value`, `bulk_chern_difference`, `is_valid_majorana_zero_mode`, `route_chiral_superconductor`
- theorem (11): `nielsen_ninomiya_pair_cancellation`, `net_chiral_charge_zero`, `weyl_pair_chern_difference`, `slab_fermi_arc_count_matches_nodes`, `anomaly_inflow_conservation`, `majorana_zero_mode_energy`, `clean_chiral_superconductor_routes_to_repair`, `chiral_anomaly_routes_to_refusal`, `arc_discrepancy_routes_to_refusal`, `inflow_anomaly_routes_to_refusal`, `phs_broken_routes_to_closure_failure`
- structure (1): `MajoranaMode`
- inductive (3): `Chirality`, `SurfaceOrientation`, `TerminalRoute`

### `Physics/Quantum/ClassicalActionCounterexamples.lean`
- imports: `ClassicalActionWave`
- namespaces: `ClassicalActionCounterexamples`
- theorem (11): `der_zero`, `der_one`, `der_neg`, `der_inv`, `gaussian_classical_equations`, `gaussian_residual`, `gaussian_residual_ne_zero`, `cs_derivatives`, `cs_classical_equations`, `cs_residual`, `cs_residual_ne_zero`

### `Physics/Quantum/ColorTwinCoverage.lean`
- imports: `Mathlib.Data.Rat.Defs`, `Mathlib.Tactic.Ring`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.NormNum`
- namespaces: `ColorTwinCoverage`
- def (16): `borelId`, `borelMul`, `borelTr`, `borelDet`, `qm213SubstantialCycle`, `leviCivita3`, `evaluateTwinCoverage`, `qm221ScalarControl`, `qm213InFiniteQMControl`, `latticeDiracControl`, `gribovDiamondControl`, `hopfAndSu3LevelControl`, `repoAbsentModulesStatus`, `f002S001Status`, `authorizesExactIdentity`, `tfq0040RepoLedger`
- theorem (10): `qm221_casimir_fierz_scalar_and_81_entry_dimension_identities`, `qm213_borel_punctured_diamond_artificial_vs_substantial_holonomy`, `levi_civita_three_quark_color_singlet_contraction`, `abj_and_gmo_color_octet_decuplet_identities`, `gribov_diamond_klein_four_and_lattice_dirac_doubling_controls`, `tri_language_coverage_gate_requires_all_three_twins_fence`, `absent_hopf_su3_level_and_baryon_contraction_recorded_fence`, `f002_s001_remains_open_bridge_fence`, `float_print_cannot_authorize_exact_identity_fence`, `tfq0040_tri_language_audit_and_f002_s001_scope_ledger_fence`
- structure (3): `Borel2Rat`, `ControlTwinPresence`, `Tfq0040ScopeLedger`
- inductive (4): `TriLanguageCoverageStatus`, `AbsenceRecordStatus`, `F002S001BridgeStatus`, `PrintKind`

### `Physics/Quantum/ComponentQuantum.lean`
- imports: (none)
- namespaces: `WitnessedDifference.ComponentQuantum`, `M2`
- def (32): `mul`, `add`, `neg`, `sub`, `smul`, `transpose`, `one`, `zero`, `entry`, `pauliZ`, `pauliX`, `chsh1`, `M4.Eq`, `kron`, `mul4`, `add4`, `sub4`, `smul4`, `transpose4`, `one4`, `sosF0`, `sosF1`, `chshBs`, `bsTable`, `quad4`, `normSq4`, `bellVec`, `sgn`, `choiTranspose`, `swapVec`, `kraussH`, `fieldControlH`
- theorem (33): `pauli_relations`, `single_qubit_minus_x`, `single_qubit_plus_x`, `single_qubit_minus_x_not_symmetric`, `sos_identity`, `sos_factors_symmetric`, `chshBs_table`, `sq_nonneg`, `bs_quad_le`, `bs_quad_bell`, `deterministic_chsh`, `pr_box_not_deterministic`, `choi_transpose_negative`, `choi_transpose_tp`, `leading_minor_trap`, `kraus_h_orthogonal`, `three_copies_complete`, `sq_mod_three`, `three_dvd_of_sq`, `mod_three_descent`, `coefficient_relax`, `coefficient_relax_iff`, `coefficient_relax_fails_at_one`, `half_slope_window`, `envelope_monotone`, `vertex_value`, `envelope_relax`, `replay_k2`, `replay_k3`, `sine_enclosure_comparison`, `field_control_square`, `correlated_control_normalization`, `time_dependent_control`
- structure (1): `M2`
- instance (1): `(anonymous)`
- abbrev (1): `M4`

### `Physics/Quantum/ConfK5TorsionReadings.lean`
- imports: `Mathlib.Data.Rat.Defs`, `Mathlib.Tactic.Ring`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.NormNum`
- namespaces: `ConfK5TorsionReadings`
- def (14): `graphBetti1`, `b1TwoComplexRat`, `b1TwoComplexF2`, `torsionRankZ2`, `k5MapProseReading`, `k5CertificateLiteralReading`, `isOrderTwoTorsionClass`, `sampleTorsionGenerator`, `sampleFreeCycle`, `sampleTrivialCycle`, `k5ExchangeLoopRepresentativeStatus`, `analyzeConf2GraphCommentVerdict`, `k5RankComparisonStatus`, `tfq0038RepoLedger`
- theorem (10): `conf2_graph_1skeleton_betti_numbers_p3_y_c4_k4_k5`, `conf2_c4_and_k4_2complex_rational_betti_numbers`, `k5_map_prose_reading_rank7_betti14_vs_certificate_reading_rank15_betti6`, `universal_coefficient_torsion_rank_identity`, `abelian_1d_character_collapse_boson_fermion`, `non_zero_torsion_rank_does_not_identify_specific_loop_representative`, `exchange_loop_representative_question_remains_open_fence`, `python_comment_order_two_claim_exceeds_certificate_fence`, `k5_rank_mismatch_recorded_beside_certificate_fence`, `tfq0038_k5_torsion_and_exchange_loop_scope_ledger_fence`
- structure (3): `K5TwoComplexReading`, `HomologyClassZPlusZ2`, `Tfq0038ScopeLedger`
- inductive (3): `ExchangeLoopStatus`, `CommentAuditVerdict`, `RankComparisonStatus`

### `Physics/Quantum/ContextualityThresholds.lean`
- imports: (none)
- namespaces: `HilbertWalk.ContextualityThresholds`
- def (16): `sqrt2_minimal_conductor`, `peres_ray_count`, `peres_orthogonal_pairs`, `peres_orthogonal_triads`, `peres_minimal_conductor`, `contextuality_threshold_conductor_d3`, `cabello_dimension`, `cabello_ray_count`, `cabello_quadruples_count`, `cabello_orthogonal_pairs`, `cabello_conductor`, `cabello_ray_degree`, `total_quadruple_incidence`, `total_ray_incidence`, `contextuality_threshold_conductor_d4`, `l5aProvenance`
- theorem (11): `sqrt2_conductor_is_eight`, `conductor_12_lacks_sqrt2`, `conductor_24_contains_sqrt2`, `conductor_24_contains_sqrt3`, `peres_invariants_verified`, `global_threshold_d3_remains_open`, `cabello_incidence_balance`, `parity_contradiction_9_not_even`, `cabello_uncolorability_by_parity`, `threshold_d4_is_one`, `mermin_peres_square_uncolorable`
- inductive (1): `MeyerColorabilityStatus`

### `Physics/Quantum/ContinuousTimeLocalityLimit.lean`
- imports: (none)
- namespaces: `HilbertWalk.ContinuousTimeLocalityLimit`
- def (4): `outside_declared_cone`, `c250_dense_orbit_audit_status`, `standard_continuous_hypotheses`, `l5aProvenance`
- theorem (9): `trotter1_denom_strictly_increasing`, `trotter2_denom_strictly_increasing`, `trotter_steps_order`, `outside_cone_arithmetic_witness`, `inside_cone_arithmetic_witness`, `declared_action_type_labels_differ`, `declared_dense_orbit_status_is_narrowed`, `declared_dense_orbit_status_not_hit`, `declared_hypotheses_leave_locality_open`
- structure (1): `ContinuousGeneratorHypotheses`
- inductive (2): `DynamicalActionType`, `DenseOrbitAuditStatus`

### `Physics/Quantum/ContinuumDerivationSpine.lean`
- imports: `GleasonContinuumDevelopment`
- namespaces: `BornFinite.ContinuumDerivationSpine`
- def (9): `complexHermitianDim`, `realSymmetricDimTwice`, `IsUnitary3`, `IsSkewHermitian3`, `IsKrausComplete`, `krausQuadForm`, `IsCauchyRefinement`, `latticeDirichletEnergy`, `IsOrthoFrameC`
- theorem (41): `gaussRat_normSq_mul`, `gaussRat_interference_cross_term`, `gaussRat_phase_shifted_interference`, `gaussRat_re_from_normSq`, `gaussRat_im_from_normSq`, `parallelogram_law_nsq`, `dotC_re_polarization`, `dotC_im_polarization`, `dotC_eq_zero_iff_polarized_norms_eq`, `gvec_inner_normSq_le`, `normSqVec_mulConjTransposeVec_le`, `factorizedState3_quadRay_in_unit_interval`, `factorizedState3_frame_prob_sum_eq_one`, `complexHermitianDim_mul`, `real_symmetric_local_tomography_deficit`, `real_symmetric_fails_local_tomography`, `tensor_diag_trace_mul`, `dotC_mulVec_mulVec`, `unitary_preserves_dotC`, `unitary_preserves_nsq`, `unitary_preserves_born_transition`, `skewHermitian_re_dotC_self_zero`, `cayley_transform_nsq_eq`, `krausQuadForm_nonneg_of_posSemidef`, `nsq_mulVec_eq_re_dotC`, `luders_conditional_weight_normalized`, `cauchyRefinement_limit_error_le`, `tight_window_observable_tail_le`, `latticeDirichletEnergy_nonneg`, `latticeDirichletEnergy_const_zero`, `discrete_laplacian_exact_on_quadratic`, `discrete_laplacian_quartic_taylor_remainder`, `iota_ne_zero_of_nonZero`, `isOrthoFrameC_iota_of_isFrame`, `no_zero_one_continuum_frameFunctionC`, `no_zero_one_continuum_subspace3D`, `no_zero_one_continuum_frameFunctionD`, `continuum_tfq0307_operational_born_synthesis`, `tfq1057_collar_chain_and_drift_synthesis`, `tfq1059_real_and_complex_sphere_spectral_synthesis`, `five_node_gleason_and_born_spine_synthesis`
- lemma (2): `nsq_sub_eq_local`, `re_dotC_self_local`

### `Physics/Quantum/ContinuumLiftBoundary.lean`
- imports: (none)
- namespaces: `HilbertWalk.ContinuumLiftBoundary`, `Mat2Z`
- def (12): `zero`, `one`, `add`, `sub`, `mul`, `trace`, `smul`, `X`, `Z`, `classify_target`, `gap_002_disposition`, `l5aProvenance`
- theorem (8): `commutator_trace_zero`, `trace_scalar_identity`, `wintner_wielandt_dim2_obstruction`, `weyl_periods`, `weyl_commutation_anticommute`, `target19_requires_continuum`, `foundational_targets_finite_internal`, `gap_002_is_priced_continuum_interface`
- structure (1): `Mat2Z`
- inductive (1): `TargetBoundaryClass`

### `Physics/Quantum/ContinuumVolumeInterfaceInventory.lean`
- imports: `Mathlib.Data.Rat.Defs`, `Mathlib.Tactic.Ring`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.NormNum`
- namespaces: `ContinuumVolumeInterfaceInventory`
- def (10): `qcdBeta0Times16Pi2`, `strongCouplingTension`, `freeTorusDoublerCount`, `wilsonLiftedDoublerCount`, `finiteCyclicCharacterCount`, `f002S000Inventory`, `f002S001BridgeShelf`, `continuumQcdDerived`, `repoQcdBridgeState`, `tfq0039RepoLedger`
- theorem (10): `finite_qcd_control_exact_rational_summary`, `finite_cyclic_dual_order_equals_lattice_period`, `f002_s001_empty_book_list_and_open_bridge_gap`, `pontryagin_dual_of_free_z_requires_unpaid_continuum_circle_fence`, `finite_qcd_controls_do_not_discharge_continuum_qcd_exit_fence`, `one_loop_beta0_polynomial_not_nonperturbative_continuum_mass_gap_fence`, `strong_coupling_plaquette_ratio_breaks_down_in_weak_coupling_continuum_limit_fence`, `wilson_torus_doubler_count_not_continuum_chiral_fermion_measure_fence`, `topological_anyon_catalog_not_continuum_su3_confining_vacuum_fence`, `tfq0039_f002_s001_open_bridge_scope_ledger_fence`
- structure (3): `ShelfInventoryRecord`, `FiniteToContinuumQcdBridgeState`, `Tfq0039ScopeLedger`

### `Physics/Quantum/CptpChannelsStinespring.lean`
- imports: (none)
- namespaces: `HilbertWalk.CptpChannelsStinespring`
- def (10): `single_qubit_dimension`, `choi_dim_d2`, `max_kraus_rank_d2`, `Choi4.isPsdDiag`, `depolChoiDiag1_3`, `depolChoiDiag1_7`, `depol_1_3`, `depol_1_7`, `channelCensusList`, `l5aProvenance`
- theorem (12): `choi_dimension_is_four`, `kraus_rank_bound_is_four`, `depol_choi_1_3_psd`, `depol_choi_1_7_psd`, `depol_1_3_conductor_is_twelve`, `depol_1_3_divides_120`, `depol_1_7_conductor_is_twenty_eight`, `depol_1_7_not_divides_120`, `stinespring_requires_extension_verified`, `depol_1_7_escalates_beyond_120_verified`, `channels_censused_count_is_eight`, `redundant_rational_weight`
- structure (2): `Choi4`, `ChannelDilation`
- inductive (1): `TargetChannel`

### `Physics/Quantum/DerivationDagQMClosure.lean`
- imports: (none)
- namespaces: `QuantumMechanics.DerivationDagQMClosure`
- def (57): `ObligationMonoid.zero`, `ObligationMonoid.add`, `ObligationMonoid.totalCost`, `eventObligation`, `traceObligation`, `ValidFreshAssertionTrace`, `GenesisLegal`, `wdpPairDefect`, `edgeResidualL1`, `attachTwoSimplex`, `c4MinimizerOne`, `c4MinimizerTwo`, `sqDiffSum3`, `diagExpectation3`, `purityDiag3`, `purityRankOneExpanded3`, `plusMinusExpectation`, `Mat2Int.mul`, `diagMat2`, `cabelloContexts`, `rayDegreeInCabello`, `traceZeroDetNeg`, `k23PrimalAlt`, `k23PrimalCenteredScaled2`, `projZ0`, `Mat2Int.sub`, `Mat2Int.trace`, `authorizeFromReceipt`, `trivalentSpinAdmissible`, `Mat2Int.add`, `pairInList`, `chshDet`, `totalWeight`, `weightedChshSum`, `mat2Det`, `mpRowColConsistent`, `zPinch2`, `weightedL1Two`, `gAdd`, `gConj`, `gMul`, `gNormSq`, `applyPreGenOp`, `o022RowCapabilities`, `o022RowAdmits`, `qm101ThresholdCertificate`, `qm207To211StageAdmits`, `c500BlockScopedFiniteHold`, `c500BlockUnboundedTargetHold`, `readoutScaled`, `authorizedStanding`, `c4Rep1`, `c4Rep2`, `c4OrbitSum`, `c4Shift`, `qm122FullMncRecovered`, `l5aProvenance`
- theorem (122): `traceObligation_append`, `declare_then_assert_cost_floor`, `genesis_to_wdp_bridge_preserves_and_reflects`, `wdp_growth_subcomplex_monotone`, `wdp_two_simplex_attachment_preserves_phi1`, `sector_weights_sum_to_phi1`, `even_cycle_sector_weights_require_selector`, `int_mul_self_nonneg`, `signed_sqrt_density_lift_cauchy_schwarz`, `qm020_thm4_hilbert_lift_redundancy`, `qm020_thm6_p1_scope_fence`, `qm020_thm7_representation_capacity`, `qm003_c17_diagonal_composable_factorization`, `qm003_c17_off_diagonal_obstruction_to_diagonal_factorization`, `qm121_ladder_rungs_2_to_6_certificate`, `power_rule_p2_unique_even_exponent`, `cabello_18_9_two_regular_and_146_census`, `trace_zero_pinching_contraction`, `k23_uncentered_zero_duality_gap`, `k23_centered_scaled2_zero_duality_gap`, `qm021_idempotent_conditioning_and_order_sensitivity`, `qm030_ungraded_overcount_witness`, `qm032_finite_feynman_interference_vs_stochastic`, `qm040_commutator_nonzero_and_trace_zero`, `qm093_cochain_d1_d0_zero`, `qm064_triangle_holonomy_gauge_invariant`, `qm081_stochastic_l1_contraction`, `qm090_authority_firewall_zero_defect_iff`, `qm110_111_lqg_gr_kinematical_witness`, `qm212_majorana_clifford_relations`, `fq_impl_amplitude_realification_and_pairing_bridges`, `pairInList_cons_preserved`, `pg_gen_rewriting_commutation_and_obstruction_persistence`, `fq_phase_blind_descent_general_n_row_sparsity`, `fq_bell_classical_joint_extension_convex_bound`, `fq_bell_rational_violation_14_5_no_joint_law`, `fq_u1_transport_n_torsion_and_sign_separation`, `fq_gap_u1_circle_pythagorean_half_exponent_obstruction`, `ds_qm060_061_phase_fiber_and_interference_non_descent`, `ds_qm070_071_product_nonfactorization_and_entanglement_witness`, `ds_qm120_mermin_peres_f2_no_global_section`, `fq_qm207_231_finite_map_controls_master_certificate`, `ds_qm072_073_090_and_fq_import_boundary_certificates`, `l1_gs001_replica_and_phi1_quotient_invariance`, `l1_qm020_thm5_phase_averaged_shadow_and_c10_pinching`, `fq_gap_stone_aliasing_and_real_embedding_conjugate`, `ds_qm030_032_033_041_043_dynamics_and_heisenberg_duality`, `ds_qm080_090_093_094_101_102_206_207_structure_and_qec_bounds`, `l1_gs000_edgewise_l1_and_symmetry_collapse`, `ds_qm062_u1_selector_layers_and_ring_iso`, `ds_qm063_holonomy_coherent_intensity_and_gauge_invariance`, `ds_qm073_074_chsh_pr_box_and_no_signaling_marginal`, `fq_entropy_purity_and_ds_qm034_051_cayley_clifford_witness`, `pg_six_operations_and_primdiff_admission_gate`, `l1_minkowski_sqrt_decoherence_and_scoped_custody_witness`, `ds_qm033_skew_hermitian_l2_norm_conservation_and_stochastic_separation`, `ds_qm090_093_o022_seven_row_registry_relative_minimality`, `ds_qm094_everett_relative_state_and_qm101_threshold_five_obligations`, `ds_qm206_207_211_non_full_non_faithful_descent_and_five_import_independence`, `fq_gap_c500_ten_blocks_and_custody_axiom_audit_certificate`, `pg_wdp_genesis_bridge_o03_o05_coherence_readout_and_standing_separation`, `l1_even_cycle_symmetry_orbit_canonical_sector_weights`, `l1_gs001_and_wdp_ch08_replica_extensivity_vs_homogeneity`, `fq_gleason_d3_orthogonal_frame_additivity_eliminates_quartic_rival`, `fq_gap_tensor_uniqueness_min_vs_max_tensor_and_covariance`, `fq_gap_stone_rational_rotation_infinite_order_and_zi_non_field_obstruction`, `fq_gap_real_embedding_conductor5_mixed_witness_sign_flip`, `fq_entropy_renyi_purity_dichotomy_and_qm122_six_import_drop_one_census`, `fq_prim_to_qm_selection_finite_quotient_vs_continuum_gap`, `fq_u1_selector_split_real_zero_divisors_and_cayley_unit_circle`, `ds_qm072_and_c10_hadamard_coherence_separation_vs_pinched_mixture`, `ds_qm063_032_034_destructive_interference_and_cayley_vs_euler_norm`, `ds_qm073_bell_chsh_pythagorean_tsirelson_vs_pr_box_and_local_bound`, `ds_qm090_093_qm_uniqueness_tier3_gpt_dimension_and_pr_box_exclusion`, `l1_gs000_edgewise_l1_weighted_anisotropy_and_l_inf_countermodels`, `l1_and_ds_imported_assumption_separation_certificates`, `pg_root_coproduct_inert_diamond_and_six_operation_separation`, `l1_observer_h1_h5_cochain_flatness_and_wdp_window_mass_realification`, `gp_and_l1_imported_field_circle_dilation_and_time_interpolation_boundaries`, `ds_and_fq_cptp_partial_transpose_born_lp_and_f64_diagnostic_firewall`, `pg_collapse_barrier_protected_questions_and_l1_kkt_trace_embed`, `l1_qm020_thm5_thm7_and_qm121_ladder_rungs_2_to_6_separation`, `fq_power_p2_cabello_146_and_weyl_commutant_irreducibility`, `fq_impl_wdp_amplitude_realification_pairing_and_gauss_matrix_algebra`, `ds_qm030_032_graded_pathsum_overcount_transfer_and_feynman_shadow`, `ds_qm021_040_041_043_commutator_heisenberg_global_weight_and_conditioning`, `ds_qm081_082_090_093_stochastic_contraction_channel_shadow_firewall_and_cochain`, `ds_qm102_110_111_212_syndrome_hamming_lqg_wilson_and_majorana_braid`, `pg_to_sn_and_wdp_route_chain_composition`, `l1_to_l2_and_cross_fragment_route_composition`, `fq_core_phase_sorkin_gleason_busch_tsirelson_dynamics_route_composition`, `l1_gap_u1_inner_product_orthogonal_additivity_and_isometric_dynamics_countermodels`, `ds_gap_measurement_projection_cptp_and_continuous_time_generator_countermodels`, `conditional_route_bridges_pg_l1_fq_ds_sixteen_route_closure`, `master_dag_177_node_10_stage_and_172_route_partition_conservation`, `master_operad_25_family_composition_and_end_to_end_chain_closure`, `gs003_coordinate_l1_weighted_sum_and_orbit_collapse`, `gs001_maximal_symmetry_direction_independence_and_gauge_proportionality`, `wdp_ch08_c01_replica_extensivity_homogeneity_and_l2_separation`, `l1_qm020_c10_branch_pinching_and_residual_sector_orbit_closure`, `ds_qm063_tree_gauge_triviality_vertex_repair_and_l1_non_factorization`, `ds_qm072_bit_shadow_q1_q4_obstruction_and_p7_c10_bloch_refutation`, `ds_qm073_bare_table_separability_single_joint_bound_and_pr_box_obstruction`, `ds_qm090_093_o022_registry_minimality_and_tier3_pr_box_bridge`, `ds_qm062_and_l1_u1_selector_frob_exclusions_and_gaussian_ring_injectivity`, `ds_qm094_everett_reduced_state_overlap_isometric_refinement_and_collapse_refutation`, `ds_qm101_threshold_repair_image_monotonicity_and_nogo_suppression_corollary`, `ds_qm206_four_tier_cochain_exactness_holonomy_invariance_and_nonfull_nonfaithful_descent`, `ds_qm032_feynman_refinement_compatibility_terminalizer_and_two_slice_action`, `ds_qm033_hermitian_graph_schrodinger_mass_conservation_and_lggr_holonomy`, `ds_qm073_diagonal_exchange_suppression_and_bell_three_clause_obstruction`, `ds_qm090_093_and_207_211_tier3_survival_rebit_tomography_and_five_import_cascade`, `pg_wdp_genesis_bridge_o01_o05_observer_completion_and_diamond_curl`, `l1_residual_sector_weights_minimizer_nonuniqueness_and_dihedral_selector`, `l1_qm122_leftover_mnc_eight_extra_finish_table_and_dilation_classifications`, `fq_embedding_relativity_and_entropy_baker_dichotomy_closure`, `fq_prim_to_qm_selection_and_gleason_busch_tomography_closure`, `fq_tensor_projection_rival_and_u1_connectedness_shadow_closure`, `fq_stone_dynamics_dichotomy_and_continuum_wintner_wielandt_closure`, `ds_qm034_035_050_051_095_200_series_finite_shadows_and_zero_conditional_dag_closure`, `tranche23_pfp_35_dag_prompt_operad_certificates_closure`, `tranche24_pfp_142_remaining_dag_nodes_and_177_total_closure`
- structure (6): `ObligationMonoid`, `FiniteGenesisWindow`, `SimplicialComplex2D`, `Mat2Int`, `DiagnosticProbe`, `CertifierReceipt`
- inductive (2): `PrimGenEvent`, `PreGenOp`

### `Physics/Quantum/DiquarkAntitripletChannel.lean`
- imports: `Mathlib.Data.Nat.Choose.Basic`, `Mathlib.Data.Rat.Defs`, `Mathlib.Tactic.Ring`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.NormNum`
- namespaces: `DiquarkAntitripletChannel`
- def (15): `c2Fund`, `c2Antitriplet`, `c2Sextet`, `antitripletDiquarkCasimir`, `sextetDiquarkCasimir`, `eps3`, `eps3NormSq`, `eps3Contract2`, `baryonEpsilonContract`, `det3Color`, `colorRed`, `colorGreen`, `colorBlue`, `exteriorColorDim`, `tfq0033RepoLedger`
- theorem (10): `su3_qq_diquark_casimir_channels`, `diquark_to_qqbar_singlet_half_strength_rule`, `su3_three_quark_dimension_decomposition`, `levi_civita_3d_antisymmetry_and_six_nonzero_permutations`, `levi_civita_contracted_square_and_norm_six`, `three_index_epsilon_contraction_equals_det3`, `baryon_contraction_vanishes_on_identical_color_states`, `baryon_singlet_total_pairwise_casimir_equals_minus_two`, `two_index_diquark_not_three_index_baryon_singlet_fence`, `tfq0033_baryon_contraction_scope_ledger_fence`
- structure (1): `Tfq0033ScopeLedger`

### `Physics/Quantum/DiscreteDynamicsStone.lean`
- imports: (none)
- namespaces: `HilbertWalk.DiscreteDynamicsStone`
- def (11): `toggle`, `gadd`, `gmul`, `mat2g_mul`, `M_scaled`, `four_X`, `neg_M_scaled`, `generator_energy_branch`, `resolution_gap_008`, `stone_interface_receipt`, `l5aProvenance`
- theorem (8): `no_bool_half_step`, `sqrt_toggle_scaled_squares`, `interpolant_not_unique`, `cayley_norm_identity`, `branch_ambiguity_distinct`, `generator_energies_distinct`, `stone_discrete_generator_ambiguity`, `stone_continuum_interface_priced`
- structure (4): `GaussInt`, `Mat2G`, `GeneratorBranch`, `StoneContinuumPriceReceipt`
- inductive (1): `StoneCosting`

### `Physics/Quantum/DynamicsDichotomy.lean`
- imports: (none)
- namespaces: `HilbertWalk.DynamicsDichotomy`
- def (6): `pythPower`, `HasPythResidue`, `Matrix2x2IsIdentity`, `periodic_generator_price`, `aperiodic_closure_price`, `l5aProvenance`
- theorem (8): `pythPower_zero_residue`, `pythPower_step_residue`, `pythPower_has_residue`, `pythPower_im_ne_zero`, `pythagorean_rotation_power_ne_identity`, `pythagorean_rotation_order_infinite`, `periodic_sector_requires_declaration`, `aperiodic_sector_closure_no_declaration`
- structure (2): `TorsionPhase`, `GeneratorBranchSelection`

### `Physics/Quantum/EmbeddingRelativity.lean`
- imports: (none)
- namespaces: `HilbertWalk.EmbeddingRelativity`, `QSqrt5`
- def (14): `zero`, `one`, `add`, `sub`, `mul`, `galoisAut`, `evalAtS`, `diag0`, `diag1`, `off`, `det`, `witnessW5_diag0`, `witnessW5_diag1`, `l5aProvenance`
- theorem (14): `galois_involutive`, `trace_fixed`, `eval_galois_conjugate`, `pure_diag0_nonneg`, `pure_diag1_nonneg`, `pure_det_vanishes`, `pure_det_nonneg`, `pure_state_totally_positive_2d`, `witnessW5_trace_is_one`, `witnessW5_primary_positive`, `witnessW5_conjugate_negative`, `witnessW5_embedding_relative`, `selection_refusal`, `authority_effect_none`
- structure (3): `QSqrt5`, `PureGram2`, `EquivariantSelection`

### `Physics/Quantum/EntropyDefs.lean`
- imports: (none)
- namespaces: `FiniteQm.C750.B01`, `RatFrac`, `RationalDensity`, `LinearFormInLogarithms`
- def (17): `zero`, `one`, `add`, `neg`, `sub`, `mul`, `smul`, `isZero`, `purity_num`, `is_pure`, `is_mixed`, `is_nonvanishing`, `is_zero`, `removable_singularity_term`, `pureOne`, `mixedHalf`, `l5aProvenance`
- theorem (6): `removable_singularity_zero`, `removable_singularity_is_zero`, `ratFrac_add_comm`, `ratFrac_sub_self_zero`, `pureOne_is_pure`, `mixedHalf_is_mixed`
- structure (3): `RatFrac`, `RationalDensity`, `LinearFormInLogarithms`

### `Physics/Quantum/FermionGinCore.lean`
- imports: (none)
- namespaces: `FermionGinCore`
- def (3): `is_exact_involution_partner`, `is_bulk_kitaev_bond`, `evaluate_gin_fermion_recovery`
- theorem (6): `involution_pair_cancels_sign`, `edge_mode_1_not_in_bulk`, `edge_mode_2L_not_in_bulk`, `exact_gin_cancellation_routes_to_repair`, `residual_sign_routes_to_refusal`, `invalid_gin_routes_to_closure_failure`
- structure (2): `SignedWeight`, `MajoranaBond`
- abbrev (1): `MajoranaIndex`
- inductive (1): `TerminalRoute`

### `Physics/Quantum/FermionSign/BfLinkedFluxBraiding.lean`
- imports: (none)
- namespaces: `BfLinkedFluxBraiding`
- def (3): `monodromyNumerator`, `level2`, `level3`
- theorem (7): `unlinked_loops_monodromy_zero`, `level2_hopf_monodromy_odd`, `level2_symmetric_orientation_cancels`, `level3_involution_order_clash`, `level3_hopf_monodromy_nontrivial`, `orientation_gap_forces_weight_split`, `orientation_asymmetric_residual_nonzero`
- structure (2): `BfLevel`, `OrientationEnergyGap`
- abbrev (1): `LinkingNumber`

### `Physics/Quantum/FermionSign/FermionSignAll.lean`
- imports: `FermionSignCore`, `Aleph.«1.0.0.0.7.GenesisFspBridge»`, `FermionGinCore`, `HaltingQuotient`, `MeronClusterInvolution`, `MeronCharacter`, `NormalFormLaws`, `BqnfSignPacket`, `FrustratedSpectrumObstruction`, `NonAbelianGaugeSigns`, `ReggePachnerWdw`, `ChiralAnomalyInflow`, `FqhLaughlinBraiding`, `FibonacciAnyonBraiding`, `IsingMajoranaBraiding`, `BfLinkedFluxBraiding`, `NonAbelianBfBraiding`, `Higher2GroupBraiding`, `Cobordism5dAnomaly`, `InstantonDyonGas`, `FoliatedFracton2Gauge`, `ChiralSuperconductorCore`, `Majorana.GinAndKitaev`, `ReggeWdwCore`
- namespaces: `FermionSignAll`
- def (1): `packageStatus`
- theorem (1): `package_mechanization_total`

### `Physics/Quantum/FermionSign/FermionSignCore.lean`
- imports: (none)
- namespaces: `FermionSignTower`
- def (7): `D2`, `swap`, `D2_rev`, `IsSwapInvariant`, `S2`, `exactMeronCancellationPacket`, `ZeroRel`
- theorem (10): `irrefl_distinct`, `D2_irrefl`, `D2_witness`, `D2_endpoints_distinct`, `swap_involutive`, `D2_rev_spec`, `swap_invariant_blind`, `S2_symmetric`, `S2_swap_invariant`, `zeroRel_equiv`
- structure (2): `Setting`, `SignGapPacket`
- instance (3): `(anonymous)`, `(anonymous)`, `(anonymous)`

### `Physics/Quantum/FermionSign/FermionSignHubbardProtected.lean`
- imports: `Mathlib.Algebra.Order.Ring.Basic`, `Mathlib.Algebra.Order.Field.Basic`, `Mathlib.Tactic.Ring`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.Positivity`, `Mathlib.Tactic.FieldSimp`
- namespaces: `FermionSignHubbardProtected`
- def (3): `DeterminantPair.weight`, `witness_doped_ring`, `witness_triangle`
- theorem (15): `attractive_pairing_sq_nonneg`, `attractive_weight_nonneg`, `attractive_weight_pos`, `half_filled_bipartite_weight_eq`, `half_filled_bipartite_weight_nonneg`, `half_filled_bipartite_weight_pos`, `opposite_signs_weight_neg`, `witness_doped_ring_d_up_pos`, `witness_doped_ring_d_down_neg`, `witness_doped_ring_weight_neg`, `witness_triangle_d_up_pos`, `witness_triangle_d_down_neg`, `witness_triangle_weight_neg`, `not_unconditional_positivity`, `hubbard_determinant_positivity_is_restricted`
- structure (1): `DeterminantPair`

### `Physics/Quantum/FermionSign/FermionSignImaginaryMuRealDet.lean`
- imports: `Mathlib.LinearAlgebra.Matrix.Block`, `Mathlib.LinearAlgebra.Matrix.ConjTranspose`, `Mathlib.LinearAlgebra.Matrix.SchurComplement`, `Mathlib.LinearAlgebra.Matrix.PosDef`, `Mathlib.Analysis.Complex.Order`, `Mathlib.Tactic`
- namespaces: `FermionSignImaginaryMuRealDet`
- def (5): `parity`, `staggered`, `bipartite`, `negativeExample`, `centerSum`
- theorem (16): `parity_sq`, `parity_hermitian`, `inverse_eq_star`, `staggered_unit`, `bipartite_adjoint`, `staggered_adjoint`, `det_real_of_involution`, `staggered_det_real`, `two_flavor_nonneg`, `bipartite_one_det`, `bipartite_one_det_pos`, `bipartite_scale`, `bipartite_det_pos`, `staggered_det_pos`, `gamma_hermitian_negative`, `centerSum_periodic`

### `Physics/Quantum/FermionSign/FermionSignLatticeAnomalyInflow.lean`
- imports: `Mathlib.LinearAlgebra.Matrix.Determinant.Basic`, `Mathlib.Tactic`
- namespaces: `FermionSignLatticeAnomalyInflow`
- def (14): `transport`, `gaugeUnit`, `schur`, `hopping`, `curvature`, `gauge`, `csCell`, `boundaryCell`, `axisOrder`, `orientation`, `tetra`, `slabPotential`, `slabGauge`, `slabCS`
- theorem (18): `transport_mul`, `transport_sub`, `transport_one`, `transport_inverse`, `transport_eq_conjugate`, `det_transport`, `chiral_fixed_basis_det`, `schur_covariant`, `hopping_covariant`, `curvature_gauge`, `bianchi`, `cs_cell_variation`, `cs_chain_variation`, `finite_variation_nonzero`, `slab_three_cs`, `slab_four_cs`, `phase_obstruction`, `phase_times_det_ne`
- abbrev (1): `Vertex`

### `Physics/Quantum/FermionSign/FermionSignLatticeWessZuminoSusy.lean`
- imports: `Mathlib.Algebra.BigOperators.Group.Finset.Basic`, `Mathlib.Analysis.Complex.Basic`, `Mathlib.LinearAlgebra.Matrix.Notation`, `Mathlib.LinearAlgebra.Matrix.Block`, `Mathlib.LinearAlgebra.Matrix.ConjTranspose`, `Mathlib.LinearAlgebra.Matrix.Determinant.Basic`, `Mathlib.LinearAlgebra.Matrix.Trace`, `Mathlib.Tactic.FinCases`, `Mathlib.Tactic.LinearCombination`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.Ring`
- namespaces: `FermionSignLatticeWessZuminoSusy`
- def (9): `fermionParity`, `supercharge`, `superchargeAdj`, `susyHamiltonian`, `hermSupercharge1`, `hermSupercharge2`, `wz2SiteBlock`, `leibnizCubicDefect3`, `brokenSupercharge2`
- theorem (27): `fermionParity_sq`, `supercharge_sq_zero`, `superchargeAdj_sq_zero`, `supercharge_anticommutes_parity`, `superchargeAdj_anticommutes_parity`, `susyHamiltonian_eq_fromBlocks`, `susyHamiltonian_commutes_parity`, `supercharge_commutes_susyHamiltonian`, `superchargeAdj_commutes_susyHamiltonian`, `supercharge_conjTranspose`, `hermSupercharge1_hermitian`, `hermSupercharge2_hermitian`, `hermSupercharge1_sq`, `hermSupercharge2_sq`, `hermSupercharge_anticomm`, `bosonBlock_quadForm_eq_sum_sq`, `bosonBlock_quadForm_nonneg`, `fermionBlock_quadForm_nonneg`, `boson_eq_fermion_trace`, `supertrace_susyHamiltonian_eq_zero`, `boson_to_fermion_eigenstate`, `fermion_to_boson_eigenstate`, `boson_partner_ne_zero`, `wz2SiteBlock_boson_eq_fermion`, `wz2SiteBlock_det`, `leibnizCubicDefect3_witness`, `brokenSupercharge_sq_ne_zero`

### `Physics/Quantum/FermionSign/FermionSignOrbits.lean`
- imports: (none)
- namespaces: `FermionSignOrbits`
- def (3): `orbitSigns`, `signedSum`, `reducedSum`
- theorem (8): `sum_neg`, `orbit_sum`, `perm_sum`, `involution_sum_zero`, `meron_reduction`, `reduced_nonneg`, `signed_sum_nonneg`, `unequal_cancellation`
- structure (1): `BreakupGraph`

### `Physics/Quantum/FermionSign/FermionSignQcdChemicalPotentialDet.lean`
- imports: `Mathlib.Algebra.BigOperators.Group.Finset.Basic`, `Mathlib.Analysis.Complex.Basic`, `Mathlib.LinearAlgebra.Matrix.Notation`, `Mathlib.LinearAlgebra.Matrix.Block`, `Mathlib.LinearAlgebra.Matrix.ConjTranspose`, `Mathlib.LinearAlgebra.Matrix.Determinant.Basic`, `Mathlib.LinearAlgebra.Matrix.Trace`, `Mathlib.Tactic.FinCases`, `Mathlib.Tactic.LinearCombination`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.Ring`
- namespaces: `FermionSignQcdChemicalPotentialDet`
- def (6): `diracMu`, `staggeredDiracMu`, `su3ClockLink`, `su3FugacityDirac`, `gamma5Chiral3`, `su2DiagLink`
- theorem (18): `det_conj_by_involution`, `gamma5_mu_intertwine_det_conj`, `gamma5_real_mu_det_conj`, `gamma5_zero_mu_det_im_zero`, `gamma5_imag_mu_det_im_zero`, `diracMu_gamma5_adjoint`, `diracMu_det_conj`, `staggeredDiracMu_gamma5_adjoint`, `staggeredDiracMu_det_conj`, `su3ClockLink_unitary`, `su3ClockLink_det`, `su3ClockLink_trace_im_ne_zero`, `gamma5Chiral3_sq`, `su3FugacityDirac_gamma5_intertwine`, `su3FugacityDirac_det_at_two`, `su3FugacityDirac_det_at_half`, `su3FugacityDirac_complex_det_witness`, `su2DiagLink_block_det_im_zero`
- lemma (2): `star_expMap_neg_star`, `star_expMap_star`

### `Physics/Quantum/FermionSign/FermionSignSu2AdjointRealDet.lean`
- imports: `Mathlib.Algebra.BigOperators.Group.Finset.Basic`, `Mathlib.Analysis.Complex.Basic`, `Mathlib.LinearAlgebra.Matrix.Notation`, `Mathlib.LinearAlgebra.Matrix.Block`, `Mathlib.LinearAlgebra.Matrix.ConjTranspose`, `Mathlib.LinearAlgebra.Matrix.Determinant.Basic`, `Mathlib.Tactic.FinCases`, `Mathlib.Tactic.LinearCombination`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.Ring`
- namespaces: `FermionSignSu2AdjointRealDet`
- def (18): `su2AdjointMatrix`, `matConj`, `realToComplexMat`, `pauli1`, `pauli2`, `pauli3`, `eps2`, `offDirac`, `gamma4d`, `gamma5Four`, `chargeConj4`, `tensorSpinReal`, `fullIntertwiner4`, `wilsonDiracAdjoint4`, `skew2`, `pfaffian2`, `skew4`, `pfaffian4`
- theorem (29): `su2AdjointMatrix_one`, `su2AdjointMatrix_center_blind`, `su2AdjointMatrix_conj_eq_transpose`, `su2AdjointMatrix_transpose_mul_self`, `su2AdjointMatrix_mul_transpose_self`, `su2AdjointMatrix_det_eq_norm_cube`, `su2AdjointMatrix_det_one`, `matConj_realToComplexMat`, `matConj_su2AdjointMatrix`, `matConj_det`, `antiunitary_intertwiner_det_conj`, `antiunitary_intertwiner_det_im_zero`, `antiunitary_intertwiner_two_flavor_nonneg`, `chargeConj4_sq`, `chargeConj4_det`, `chargeConj4_intertwines_gamma4d`, `chargeConj4_intertwines_gamma5Four`, `fullIntertwiner4_sq`, `fullIntertwiner4_det_ne_zero`, `wilsonDiracAdjoint4_intertwined`, `wilsonDiracAdjoint4_det_conj`, `wilsonDiracAdjoint4_det_im_zero`, `reality_not_positivity_witness`, `skew2_transpose`, `skew2_det_eq_pfaffian2_sq`, `majorana_pfaffian2_sign_flip`, `skew4_transpose`, `skew4_det_eq_pfaffian4_sq`, `majorana_pfaffian4_sign_flip`
- lemma (26): `matConj_apply`, `realToComplexMat_apply`, `eps2_sq`, `eps2_det`, `eps2_intertwines_neg_I_pauli1`, `eps2_intertwines_I_pauli1`, `eps2_intertwines_neg_I_pauli2`, `eps2_intertwines_I_pauli2`, `eps2_intertwines_neg_I_pauli3`, `eps2_intertwines_I_pauli3`, `eps2_intertwines_one`, `matConj_fromBlocks`, `matConj_zero`, `matConj_one`, `matConj_neg`, `tensorSpinReal_mul`, `tensorSpinReal_one`, `tensorSpinReal_neg_left`, `matConj_tensorSpinReal`, `fullIntertwiner4_intertwines_channel`, `chargeConj4_intertwines_wilson_proj_pos`, `chargeConj4_intertwines_wilson_proj_neg`, `matConj_add`, `matConj_sub`, `matConj_sum`, `matConj_half_smul`
- abbrev (1): `Spin4`

### `Physics/Quantum/FermionSign/FermionSignThetaTermComplexWeight.lean`
- imports: (none)
- namespaces: `FermionSignThetaTermComplexWeight`
- def (4): `mulNegI`, `gMul`, `quarter`, `weight`
- theorem (25): `quarter0`, `quarter1`, `quarter2`, `quarter3`, `quarter4`, `mulNegI_eq_gMul`, `phaseProduct`, `weight00`, `weight10`, `weight20`, `weight30`, `weight01`, `weight11`, `weight21`, `weight31`, `im01`, `im11`, `im21`, `im31`, `im11_ne`, `im31_ne`, `re21`, `notPositive21`, `positive01`, `charge1PositiveOnlyAtZero`

### `Physics/Quantum/FermionSign/FermionSignU1WilsonAction.lean`
- imports: `Mathlib.Algebra.BigOperators.Group.Finset.Basic`, `Mathlib.Algebra.Order.BigOperators.Group.Finset`, `Mathlib.Analysis.Complex.Circle`, `Mathlib.Analysis.Complex.Trigonometric`, `Mathlib.Data.Fintype.Pi`, `Mathlib.Data.ZMod.Basic`
- namespaces: `FermionSignU1WilsonAction`
- def (12): `gaugeAct`, `holonomy`, `endpoint`, `loopHolonomy`, `wilsonAction`, `selfLoop`, `linkOfAngle`, `gaugeAngle`, `pathAngle`, `unitVec`, `plaquette`, `hypercubicWilson`
- theorem (19): `gaugeAct_one`, `gaugeAct_gaugeAct`, `gaugeAct_reversal`, `holonomy_gaugeAct`, `loopHolonomy_gaugeAct_conj`, `loopHolonomy_gaugeAct`, `wilsonAction_gauge_invariant`, `one_sub_re_nonneg`, `re_eq_one_iff`, `wilsonAction_nonneg`, `wilsonAction_eq_zero_iff`, `wilsonAction_negative_beta_witness`, `wilsonAction_nonneg_needs_beta`, `linkOfAngle_gaugeAngle`, `holonomy_linkOfAngle`, `wilsonAction_linkOfAngle`, `fsp_u1_wilson_action`, `hypercubicWilson_gauge_invariant`, `hypercubicWilson_nonneg`
- structure (1): `ClosedPath`
- abbrev (2): `Site`, `PlaqIndex`

### `Physics/Quantum/FermionSign/FermionSignWilsonDiracGamma5.lean`
- imports: `Mathlib.Algebra.BigOperators.Group.Finset.Basic`, `Mathlib.Algebra.Polynomial.Div`, `Mathlib.Basic.Complex.Basic`, `Mathlib.LinearAlgebra.Matrix.Notation`, `Mathlib.LinearAlgebra.Matrix.Block`, `Mathlib.LinearAlgebra.Matrix.Charpoly.Basic`, `Mathlib.LinearAlgebra.Matrix.ConjTranspose`, `Mathlib.LinearAlgebra.Matrix.Determinant.Basic`, `Mathlib.LinearAlgebra.Matrix.Kronecker`, `Mathlib.Tactic.FinCases`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.Ring`, `Mathlib.Tactic.NormDet`
- namespaces: `FermionSignWilsonDiracGamma5`
- def (13): `forwardSpin`, `backwardSpin`, `gamma2d`, `gamma5Two`, `euclideanClifford2`, `pauli1`, `pauli2`, `pauli3`, `offDirac`, `gamma5Four`, `gamma4d`, `euclideanClifford4`, `twoFlavor`
- theorem (3): `charpoly_rootMultiplicity_conj`, `two_flavor_det_eq_sq`, `two_flavor_det_real_nonneg`
- lemma (36): `half_selfAdjoint`, `neg_half_selfAdjoint`, `forwardSpin_herm`, `backwardSpin_herm`, `gamma5_conj_forwardSpin`, `gamma2d_sq`, `gamma2d_herm`, `gamma2d_off`, `gamma5Two_herm`, `gamma5Two_sq`, `gamma5Two_anti`, `pauli1_sq`, `pauli3_sq`, `pauli2_sq`, `pauli1_herm`, `pauli3_herm`, `pauli2_herm`, `pauli_anti_12`, `pauli_anti_13`, `pauli_anti_23`, `scalar_shift`, `scalar_shift'`, `offDirac_mul`, `offDirac_sq_of`, `offDirac_anti_of`, `temporal_sq`, `spatial_temporal_anti`, `offDirac_herm`, `temporal_herm`, `gamma5Four_sq`, `gamma5Four_herm`, `gamma5Four_conj_off`, `gamma4d_sq`, `gamma4d_herm`, `gamma4d_anti_pair`, `gamma5Four_anti`
- structure (1): `EuclideanClifford`

### `Physics/Quantum/FermionSign/FoliatedFracton2Gauge.lean`
- imports: `Mathlib.Data.Rat.Defs`, `Mathlib.Tactic.Ring`, `Mathlib.Tactic.NormNum`
- namespaces: `FoliatedFracton2Gauge`, `GaussRat`, `Mat2x2Q`
- def (31): `hingeCommutatorTrace`, `fractonDefectMass`, `foliatedProjectedTrace`, `yJunctionAdj`, `yConfigXY`, `yConfig0Y`, `yConfigZY`, `yConfigZ0`, `yConfigZX`, `yConfig0X`, `yConfigYX`, `yJunctionExchangeSign`, `zero`, `one`, `iUnit`, `negIUnit`, `add`, `sub`, `neg`, `mul`, `identity`, `negIdentity`, `neg`, `mul`, `trace`, `det`, `commutatorHolonomy`, `su2CounterexampleA`, `su2CounterexampleAInv`, `su2CounterexampleB`, `su2CounterexampleBInv`
- theorem (27): `planon_dipole_neutrality`, `planon_dipole_defect_nullification`, `subsystem_extensive_gap_positive`, `extensive_gap_separates_weights`, `abelian_hinge_trace_positive`, `nonabelian_hinge_trace_negative`, `abelian_hinge_defect_mass_zero`, `nonabelian_hinge_defect_mass_two`, `decoupled_foliated_projection_nonnegative`, `corner_lineon_obstruction_persists`, `hinge_path_preserves_relative_order`, `hinge_path_exchange_impossible`, `discrete_ivt_zero`, `hinge_lineon_exchange_collision_obstruction`, `hinge_lineon_worldline_permutation_sign_trivial`, `nonabelian_hinge_commutator_curvature_obstruction`, `decoupled_foliated_lineon_sign_free`, `y_junction_collision_free_exchange_exists`, `y_junction_exchange_induces_negative_sign`, `axis_conserving_path_preserves_axes`, `foliated_lineon_axis_conservation_forbids_branch_exchange`, `mul_assoc`, `neg_mul`, `identity_mul`, `neg_identity_eq`, `anticommuting_mat2x2_commutator_trace_neg_two`, `noncommuting_su2_positive_commutator_trace_counterexample`
- structure (6): `Lineon1D`, `TwoLineonConfig`, `TwoParticleYJunctionConfig`, `AxisConservedTwoLineonState`, `GaussRat`, `Mat2x2Q`
- inductive (8): `FoliationPlane`, `Mobility`, `DiscreteHop1D`, `HingePath`, `YJunctionVertex`, `YJunctionHop`, `YJunctionPath`, `AxisConservingPath`

### `Physics/Quantum/FermionSign/KitaevSectorBlock.lean`
- imports: `Std`
- namespaces: `KitaevSectorBlock`
- def (4): `sign`, `flux`, `hopping`, `project`
- theorem (7): `flux_involution`, `hopping_involution`, `flux_commutes_hopping`, `project_commutes_hopping`, `sector_decomposition`, `restricted_hopping`, `sectors_distinct`
- abbrev (1): `State`

### `Physics/Quantum/FermionSign/LaughlinRootAmbiguity.lean`
- imports: `Std`
- namespaces: `LaughlinRootAmbiguity`
- def (1): `monodromy`
- theorem (3): `two_distinct_exchange_roots`, `monodromy_not_injective`, `roots_at_third_filling`

### `Physics/Quantum/FermionSign/MajoranaCliffordParity.lean`
- imports: `Mathlib.LinearAlgebra.Matrix.ConjTranspose`, `Mathlib.LinearAlgebra.Matrix.PosDef`, `Mathlib.Analysis.Complex.Order`, `Mathlib.Algebra.Algebra.Subalgebra.Basic`, `Mathlib.Tactic`
- namespaces: `MajoranaCliffordParity`, `CARFamily`
- def (8): `ac`, `gamma`, `occupation`, `localParity`, `oneC`, `oneCAR`, `oneRho`, `oneGram`
- theorem (31): `ac_comm`, `ac_add_left`, `ac_sub_left`, `ac_add_right`, `ac_sub_right`, `ac_smul_left`, `ac_smul_right`, `dd`, `mixed_rev`, `gamma_star`, `gamma_ac`, `recover_c`, `recover_star_c`, `generated_algebra`, `annihilate_sq`, `occupation_star`, `occupation_sq`, `localParity_pair`, `localParity_star`, `localParity_sq`, `parity_product`, `localParity_action`, `parity_action`, `gamma_index_count`, `oneRho_star`, `oneRho_trace`, `oneRho_gram`, `oneRho_idempotent`, `oneRho_posSemidef`, `one_parity`, `parity_superselection_not_forced`
- structure (1): `CARFamily`

### `Physics/Quantum/FermionSign/MeronCharacter.lean`
- imports: (none)
- namespaces: `MeronCharacter`
- def (2): `orbitSigns`, `compressedSum`
- theorem (6): `sum_neg`, `meron_orbit_cancels`, `zero_meron_orbit_positive`, `compression_preserves_partition`, `unequal_three_term_cancellation`, `observable_doublet_counterexample`

### `Physics/Quantum/FermionSign/MeronClusterInvolution.lean`
- imports: (none)
- namespaces: `MeronClusterInvolution`
- def (2): `toInt`, `flipSign`
- theorem (8): `flipSign_involutive`, `flipSign_negates`, `meron_pair_exact_cancellation`, `no_fixed_points_when_sign_reverses`, `sign_ne_flipSign`, `fixed_point_contradiction`, `opposite_sign_equal_weight_cancels`, `weight_asymmetry_obstructs_cancellation`
- structure (2): `MeronConfig`, `MeronFlipInvolution`
- inductive (1): `MeronSign`

### `Physics/Quantum/FiniteGroupoidConvolutionAlgebra.lean`
- imports: `Mathlib.Data.Rat.Defs`, `Mathlib.Tactic.Ring`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.NormNum`
- namespaces: `FiniteGroupoidConvolutionAlgebra`
- def (17): `giZero`, `giOne`, `giAdd`, `giSub`, `giMul`, `groupoidZero`, `groupoidId`, `objIdem0`, `objIdem1`, `groupoidConv`, `groupoidAdd`, `groupoidSub`, `groupoidScale`, `mat2GITrace`, `packetD0`, `suFundCasimir`, `tfq0014RepoLedger`
- theorem (10): `pair_groupoid_convolution_associative`, `pair_groupoid_unit_and_orthogonal_object_idempotents`, `groupoid_cstar_norm_requires_sqrt_extension_fence`, `packet_d0_commutator_trace_zero`, `packet_d0_scalar_kernel_and_leibniz_derivation`, `packet_d0_jacobi_identity`, `groupoid_convolution_vs_packet_d0_distinct_objects_fence`, `m2_packet_vs_su3_color_dimension_and_casimir_fence`, `neither_module_is_hopf_or_su3_scope_ledger_fence`, `commutator_derivation_breaks_grouplike_multiplicativity_fence`
- structure (3): `GaussInt`, `PairGroupoid2`, `Tfq0014ScopeLedger`

### `Physics/Quantum/FiniteHilbertBoundary.lean`
- imports: `HWKernel`, `Core`, `ReversibilityGate`, `FreeLinearization`, `InnerProductAdmission`, `PermutationUnitary`, `HilbertWalkPhaseBlindPresentation`, `PhaseFiber`, `InterferenceNonDescent`, `BornPairingBoundary`, `TensorCompositionBoundary`, `IrreversibleFork`, `ContinuousDynamicsFork`
- namespaces: `HilbertWalk.FiniteHilbertBoundary`, `HilbertWalk.FiniteHilbertBoundary`
- def (9): `walkLedger`, `AllDischarged`, `l5aProvenance`, `gWeight`, `psi3Plus`, `psi3Minus`, `mix3`, `totalWeight3`, `projectiveBorn3`
- theorem (13): `import_ledger_gate`, `finite_hilbert_boundary`, `gconj_gmul_self_prod`, `gWeight_mul`, `gWeight_conj`, `row_monomial_intensity_descent`, `gadd_mul`, `gWeight_add_expand`, `gmul_gneg_right`, `gWeight_neg`, `gmul_gi_re`, `row_two_nonzero_cross_term_obstruction`, `dim3_projective_readout_non_descent`
- structure (1): `ImportLedger`

### `Physics/Quantum/FiniteOperationalClosureContract.lean`
- imports: (none)
- namespaces: `HilbertWalk.FiniteOperationalClosureContract`
- def (4): `allClauses`, `decide_terminal`, `refusalLabels`, `l5aProvenance`
- theorem (6): `fqmc1_has_ten_clause_labels`, `every_clause_label_listed`, `unresolved_counts_yield_open`, `zero_counts_yield_conditional_closed`, `explicit_global_refusal`, `has_four_refusal_labels`
- inductive (3): `FQMC1Clause`, `CampaignTerminal`, `RefusalId`

### `Physics/Quantum/FiniteQM.lean`
- imports: (none)
- namespaces: `FiniteQM`, `QZeta12`, `Mat2Rat`, `GaussRat`
- def (6): `carrierNormSq`, `carrierEffectPairing`, `unitEffect`, `compEffect`, `phaseBlindReadout`, `l5aProvenance`
- theorem (88): `p2_sq_eq_p4_add_two_p22`, `degree4_unit_sphere_basis_identity`, `p4_eq_one_sub_two_p22_on_unit_sphere`, `sym_deg4_frame_sum_on_unit_sphere`, `unit_sphere_standard_ray_witness`, `unit_sphere_pythagorean_ray_witness`, `unit_sphere_rational_3d_ray_witness`, `sym_deg4_sorkin_i3_at_unit_triple`, `quadratic_readout_selected_in_sym_deg4_class`, `zeta_minus_one_unit_inverse`, `fundamental_unit_norm_identities`, `qzeta12_rational_readout_cone_and_galois_selection`, `quad_readout_sorkin_i3_zero`, `countermodel_m207_properties`, `no_rat_square_eq_neg_one`, `countermodel_m208_properties`, `countermodel_m209_all_diagonal_commute`, `countermodel_m210_properties`, `countermodel_m211_properties`, `countermodel_m211_no_left_inverse`, `countermodel_matrix_diagonal_all_false`, `countermodel_matrix_off_diagonal_all_true`, `five_import_mutual_independence`, `born_trace_vs_quartic_readout_and_three_ray_positivity_gap`, `ew_dfm_goldstone_elimination_on_sphere`, `ew_unbroken_electric_charge_annihilates_dressed_vacuum`, `ew_gaussian_4d_goldstone_elimination`, `ew_dfm_doublet_witnesses`, `ew_neutral_mass_matrix_det_and_trace`, `weinberg_projectors_complete_orthogonal_idempotent`, `ew_custodial_rho_eq_one`, `ew_weinberg_and_triplet_witnesses`, `sm_gell_mann_nishijima_charge_identities`, `sm_all_four_anomalies_cancel_at_nc3_and_fail_at_nc1`, `sm_cubic_anomaly_charge_quantization_polynomial`, `su3_casimir_and_channel_identities`, `su3_fierz_diagonal_and_offdiagonal_identities`, `qcd_beta0_asymptotic_freedom_window`, `qcd_beta1_and_banks_zaks_fixed_point`, `wilson_creutz_ratio_area_vs_perimeter`, `wilson_lattice_3x3_dfm_betti_identity`, `ckm_bipartite_dfm_parameter_count`, `gaussRat_unit_phase_cancel`, `jarlskog_quartet_rephasing_dressing_invariance`, `two_gen_cabibbo_artificial_cp_phase_zero`, `three_gen_ckm_substantial_jarlskog_witness`, `su3_diagonal_klein_four_landau_gribov_copies`, `spanning_tree_dfm_eliminates_gribov_copies`, `lorentz_boost_preserves_minkowski_and_det_one`, `cartan_regge_tetrad_dressed_metric_invariance`, `cartan_regge_hinge_holonomy_and_bianchi_witness`, `weyl_heisenberg_finite_trace_obstruction`, `lorentz_boost_non_unitary_in_finite_dim`, `finite_clock_poincare_recurrence_vs_kraus_decoherence`, `wigners_friend_rational_chsh_multi_observer_obstruction`, `qutrit_stabilizer_wigner_nonnegative_vs_magic_negative`, `busch_ic_povm_vs_polyhedral_frame_cone`, `galois_conjugate_negativity_vs_sos_total_positivity`, `char2_mermin_peres_cocycle_and_choi_transpose_separation`, `rational_cayley_unitarity_and_pythagorean_renyi_moments`, `graph_conf2_exchange_betti_and_character_collapse`, `slater_determinant_pauli_exclusion_and_swap_antisymmetry`, `car_clifford_nilpotency_and_occupation_projector`, `pauli_shell_capacities_and_madelung_noble_gas_closures`, `dirac_coulomb_fine_structure_n2_and_darwin_spin_orbit_degeneracy`, `qed_one_loop_lamb_shift_contact_and_bethe_lifting`, `helium_kellner_variational_bound_and_virial_identity`, `helium_ortho_para_exchange_splitting_and_rhf_contraction`, `dirichlet_square_well_laplacian_and_sturm_nodes`, `harmonic_oscillator_truncated_fock_ladder_and_boundary_defect`, `potential_barrier_transfer_matrix_and_flux_conservation`, `stern_gerlach_three_filter_regeneration_and_rabi_cayley_step`, `spin_half_pair_clebsch_gordan_singlet_triplet_casimir`, `rayleigh_schrodinger_perturbation_and_degenerate_stark_splitting`, `pancharatnam_berry_discrete_holonomy_gauge_invariance`, `fermi_golden_rule_short_time_decay_vs_heisenberg_revival`, `carrierEffectPairing_unitEffect_eq_normSq`, `carrierEffectPairing_add_compEffect_eq_normSq`, `gaussRat_normSq_mul`, `carrierNormSq_scale_eq`, `sorkin_i3_phase_blind_polynomial_identity`, `power_rule_p2_shared_ray_context_selection`, `finite_qm_core_carrier_state_effect_pairing_gate`, `cayley_planar_step_norm_preserving`, `kraus_two_branch_trace_and_heisenberg_duality`, `classical_hamilton_free_flow_and_noether_momentum_conservation`, `algebraic_commutator_derivation_leibniz_and_scalar_gauge`, `finite_qm_dynamics_cayley_kraus_step_gate`
- structure (4): `QZeta12`, `Mat2Rat`, `RationalCountermodel2x2`, `GaussRat`
- abbrev (80): `P2`, `P4`, `P22`, `symDeg4FrameSum`, `sorkinI3`, `symDeg4AxisReadout`, `zero`, `one`, `zeta`, `sub`, `mul`, `conj`, `bornWeight`, `normN0`, `normN1`, `vPlus`, `vMinus`, `readoutAB`, `zero`, `id`, `add`, `mul`, `sub`, `transpose`, `tr`, `det`, `comm`, `quadForm`, `rot207`, `pauliX2`, `pauliZ2`, `rhoReal2`, `quadReadoutRat`, `quarticReadoutRat`, `diag2Rat`, `rhoQuasi2Rat`, `stepSingular2Rat`, `AdmitsImport`, `modelDrop207`, `modelDrop208`, `modelDrop209`, `modelDrop210`, `modelDrop211`, `countermodelFor`, `ewDressingMat`, `ewDressedDoublet`, `ewNeutralMassSqMat`, `ewMW2`, `ewMZ2`, `weinbergSin2`, `weinbergCos2`, `weinbergPiGamma`, `weinbergPiZ`, `anomalySU3SqU1`, `anomalySU2SqU1`, `anomalyGravSqU1`, `anomalyU1CubicQuarks`, `anomalyU1CubicLeptons`, `anomalyU1CubicTotal`, `suNCasimirFundamental`, `suNCasimirAdjoint`, `suNSingletChannelCoeff`, `suNOctetChannelCoeff`, `suNSextetChannelCoeff`, `suNAntitripletChannelCoeff`, `qcdBeta0`, `qcdBeta1`, `zero`, `one`, `add`, `mul`, `conj`, `normSq`, `dressEntry`, `quartet`, `minkowskiEta2`, `lorentzBoost2`, `dressedSimplicialMetric2`, `cayleyStep2`, `eulerStep2`
- inductive (1): `SingleSystemImport`

### `Physics/Quantum/FiniteQcdColorWilsonLoops.lean`
- imports: `Mathlib.Data.Rat.Defs`, `Mathlib.Tactic.Ring`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.NormNum`
- namespaces: `FiniteQcdColorWilsonLoops`
- def (16): `casimirFund`, `casimirAdj`, `channelSinglet`, `channelOctet`, `channelSextet`, `channelAntitriplet`, `wilsonArea`, `wilsonPerim`, `qcdBeta0`, `qcdBeta1`, `naiveDiracDoublerCount`, `authorizesFiniteStatement`, `evaluateFiniteWilsonBeta0ConfinementRelation`, `repoDiracDoublingPolicy`, `f002ContinuumQcdStatus`, `tfq0011RepoLedger`
- theorem (10): `su3_color_casimir_and_fierz_channel_identities`, `wilson_plaquette_creutz_ratio_area_vs_perimeter_and_3x3_betti`, `qcd_beta0_asymptotic_freedom_window_and_beta1_banks_zaks`, `naive_lattice_dirac_doubling_obstruction_and_wilson_lift`, `nonabelian_su3_klein_four_gribov_copies_and_spanning_tree_gauge`, `exact_rational_certificate_vs_float_benchmark_epistemic_separation_fence`, `finite_wilson_beta0_control_not_continuum_confinement_fence`, `lattice_dirac_doubling_recorded_as_explicit_obstruction_fence`, `f002_continuum_qcd_remains_open_interface_fence`, `tfq0011_finite_qcd_shadow_scope_ledger_fence`
- structure (1): `Tfq0011ScopeLedger`
- inductive (4): `ArtifactArithmeticKind`, `ContinuumConfinementStatus`, `DiracDoublingStatus`, `F002ContinuumQcdStatus`

### `Physics/Quantum/FiniteQedElectroweakShadow.lean`
- imports: `Mathlib.Data.Rat.Defs`, `Mathlib.Tactic.Ring`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.NormNum`
- namespaces: `FiniteQedElectroweakShadow`
- def (29): `triangleGaugeCoupling`, `triangleDiv0`, `triangleDiv1`, `triangleDiv2`, `gaussMul`, `gaussSub`, `gaussConj`, `gaussNormSq`, `pythPhase345`, `mat2Zero`, `mat2Id`, `mat2Add`, `mat2Mul`, `mat2Tr`, `mat2Det`, `carAnn`, `carCre`, `carNum`, `qedLambContactCoeff`, `weinbergSin2Witness`, `weinbergCos2Witness`, `piGammaWitness`, `piZWitness`, `neutralMassSqWitness`, `evaluateF002QedAuthorization`, `f002RepoQedFloor`, `checksDeclaredFiniteIdentity`, `claimsContinuumQedDerivation`, `tfq0010RepoLedger`
- theorem (10): `discrete_ward_identity_and_coboundary_gauge_coupling_invariance`, `charged_gaussian_rational_link_transport_and_vertex_covariant_difference`, `finite_clifford_car_nilpotency_and_occupation_number_projector`, `dirac_coulomb_n2_fine_structure_darwin_and_spin_orbit_degeneracy`, `qed_one_loop_vacuum_polarization_and_lamb_shift_contact_datum`, `weinberg_electroweak_projectors_and_custodial_rho_identity`, `gell_mann_nishijima_and_anomaly_cancellation_at_nc3_vs_nc1`, `f002_interface_inventory_does_not_derive_continuum_qed_fence`, `finite_qed_computational_controls_scope_separation_fence`, `tfq0010_finite_qed_and_electroweak_shadow_ledger_fence`
- structure (4): `GaussRat`, `Mat2Rat`, `F002FloorQedInterface`, `Tfq0010ScopeLedger`
- inductive (2): `ContinuumQedAuthorization`, `FiniteQedControlFamily`

### `Physics/Quantum/Gauge/GaugeActionFoundationChecks.lean`
- imports: `Mathlib.Algebra.Lie.TraceForm`, `Mathlib.Algebra.Lie.Matrix`, `Mathlib.LinearAlgebra.Matrix.Trace`, `Mathlib.LinearAlgebra.Matrix.Notation`, `Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv`, `Mathlib.Tactic.FinCases`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.Ring`
- namespaces: `GaugeActionFoundationChecks`
- def (2): `centralPairing`, `neutralCoefficients`
- theorem (12): `abelian_killing_zero`, `central_pairing_invariant`, `central_pairing_positive`, `central_pairing_not_killing_multiple`, `invariant_linear_form_zero_of_bracket_span`, `matrix_commutator_trace_zero`, `derivative_square_not_maxwell`, `neutral_lepton_convention`, `neutral_quark_coefficients`, `printed_down_current_ne`, `common_axial_convention_cannot_repair`, `trivial_bundle_curvature_coefficient`
- instance (1): `(anonymous)`

### `Physics/Quantum/Gauge/GaugeActionInteractionChecks.lean`
- imports: `Mathlib.Analysis.Calculus.Deriv.Pow`, `Mathlib.Analysis.Calculus.Deriv.Mul`, `Mathlib.Analysis.Calculus.Deriv.Add`, `Mathlib.Basic.Complex.Basic`, `Mathlib.Algebra.BigOperators.Field`, `Mathlib.Tactic`
- namespaces: `GaugeActionInteractionChecks`
- def (3): `chargedPair`, `cubicPair`, `nonlinearDensity`
- theorem (16): `curvature_pair_expansion`, `antisymmetric_cross_sum`, `charged_pair_normalization`, `charged_pair_components`, `charged_pair_conjugation`, `symmetrized_contraction`, `weak_cubic_pair`, `four_w_pair`, `neutral_four_pair`, `cubic_neutral_linear`, `neutral_quartic_mixing`, `nonlinear_density_nonnegative`, `nonlinear_density_not_quadratic`, `nonlinear_density_derivative`, `nonlinear_flux_derivative`, `nonlinear_principal_coefficient_positive`

### `Physics/Quantum/Gauge/GaugeAuthorForcingCore.lean`
- imports: (none)
- namespaces: `TUFT`
- def (4): `admissible`, `prodRing`, `classifying_unique`, `U1_forcing`
- theorem (7): `trivial_holonomy_admits_all`, `charge_quantization_forces_holonomy`, `eq_one_of_add_neg_one_eq_zero`, `domain_idempotents_trivial`, `product_has_zero_divisors`, `every_field_configuration_is_in_the_bundle`, `second_diff_affine_invariant`
- structure (6): `HolonomySetup`, `MiniRing`, `HoCat`, `BundleFunctor`, `Classifies`, `HEquiv`

### `Physics/Quantum/Gauge/GaugeCalibrationAppendixChecks.lean`
- imports: `Mathlib.Analysis.Real.Pi.Bounds`, `Mathlib.Analysis.SpecialFunctions.Sqrt`, `Mathlib.Tactic.FieldSimp`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.Positivity`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.Ring`
- namespaces: `GaugeCalibrationAppendixChecks`
- def (2): `printedAlpha`, `printedInverseAlpha`
- theorem (10): `printedAlpha_pos`, `fourth_root_fourth_power`, `printed_inverse_fourth_power`, `printed_inverse_decimal_bounds`, `printed_reference_alpha_pull`, `codata_2022_alpha_pull`, `one_tenth_percent_electron_error_exceeds_three_million_sigmas`, `electromagnetic_scale_calibration_changes_masses`, `anchor_removes_one_scale`, `gravitational_scale_calibration`

### `Physics/Quantum/Gauge/GaugeChargePhaseDescent.lean`
- imports: `Mathlib.Analysis.SpecialFunctions.Complex.Circle`, `Mathlib.Tactic`
- namespaces: `GaugeChargePhaseDescent`
- theorem (4): `same_circle_phase`, `half_charge_changes_identity_test`, `no_half_charge_descent`, `charge_descends_iff_integer`

### `Physics/Quantum/Gauge/GaugeDarkSectorObstructions.lean`
- imports: `Mathlib.Analysis.Calculus.FDeriv.Symmetric`, `Mathlib.Analysis.SpecialFunctions.Integrals.Basic`, `Mathlib.Analysis.Complex.ExponentialBounds`, `Mathlib.Topology.LocallyConstant.Basic`, `Mathlib.Tactic`
- namespaces: `GaugeDarkSectorObstructions`
- def (14): `exponentialScale`, `timeDeceleration`, `inferredH`, `redshiftDeceleration`, `fixedRadiusVelocity`, `coordinateVector`, `secondComponent`, `divCurlExpansion`, `observedVelocity`, `proposedVelocity`, `printedError`, `percentError`, `trefoilRatio`, `claimedDimension`
- theorem (30): `continuous_discrete_invariant_constant`, `raychaudhuri_reduction_needs_constraint`, `raychaudhuri_with_flat_constraint`, `constant_H_balance`, `exponentialScale_deriv`, `exponentialScale_second_deriv`, `positive_constant_H_accelerates`, `constant_H_deceleration`, `coasting_rate_deriv`, `reciprocal_bias_exact`, `integrated_linear_bias`, `average_linear_bias`, `average_bias_not_endpoint`, `affine_distance_derivative`, `inverse_distance_derivative_is_inferredH`, `inferredH_deriv`, `inferred_deceleration_plus_sign`, `small_bias_positive_slope_not_negative_q`, `fixedRadiusVelocity_limit`, `fixedRadiusVelocity_square`, `fixedRadiusVelocity_halves`, `divCurl_coordinate_expansion_zero`, `hbar_c_over_G_radius_dimensions`, `printed_density_dimension_not_mass_density`, `printed_velocity_square_dimensions`, `printed_velocity_square_not_velocity_dimension`, `velocity_table_errors_round_correctly`, `trefoil_ratio_exact`, `claimed_dimension_rewrite`, `claimed_dimension_rounds_to_two_point_zero_six`
- abbrev (1): `V`

### `Physics/Quantum/Gauge/GaugeDeterminantInformationLoss.lean`
- imports: `Mathlib.LinearAlgebra.UnitaryGroup`, `Mathlib.Analysis.Complex.Basic`, `Mathlib.Tactic.NormNum`
- namespaces: `GaugeDeterminantInformationLoss`
- def (1): `minusIdentity`
- theorem (4): `minus_identity_distinct`, `determinant_constant`, `determinant_not_injective`, `shared_identity_has_no_nonzero_commutator`
- abbrev (2): `MatrixTwo`, `SpecialUnitaryTwo`

### `Physics/Quantum/Gauge/GaugeFiveSphereObstructions.lean`
- imports: `Mathlib.LinearAlgebra.ExteriorPower.Basic`, `Mathlib.Analysis.InnerProductSpace.Basic`, `Mathlib.GroupTheory.GroupAction.Basic`, `Mathlib.NumberTheory.Harmonic.ZetaAsymp`, `Mathlib.NumberTheory.ZetaValues`, `Mathlib.Analysis.Real.Pi.Bounds`, `Mathlib.LinearAlgebra.Matrix.Determinant.Basic`, `Mathlib.Tactic.FieldSimp`, `Mathlib.Tactic.FinCases`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.Ring`
- namespaces: `GaugeFiveSphereObstructions`
- def (3): `fiveSphereZeta`, `hopfBoundaryOne`, `hopfBoundaryTwo`
- theorem (20): `two_three_wedge_commute`, `even_square_leibniz`, `even_action_zero_of_leibniz_stokes`, `skew_inner_self_zero`, `skew_real_eigenvalue_zero`, `transitive_invariant_nonempty_eq_univ`, `fiveSphereZeta_derivative`, `fiveSphereZeta_derivative_log_term`, `fiveSphereZeta_derivative_not_truncated`, `zeta_three_re_le_zeta_two`, `five_helicity_product`, `five_helicity_assembly_ne`, `printed_hopf_rational_is_zero`, `hopf_boundaries_compose_zero`, `hopf_boundary_two_injective`, `hopf_boundary_one_surjective`, `hopf_complex_exact`, `hopf_based_torsion_ratio`, `component_ratio_not_normalized_fraction`, `printed_bottom_below_reported_interval`

### `Physics/Quantum/Gauge/GaugeFlavorPhaseObstructions.lean`
- imports: `Mathlib.Analysis.Matrix.Spectrum`, `Mathlib.Analysis.Complex.Exponential`, `Mathlib.Analysis.Real.Pi.Bounds`, `Mathlib.LinearAlgebra.Alternating.Basic`, `Mathlib.LinearAlgebra.Dimension.Finrank`, `Mathlib.LinearAlgebra.SymplecticGroup`, `Mathlib.LinearAlgebra.Matrix.Notation`, `Mathlib.Tactic.FinCases`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.Ring`, `Mathlib.Tactic.FieldSimp`, `Mathlib.Tactic.LinearCombination`
- namespaces: `GaugeFlavorPhaseObstructions`
- def (6): `realPath`, `complexPath`, `phaseDiagonal`, `volumeRatioFourth`, `pairedReflectionSigns`, `pairedReflection`
- theorem (30): `contact_normalization`, `contact_normalization_ne_printed`, `four_form_on_three_dimensions`, `invariant_derivative`, `commuting_operator_preserves_weight`, `commuting_diagonal_has_no_distinct_weight_entry`, `complex_phase_unit_modulus`, `realPath_isHermitian`, `phaseDiagonal_unitary`, `shared_phase_removal`, `shared_left_unitary_cancels`, `real_mixing_matrix`, `real_matrix_quartet_zero`, `realPath_orthogonal_diagonalization`, `real_sandwich_complexification`, `phase_lift_diagonalizes`, `shared_phase_mixing_quartet_zero`, `phase_lift_unitary`, `shared_phase_pair_has_real_mixing`, `realPath_determinant`, `geometric_mean_couplings_change_determinant`, `trefoil_orbifold_euler`, `omitted_cabibbo_term_exceeds_fifty_errors`, `printed_alpha_pull`, `volume_ratio_scale_power`, `pairedReflection_orthogonal`, `pairedReflection_determinant`, `pairedReflection_in_SO10`, `pairedReflection_does_not_preserve_standard_J`, `pairedReflection_fixed_point_tangent_witness`
- abbrev (1): `TenCoordinates`

### `Physics/Quantum/Gauge/GaugeFormalBayesChecks.lean`
- imports: `GaugeAuthorForcingCore`, `Mathlib.Probability.Distributions.Gaussian.Real`, `Mathlib.Algebra.Order.Chebyshev`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.Positivity`, `Mathlib.Tactic.Ring`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.FieldSimp`
- namespaces: `GaugeFormalBayesChecks`
- def (5): `halfLineSetup`, `pointCategory`, `pointBundles`, `pointClassifies`, `posterior`
- theorem (22): `half_line_admissible`, `half_line_has_rejected_charge`, `half_line_allows_every_positive_real`, `half_line_holonomy_nontrivial`, `formal_completeness_has_trivial_model`, `forgetting_a_field_label_is_not_injective`, `surjectivity_does_not_supply_uniqueness`, `real_affine_second_difference`, `listed_constraint_count`, `listed_constraint_count_not_thirty`, `mean_does_not_determine_sum_squares`, `sum_squared_deviations`, `gaussian_density_ratio`, `gaussian_exponent_for_printed_scales`, `printed_exponent_differs_at_nonzero_residual`, `printed_bayes_factor_upper_bound`, `category_exponents_exceed_printed_counts`, `category_exponents_sum`, `posterior_gap_from_printed_inputs`, `posterior_gap_bounds`, `printed_posterior_gap_incorrect`, `printed_posterior_lower_bound_still_holds_conditionally`

### `Physics/Quantum/Gauge/GaugeFoundationChecks.lean`
- imports: `Mathlib.Topology.FiberBundle.Constructions`, `Mathlib.Analysis.Complex.Circle`, `Mathlib.Topology.Homotopy.Basic`, `Mathlib.Algebra.Lie.Matrix`, `Mathlib.Algebra.Lie.Subalgebra`, `Mathlib.LinearAlgebra.Matrix.Notation`, `Mathlib.LinearAlgebra.Span.Basic`, `Mathlib.Analysis.Calculus.Deriv.Mul`, `Mathlib.Analysis.Calculus.Deriv.Add`, `Mathlib.Tactic.FinCases`, `Mathlib.Tactic.FunProp`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.Ring`
- namespaces: `GaugeFoundationChecks`
- def (7): `circleSection`, `affineMatrix`, `affineAlgebra`, `diagGenerator`, `shearGenerator`, `constantToIdentity`, `lineDerivative`
- theorem (18): `circle_bundle_has_global_chart`, `circle_section_continuous`, `circle_section_projects`, `product_fiber_unique_translation`, `affine_matrix_lie`, `affine_members_decompose`, `affine_sector_spans_disjoint`, `affine_cross_bracket_nonzero`, `each_affine_sector_commutes`, `zero_second_sector_has_zero_cross_bracket`, `commuting_sectors_need_not_be_disjoint`, `product_cocycle_splits`, `distinct_maps_are_homotopic`, `line_derivative_zero`, `line_derivative_one`, `line_derivatives_distinct`, `line_derivative_add`, `line_derivative_leibniz`
- abbrev (2): `CircleTotal`, `M`

### `Physics/Quantum/Gauge/GaugeIntroductionChecks.lean`
- imports: `Mathlib.LinearAlgebra.Projection`, `Mathlib.Basic.Real.Basic`, `Mathlib.Data.Fin.Basic`, `Mathlib.Tactic.NormNum`
- namespaces: `GaugeIntroductionChecks`
- theorem (4): `normalized_vector_not_horizontal`, `nonzero_scaled_normalized_vector_not_horizontal`, `arbitrarily_many_points_fit_two_coefficients`, `some_three_point_data_have_no_affine_fit`

### `Physics/Quantum/Gauge/GaugeNeutrinoModeObstructions.lean`
- imports: `Mathlib.Analysis.InnerProductSpace.Calculus`, `Mathlib.Analysis.Fourier.AddCircle`, `Mathlib.Analysis.SpecialFunctions.Exp`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.Ring`, `Mathlib.Tactic.FieldSimp`
- namespaces: `GaugeNeutrinoModeObstructions`
- theorem (16): `norm_squared_hessian`, `norm_squared_hessian_apply`, `printed_neutrino_coefficient_lt`, `common_prefactor_forces_same_slope`, `printed_neutrino_prefactor_impossible`, `circle_fourier_derivative`, `circle_second_mode_not_first_eigenvalue`, `circle_all_modes_nonzero`, `imaginary_eigenvalue_has_nonzero_square`, `printed_neutrino_splittings`, `neutrino_splitting_index_identity`, `rounded_neutrino_delta32_below_pdg`, `supplied_s9_spectrum_gap`, `s9_multiplicity_centering`, `lowest_s9_multiplicity`, `ambient_and_tangent_three_form_counts`

### `Physics/Quantum/Gauge/GaugePhaseInformationLoss.lean`
- imports: `Mathlib.Analysis.Complex.Circle`, `Mathlib.LinearAlgebra.Matrix.Trace`, `Mathlib.LinearAlgebra.Matrix.ConjTranspose`, `Mathlib.Tactic.Ring`
- namespaces: `GaugePhaseInformationLoss`
- theorem (5): `circle_outer_invariant`, `outer_hermitian`, `normalized_outer_idempotent`, `normalized_outer_trace`, `finite_phase_average`

### `Physics/Quantum/Gauge/GaugePrequantizationChecks.lean`
- imports: `Mathlib.Algebra.MvPolynomial.PDeriv`, `Mathlib.Basic.Complex.Basic`, `Mathlib.LinearAlgebra.Matrix.Hermitian`, `Mathlib.LinearAlgebra.Matrix.Notation`, `Mathlib.Tactic`
- namespaces: `GaugePrequantizationChecks`
- def (12): `q`, `p`, `poisson`, `prequantum`, `nablaQ`, `nablaP`, `nablaHamiltonian`, `observableA`, `observableB`, `state`, `expectation`, `variance`
- theorem (25): `poisson_q_p`, `poisson_skew`, `poisson_leibniz`, `poisson_jacobi`, `prequantum_add`, `prequantum_scalar`, `prequantum_one`, `prequantum_q`, `prequantum_p`, `prequantum_commutator`, `prequantum_dirac`, `canonical_pair_commutator`, `dirac_condition_iff`, `connection_curvature`, `connection_to_prequantum`, `flat_connection_curvature`, `polarized_position`, `polarized_momentum`, `position_preserves_polarization`, `momentum_preserves_polarization`, `observables_hermitian`, `state_normalized`, `nonzero_commutator`, `commutator_expectation_zero`, `variance_values`
- abbrev (2): `Poly`, `Two`

### `Physics/Quantum/Gauge/GaugeRegularizationAnomalyObstructions.lean`
- imports: `Mathlib`, `GaugeDarkSectorObstructions`
- namespaces: `GaugeRegularizationAnomalyObstructions`
- def (6): `radialPotential`, `radialLaplacian`, `sphereGreenTerm`, `sphereFlux`, `sphereEnergy`, `polynomialBlowup`
- theorem (41): `constant_coefficient_curl_source_zero`, `static_source_cannot_equal_positive_density`, `radialPotential_eq_quotient`, `radialPotential_derivative`, `radialPotential_second_derivative`, `radialPotential_deriv_function`, `cylindrical_log_laplacian`, `spherical_log_laplacian`, `logarithmic_circular_speed`, `source_density_normalization_condition`, `negative_flux_not_positive_speed`, `mass_matching_with_linear_core`, `quadratic_core_gives_sixth_power`, `core_correlation_counterexample`, `sphereGreenTerm_partial_fractions`, `sphere_green_trace_not_summable`, `abstract_sector_tower_sum`, `zeta_coefficient_cancellation`, `shifted_CS_sine_factor_not_one`, `quoted_Hubble_standardized_offsets`, `quoted_Lambda_standardized_offset`, `sphere_area_integral`, `printed_area_normalization_false`, `sphere_exact_curvature_flux`, `sphere_curvature_energy`, `fixed_zero_flux_different_energy`, `polynomial_blowup_derivative`, `polynomial_blowup_sequence`, `polynomial_blowup_times_before_one`, `hermitian_identity_without_negative_partner`, `quadratic_trace_cancels_but_cubic_doubles`, `charged_conjugate_chirality_pair_anomalous`, `supplied_generation_doublets_even`, `polynomial_Chern_cube_nonzero`, `imaginary_action_exponential`, `imaginary_action_not_unit_phase`, `real_integral_action_has_unit_phase`, `incompatible_finite_marginals`, `unnormalized_constant_observable`, `normalized_constant_observable`, `no_uniform_denominator_for_all_reciprocals`

### `Physics/Quantum/Gauge/GaugeRenormalizationPredictionObstructions.lean`
- imports: `GaugeNeutrinoModeObstructions`, `Mathlib.LinearAlgebra.Matrix.Trace`, `Mathlib.LinearAlgebra.Matrix.Notation`, `Mathlib.Analysis.Complex.Basic`, `Mathlib.Tactic.FinCases`
- namespaces: `GaugeRenormalizationPredictionObstructions`
- def (8): `printedHopfForm`, `candidateQGT`, `tableAcceleration`, `tableLength`, `tableDuration`, `phaseValues`, `steeringValues`, `polarizationValues`
- theorem (23): `circle_second_derivative`, `positive_circle_modes_have_gap`, `positive_circle_spectrum_unbounded`, `square_derivative`, `square_finite_difference`, `finite_difference_not_derivative`, `beta_coordinate_chain_rule`, `unnormalized_scalar_trace`, `scalar_trace_can_change_beta`, `printed_hopf_vertical_normalization`, `quoted_planck_time_ratio`, `orthogonality_after_operator_not_kernel`, `candidate_qgt_hermitian`, `candidate_qgt_quadratic`, `candidate_qgt_negative_witness`, `phase_table_rounding`, `steering_table_rounding`, `polarization_table_rounding`, `corrected_neutrino_comparison`, `quoted_electron_uncertainty_inflation`, `electron_literal_point_offset`, `electron_rounding_lower_offset`, `supplied_muon_comparisons`

### `Physics/Quantum/Gauge/GaugeRightActionEquivariance.lean`
- imports: `Mathlib.LinearAlgebra.Matrix.Notation`, `Mathlib.Data.Matrix.Mul`, `Mathlib.Basic.Real.Basic`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.FinCases`
- namespaces: `GaugeRightActionEquivariance`
- def (4): `g`, `gInv`, `xi`, `invertibleWitness`
- theorem (3): `inverse_products`, `printed_inverse_adjoint_fails`, `corrected_adjoint_identity`
- abbrev (1): `M`

### `Physics/Quantum/Gauge/GaugeSpectralDeterminantObstruction.lean`
- imports: `Mathlib.LinearAlgebra.Matrix.PosDef`, `Mathlib.LinearAlgebra.Matrix.Determinant.Basic`, `Mathlib.LinearAlgebra.Matrix.Trace`, `Mathlib.Algebra.Order.Star.Real`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.FinCases`, `Mathlib.Tactic.Linarith`
- namespaces: `GaugeSpectralDeterminantObstruction`
- def (2): `first`, `second`
- theorem (5): `positive_definite`, `equal_determinants`, `unequal_traces`, `shifted_determinants`, `distinct_eigenvalue_one`
- abbrev (1): `MatrixTwo`

### `Physics/Quantum/Gauge/GaugeSpectralFoundationChecks.lean`
- imports: `Mathlib.RepresentationTheory.Intertwining`, `Mathlib.Probability.Distributions.Gaussian.Real`, `Mathlib.LinearAlgebra.Matrix.NonsingularInverse`, `Mathlib.Tactic`
- namespaces: `GaugeSpectralFoundationChecks`
- theorem (10): `kernel_element_intertwiner_zero`, `double_central_matrix_action`, `printed_negative_shift_fails`, `corrected_branch_shifts`, `no_common_signed_shift`, `supplied_multiplicities_differ`, `squared_operator_eigenvalue`, `negative_value_not_real_mass_square`, `unhalved_quadratic_gaussian_density`, `unhalved_quadratic_gaussian_variance`

### `Physics/Quantum/Gauge/GaugeSpectralReductionObstructions.lean`
- imports: `Mathlib.LinearAlgebra.QuadraticForm.Basic`, `Mathlib.Basic.Real.Basic`, `Mathlib.Data.Fin.VecNotation`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.Ring`
- namespaces: `GaugeSpectralReductionObstructions`
- def (1): `lorentzPlane`
- theorem (8): `no_surjective_nonnegative_pullback`, `lorentz_negative_direction`, `no_lorentz_plane_quotient`, `positive_eigenvector_not_plus_zero`, `claimed_minmax_bound_insufficient`, `claimed_dimension_exceeds_two_at_every_positive_level`, `inverse_sqrt_determinant_exponent`, `inverse_sqrt_exponent_not_claimed_suppression`

### `Physics/Quantum/Gauge/GaugeTorsionQuadraticObstruction.lean`
- imports: `Mathlib.LinearAlgebra.Matrix.PosDef`, `Mathlib.Algebra.Order.Star.Real`, `Mathlib.Basic.Real.Basic`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.Ring`
- namespaces: `GaugeTorsionQuadraticObstruction`
- def (2): `normQuadratic`, `alternativeQuadratic`
- theorem (10): `alternative_homogeneous`, `alternative_parallelogram`, `norm_nonnegative`, `norm_zero_iff`, `norm_positive`, `alternative_positive`, `trace_frame_invariant`, `norm_frame_invariant`, `alternative_frame_invariant`, `alternative_not_proportional`
- abbrev (1): `M`

### `Physics/Quantum/Gauge/GaugeTorsorOriginObstruction.lean`
- imports: `Mathlib.Algebra.Torsor.Basic`
- namespaces: `GaugeTorsorOriginObstruction`
- theorem (4): `translation_preserves_heap`, `nonzero_translation_moves`, `no_translation_invariant_origin`, `every_chosen_point_has_identity_laws`

### `Physics/Quantum/Gauge/GaugeTorusSpectralChecks.lean`
- imports: `Mathlib.NumberTheory.Harmonic.ZetaAsymp`, `Mathlib.Analysis.Real.Pi.Bounds`, `Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp`, `Mathlib.Analysis.SpecialFunctions.Pow.Deriv`, `Mathlib.Analysis.Complex.Circle`, `Mathlib.LinearAlgebra.QuadraticForm.Basic`, `Mathlib.Tactic.FieldSimp`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.Ring`, `Mathlib.Tactic.LinearCombination`
- namespaces: `GaugeTorusSpectralChecks`
- def (3): `positiveCurlZeta`, `curlTerm`, `cutoffCurlZeta`
- theorem (21): `positiveCurlZeta_series`, `positiveCurlZeta_derivative`, `positiveCurl_logdet`, `positiveCurl_logdet_not_truncated`, `even_evolution_ne_heat`, `cyclic_invariance_does_not_select_weight`, `quadratic_not_amplitude_invariant`, `quadratic_radial_derivative`, `curlTerm_summable`, `cutoffCurlZeta_series`, `curlTerm_derivative`, `cutoffCurlZeta_derivative`, `cutoff_logdet_successor`, `cutoff_logdet_two`, `cutoff_logdet_three`, `cutoff_determinant_ratio_two`, `cutoff_determinant_ratio_three`, `framing_phase_not_positive_dressing`, `left_invariant_nonempty_eq_univ`, `trefoil_quadratic_unique_other_root`, `printed_muon_outside_reported_error`

### `Physics/Quantum/Gauge/RaveraDfmFiniteToContinuum.lean`
- imports: (none)
- namespaces: `RaveraDfmFiniteToContinuum`, `Mat2Rat`, `GaussRat`
- def (1): `l5aProvenance`
- theorem (18): `ew_dfm_goldstone_elimination_on_sphere`, `ew_gaussian_4d_goldstone_elimination`, `weinberg_projectors_complete_orthogonal_idempotent`, `ew_custodial_rho_eq_one`, `sm_all_four_anomalies_cancel_at_nc3_and_fail_at_nc1`, `sm_anomaly_polynomials_general_nc`, `ckm_bipartite_dfm_parameter_count`, `jarlskog_quartet_rephasing_dressing_invariance`, `two_gen_cabibbo_artificial_cp_phase_zero`, `three_gen_ckm_substantial_jarlskog_witness`, `su3_diagonal_klein_four_landau_gribov_copies`, `spanning_tree_dfm_eliminates_gribov_copies`, `mat2_mul_assoc`, `mat2_mul_id`, `spanning_tree_nonabelian_mat2_factorization`, `lorentz_boost_preserves_minkowski_and_det_one`, `cartan_regge_tetrad_dressed_metric_invariance`, `cartan_regge_hinge_holonomy_and_bianchi_witness`
- structure (2): `Mat2Rat`, `GaussRat`
- abbrev (34): `zero`, `id`, `add`, `sub`, `mul`, `transpose`, `tr`, `det`, `ewDressingMat`, `ewDressedDoublet`, `ewNeutralMassSqMat`, `ewMW2`, `ewMZ2`, `weinbergSin2`, `weinbergCos2`, `weinbergPiGamma`, `weinbergPiZ`, `anomalySU3SqU1`, `anomalySU2SqU1`, `anomalyGravSqU1`, `anomalyU1CubicQuarks`, `anomalyU1CubicLeptons`, `anomalyU1CubicTotal`, `zero`, `one`, `add`, `mul`, `conj`, `normSq`, `dressEntry`, `quartet`, `minkowskiEta2`, `lorentzBoost2`, `dressedSimplicialMetric2`

### `Physics/Quantum/GleasonBornCompletion.lean`
- imports: `GleasonGaussianBridge`, `Mathlib.LinearAlgebra.Matrix.PosDef`, `Mathlib.Topology.Instances.Matrix`
- namespaces: `BornFinite.BornCompletion`
- def (3): `toMatrix`, `Qc`, `QcRay`
- theorem (8): `eq_on_nonzero_of_eq_on_ι`, `F_eq_QcRay`, `Qc_nonneg`, `toMatrix_posSemidef`, `eq_of_re_dotC_mulVec_self`, `born_density_matrix_of_uniformlyRayContinuous`, `isUniformlyRayContinuous_quadRay`, `uniformlyRayContinuous_frameFunction_iff`
- lemma (19): `toMatrix_isHermitian`, `trace_toMatrix`, `mulVec_ι`, `dotC_eq_dotProduct`, `dotC_mulVec_left`, `im_dotC_mulVec_self`, `Qc_ι`, `Qc_smul`, `continuous_mulVec`, `continuous_Qc`, `QcRay_ι`, `QcRay_smul`, `continuousOn_QcRay`, `denseRange_ι`, `quadNum_nonneg_of_quadRay_nonneg`, `dotC_single_mulVec_single`, `exists_phase`, `normSq_dotC_normalize`, `nsq_sub_eq`

### `Physics/Quantum/GleasonContinuumDevelopment.lean`
- imports: `GleasonContinuumShadow`
- namespaces: `BornFinite.ContinuumDevelopment`, `GleasonReal`, `GleasonComplex`, `BornFinite.ContinuumDevelopment`
- def (38): `mulConjTransposeVec`, `frobNormSq`, `gramHermForm3`, `scaleHermForm3`, `factorizedState3`, `complexQuadForm`, `complexRayleigh`, `matEntryL1Norm`, `IsDim1FrameValuation`, `GVec2.NonZero`, `GVec2.inner`, `normSqVec2`, `IsFrame2`, `IsFrameFunction2`, `IsNonnegFrameFunction2`, `quadRay2`, `dim2AxisCounterexample`, `dotCD`, `complexQuadFormD`, `submatrix3D`, `IsContinuumFrame3`, `IsContinuumFrameFunction3`, `IsNonnegContinuumFrameFunction3`, `compressionTrace`, `IsTightState`, `basisEscapeState`, `AttainsExtrema`, `deflateIso`, `deflateIsoC`, `AttainsExtremaC`, `nsqD`, `IsOrthonormalTripleD`, `embed3D`, `IsOrthonormalBasisD`, `replaceBasis3D`, `restrict3D`, `complexRayleighD`, `subspaceMatrix3D`
- theorem (132): `scaleHermForm3_tr`, `quadNum_scaleHermForm3`, `quadRay_scaleHermForm3`, `gramHermForm3_tr`, `frobNormSq_nonneg`, `frobNormSq_pos_of_entry_ne_zero`, `frobNormSq_ne_zero_of_entry_ne_zero`, `quadNum_gramHermForm3`, `gramHermForm3_quadNum_nonneg`, `factorizedState3_tr_eq_one`, `factorizedState3_quadNum_nonneg`, `toMatrix_factorizedState3_posSemidef_and_trace_one`, `matEntryL1Norm_nonneg`, `complexQuadForm_toMatrix`, `complexRayleigh_toMatrix`, `complexQuadForm_sub`, `complexRayleigh_sub`, `abs_complexQuadForm_le`, `abs_complexRayleigh_sub_le`, `factorizedState3_born_prob_error_le`, `complex_hermitian_unique_of_rayleigh_eq`, `dim0_no_nonzero_vectors`, `dim0_frameValuation_vacuously_unique`, `dim1_frameValuation_eq_one`, `dim2AxisCounterexample_isNonnegFrameFunction2`, `dim2AxisCounterexample_not_quadratic`, `dim2_projection_measure_obstruction`, `submatrix3D_isHermitian`, `submatrix3D_trace_eq_subspace_weight`, `compat_submatrix3D_overlap`, `eq_of_complexQuadFormD_eq`, `exists_continuumFrame3_completion`, `nonneg_continuum_frameFunction_bounds`, `continuum_piron_subadditivity`, `continuum_eq_zero_on_perp_of_pole_one`, `compressionTrace_mono`, `tail_weight_le_of_tight`, `basisEscapeState_nonneg`, `basisEscapeState_normalized_at_stage`, `basisEscapeState_compression_eq_zero_of_ge`, `basisEscapeState_escapes_to_zero_without_tightness`, `IsNonnegFrameFunction.comp_ofFrame`, `weight_nonneg_of_nonneg`, `le_weight_of_nonneg`, `bounded_of_nonneg`, `ortho_add_le_weight_of_nonneg`, `ortho_le_weight_sub_of_nonneg`, `eq_zero_on_perp_of_pole_eq_weight`, `tangentStep_le_add_equator_of_nonneg`, `tangentStep_sub_le_weight_sub_pole_of_nonneg`, `equator_const_is_min_of_max`, `exists_common_normal_lat_add`, `exists_lat_pair_sum_eq_refPt`, `prop1_pole_of_max`, `continuousOn_of_max_and_equator_const`, `prop1_of_max`, `sum_phat_of_max`, `sum_rhat_of_min`, `eq_stdQuad_on_six_circles_of_extrema`, `pure_state_nonneg_gleason_real`, `nonempty_image_sphere3`, `bddAbove_image_sphere3_of_nonneg`, `bddBelow_image_sphere3_of_nonneg`, `le_sSup_sphere3_of_nonneg`, `sInf_sphere3_le_of_nonneg`, `sSup_sphere3_bounds_of_nonneg`, `attainsExtrema_of_continuousOn_sphere3`, `attainsExtrema_of_continuousOn`, `exists_min_on_equator_pole_of_max_and_min`, `exists_min_perp_of_max_and_min`, `isFrameFunction_deflateIso`, `isNonnegFrameFunction_deflateIso`, `axisymmetric_mixed_state_nonneg_gleason_real`, `eq_zero_of_vanishes_on_six_circles_of_extrema`, `mixed_state_gleason_real_of_extrema`, `gleason_real_of_continuousOn_sphere3`, `triaxial_eigenvalues_nonneg_and_ordered`, `stdQuad_nonneg_and_le_weight_of_eigenvalues`, `nonneg_gleason_real_of_extrema`, `nonneg_gleason_real_of_continuousOn_sphere3`, `IsNonnegFrameFunctionC.pullback`, `weight_nonneg_of_nonnegC`, `le_weight_of_nonnegC`, `bounded_of_nonnegC`, `ortho_add_le_weight_of_nonnegC`, `ortho_le_weight_sub_of_nonnegC`, `eq_zero_on_perp_of_pole_eq_weightC`, `prop1_of_maxC`, `pure_state_nonneg_gleason_complex`, `isFrameFunctionC_deflateIsoC`, `isNonnegFrameFunctionC_deflateIsoC`, `axisymmetric_mixed_state_nonneg_gleason_complex`, `nonempty_image_sphereC`, `bddAbove_image_sphereC_of_nonnegC`, `bddBelow_image_sphereC_of_nonnegC`, `le_sSup_sphereC_of_nonnegC`, `sInf_sphereC_le_of_nonnegC`, `sSup_sphereC_bounds_of_nonnegC`, `attainsExtremaC_of_continuousOn_sphereC`, `attainsExtremaC_of_continuousOn`, `complex_eigenvalues_nonneg_and_ordered`, `isOrthonormalTripleD_single`, `dotCD_embed3D`, `nsqD_embed3D`, `embed3D_ne_zero_iff`, `continuous_embed3D`, `isOrthonormalBasisD_single`, `isOrthonormalTripleD_of_basis`, `isOrthonormalBasisD_replaceBasis3D`, `sum_replaceBasis3D_sub`, `isFrameFunctionC_restrict3D_of_basis`, `isFrameFunctionC_restrict3D`, `isNonnegFrameFunctionC_restrict3D`, `isNonnegFrameFunctionC_restrict3D_of_basis`, `continuousOn_restrict3D`, `gleason_subspace3D_of_continuousD`, `gleason_basis3D_of_continuousD`, `pure_state_nonneg_gleason_subspace3D`, `pure_state_nonneg_gleason_basis3D`, `complexQuadFormD_parallelogram`, `complexQuadFormD_embed3D_single_eq_submatrix3D`, `complexRayleighD_embed3D_single_eq_submatrix3D`, `subspaceMatrix3D_isHermitian`, `subspaceMatrix3D_single_eq_submatrix3D`, `complexQuadFormD_embed3D_eq_subspaceMatrix3D`, `complexRayleighD_embed3D_eq_subspaceMatrix3D`, `hasSubspace3FrameAdditivityD_complexRayleighD`, `eq_of_complexRayleighD_eq`, `sum_conj_mul_of_isOrthonormalBasisD`, `sum_dotCD_mulVec_of_isOrthonormalBasisD`, `sum_complexRayleighD_of_isOrthonormalBasisD`, `isFrameFunctionD_complexRayleighD`
- lemma (42): `norm_coord_sq_le_nsq`, `norm_coord_mul_le_nsq`, `star_eq_zero_iff`, `dotCD_single_mulVec_single`, `dotCD_conj_symm`, `dotCD_mulVec_left`, `im_dotCD_mulVec_self`, `refPt_sub_add_le_of_lt`, `refPt_sub_le_add_of_lt`, `nat_mul_refPt_sub_le`, `refPt_sub_le_nat_mul`, `rat_mul_pole_sub_bounds_of_lat`, `dotCD_add_left`, `dotCD_add_right`, `dotCD_sub_left`, `dotCD_sub_right`, `dotCD_smul_left`, `dotCD_smul_right`, `dotCD_zero_left`, `dotCD_zero_right`, `dotCD_self_eq_nsqD`, `nsqD_nonneg`, `nsqD_eq_zero_iff`, `nsqD_pos_iff_ne_zero`, `nsqD_smul`, `nsqD_single`, `dotCD_single_single`, `embed3D_add`, `embed3D_sub`, `embed3D_smul`, `embed3D_zero`, `embed3D_e0`, `embed3D_e1`, `embed3D_e2`, `dotCD_embed3D_basis_other`, `replaceBasis3D_eq`, `complexQuadFormD_smul`, `complexRayleighD_smul`, `vec3_two`, `dotCD_embed3D_mulVec_embed3D`, `orthonormalC_outer_sum`, `dotC_mulVec_sum_of_isOrthonormalC`
- structure (6): `GVec2`, `HermForm2`, `IsNonnegFrameFunction`, `IsNonnegFrameFunctionC`, `IsFrameFunctionD`, `HasSubspace3FrameAdditivityD`
- abbrev (2): `GaussMatrix3`, `complexQuadForm3`

### `Physics/Quantum/GleasonContinuumShadow.lean`
- imports: `BornGaussianFiniteModel`
- namespaces: `BornFinite.ContinuumShadow`
- def (17): `FibreConstant`, `FactorsThroughOnRange`, `FactorsThroughTotal`, `descendOnRange`, `ApproxDecodes`, `profileL1Dist`, `stageRayProfile`, `stageRefinement`, `anchorRay`, `nineRayProfile`, `decodeNineRayProfile`, `IsQuadraticRayFunction`, `IsNormalizedQuadraticRayFunction`, `maximallyMixedForm3`, `NineRayClose`, `subForm`, `rationalRayModulus`
- theorem (60): `descendOnRange_spec`, `descendOnRange_unique`, `fibreConstant_iff_factorsThroughOnRange`, `factorsThroughOnRange_of_factorsThroughTotal`, `extendFromRange_nonunique_outside_range`, `approxDecodes_query_diff_le`, `approxDecodes_collision_bound`, `approxDecodes_ne_of_gap_gt_two_eps`, `profileL1Dist_nonneg`, `profileL1Dist_self`, `profileL1Dist_comm`, `profileL1Dist_triangle`, `profileL1Dist_eq_zero_iff`, `profileL1Dist_zero_not_eq_of_collision`, `stageRefinement_stageRayProfile`, `stageRefinement_trans`, `fibreConstant_mono_stage`, `anchorRay_nonZero`, `decodeNineRayProfile_nineRayProfile`, `tomographyForm_eq_of_nineRayProfile_eq`, `nineRayProfile_quadRay_tomographyForm`, `nineRayProfile_quadRay_decode`, `decodeNineRayProfile_quadRay`, `decodeNineRayProfile_eq_of_isQuadratic`, `quadratic_ray_eq_decodeNineRayProfile`, `quadratic_fibreConstant_nineRayProfile`, `maximallyMixedForm3_tr`, `quadRay_maximallyMixedForm3`, `vanishesOnNineRays_iff_nineRayProfile_eq_zero`, `nineRayProfile_s3_eq_zero`, `s3_aliases_zero_on_witness_111`, `exoticQi3_witness_111_eq_two_thirds`, `nineRayProfile_exoticQi3_eq_maximallyMixed`, `exoticQi3_aliases_maximallyMixed_on_witness_111`, `quadNum_subForm`, `quadRay_subForm`, `tr_subForm`, `tomography_diag_error_le`, `tomography_offdiag_error_le`, `tomography_coeffNorm_sub_le`, `tomography_quadRay_error_le`, `tomography_trace_error_le`, `tomography_approx_nonneg_of_nineRayClose`, `nineRayClose_trans`, `tomography_quadRay_error_trans`, `abs_Qc_le_coeffNorm_mul_nsq`, `abs_QcRay_le_coeffNorm`, `nsq_parallelogram`, `Qc_add_sub`, `Qc_sub_eq_re_dotC_sub_add`, `Qc_scaled_polar_bound`, `sq_Qc_sub_le`, `abs_Qc_sub_le`, `raySinSq_nonneg_of_nonZero`, `sq_quadRay_sub_le`, `sq_quadRay_sub_le_eight`, `abs_quadRay_sub_le_sqrt`, `rationalRayModulus_pos`, `quadRay_sub_lt_of_raySinSq_lt_modulus`, `isUniformlyRayContinuous_quadRay_constructive`
- lemma (3): `offdiag_a_bound`, `offdiag_b_bound`, `nsq_add_eq`
- abbrev (1): `ObservationProfile`

### `Physics/Quantum/GleasonRationalPlane.lean`
- imports: (none)
- namespaces: `FiniteQm.GleasonRationalPlane`
- def (2): `binaryRay`, `l5aProvenance`
- theorem (5): `binary_values`, `perpendicular_complement`, `no_quadratic_representation`, `scale_invariant`, `orthogonal_frame_sum`

### `Physics/Quantum/GroupParameter.lean`
- imports: (none)
- namespaces: `GroupParameter`
- def (11): `classifyGroupParameter`, `b1Numerator`, `pythRotNumerator`, `pauliZ`, `IsTranscendental`, `LindemannWeierstrassHypothesis`, `terminalOutcome`, `inventoryTotalCount`, `inventoryCarriedCount`, `inventoryRefusedCount`, `l5aProvenance`
- theorem (13): `classify_identity_carried`, `classify_rotation_non_identity`, `classify_boost_non_identity`, `classify_time_non_identity`, `b1_numerator_det`, `pyth_rot_numerator_det`, `pauli_z_trace_zero`, `rotation_parameter_transcendental`, `boost_parameter_transcendental`, `time_parameter_transcendental`, `unified_group_parameter_dichotomy`, `terminal_outcome_correct`, `inventory_partition`
- structure (1): `SubgroupElementRecord`
- inductive (2): `SubgroupType`, `ParameterVerdict`

### `Physics/Quantum/HWCarrierThread.lean`
- imports: `HWKernel`, `FinitePresentedCarrier`, `ReportDynamics`, `FreeLinearization`, `HilbertWalkPhaseBlindPresentation`, `PhaseFiber`, `InterferenceNonDescent`, `TensorCompositionBoundary`
- namespaces: `HilbertWalk.HWCarrierThread`
- def (3): `reports`, `alongPres`, `l5aProvenance`
- theorem (12): `reports_are_the_bool_labels`, `superposition_is_the_phase_blind_fiber`, `mixing_leftover_on_these_reports`, `entanglement_needs_a_tensor_host`, `of_mem_filter`, `same_report_same_amplitude`, `phaseBlind_alongPres`, `push_alongPres_eq_fiber_sum`, `boolFixture_fiber`, `rsum_two_const`, `push_alongPres_scale_two`, `one_carrier_through_mixing_leftover`

### `Physics/Quantum/HWFullThread.lean`
- imports: `HWKernel`, `FinitePresentedCarrier`, `ProbabilitySimplex`, `ReportDynamics`, `ReversibilityGate`, `FreeLinearization`, `InnerProductAdmission`, `PermutationUnitary`, `HilbertWalkPhaseBlindPresentation`, `InterferenceNonDescent`, `OperatorAlgebraShadow`, `BornPairingBoundary`, `TensorCompositionBoundary`, `IrreversibleFork`, `ContinuousDynamicsFork`, `HWThread`, `HWCarrierThread`
- namespaces: `HilbertWalk.HWFullThread`
- def (2): `productHost`, `l5aProvenance`
- theorem (12): `parametric_thread`, `along_report_constant`, `not_along_if_fiber_splits`, `bell_splits_a_fiber`, `bell_not_along_presentation`, `this_report_end_has_two_labels`, `tensor_host_has_four_labels`, `this_report_end_is_not_the_tensor_host`, `bell_is_a_report_of_the_product_host`, `dilations_preserve_this_presentation`, `from_one_presented_carrier`, `one_carrier_through_H000_H016`

### `Physics/Quantum/HWThread.lean`
- imports: `HWKernel`, `FinitePresentedCarrier`, `ReportDynamics`, `ReversibilityGate`, `PermutationUnitary`, `HilbertWalkPhaseBlindPresentation`
- namespaces: `HilbertWalk.HWThread`
- def (1): `l5aProvenance`
- theorem (2): `phaseBlind_intertwines`, `thread_over_boolFixture`

### `Physics/Quantum/HeisenbergRepresentationUniqueness.lean`
- imports: (none)
- namespaces: `HilbertWalk.HeisenbergRepresentationUniqueness`
- def (8): `inv2_3`, `omega3`, `mul_heis3`, `eye_heis3`, `is_central3`, `census_for_character`, `classify_modulus`, `l5aProvenance`
- theorem (12): `center_commutes_heis3`, `generator_commutation_heis3`, `heis3_sum_of_squares`, `heis5_sum_of_squares`, `heis7_sum_of_squares`, `heis11_sum_of_squares`, `declared_census_table_fields`, `char2_is_separated`, `composite6_splits`, `modulus3_declared_census_input`, `modulus9_unclassified`, `falsification_degenerate_carrier`
- structure (2): `Heis3`, `RepresentationCensus`
- instance (1): `(anonymous)`
- inductive (2): `CentralCharacterType`, `ModulusClassificationStatus`

### `Physics/Quantum/HigherDimConductorBounds.lean`
- imports: (none)
- namespaces: `HilbertWalk.HigherDimConductorBounds`
- def (2): `targetLcm120`, `l5aProvenance`
- theorem (23): `css_horodecki_conductor_1_div_120`, `qubit_stabilizer_conductor_4_div_120`, `qubit_hadamard_conductor_8_div_120`, `w_state_conductor_12_div_120`, `all_pauli_stabilizers_embed_in_120`, `prime_2_div_120`, `prime_3_div_120`, `prime_5_div_120`, `prime_7_not_dvd_120`, `prime_7_disc_not_dvd_120`, `escalation_lcm_7_120`, `prime_11_not_dvd_120`, `escalation_lcm_11_120`, `cglmp_3_div_120`, `cglmp_4_phase_not_dvd_120`, `escalation_cglmp_4_120`, `cglmp_5_div_120`, `cglmp_6_div_120`, `cglmp_7_not_dvd_120`, `cglmp_8_phase_not_dvd_120`, `escalation_cglmp_8_120`, `foundationalHierarchyReceipt`, `conductor_escalation_strict`
- structure (1): `ConductorEscalationSummary`

### `Physics/Quantum/HilbertWalkAll.lean`
- imports: `HWKernel`, `FinitePresentedCarrier`, `ProbabilitySimplex`, `HilbertWalkRationals`, `ReportDynamics`, `ReversibilityGate`, `FreeLinearization`, `InnerProductAdmission`, `PermutationUnitary`, `HilbertWalkEnvelope`, `Complexification`, `HilbertWalkPhaseBlindPresentation`, `PhaseFiber`, `InterferenceNonDescent`, `HilbertWalkScale`, `HilbertWalkHadamard`, `U1SelectorBoundary`, `HilbertWalkCircle`, `OperatorAlgebraShadow`, `BornPairingBoundary`, `FrameAdditivity`, `HilbertWalkSameContract`, `TensorCompositionBoundary`, `BilinearProduct`, `HilbertWalkInterface`, `IrreversibleFork`, `DilationCount`, `CollapseDilations`, `ContinuousDynamicsFork`, `FiniteHilbertBoundary`, `MatrixFiniteRecovery`, `HilbertWalkDensity`, `HilbertWalkChannel`, `HilbertWalkGleasonFin`, `HilbertWalkGleason`, `HilbertWalkGleasonExtras`, `HilbertWalkGleasonExtrasDropOne`, `HilbertWalkGleasonFinish`, `HWThread`, `HWCarrierThread`, `HWFullThread`
- namespaces: `HilbertWalk`
- def (1): `l5aProvenance`
- theorem (24): `walk_root_reaches_boundary`, `walk_root_reaches_frame_additivity`, `walk_root_assigns_superposition_and_entanglement`, `walk_root_threads_one_carrier_through_mixing`, `walk_root_bilinear_product_unique`, `walk_root_two_effect_rules_share_unit_total`, `walk_root_sign_fails_connectedness_shadow`, `walk_root_two_level_gauss_matrix_algebra`, `walk_root_finite_gauss_matrix_algebra`, `walk_root_gleason_cannot_run_on_two_label`, `walk_root_gleason_pack_still_imported`, `walk_root_remaining_mnC_extras`, `walk_root_drop_one_count`, `walk_root_four_report_id_dilations`, `walk_root_mix_doubles_total_any`, `walk_root_mix_mix_is_two`, `walk_root_bell_ptr_eq_ident`, `walk_root_diagonal_shadow_does_not_fix_channel`, `walk_root_combining_interface_has_rival`, `walk_root_one_carrier_through_H000_H016`, `walk_root_choice_free_fractional_weights`, `walk_root_two_permutation_lifts`, `walk_root_four_collapse_dilations`, `walk_root_remaining_import_list`

### `Physics/Quantum/HilbertWalkCircle.lean`
- imports: `HWKernel`, `InterferenceNonDescent`, `U1SelectorBoundary`
- namespaces: `HilbertWalk.Circle`
- def (7): `ConnectednessShadow`, `isSign`, `signCarrier`, `isGaussUnit`, `gaussUnitCarrier`, `cyc3Carrier`, `l5aProvenance`
- theorem (10): `isSign_mul`, `sign_every_square_is_one`, `sign_fails_connectedness_shadow`, `sign_excluded_under_connectedness_shadow`, `isGaussUnit_mul`, `gi_sq_ne_one`, `gauss_units_meet_connectedness_shadow`, `cyc3_one_double_ne_zero`, `cyc3_meets_connectedness_shadow`, `sign_excluded_circle_still_imported`
- structure (1): `PhaseCarrier`

### `Physics/Quantum/HilbertWalkGleason.lean`
- imports: `HWKernel`, `FreeLinearization`, `InnerProductAdmission`, `BornPairingBoundary`, `HilbertWalkSameContract`
- namespaces: `HilbertWalk.Gleason`
- def (2): `GleasonDimAtLeastThree`, `l5aProvenance`
- theorem (6): `enumBool_length_two`, `two_label_host_not_gleason_dimension`, `no_three_pairwise_distinct_reports`, `no_three_orthonormal_report_deltas`, `gleason_pack_uniqueness_still_imported`, `gleason_uniqueness_cannot_run_on_two_label_host`

### `Physics/Quantum/HilbertWalkGleasonExtras.lean`
- imports: `HWKernel`, `ReversibilityGate`, `FreeLinearization`, `Complexification`, `HilbertWalkCircle`, `TensorCompositionBoundary`, `HilbertWalkInterface`, `IrreversibleFork`, `ContinuousDynamicsFork`, `MatrixFiniteRecovery`, `HilbertWalkGleasonFin`, `HilbertWalkGleason`
- namespaces: `HilbertWalk.GleasonExtras`
- def (5): `IsFieldPack`, `notSpectral`, `gnormSq`, `SpectralEigenvalueExtra`, `l5aProvenance`
- theorem (17): `one_plus_i_not_unit`, `gauss_not_a_field`, `notSpectral_self_adjoint`, `sq_ge_four_of_abs_ge_two`, `int_mul_self_ne_two`, `int_mul_self_nonneg`, `int_mul_self_ne_neg_two`, `no_gauss_sq_two`, `gnormSq_zero_iff`, `gnormSq_mul`, `gauss_mul_eq_zero`, `notSpectral_apply`, `gadd_mul`, `gneg_mul`, `notSpectral_has_no_gauss_eigenvalue`, `spectral_eigenvalue_extra_fails_on_two_label`, `remaining_extras_for_ordinary_mnC`

### `Physics/Quantum/HilbertWalkGleasonExtrasDropOne.lean`
- imports: `HWKernel`, `ReversibilityGate`, `ContinuousDynamicsFork`, `HilbertWalkGleasonExtras`
- namespaces: `HilbertWalk.GleasonExtrasDropOne`
- def (5): `dropVerdict`, `allExtras`, `lostExtras`, `openExtras`, `l5aProvenance`
- theorem (18): `extra_list_length`, `lost_length`, `open_length`, `extras_complete`, `extras_nodup`, `lost_or_open`, `mem_lost_iff`, `mem_open_iff`, `drop_fieldC_loses_inverses`, `drop_spectral_loses_gauss_eigenvalues`, `drop_continuousTime_loses_report_half_step`, `drop_gleasonUniqueness_necessity_open`, `drop_cptp_necessity_open`, `drop_uniqueTensor_necessity_open`, `drop_circle_necessity_open`, `drop_pythonDual_necessity_open`, `drop_one_count`, `drop_one_is_not_ordinary_mnC`
- inductive (2): `FrozenExtra`, `DropVerdict`

### `Physics/Quantum/HilbertWalkGleasonFinish.lean`
- imports: `HWKernel`, `ReversibilityGate`, `FreeLinearization`, `InnerProductAdmission`, `HilbertWalkCircle`, `BornPairingBoundary`, `TensorCompositionBoundary`, `HilbertWalkInterface`, `IrreversibleFork`, `DilationCount`, `ContinuousDynamicsFork`, `HilbertWalkGleasonExtras`, `HilbertWalkGleasonExtrasDropOne`, `HilbertWalkGleason`
- namespaces: `HilbertWalk.GleasonFinish`
- def (3): `finishFate`, `assigned`, `l5aProvenance`
- theorem (14): `finish_fieldC_refused`, `finish_spectral_refused`, `finish_gleason_imported`, `finish_cptp_imported`, `finish_uniqueTensor_imported`, `finish_circle_imported`, `finish_continuousTime_refused`, `finish_pythonDual_outside_lean`, `susy_unassigned`, `standard_model_gauge_unassigned`, `assigned_leftovers_are_the_three`, `remaining_import_list`, `finish_is_not_ordinary_mnC`, `dropone_open_verdicts_untouched`
- inductive (2): `FinishFate`, `PhysicsName`

### `Physics/Quantum/IntervalMeasurementEvidence.lean`
- imports: `Mathlib.Data.Rat.Defs`, `Mathlib.Tactic.Ring`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.NormNum`
- namespaces: `IntervalMeasurementEvidence`
- def (8): `toGovernanceScalarWithoutPolicy`, `decideIntervalComparison`, `authorizesGovernanceBound`, `repoTfq0191Status`, `affineCalibrationStatus`, `finiteResponseStatus`, `finiteChainClockStatus`, `tfq0191RepoLedger`
- theorem (10): `interval_order_straddling_indeterminacy_vs_strict_comparison`, `decimal_fixed_scale_cannot_represent_one_third_exactly`, `ieee754_f64_tenth_binary_approximation_differs_from_exact_tenth`, `affine_interval_calibration_and_finite_chain_clock_propagation`, `measurement_value_arms_vs_governance_scalar_admission_fence`, `interval_requires_policy_refusal_fence`, `f64_unchecked_decimal_cannot_authorize_exact_bound_fence`, `missing_local_omega_measurement_crate_recorded_fence`, `interval_clock_and_calibration_remain_pending_policy_fence`, `tfq0191_interval_evidence_and_f64_decimal_scope_ledger_fence`
- structure (2): `Tfq0191WitnessStatus`, `Tfq0191ScopeLedger`
- inductive (5): `MeasurementValueKind`, `GovernanceScalarConversion`, `IntervalDecisionOutcome`, `DecimalBoundConstructor`, `IntervalModuleOutputStatus`

### `Physics/Quantum/JordanQubit/CatalogueApplications.lean`
- imports: `SupportedJordanCatalogue`, `JordanConeSquares`
- namespaces: `FiniteQM.CatalogueApplications`
- theorem (3): `no_classical_composite`, `classical_states_are_normalized_squares`, `qubit_states_are_normalized_squares`

### `Physics/Quantum/JordanQubit/CatalogueGeometry.lean`
- imports: `ReconstructionGeometry`, `Mathlib.Analysis.Convex.Combination`, `Mathlib.Analysis.Convex.Topology`, `Mathlib.Analysis.Normed.Affine.AddTorsorBases`, `Mathlib.LinearAlgebra.AffineSpace.Midpoint`
- namespaces: `FiniteQM.CatalogueGeometry`
- theorem (4): `affine_combo`, `extreme_of_unique_affine_max`, `affine_reflection`, `symmetric_frame_bound`

### `Physics/Quantum/JordanQubit/ClassicalModel.lean`
- imports: `CatalogueGeometry`, `Mathlib.Analysis.Convex.StdSimplex`
- namespaces: `FiniteQM.ClassicalModel`
- def (4): `basis`, `states`, `coordEffect`, `system`
- theorem (15): `coord_nonneg`, `coord_le_one`, `coord_one_unique`, `vertex_mem`, `vertex_extreme`, `vertex_frame`, `frame_bound`, `rank_eq`, `dim_eq`, `finite_polytope`, `spectral`, `coords_probability`, `coords_reconstruct`, `pure_eq_vertices`, `coords_image`

### `Physics/Quantum/JordanQubit/ConcreteJordanProducts.lean`
- imports: `ReconstructionArithmetic`, `Mathlib.Analysis.InnerProductSpace.PiL2`, `Mathlib.Analysis.Convex.StdSimplex`, `Mathlib.Tactic`
- namespaces: `FiniteQM.ConcreteJordanProducts`
- def (9): `classicalMul`, `classicalUnit`, `classicalTrace`, `classicalPositive`, `spinMul`, `spinUnit`, `spinTrace`, `spinPositive`, `blochState`
- theorem (16): `classical_comm`, `classical_unit`, `classical_jordan_identity`, `classical_square_positive`, `classical_normalized`, `spin_comm`, `spin_unit`, `spin_jordan_identity`, `spin_square_positive`, `bloch_trace`, `bloch_positive_iff`, `classical_add_left`, `classical_smul_left`, `spin_add_left`, `spin_smul_left`, `normalized_spin_iff`
- abbrev (1): `Spin3`

### `Physics/Quantum/JordanQubit/JordanConeSquares.lean`
- imports: `ConcreteJordanProducts`
- namespaces: `FiniteQM.JordanConeSquares`
- theorem (2): `classical_positive_iff_square`, `spin_positive_iff_square`

### `Physics/Quantum/JordanQubit/QubitModel.lean`
- imports: `CatalogueGeometry`
- namespaces: `FiniteQM.QubitModel`
- def (3): `axisFunctional`, `axisEffect`, `system`
- theorem (11): `axisFunctional_apply`, `inner_bounds`, `unit_ne_neg`, `unit_pair_frame`, `frame_bound`, `rank_eq`, `dim_eq`, `state_chart`, `diameter_mem`, `spectral`, `pure_eq_sphere`

### `Physics/Quantum/JordanQubit/SupportedJordanCatalogue.lean`
- imports: `ClassicalModel`, `QubitModel`, `ConcreteJordanProducts`
- namespaces: `FiniteQM.SupportedJordanCatalogue`
- def (8): `Supported`, `classicalEntry`, `qubitEntry`, `entry`, `complexQubitTag`, `spinQubitTag`, `completeEntry`, `completeCatalogue`
- theorem (7): `qubit_invariants`, `qubit_not_classical`, `classical_entry_calibrated`, `supported_entry_calibrated`, `complexQubit_supported`, `spinQubit_supported`, `extension_agrees`
- structure (1): `Entry`

### `Physics/Quantum/L1ResidualSectorWeights.lean`
- imports: (none)
- namespaces: (none)
- def (3): `weightA`, `weightB`, `coordSum`
- theorem (4): `same_phi1`, `weights_differ`, `holonomy_two_not_divisible`, `holonomy_four_divisible`

### `Physics/Quantum/LatticeDiracDoubling.lean`
- imports: `Mathlib.Data.Rat.Defs`, `Mathlib.Tactic.Ring`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.NormNum`
- namespaces: `LatticeDiracDoubling`
- def (23): `giZero`, `giOne`, `giNegOne`, `giI`, `giNegI`, `giAdd`, `giMul`, `mat2GIZero`, `mat2GIId`, `mat2GIAdd`, `mat2GIMul`, `mat2GIScale`, `mat2GIAnticomm`, `gamma1`, `gamma2`, `gamma5`, `naiveSymmetricDiff`, `axisPeriodicZeroModes`, `naiveSpeciesCount`, `wilsonCornerMass`, `carrierDimension`, `admitLatticeCarrier`, `tfq0026RepoLedger`
- theorem (10): `euclidean_clifford_anticommutator_relations`, `naive_symmetric_difference_vanishes_at_zero_and_pi_modes`, `even_vs_odd_period_pi_mode_periodicity`, `naive_species_count_values_1d_to_4d`, `wilson_term_lifts_nonzero_pi_corners`, `wilson_critical_mass_selects_corner_shell`, `carrier_dimension_admission_guard_128`, `wilson_scalar_mass_breaks_gamma5_anticommutativity_fence`, `finite_brillouin_grid_cardinality_fence`, `tfq0026_tri_language_replay_scope_ledger_fence`
- structure (3): `GaussInt`, `Mat2GI`, `Tfq0026ScopeLedger`

### `Physics/Quantum/LatticeGaugeManybodyBenchmark.lean`
- imports: (none)
- namespaces: `HilbertWalk.LatticeGaugeManybodyBenchmark`
- def (11): `entry`, `mm`, `transpose`, `hMatrix`, `changeBasis`, `blockMatrix`, `hPolynomial`, `bitAt`, `satisfiesGauss`, `physicalLabels`, `l5aProvenance`
- theorem (8): `tfim_block_identity`, `tfim_basis_gram_identity`, `tfim_matrix_polynomial_identity`, `old_tfim_eigenvalue_two_fails_polynomial`, `physical_x_basis_census`, `flux_preserves_enumerated_physical_labels`, `volume_ne_spacing_limit`, `truncation_ne_spacing_limit`
- abbrev (1): `Matrix4`
- inductive (1): `ContinuumScalingObligation`

### `Physics/Quantum/Majorana/Core.lean`
- imports: (none)
- namespaces: (none)
- def (21): `coreProvenanceRecord`, `f2_add`, `f2_mul`, `F2Vec`, `F2Vec.zero`, `F2Vec.add`, `F2Vec.weight`, `is_exact`, `is_cocycle`, `is_closed_residual`, `is_open_obstruction`, `evaluate_complex_nilpotency`, `gaussian_elimination_ops`, `ising_quantum_dim_sq`, `detector_inadequate`, `betti1_of_topology`, `toric_distance`, `coset_weight_upper_bound`, `admit_exact_tag`, `refusal_invariant`, `tag_is_admitted`
- theorem (39): `f2_weight_l1_l2_coincide`, `coboundary_is_cocycle`, `nilpotency_refusal_sound`, `exact_not_open`, `exact_not_closed_residual`, `closed_residual_not_open`, `trichotomy_pairwise_disjoint`, `gaussian_elimination_cubic_bound`, `surface_code_error_detection_bound`, `mzm_boundary_decoupling`, `disjoint_majorana_pair_commute`, `ising_quantum_dim_squared`, `parity_eigenvalues`, `pfaffian_topological_sign`, `detector_inadequate_when_kernel_nontrivial`, `local_green_not_global_red`, `torus_h1_dimension`, `cylinder_h1_dimension`, `disk_h1_dimension`, `legacy_carrier_obstruction`, `toric_distance_3x4`, `torus_3x4_additive_weight`, `candidate_gauge_is_upper_bound`, `transfer_defect_lower_bound_pos`, `transfer_pareto_defect_pos`, `transfer_gap_strictly_positive`, `non_markovian_transfer_defect_pos`, `pareto_denominator_pos`, `non_markovian_pareto_defect_pos`, `sub_ohmic_exponent_shift`, `multiterminal_transfer_defect_pos`, `multiterminal_crosstalk_channels_pos`, `multiterminal_pareto_defect_pos`, `disorder_gap_degradation_lower_bound`, `float_tag_refused`, `bool_tag_refused`, `nat_tag_admitted`, `int_tag_admitted`, `other_tag_refused`
- structure (9): `F2Map`, `F2CochainComplex`, `SurfaceCodeShadow`, `KitaevSweetSpotChain`, `ParityObservable`, `MeasurementProjection`, `OpenSystemTransferBound`, `NonMarkovianTransferBound`, `MultiTerminalTransferBound`
- inductive (4): `TrichotomyClass`, `IsingAnyon`, `SurfaceTopology`, `CoreBoundaryError`

### `Physics/Quantum/Majorana/EvaluatorControls.lean`
- imports: `Mathlib.Data.Rat.Defs`, `Mathlib.Tactic.Ring`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.NormNum`
- namespaces: `MajoranaEvaluatorControls`
- def (7): `computeDimH1`, `classifyPaper009Declaration`, `f004MajoranaStatus`, `noiseSweepRelation`, `majoranaEvaluatorRole`, `wdpCarrierScope`, `tfq0184RepoLedger`
- theorem (10): `gaussian_elimination_exact_flop_count_vs_cubic_reflexivity_bound`, `tetron_gf2_homology_requires_boundary_rank_difference_not_enum_rfl`, `kitaev_sweet_spot_boundary_isolation_and_ising_quantum_dimensions`, `fermion_parity_involutive_sector_splitting`, `binary_carrier_lp_norm_equals_hamming_weight`, `reflexivity_declaration_is_not_measured_tetron_homology_fence`, `f004_realization_packet_gap_remains_open_and_separate_from_noise_sweeps_fence`, `majorana_evaluator_is_companion_control_not_gap_closure_fence`, `wdp_carrier_manifest_homology_conversion_fence`, `tfq0184_paper009_reflexivity_and_evaluator_scope_ledger_fence`
- structure (2): `WdpHomologyCarrierScope`, `Tfq0184ScopeLedger`
- inductive (5): `DeclarationKind`, `HomologyEvidenceClass`, `F004MajoranaProgramStatus`, `NoiseSweepProgramRelation`, `CompanionControlRole`

### `Physics/Quantum/Majorana/ExactWitnesses.lean`
- imports: (none)
- namespaces: `MajoranaExactWitnesses`, `Z16`
- def (26): `zero`, `one`, `ofInt`, `zeta`, `sqrt2`, `iImag`, `r_ss_1`, `r_ss_psi`, `r_ps_s`, `neg`, `add`, `sub`, `smul`, `mul`, `Mat2.mul`, `Mat2.smul`, `F_num`, `R_mat`, `I2`, `B2_num`, `F_num_entry`, `r_ss_entry`, `r_gs_entry`, `sumList`, `cutBitSum`, `edgeDualSum`
- theorem (13): `z16_sqrt2_sq_eq_two`, `z16_i_sq_eq_neg_one`, `z16_ising_f_sq_eq_id`, `z16_ising_yang_baxter`, `z16_ising_hexagon_all`, `sumList_add`, `sumList_mul_const`, `sumList_const_mul`, `sumList_le_sumList`, `sumList_swap`, `odd_parity_cut_weak_duality`, `kernel_blocks_linear_decoder`, `augmented_probe_separates`
- structure (2): `Z16`, `Mat2`

### `Physics/Quantum/Majorana/GinAndKitaev.lean`
- imports: (none)
- namespaces: `MajoranaGinCore`, `KitaevHoneycombCore`
- def (11): `ginProvenanceRecord`, `is_exact_involution_partner`, `is_bulk_kitaev_bond`, `evaluate_gin_fermion_recovery`, `admit_gin_tag`, `gin_refusal_invariant`, `is_vortex`, `is_vortex_free`, `is_valid_gauge_link`, `ising_mutual_braiding_angle_units`, `route_honeycomb_state`
- theorem (19): `involution_pair_cancels_sign`, `edge_mode_1_not_in_bulk`, `edge_mode_2L_not_in_bulk`, `exact_gin_cancellation_routes_to_repair`, `residual_sign_routes_to_refusal`, `invalid_gin_routes_to_closure_failure`, `gin_float_tag_refused`, `gin_bool_tag_refused`, `gauge_link_square`, `link_gauge_operators_commute`, `plaquette_flux_gauge_invariant`, `torus_flux_parity_even`, `fermion_parity_conserved`, `ising_braiding_phase_distinction`, `ground_state_routes_to_repair`, `valid_vortex_pair_routes_to_repair`, `parity_defect_routes_to_refusal`, `odd_flux_anomaly_routes_to_refusal`, `gauge_defect_routes_to_closure_failure`
- structure (2): `SignedWeight`, `MajoranaBond`
- abbrev (1): `MajoranaIndex`
- inductive (5): `TerminalRoute`, `GinBoundaryError`, `Sublattice`, `BondDir`, `TerminalRoute`

### `Physics/Quantum/Majorana/QcLimitsSchedules.lean`
- imports: (none)
- namespaces: `QcLimitsSchedules`
- def (32): `residualGap`, `expNum`, `exposureNum`, `exposureDen`, `leftCleared`, `rightCleared`, `noPositiveResidual`, `expDominatedByExposure`, `snrNotAboveDeclaredLine`, `h1SufficientStop`, `quarter`, `sixteenth`, `lowSnr`, `closedGap`, `zeroGamma`, `zeroTau`, `zeroSnr`, `lengthZero`, `repairSlots`, `decoderMargin`, `coolingMargin`, `h2SufficientStop`, `d2Burst`, `d2Idle`, `d31Idle`, `d7Heavy`, `coolShort`, `bit`, `weight3`, `parity3`, `certificateHolds`, `evenWeight`
- theorem (33): `quarter_gap_meets_exposure`, `sixteenth_gap_misses_exposure`, `quarter_is_exposure_dominated`, `sixteenth_is_not_exposure_dominated`, `quarter_stop_holds`, `sixteenth_stop_fails`, `low_snr_hits_the_declared_line`, `low_snr_is_not_exposure_domination`, `closed_gap_has_no_positive_residual`, `closed_gap_is_not_exposure_domination`, `closed_gap_snr_line_is_false`, `closed_gap_stops_on_the_residual_arm`, `low_snr_residual_is_positive`, `low_snr_stops_on_the_line`, `zero_gamma_den_blocks_domination`, `zero_tau_den_blocks_domination`, `zero_snr_den_trips_the_line`, `length_zero_misses_exposure`, `repair_slots_on_distance_two`, `repair_slots_on_idle_d31`, `decoder_margin_on_distance_two_burst`, `decoder_margin_on_distance_two_idle`, `idle_distance_two_does_not_stop`, `idle_d31_does_not_stop`, `heavy_d7_stops`, `cooling_short_stops_on_cooling`, `this_plant_accepts_the_unflipped_certificate`, `this_plant_rejects_the_stale_certificate_after_one_flip`, `weight_match_with_parity_mismatch_fails`, `parity_match_with_weight_mismatch_fails`, `even_weight_on_both_false`, `even_weight_on_both_true`, `even_weight_on_one_true`
- structure (2): `H1Schedule`, `H2Account`

### `Physics/Quantum/Majorana/ReadoutControls.lean`
- imports: (none)
- namespaces: `MajoranaCosetWeightImport`, `MajoranaLegacyCarrierRetraction`, `MajoranaOpenEvidenceAdequacy`, `MajoranaOpenLindbladTransferEnvelope`, `TetronFourModeCounts`
- def (26): `bit`, `row1`, `row2`, `dot4`, `inCoset`, `inKernel`, `wt`, `weight1`, `coset`, `kernel`, `zero1`, `d0`, `d1`, `isExact`, `isCocycle`, `isClosed`, `topo`, `andreev`, `readingDiff`, `firstCoord`, `secondCoord`, `f`, `comparison`, `modeCount`, `channelCount`, `islandCount`
- theorem (28): `length_sixteen`, `row1_matches`, `row2_matches`, `coset_is`, `coset_weights`, `min_weight_one`, `weight_one_labels`, `label_one_coordinates`, `kernel_is`, `d0_id`, `nilpotent`, `all_cocycle`, `all_exact`, `no_closed`, `window_no_closed`, `diff_is_zero_neg_one`, `first_coord_kernel`, `second_coord_separates`, `envelope_at_one`, `envelope_at_two`, `envelope_at_three`, `envelope_positive`, `defect_zero_below_envelope`, `counts`, `eulerChar`, `bettiArithmetic`, `cornerParity`, `fourNeTwo`
- abbrev (1): `V`

### `Physics/Quantum/Majorana/ReadoutObstructions.lean`
- imports: (none)
- namespaces: `MajoranaReadoutObstructions`
- def (21): `zeroV4`, `zeroE8`, `col0LoopE8`, `singleEdgeE8`, `xorE8`, `d0`, `d1`, `loops`, `natToV4`, `natToE8`, `sumFin`, `pairingMat`, `onsitePairing`, `intersitePairing`, `onsiteA`, `intersiteA`, `minorIndex`, `minorPair`, `pfaffian`, `kitaevScaled3`, `qspResponse`
- theorem (30): `xor_rearrange4`, `xor_sum4_split`, `xor_cancel2`, `torus_d1_comp_d0_eq_zero`, `torus_d1_xor`, `torus_loops_coboundary_invariant`, `xor_eq_of_eq_false`, `eq_xor_of_xor4`, `torus_zero_loops_is_exact`, `xorE8_eq_zero_iff`, `xor_cancel_eq_false`, `torus_loops_classify_closed`, `torus_syndrome_detector_inadequate`, `torus_no_syndrome_only_decoder`, `torus_one_bit_insufficient`, `torus_single_edge_open_defect`, `torus_closed_count`, `torus_coboundary_count`, `sumFin_zero`, `sumFin_single`, `pairingMat_skew`, `pairingMat_sq_neg_id`, `kitaev_ring_equal_sq_all_L`, `minorPair_onsite`, `pfaffian_onsite`, `minorPair_intersite`, `pfaffian_intersite`, `kitaev_ring_parity_product_separates_all_L`, `kitaev_ring_3_gap_closing_pfaffian_zero`, `qsp_zero_theta_phase_blind`
- structure (3): `V4`, `E8`, `SignedPairing`
- example (1): `(anonymous)`

### `Physics/Quantum/Majorana/TetronHomology.lean`
- imports: `Mathlib.Data.Rat.Defs`, `Mathlib.Tactic.Ring`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.NormNum`
- namespaces: `TetronGf2Homology`
- def (5): `evaluateTetronWordingUnderFence`, `classifyNoiseSweepModule`, `repoTfq0183PythonStatus`, `tetronCrateModel`, `tfq0183RepoLedger`
- theorem (10): `tetron_disk_cylinder_torus_euler_and_betti_formulas`, `tetron_boundary_squares_to_zero_over_gf2`, `tetron_gf2_ranks_and_first_betti_numbers`, `local_majorana_noise_skew_symmetry_and_zero_diagonal`, `noise_mc_schedule_partition_conservation`, `tetron_hardware_reading_withheld_by_gf2_diagnostic_fence`, `noise_sweeps_are_not_authority_terminals_fence`, `missing_tetron_carrier_py_recorded_and_repaired_fence`, `gf2_cell_incidence_is_not_superconducting_device_proof_fence`, `tfq0183_tetron_gf2_diagnostic_and_noise_scope_ledger_fence`
- structure (3): `Tfq0183PythonWitnessStatus`, `TetronModelProperties`, `Tfq0183ScopeLedger`
- inductive (2): `TetronClaimScope`, `SweepTerminalStatus`

### `Physics/Quantum/Majorana/TorusDistance.lean`
- imports: (none)
- namespaces: `MajoranaTorusDistance`
- def (9): `zeroV4`, `natToV4`, `natToE8`, `d0`, `d1`, `loops`, `weight`, `isCoboundary`, `nontrivialClosed`
- theorem (7): `boundary_square_zero`, `closed_record_count`, `coboundary_record_count`, `four_loop_classes_inhabited`, `weight_one_records_are_open`, `nontrivial_closed_min_weight_two`, `repair_radius_zero`
- structure (2): `V4`, `E8`

### `Physics/Quantum/MesonColorChannels.lean`
- imports: `Mathlib.Data.Rat.Defs`, `Mathlib.Tactic.Ring`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.NormNum`
- namespaces: `MesonColorChannels`
- def (12): `suNFundCasimir`, `suNAdjCasimir`, `singletChannelFactor`, `adjointChannelFactor`, `qqbarColorTrace`, `singletProj`, `octetProj`, `mesonCarrierDim`, `mesonRadialHamTrace`, `mesonRadialHamDet`, `hyperfineMesonMass`, `tfq0032RepoLedger`
- theorem (10): `suN_qqbar_casimir_channel_formulas`, `su3_qqbar_dimension_and_weighted_trace_sum_zero`, `singlet_attractive_vs_octet_repulsive_sign_dichotomy`, `su2_vs_su3_qqbar_casimir_channel_contrast`, `color_contraction_projector_idempotence_and_orthogonality`, `finite_meson_composite_carrier_dimension`, `meson_mass_operator_requires_spatial_kinetic_and_potential_terms_fence`, `channel_casimir_ratio_not_spatial_wavefunction_fence`, `pseudoscalar_vs_vector_hyperfine_splitting_requires_spin_operator_fence`, `tfq0032_meson_channel_scope_ledger_fence`
- structure (1): `Tfq0032ScopeLedger`

### `Physics/Quantum/NoSignallingCore.lean`
- imports: (none)
- namespaces: `WitnessedDifference.NoSignallingCore`
- def (12): `sumRange`, `aliceMarg`, `bobMarg`, `checkNoSignalling`, `prodTable`, `applyBobKernel`, `coinTable`, `prTable`, `chshWinCount`, `detTable`, `allBools`, `sigTable`
- theorem (14): `sumRange_add`, `sumRange_mul_left`, `sumRange_mul_right`, `sumRange_swap`, `sumRange_congr`, `checkNoSignalling_sound`, `product_is_noSignalling`, `add_noSignalling`, `scale_noSignalling`, `local_bob_kernel_marginal`, `local_bob_kernel_preserves_alice_ns`, `coinTable_noSignalling_not_product`, `prTable_exceeds_all_deterministic`, `sigTable_refused`
- structure (1): `NoSignalling`

### `Physics/Quantum/OperationalAxiomSelection.lean`
- imports: (none)
- namespaces: `HilbertWalk.OperationalAxiomSelection`
- def (8): `classical_dim`, `complex_dim`, `real_dim`, `quaternionic_dim`, `declared_local_tomography`, `declared_purification`, `naimark_status`, `l5aProvenance`
- theorem (6): `classical_dimension_product_identity`, `complex_dimension_product_identity`, `real_quantum_fails_local_tomography_d2`, `quaternionic_fails_local_tomography_d2`, `declared_table_selects_complex_row`, `naimark_does_not_derive_born_unconditionally`
- inductive (2): `FiniteRivalTheory`, `DilationDerivationStatus`

### `Physics/Quantum/PrimToQmSelection.lean`
- imports: (none)
- namespaces: (none)
- def (8): `amp0`, `amp1`, `quad0`, `quad1`, `quadDen`, `quart0`, `quart1`, `quartDen`
- theorem (4): `quad_weights`, `quart_weights`, `normalized_first_weights_differ`, `symmetric_agreement`

### `Physics/Quantum/PromptBornBoundaries.lean`
- imports: `Mathlib.Algebra.Order.Ring.Abs`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.Ring`, `Mathlib.Tactic.FieldSimp`, `Mathlib.Tactic.Linarith`, `Init.Omega`
- namespaces: `QuantumMechanics.PromptBornBoundaries`
- theorem (40): `isometry_law`, `isometry_control`, `orthogonal_law`, `orthogonal_control`, `sqrt_law`, `sqrt_control`, `phases_law`, `phases_control`, `trace_law`, `trace_control`, `factor_law`, `factor_control`, `branch_law`, `branch_control`, `normalize_law`, `normalize_control`, `defect_law`, `defect_control`, `minkowski_law`, `minkowski_control`, `sparse_law`, `sparse_control`, `redundancy_law`, `redundancy_control`, `shadow_law`, `shadow_control`, `scope_law`, `scope_control`, `gleason_law`, `gleason_control`, `capacity_law`, `capacity_control`, `ladder_law`, `ladder_control`, `pairing_law`, `pairing_control`, `selector_law`, `selector_control`, `finish_law`, `finish_control`

### `Physics/Quantum/PromptBoundaries.lean`
- imports: `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.Ring`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.FieldSimp`, `Mathlib.Tactic.FinCases`, `Mathlib.Tactic.Ext`, `Mathlib.Data.ZMod.Basic`, `Mathlib.Algebra.Order.Ring.Abs`
- namespaces: `QuantumMechanics.PromptBoundaries`
- def (16): `relativeMinimum`, `survivalGate`, `weight3`, `q8mul`, `q8inv`, `mpParity`, `mpSelected`, `droppedWitness`, `Mat2.mul`, `Mat2.add`, `Mat2.transpose`, `Mat2.det`, `Mat2.trace`, `Mat2.quad`, `proxyFor`, `proxyAdmits`
- theorem (47): `registry_scope`, `registry_conjunction`, `uniqueness_odd_cycle`, `spectator_recovery`, `cochain_telescope`, `cochain_gauge_pairing`, `survival_is_conditional`, `survival_missing_seal`, `relative_orthogonal`, `relative_off_bound`, `threshold_queue`, `threshold_gate`, `syndrome_distance`, `syndrome_repetition3`, `syndrome_silent_logical`, `packet_fields_are_not_validation`, `packet_zero_missing`, `q8_associative`, `q8_identity_inverse`, `q8_pure_gauge`, `q8_commutator`, `parity_no_global`, `parity_every_drop`, `born_pair_normalization`, `born_norm_rotation`, `born_quartic_divergence`, `synthesis_hom`, `synthesis_nonfaithful`, `synthesis_nonfull`, `cascade_mass_gap`, `cascade_cross`, `majorana_clifford`, `majorana_scaled_braid`, `busch_roundtrip`, `busch_finite_probes_not_psd`, `choi_eigenvalue_interval`, `choi_trace`, `proxy_separation`, `proxy_three_rays_incomplete`, `maps_completed_square`, `maps_polynomial_bound`, `maps_virial`, `tensor_no_dump_action`, `tensor_kronecker_expansion`, `torsion_gauge_cycles`, `torsion_pair_card`, `torsion_shadow_is_finite_algebra`
- structure (1): `Proxy`
- instance (1): `(anonymous)`

### `Physics/Quantum/PromptDeclaredInterface.lean`
- imports: `Mathlib.Tactic.NormNum`
- namespaces: `QuantumMechanics.PromptDeclaredInterface`
- theorem (5): `normalization_consumes_supplied_law`, `admitted_channel_composes`, `concrete_density_trace_and_Born`, `concrete_pinching_preserves_trace`, `supplied_rotation_is_orthogonal`
- structure (1): `Inputs`

### `Physics/Quantum/PromptL1Imports.lean`
- imports: `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.Ring`, `Mathlib.Tactic.FieldSimp`, `Mathlib.Tactic.Linarith`, `Init.Omega`
- namespaces: `QuantumMechanics.PromptL1Imports`
- def (1): `boolSquare`
- theorem (40): `chain_law`, `chain_control`, `kkt_law`, `kkt_control`, `edge_law`, `edge_control`, `gauge_law`, `gauge_control`, `observer_law`, `observer_control`, `quotient_law`, `quotient_control`, `replica_law`, `replica_control`, `window_law`, `window_control`, `mass_law`, `mass_control`, `circle_law`, `circle_control`, `gauss_law`, `gauss_control`, `time_law`, `time_control`, `hilbert_law`, `hilbert_control`, `dilation_law`, `dilation_control`, `gleason_law`, `gleason_control`, `tensor_law`, `tensor_control`, `lift_law`, `lift_control`, `complex_law`, `complex_control`, `average_law`, `average_control`, `gram_law`, `gram_control`

### `Physics/Quantum/PromptPhaseScope.lean`
- imports: `GleasonRationalPlane`, `BornRedundancy`, `InterferenceNonDescent`, `Mathlib.Tactic.Ring`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.NormNum`
- namespaces: `QuantumMechanics.PromptPhaseScope`
- theorem (22): `continuum_two_not_unit`, `continuum_discriminant`, `corpus_partial_coverage`, `custody_changed_pin`, `tensor_product_det`, `tensor_entangled_det`, `u1_cayley_cleared`, `u1_half_square_constraint`, `d2_no_quadratic`, `d2_frame_sum`, `d2_scale`, `interference_no_descent`, `interference_mass_doubles`, `zero_integer_row_characterization`, `zero_projective_cancellation`, `fiber_relative`, `fiber_global`, `fiber_equivalence`, `fiber_unit_orbit_incomplete`, `weights_two_preparations`, `weights_signed_control`, `weights_convex_bound`

### `Physics/Quantum/PromptResources.lean`
- imports: `Mathlib.Algebra.BigOperators.Ring.Finset`, `Mathlib.Algebra.Order.Ring.Abs`, `Mathlib.Tactic.FieldSimp`, `BuildabilitySetS`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.Ring`, `Mathlib.Tactic.Linarith`, `Mathlib.Algebra.Order.BigOperators.Group.Finset`
- namespaces: `QuantumMechanics.PromptResources`
- def (1): `receiptGate`
- theorem (38): `projection_scalar`, `pairing_ambiguity`, `fiber_global_i`, `interference_cross`, `interference_no_descent`, `buildability_alias`, `buildability_conjunction`, `torsion_compatible`, `torsion_fourth`, `selector_product`, `selector_conjugation`, `holonomy_gauge`, `annex_triangle`, `product_residuals`, `product_defect_zero`, `product_fidelity_gap`, `finite_hull_separator`, `qubit_phase_readout`, `qubit_purity`, `bell_table_readout`, `bell_admission_counterexample`, `chsh_deterministic`, `convex_abs_bound`, `nosignal_family`, `nosignal_not_product`, `trace_diagonal`, `dual_shift`, `dual_bound`, `dual_attained`, `monotone_rescaling`, `monotone_distinct`, `stochastic_contraction`, `channel_cayley`, `channel_population`, `channel_shadow_not_unique`, `firewall_gate`, `firewall_nonimplication`, `unary_graft_assoc`

### `Physics/Quantum/QcSelfObstruction.lean`
- imports: `QcConcatenation`, `QcRepairQueue`, `QcEntropySink`
- namespaces: `QcSelfObstruction`
- theorem (10): `level_error_le`, `level_error_ge`, `explicit_level`, `conditional_viability`, `conditional_viability_explicit`, `model_viable_iff`, `not_viable_without_supply`, `not_viable_unit_gain`, `not_viable_dexp_profile`, `conditional_viability_instance`

### `Physics/Quantum/QuantumReadouts.lean`
- imports: `DerivationDagQMClosure`, `Aleph.«1.2.0.0.16.CoupledRelationalProjectors»`
- namespaces: `Reasoning.GradeTwo.QuantumReadouts`
- def (20): `atEntry`, `threePatchD`, `threePatchQ`, `coupledVD`, `coupledVQ`, `coupledProjectionD`, `coupledProjectionQ`, `echelonRank`, `fixtureRanks`, `rotationPower`, `mask`, `mix`, `pauliI`, `pauliX`, `realY`, `pauliZ`, `diagFour`, `channelTerms`, `choiRank`, `fourSquareWitness`
- theorem (23): `diamond_and_gate`, `observer_ranks`, `minkowski_trace_and_reported_counts`, `sqrt_two_bounded_denominator`, `extended_registry_minimum`, `c500_scoped_blocks`, `cycle_minimum`, `cycle_orbits`, `rotation_and_norm`, `rational_roots`, `finite_carrier_dimension`, `carrier_projector_ranks`, `sector_idempotence`, `three_site_order`, `pair_membership`, `renamed_obstruction`, `five_divides_square_root`, `no_rational_square_five`, `import_boundary`, `dynamics`, `conjugation_trace`, `eight_kraus_censuses`, `split_weight_outer`
- abbrev (1): `Sparse`

### `Physics/Quantum/QuaternionQ8GaugeShadow.lean`
- imports: `Mathlib.Data.Rat.Defs`, `Mathlib.Tactic.Ring`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.NormNum`
- namespaces: `QuaternionQ8GaugeShadow`
- def (19): `q8Neg`, `q8Mul`, `q8Inv`, `giZero`, `giOne`, `giNegOne`, `giI`, `giNegI`, `giAdd`, `giSub`, `giMul`, `mat2GIMul`, `mat2GIDet`, `mat2GITraceRe`, `q8ToMat2GI`, `q8Conj`, `suLieDim`, `diagSquare`, `tfq0012RepoLedger`
- theorem (10): `q8_group_associativity_unit_and_inverses`, `q8_nonabelian_hamilton_relations_and_class_equation`, `q8_mat2gi_embedding_homomorphism`, `q8_mat2gi_embedding_injective_and_unit_det`, `q8_plaquette_holonomy_conjugation_and_trace_invariance`, `q8_su2_vs_su3_color_dimension_and_center_fence`, `q8_irrep_max_degree_two_no_color_triplet_fence`, `group_like_coproduct_vs_hopf_linearity_fence`, `f001_s000_carrier_coordination_not_color_connection_fence`, `q8_wilson_plaquette_character_discrete_spectrum_fence`
- structure (3): `GaussInt`, `Mat2GI`, `FiniteQcdScopeLedger`
- inductive (1): `Q8Elem`

### `Physics/Quantum/QuaternionQ8InSU2.lean`
- imports: `Mathlib.Data.Rat.Defs`, `Mathlib.Tactic.Ring`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.NormNum`
- namespaces: `QuaternionQ8InSU2`
- def (13): `quatOne`, `quatNeg`, `quatConj`, `quatMul`, `quatNormSq`, `quatAdjoint`, `su2FiniteSubgroupOrder`, `diag3Trace`, `diag3Inner`, `gellMannLambda3`, `gellMannLambda8Scaled`, `diag3Sq`, `tfq0017RepoLedger`
- theorem (10): `quat_norm_multiplicative_four_square_identity`, `q8_proper_subgroup_of_su2_pythagorean_witness`, `su2_adjoint_cover_two_to_one_kernel`, `binary_polyhedral_orders_and_2d_carrier`, `su2_cartan_rank_one_vs_su3_gell_mann_cartan_rank_two_fence`, `gell_mann_diagonal_orthogonality_and_three_color_separation`, `su2_cartan_cannot_span_gell_mann_lambda8_fence`, `su2_zero_d_symbol_vs_su3_lambda8_square_fence`, `q8_finite_order_four_vs_continuous_lie_generator_fence`, `tfq0017_su2_shadow_kept_on_gauge_side_scope_ledger_fence`
- structure (3): `QuatQ`, `Diag3Q`, `Tfq0017ScopeLedger`

### `Physics/Quantum/RationalQubitCarrier.lean`
- imports: `FiniteStateEffectReadout`, `Std`
- namespaces: `OmegaCodex.Cosmos.RationalQubitCarrier`
- def (10): `scalar`, `encode`, `matrix`, `quadratic`, `Positive`, `complement`, `diag`, `diagDensity`, `diagEffect`, `read`
- theorem (16): `scalar_encode`, `scalar_injective`, `encode_scalar`, `scalar_zero`, `scalar_one`, `scalar_add`, `scalar_mul`, `scalar_neg`, `scalar_sub`, `scalar_div`, `scalar_nonnegative`, `scalar_le`, `square_nonnegative`, `diag_positive`, `read_formula`, `trace_imaginary_zero`
- structure (3): `Hermitian`, `Density`, `Effect`

### `Physics/Quantum/RefinementSubsystemTower.lean`
- imports: (none)
- namespaces: `HilbertWalk.RefinementSubsystemTower`
- def (2): `preservation_for_arrow`, `l5aProvenance`
- theorem (10): `divisibility_refl`, `divisibility_trans`, `multiplicity_composition`, `dyadic_step_divides`, `dyadic_jump_divides`, `triadic_step_divides`, `phase_fraction_inequality`, `dyadic_step_phase_mismatch`, `declared_arrow_labels_differ`, `categorical_directions_are_distinct`
- inductive (3): `ArrowClass`, `ArrowPreservation`, `CategoricalDirection`

### `Physics/Quantum/RibbonCategoryCatalog.lean`
- imports: `Mathlib.Data.Rat.Defs`, `Mathlib.Tactic.Ring`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.NormNum`
- namespaces: `RibbonCategoryCatalog`
- def (21): `isingTotalDimSq`, `semionTotalDimSq`, `z2x2PointedTotalDimSq`, `quantumDoubleCyclicRank`, `toricCodeSpinParity`, `threeFermionSpinParity`, `fieldAdmitsRootOrder`, `isingRootOrder`, `fibonacciRootOrder`, `semionRootOrder`, `su2LevelRootOrder`, `su3WeylAlcoveCount`, `su3WeightConjugate`, `qphiAdd`, `qphiMul`, `su3Level2Dim10`, `su3Level2Dim01`, `su3Level2Dim20`, `su3LevelRepoClassification`, `catalogVerifiedEntry`, `tfq0050RepoLedger`
- theorem (10): `catalog_ribbon_ranks_and_total_squared_dimensions`, `toric_code_vs_three_fermion_topological_spin_twists`, `catalog_cyclotomic_field_admission_and_refusal`, `su3_level1_pointed_z3_fusion_vs_higher_level_nonpointed`, `quantum_double_z3_rank9_not_su3_level_k_fence`, `catalog_self_dual_models_not_su3_conjugate_pair_fence`, `su3_level2_fundamental_quantum_dimension_golden_ratio`, `absence_of_su3_level_rs_is_open_obligation_not_impossibility_theorem_fence`, `catalog_ribbon_categories_do_not_assert_material_host_or_qcd_confinement_fence`, `tfq0050_catalog_and_su3_level_scope_ledger_fence`
- structure (3): `QPhi`, `RibbonCatalogEntryAudit`, `Tfq0050ScopeLedger`
- inductive (1): `ObligationEpistemicKind`

### `Physics/Quantum/Su3GribovDiamond.lean`
- imports: `Mathlib.Data.Rat.Defs`, `Mathlib.Tactic.Ring`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.NormNum`
- namespaces: `Su3GribovDiamond`
- def (14): `mat3Mul`, `block01Swap`, `block12Swap`, `mat2Id`, `mat2Mul`, `treeLinkU01`, `treeLinkU01Inv`, `treeLinkU12`, `treeLinkU12Inv`, `finiteQmLeanScalarShadow`, `raveraDiamondMatrixControl`, `evaluateContinuumModuleTitle`, `repoGribovDiamondPythonStatus`, `tfq0042RepoLedger`
- theorem (10): `diamond_graph_betti_and_spanning_tree_count`, `su3_block_links_nonabelian_commutator_witness`, `pythagorean_qi_block_unitarity_and_det_one`, `matrix_spanning_tree_dressing_neutralizes_tree_links`, `su3_diagonal_klein_four_landau_gribov_64_copies`, `lean_finite_qm_rational_shadow_vs_matrix_link_scope_separation`, `continuum_module_title_is_not_bridge_theorem_fence`, `missing_006_finite_qm_python_twin_and_independent_replay_fence`, `gribov_diamond_control_does_not_derive_continuum_qcd_fence`, `tfq0042_gribov_diamond_and_title_scope_ledger_fence`
- structure (5): `Mat3Rat`, `Mat2Rat`, `LinkRepresentationDescriptor`, `GribovDiamondPythonStatus`, `Tfq0042ScopeLedger`
- inductive (1): `TitleAuditStatus`

### `Physics/Quantum/TensorCommutingCorrelationFrontier.lean`
- imports: (none)
- namespaces: `HilbertWalk.TensorCommutingCorrelationFrontier`
- def (8): `chshClassicalNum`, `chshClassicalDen`, `chshLowerNum`, `chshLowerDen`, `chshUpperNum`, `chshUpperDen`, `ratBelow`, `l5aProvenance`
- theorem (9): `cqa_label_ne_cqc_label`, `cq_label_ne_cqa_label`, `chsh_strictly_superclassical`, `chsh_interval_valid`, `chsh_lower_shift_is_seven_fifths`, `chsh_lower_root_squared_bound`, `chsh_upper_root_squared_bound`, `npa_outer_relaxation_ne_exact`, `bounded_solver_ne_unrestricted`
- inductive (3): `CorrelationModelClass`, `NpaLevelSemantics`, `SolverScope`

### `Physics/Quantum/TerminalPriceList.lean`
- imports: (none)
- namespaces: `HilbertWalk.TerminalPriceList`
- def (6): `declarations`, `declarationName`, `good`, `bad`, `evaluate`, `l5aProvenance`
- theorem (7): `declaration_count_is_six`, `inventory_contains_each_id`, `no_entry_named_born_rule`, `label_collision`, `different_evidence`, `verification_does_not_descend_to_label`, `verified_requires_present_success`
- structure (1): `EvidenceState`
- inductive (2): `DeclarationId`, `Outcome`

### `Physics/Quantum/TowerTopologicalCompletion.lean`
- imports: (none)
- namespaces: `HilbertWalk.TowerTopologicalCompletion`
- def (4): `fuzzyCommutatorNum`, `fuzzyCommutatorDen`, `declared_rank1_moment_verdict`, `l5aProvenance`
- theorem (12): `algebraic_colimit_ne_norm_completion`, `tracial_moment_label_ne_norm_completion`, `moment_ne_quantum_metric`, `bound_numerator_le_dim`, `bound_cross_products_increase`, `fuzzy_sphere_dim_steps`, `two_over_d_bounds_commutator`, `casimir_below_one`, `declared_moment_and_norm_verdicts_differ`, `declared_algebraic_and_archimedean_labels_differ`, `declared_archimedean_and_padic_labels_differ`, `declared_algebraic_and_padic_labels_differ`
- inductive (3): `LimitTopology`, `ConvergenceVerdict`, `CompletionFamily`

### `Physics/Quantum/U1PhaseSynthesis.lean`
- imports: `U1PythagoreanObstruction`, `U1PowerMapInjectivity`, `U1CayleyProjectiveCircle`, `U1CyclotomicTorsionTower`, `U1CauchyCircleCompletion`, `U1ChebyshevCauchyBridge`, `U1QuadraticTowerAndCayleyStone`
- namespaces: `U1Finite.PhaseSynthesis`
- theorem (9): `sign_carrier_exponent_two`, `split_complex_vs_elliptic_anisotropy`, `affine_cayley_puncture_and_projective_closure`, `pythagorean_circle_divisibility_and_hom_obstruction`, `torsion_tower_vs_pythagorean_circle_duality`, `algebraic_half_angle_and_precompact_cauchy_bridge`, `chebyshev_taylor_and_hermitian_qi_bridge`, `iterated_quadratic_tower_and_cayley_stone_bridge`, `u1_phase_structure_master_synthesis`

### `Physics/Quantum/U1SelectorBoundary.lean`
- imports: `HWKernel`, `InterferenceNonDescent`
- namespaces: `HilbertWalk.U1SelectorBoundary`
- def (3): `SelectorDischarged`, `qm062Route`, `l5aProvenance`
- theorem (6): `selector_not_free`, `sign_carrier_suffices`, `u1_selector_boundary`, `selector_requires_rival_exclusion`, `sign_units_closed`, `quarter_turn_outside_sign_subgroup`
- structure (1): `SelectorPack`

### `Physics/Quantum/WeightedFlipChannel.lean`
- imports: `RationalQubitCarrier`, `Aleph.«1.2.0.0.6.BinaryChannel»`
- namespaces: `OmegaCodex.Cosmos.WeightedFlipChannel`
- def (6): `xgate`, `flipH`, `weighted`, `mixGaussian`, `mixMatrix`, `channel`
- theorem (10): `encode_neg`, `flip_matrix`, `flip_quadratic`, `weighted_quadratic`, `weighted_positive`, `weighted_trace`, `weighted_matrix`, `channel_matrix`, `channel_diagonal`, `channel_diagonal_bounds`

### `Physics/Quantum/WeylCcrResidual.lean`
- imports: (none)
- namespaces: `HilbertWalk.WeylCcrResidual`
- def (35): `tr2`, `mul2`, `sub2`, `smul2`, `comm2`, `eye2`, `tr3`, `mul3`, `sub3`, `smul3`, `comm3`, `eye3`, `badd`, `bmul`, `mul2Z2`, `comm2Z2`, `eye2Z2`, `P_char2`, `Q_char2`, `X_shift2`, `Z_clock2`, `ez`, `eone`, `eomega`, `eomega2`, `eadd`, `esub`, `emul`, `mul3E`, `smul3E`, `eye3E`, `X_shift3`, `Z_clock3`, `finite_differentiation_refusal`, `l5aProvenance`
- theorem (16): `tr_mul_comm2`, `tr_comm2_vanishes`, `tr_smul_eye2`, `ccr_obstruction_d2`, `tr_mul_comm3`, `tr_comm3_vanishes`, `tr_smul_eye3`, `ccr_obstruction_d3`, `char2_ccr_countermodel`, `x_order_2`, `z_order_2`, `weyl_relation_d2`, `x_order_3`, `z_order_3`, `weyl_relation_d3`, `refuse_finite_differentiation_to_ccr`
- structure (5): `Mat2`, `Mat3`, `Mat2Z2`, `Eisenstein`, `Mat3E`
- instance (5): `(anonymous)`, `(anonymous)`, `(anonymous)`, `(anonymous)`, `(anonymous)`

### `Physics/Quantum/WilsonSpeciesCount.lean`
- imports: `Mathlib.Data.Rat.Defs`, `Mathlib.Tactic.Ring`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.NormNum`, `Aleph.«1.0.0.0.18.IntegralRefinementC3C6»`
- namespaces: `WilsonSpeciesCount`
- def (24): `binom4`, `wilsonCornerMass`, `wilsonSpeciesCount4D`, `wilsonShift`, `giZero`, `giOne`, `giNegOne`, `giI`, `giNegI`, `giAdd`, `giMul`, `mat2GIZero`, `mat2GIId`, `mat2GIAdd`, `mat2GIMul`, `mat2GIScale`, `mat2GIAnticomm`, `gamma1`, `gamma2`, `gamma5`, `zeroModeCount`, `boundaryTwistEvenNSpeciesCount`, `admitDenseOperator`, `tfq0027RepoLedger`
- theorem (10): `wilson_species_count_shell_selection`, `wilson_term_vanishes_only_at_origin_corner`, `wilson_scalar_term_anticommutes_with_no_gamma_generator`, `zero_mode_count_rank_nullity_formula`, `antiperiodic_twist_excludes_zero_and_pi_corners`, `even_n_periodic_vs_antiperiodic_species_contrast`, `c3_to_c6_naive_duplication_vs_block_last_refinement`, `c3_c6_charge_refinement_not_lattice_dirac_obstruction_fence`, `max_carrier_dimension_128_dense_operator_fence`, `tfq0027_scope_and_citation_fence`
- structure (3): `GaussInt`, `Mat2GI`, `Tfq0027ScopeLedger`

### `Physics/Quantum/WorldCovariantWignerYanase.lean`
- imports: (none)
- namespaces: `ObserverWorld`, `WignerYanaseQ10`
- def (31): `matrixAdd`, `matrixSub`, `scaleMatrix`, `matrixTranspose`, `matrixMul`, `trace2`, `commutator`, `identity2`, `zObservable`, `pZero`, `pOne`, `dephaseZ`, `GeneratorIntertwining`, `gram2`, `skewNumerator`, `skewDenominator`, `inputRho`, `outputRho`, `inputRoot`, `outputRoot`, `inputGramFactor`, `outputStateGramFactor`, `outputRootGramFactor`, `inputRhoGram`, `inputRootGram`, `outputRhoGram`, `outputRootGram`, `rootedInput`, `rootedOutput`, `scopedCovariantWignerYanaseWitness`, `l5aProvenance`
- theorem (15): `dephaseZ_two_kraus_action`, `dephaseZ_kraus_completeness`, `dephaseZ_trace_preserving`, `dephaseZ_unital`, `dephaseZ_generator_intertwining`, `input_root_square`, `output_root_square`, `dephaseZ_maps_fixture`, `fixture_is_moved`, `input_skew_numerator_exact`, `input_skew_denominator_exact`, `input_skew_is_576_over_625`, `output_skew_numerator_exact`, `output_skew_denominator_exact`, `fixture_strict_wigner_yanase_decrease`
- structure (3): `ScaledGramCertificate`, `RootedDensity`, `ScopedCovariantWignerYanaseWitness`
- abbrev (2): `Matrix2`, `Factor4x2`
- inductive (3): `Q10AuthorityEffect`, `Coord2`, `FactorCoord4`

### `Physics/Quantum/WorldRebitHiddenDirection.lean`
- imports: (none)
- namespaces: `ObserverWorld`, `RebitQ9`
- def (20): `leftCoord`, `rightCoord`, `jEntry`, `deltaEntry`, `localBasisEntry`, `productEntry`, `productMatrixEntry`, `Symmetric2`, `rowInner`, `frobeniusInner`, `identityEntry`, `matrixMulEntry`, `pPlusScaled`, `pMinusScaled`, `rhoPlusScaled`, `rhoMinusScaled`, `trace4`, `hiddenDirectionWitness`, `rhoPairWitness`, `l5aProvenance`
- theorem (11): `delta_symmetric`, `delta_nonzero`, `product_basis_invisible`, `all_symmetric_product_matrices_invisible`, `pPlus_scaled_idempotent`, `pMinus_scaled_idempotent`, `rho_scaled_unit_trace`, `rho_scaled_distinct`, `rho_product_statistics_equal`, `rho_all_symmetric_product_statistics_equal`, `rho_pPlus_scaled_separator`
- structure (2): `HiddenDirectionWitness`, `RhoPairWitness`
- abbrev (2): `Matrix2`, `Matrix4`
- inductive (4): `Q9AuthorityEffect`, `RebitCoord`, `JointCoord`, `LocalSymBasis`

### `Physics/Quantum/WorldReconstructionRetraction.lean`
- imports: `WorldFiniteReconstruction`
- namespaces: `ObserverWorld`, `ReconstructionQ12`
- def (17): `zeroMatrix`, `identityMatrix`, `matrixAdd`, `matrixScale`, `matrixMul`, `trace2`, `encodeState`, `matrixMatches`, `decodeState`, `malformedMatrix`, `outsideImageDiagonal`, `effectProjector`, `bornCount`, `packageConditional`, `exposeConditional`, `diagonalReconstructionRetraction`, `l5aProvenance`
- theorem (20): `decode_encode`, `encode_injective`, `encoded_images_pairwise_distinct`, `decode_malformed_none`, `outside_diagonal_trace_twenty_five`, `outside_diagonal_nonnegative`, `outside_diagonal_off_diagonal_zero`, `decode_outside_diagonal_none`, `outside_diagonal_not_encoded`, `born_table_exact`, `encoded_trace_twenty_five`, `encoded_diagonal_nonnegative`, `encoded_off_diagonal_zero`, `encoded_symmetric`, `effect_projector_idempotent`, `effect_projectors_orthogonal`, `effect_projectors_resolve_identity`, `mixed_state_affine_identity`, `expose_package_roundtrip`, `package_expose_roundtrip`
- structure (2): `ConditionalPackage`, `DiagonalReconstructionRetraction`
- abbrev (1): `Matrix2`

### `Physics/Quantum/WorldWGOCSealedRefusal.lean`
- imports: `WorldReconstructionRetraction`
- namespaces: `ObserverWorld`, `WGOCSealedRefusal`
- def (8): `dependencyId`, `exactFixtureAudit`, `premiseClaim`, `PremiseFlagAsserted`, `SealedRecFullSurface`, `exactLocalPackage`, `finiteWGOCSealedRefusal`, `l5aProvenance`
- theorem (11): `dependency_id_injective`, `exact_fixture_refuses_each_dependency`, `exact_fixture_not_sealed`, `exact_local_package_roundtrip`, `package_preserves_premise_claim`, `exact_local_package_refuses_each_dependency`, `exact_local_package_not_sealed`, `exact_local_package_refuses_wgoc_sealed_entry`, `exact_local_package_rec_full_promotion_false`, `exact_local_package_primitive_difference_promotion_false`, `exact_local_package_authority_none`
- structure (3): `LocalPremiseAudit`, `WGOCSealedEntryPremises`, `FiniteWGOCSealedRefusal`
- abbrev (1): `LocalPackage`
- inductive (1): `RecFullDependency`

### `Physics/Relativity/BoxReggeAction.lean`
- imports: (none)
- namespaces: `WitnessedDifference.BoxReggeAction`
- def (19): `deficit`, `action`, `zoneTotal`, `sumBelow`, `unit`, `Nondegenerate`, `Stationary`, `dot`, `normalsAtXEdge`, `normalsAtYEdge`, `normalsAtZEdge`, `mixedTable`, `bit`, `inFacet`, `allFacets`, `edgePositions`, `allEdges`, `hingeOf`, `tess`
- theorem (23): `box_normals_orthogonal`, `action_add`, `action_smul`, `action_unit`, `first_variation`, `sumBelow_add`, `sumBelow_single`, `sumBelow_zero`, `action_regroup`, `stationary_iff`, `flat_action_zero`, `flat_stationary`, `per_zone_weaker`, `tess_edges_and_facets`, `tess_zones_respect_boxes`, `tess_cells`, `tess_zones`, `tess_zone_totals`, `tess_action`, `tess_not_stationary`, `tess_shrinks`, `tess_no_stationary_geometry`, `tess_action_positive`
- structure (4): `Hinge`, `V3`, `Edge4`, `Facet4`
- abbrev (1): `Code`

### `Physics/Relativity/BoxSubdivision.lean`
- imports: (none)
- namespaces: `WitnessedDifference.BoxSubdivision`
- def (6): `splitAxis`, `parentAxis`, `side`, `child`, `locate`, `volumeDenominator`
- theorem (3): `locate_child`, `child_locate`, `volume_conservation`
- abbrev (2): `Cell`, `Octant`

### `Physics/Relativity/CosmologicalCouplingReplay.lean`
- imports: `Mathlib.Data.Rat.Defs`, `Mathlib.Tactic.Ring`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.FieldSimp`
- namespaces: `CosmologicalCouplingReplay`
- def (10): `effectiveScalarCurvature`, `evaluateCosmologicalAction`, `lambdaResidual`, `immirziLambdaResidual`, `fourHingeMean`, `symTensorComponents`, `traceFreeSymComponents`, `diagonalEinsteinMeanResidual`, `diagonalEinsteinSqResidual`, `l5aProvenance`
- theorem (12): `rust_cosmological_action_unit_test_replay`, `cosmological_action_zero_iff_curvature_balance`, `cosmological_action_scaling_and_invariance`, `cell_volume_4d_length_rescaling`, `any_target_lambda_achievable_by_cell_volume_calibration`, `cell_volume_calibration_injective`, `immirzi_and_cell_volume_scale_degeneracy`, `default_valency_scaffold_calibration_spread`, `four_dim_symmetric_tensor_component_counts`, `anisotropic_curvature_vanishing_scalar_mean_fence`, `anisotropic_profile_violates_tensorial_einstein`, `diagonal_einstein_iff_sq_residual_zero`

### `Physics/Relativity/FieldEquationConstraintReplay.lean`
- imports: `Mathlib.Data.Rat.Defs`, `Mathlib.Tactic.Ring`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.FieldSimp`
- namespaces: `FieldEquationConstraintReplay`
- def (12): `cosmoGrad`, `reggeEdgeResidual`, `discreteEinsteinTensor`, `reggeRelaxationStepSq`, `vertexDualVolumeShare`, `vertexKineticTerm`, `vertexCurvaturePotential`, `vertexCosmologicalPotential`, `vertexHamiltonianResidual`, `twoHingeCurvatureGrad`, `twoHingeDeficitSqNorm`, `l5aProvenance`
- theorem (10): `regge_edge_residual_zero_iff`, `flat_interior_regge_residual_replay`, `regge_relaxation_fixed_point_iff`, `single_tetrahedron_zero_momentum_replay`, `dewitt_kinetic_null_and_negative_modes`, `hamiltonian_lambda_underdetermination`, `regge_edge_lambda_underdetermination`, `static_hamiltonian_scaling_mismatch`, `two_hinge_curvature_grad_cancellation_fence`, `two_hinge_deficit_zero_iff_sq_norm_zero`

### `Physics/Relativity/FiniteQFTAndGravity.lean`
- imports: (none)
- namespaces: `FiniteQFTAndGravity`, `Mat4Rat`, `GRat`, `GMat2`
- def (3): `sgn`, `twoChern`, `l5aProvenance`
- theorem (64): `kn_textbook_form`, `kn_forward_eta`, `kn_forward`, `kn_thomson_eta`, `kn_thomson`, `kn_samples`, `kn_sample_etas`, `thomson_normalized`, `thomson_weight_vs_ratio`, `thomson_antiderivative_difference`, `moller_eq_bhabha_su`, `moller_tu_symmetric`, `crossing_sample`, `crossing_st_witness`, `gamma5_squared`, `gamma5_traceless`, `chiral_projectors`, `chiral_projectors_explicit`, `projL_projR_vec`, `muonF0_endpoints`, `muonF0_factor`, `muon_qed_correction_negative`, `abj_factor_closed`, `abj_factor_values`, `abj_rate_ratio`, `gmo_octet`, `gmo_decuplet_equal_spacing`, `gmo_decuplet_spacing_value`, `gmo_omega_from_spacing`, `deflection_factor_values`, `gr_deflection_twice_newton`, `flow_tensor_trace`, `null_probe_traceless`, `dust_trace`, `perihelion_factor_gr`, `mercury_per_orbit_arcsec`, `clock_shift_action`, `clock_shift_order_four`, `clock_shift_not_id`, `grat_i_squared`, `pauli_squares`, `pauli_ghz_sites`, `pauli_xy_anticommute`, `mermin_deterministic_bound`, `mermin_bound_attained`, `pw_frame_unitary`, `step_unitary_factorization`, `step_unitary_unitary`, `step_unitary_order_four`, `phase_damping_trace_preserving`, `phase_damping_triples`, `kraus_completeness`, `phase_damping_channel_step`, `phase_damping_step_one`, `phase_damping_step_two`, `phase_damping_step_three`, `phase_damping_three_applications`, `phase_damping_coherence_three_steps`, `sgn_values`, `sgn_cases`, `sgn_nonzero`, `chern_table`, `chern_gap_closings_odd`, `chern_parity`
- abbrev (54): `knRatio`, `thomsonAntiderivative`, `bhabha`, `moller`, `zero`, `id`, `add`, `sub`, `smul`, `mul`, `tr`, `Vec4Rat.zero`, `Mat4Rat.mulVec`, `gamma5`, `projL`, `projR`, `muonF0`, `abjFactor`, `gmoMass`, `deflectionFactor`, `perihelionFactor`, `newtonDeflection`, `grDeflection`, `flowTensor`, `minkowskiTrace`, `minkowskiNorm`, `mercuryPerOrbitArcsec`, `clockShift`, `zero`, `one`, `i`, `add`, `neg`, `mul`, `conj`, `id`, `neg`, `add`, `mul`, `dagger`, `pauliX`, `pauliY`, `pauliZ`, `merminCombo`, `pwFrame`, `pwPhase`, `stepUnitary`, `kraus0`, `kraus1`, `rhoPlus`, `dampStep`, `rhoOne`, `rhoTwo`, `rhoThree`

### `Physics/Relativity/GaugeBlackHoleRegularityObstructions.lean`
- imports: `Mathlib`, `EntropyDichotomy`, `NoSignalling`
- namespaces: `GaugeBlackHoleRegularityObstructions`
- def (7): `oscillation`, `expansionSquared`, `proposedPage`, `productProjector`, `pureSpectrum`, `erase`, `scaledZeta`
- theorem (33): `oscillation_at_zero`, `expansion_normalization`, `table_normalization_counterexample`, `oscillation_derivative`, `oscillation_positive`, `quoted_Hubble_intervals_disjoint`, `quoted_Hubble_combined_variance_ratios`, `printed_density_fractions_normalized`, `entropy_term_upper`, `finite_entropy_bound`, `existing_entropy_bound`, `area_level_relation`, `logarithmic_count_sublinear`, `claimed_area_leading_ratio`, `proposedPage_endpoints`, `proposedPage_reflection`, `proposedPage_odd_two_peaks`, `tensor_count_exceeds_initial`, `productProjector_marginal`, `productProjector_normalized`, `productProjector_idempotent`, `product_spectrum_entropy_zero`, `product_state_not_proposed_Page`, `erasure_Kraus_completeness`, `erase_two_distinct_pure_inputs`, `erase_not_injective`, `scaledZeta_derivative`, `logdet_scale_shift`, `nonzero_kernel_scale_dependence`, `zero_kernel_scale_independence`, `unconstrained_zero_mode_integral_diverges`, `vacuum_equation_of_state`, `zero_density_ratio_not_minus_one`

### `Physics/Relativity/GaugeConnectionMetricChoices.lean`
- imports: `Mathlib.Analysis.Calculus.ContDiff.Operations`, `Mathlib.Analysis.Calculus.FDeriv.Add`, `Mathlib.Analysis.Calculus.FDeriv.Prod`, `Mathlib.LinearAlgebra.Projection`, `Mathlib.Tactic`
- namespaces: `GaugeConnectionMetricChoices`
- def (6): `projection`, `shift`, `omega`, `vertical`, `horizontal`, `metric`
- theorem (32): `action_identity`, `action_composition`, `action_free`, `projection_invariant`, `transitive_on_fibres`, `action_smooth`, `projection_smooth`, `projection_derivative`, `orbit_derivative`, `connection_field_smooth`, `action_derivative`, `action_fderiv`, `vertical_reproduction`, `connection_equivariance`, `tangent_decomposition`, `connection_complement`, `different_connections`, `metric_symmetric`, `metric_add_left`, `metric_smul_left`, `metric_add_right`, `metric_smul_right`, `metric_self_nonnegative`, `metric_self_zero_iff`, `metric_positive_definite`, `metric_smooth`, `metric_invariant`, `fixed_euclidean_metric`, `fixed_metric_counterexample`, `fixed_metric_orthogonal_iff`, `adapted_metric_orthogonal`, `metric_depends_on_connection`
- abbrev (1): `Point`

### `Physics/Relativity/GaugeCosmologyWorldlineObstructions.lean`
- imports: `Mathlib.Analysis.InnerProductSpace.PiL2`, `Mathlib.Analysis.Real.Pi.Bounds`, `Mathlib.Analysis.SpecialFunctions.Complex.Circle`, `Mathlib.LinearAlgebra.Projectivization.Basic`, `Mathlib.LinearAlgebra.Matrix.Determinant.Basic`, `Mathlib.LinearAlgebra.Matrix.Notation`, `Mathlib.Topology.Order.Compact`, `Mathlib.Tactic`
- namespaces: `GaugeCosmologyWorldlineObstructions`
- def (16): `scaleFactor`, `spatialMetric`, `printedConnection`, `hopfConnection`, `verticalGenerator`, `printedCurvature`, `baseVector`, `fiberOrbit`, `sphereOrbit`, `parsecMetres`, `hubble70`, `curvatureRatio`, `radiusCoefficient`, `lorentzSign`, `electricField`, `maxwellStress`
- theorem (27): `scaleFactor_has_zero`, `scaleFactor_changes_under_fiber_phase`, `cosine_descent_requires_integer`, `spatialMetric_determinant`, `scale_zero_degenerates_metric`, `hopfConnection_reproduces_generator`, `printedConnection_fails_generator`, `printedCurvature_not_horizontal`, `euclidean_pullback_nonnegative`, `euclidean_pullback_cannot_be_lorentzian`, `compact_real_map_not_surjective`, `baseVector_norm`, `fiberOrbit_norm`, `baseVector_ne_zero`, `fiberOrbit_ne_zero`, `fiberOrbit_continuous`, `fiberOrbit_closes`, `fiberOrbit_nonconstant`, `fiberOrbit_projective_constant`, `no_strictly_increasing_clock_on_closed_orbit`, `curvature_at_stated_radius`, `curvature_at_stated_radius_bounds`, `radius_lower_bound_does_not_imply_flatness`, `electric_maxwell_stress`, `electric_stress_not_isotropic`, `maxwell_stress_trace_zero`, `radiation_acceleration_negative`
- abbrev (1): `Ambient`

### `Physics/Relativity/GaugeGravityMeasurementObstructions.lean`
- imports: `Mathlib.LinearAlgebra.Projectivization.Basic`, `Mathlib.LinearAlgebra.Matrix.Determinant.Basic`, `Mathlib.LinearAlgebra.Matrix.Trace`, `Mathlib.LinearAlgebra.Matrix.Notation`, `Mathlib.Analysis.Complex.Exponential`, `Mathlib.Analysis.Complex.Circle`, `Mathlib.Tactic`
- namespaces: `GaugeGravityMeasurementObstructions`
- def (10): `pairSwap`, `sectorWeight`, `complexRepresentative`, `rotatedRepresentative`, `realPart`, `boostTime`, `boostPosition`, `relativePhase`, `coherentState`, `phaseMixture`
- theorem (28): `planck_square_from_printed_G`, `printed_planck_square_has_extra_c`, `printed_planck_compatibility_forces_c_one`, `energy_to_mass_restores_c_five`, `diagonal_sixteen_determinant`, `diagonal_sixteen_trace`, `equal_couplings_do_not_identify_sum_and_product`, `pairSwap_involution`, `invariant_sixteen_weights_not_constant`, `simultaneous_sign_change_preserves_bilinear`, `complexRepresentative_ne_zero`, `rotatedRepresentative_ne_zero`, `first_real_part_ne_zero`, `second_real_part_ne_zero`, `same_complex_ray`, `different_real_rays`, `real_part_does_not_descend`, `boost_preserves_minkowski_form`, `future_causal_order_preserved`, `imaginary_time_factor_not_unit_modulus`, `relativePhase_unitary`, `relativePhase_time_add`, `coherentState_trace`, `coherentState_idempotent`, `phaseMixture_zero`, `phaseMixture_dephased`, `phaseMixture_revival`, `dephased_state_differs`

### `Physics/Relativity/GaugeGroupGravityChecks.lean`
- imports: `Mathlib.GroupTheory.GroupAction.SubMulAction`, `Mathlib.LinearAlgebra.UnitaryGroup`, `Mathlib.Analysis.Complex.Basic`, `Mathlib.Algebra.Lie.Matrix`, `Mathlib.Algebra.Lie.Subalgebra`, `Mathlib.LinearAlgebra.Projection`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.Ring`
- namespaces: `GaugeGroupGravityChecks`
- def (1): `centralLine`
- theorem (7): `equivariance_restricts_to_subgroup`, `scalar_phase_determinant`, `scalar_i_not_in_standard_su2`, `quarter_turn_squared`, `quarter_turn_not_involution`, `central_overlap_without_nonzero_bracket`, `horizontal_vertical_eigenvector_zero`
- abbrev (1): `MatrixTwo`

### `Physics/Relativity/GravityProxyVsReggeSum.lean`
- imports: `Mathlib.Tactic`, `FiniteQFTAndGravity`
- namespaces: `GravityProxyVsReggeSum`
- def (12): `standardSimplexCount`, `eulerCharDelta2`, `eulerCharDelta4`, `cayleyMengerAreaSq`, `pentatopeReggeProxyAction`, `singleRightHingeProxyAction`, `flatChartAdmitted`, `naiveCutoffFlat`, `defectBoundHolds`, `fan2DCenterDeficitPiUnits`, `fan2DTotalActionPiUnits`, `canonicalGravityShadowFence`
- theorem (10): `simplex_carrier_dimension_separation`, `euler_characteristic_contractible_invariance`, `orthogonal_pentatope_hinge_areas_squared`, `exact_flat_fence_rejects_sub_cutoff_curvature`, `defect_bound_exact_rational_witnesses`, `regge_2d_vertex_sum_vs_4d_area_sq_scaling`, `gf2_plaquette_holonomy_vs_rational_quaternion`, `finite_qft_and_gravity_pi_sqrt_free_identities`, `canonical_gravity_shadow_fence_valid`, `tfq0199_gr_holonomy_regge_not_4d_gravity_shadow_scope_certificate`
- structure (1): `GravityShadowFenceCertificate`

### `Physics/Relativity/HappyMincut.lean`
- imports: (none)
- namespaces: `BlackHoles.HappyMincut`
- def (17): `setXZ`, `localBlock3`, `pushXBlock`, `pushZBlock`, `centralGens5`, `encodeLocalGen`, `encodeCentralGen`, `boundaryGens20`, `commutes20`, `firstSetBit40`, `insertPivotBasis`, `gf2Rank`, `inContiguousInterval`, `intervalBitmask40`, `intervalEntropy`, `intervalMincut`, `allIntervals380`
- theorem (2): `boundary_stabilizer_commutes_and_full_rank_20`, `happy_patch_380_intervals_entropy_vs_mincut`

### `Physics/Relativity/LossLedgerAssociativity.lean`
- imports: `Mathlib.Data.Rat.Defs`, `Mathlib.Data.Nat.Choose.Basic`, `Mathlib.Tactic.Ring`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.FieldSimp`, `Mathlib.Tactic.Positivity`
- namespaces: `LossLedgerAssociativity`
- def (10): `composeNatCell`, `idNatCell`, `ulpAbsorbedAdd`, `simplexFaceCount`, `simplexTotalFaces`, `reggeHingeDim`, `symmetricTensorComponents`, `frameTrace`, `frameDet`, `l5aProvenance`
- theorem (10): `nat_transport_cell_assoc`, `nat_transport_cell_unit_laws`, `nat_transport_loss_monotonicity_and_zero_iff`, `dyadic_triple_exact_coincidence`, `gap_f002_s000_002_float_absorption_breaks_associativity`, `gap_f002_s000_002_nat_not_divisible_carrier_mismatch`, `simplex_11d_combinatorial_skeleton_counts`, `simplex_11d_hinge_codimension_and_euler_characteristic`, `transport_loss_ledger_discards_frame_rotation_fence`, `scalar_loss_ledger_underdetermines_11d_ricci_fence`
- structure (2): `NatTransportCell`, `Frame2D`

### `Physics/Relativity/PatchInterval.lean`
- imports: `HappyMincut`
- namespaces: (none)

### `Physics/Relativity/ReggeWdwCore.lean`
- imports: (none)
- namespaces: `PhysicsNormalForms`
- def (51): `TriangleInequality`, `SchlafliVanishing`, `route_bqnf_regge`, `WdwKernelCondition`, `PageWoottersConditionedState`, `QuantumContinuumSpacetimeObstruction`, `DiscreteRiemannComponent`, `IsAntisymmetric`, `CyclicSumVanishes`, `BoneBoundaryClosure`, `DiscreteEinsteinVacuumCondition`, `route_lorentzian_cdt_pachner`, `IsPositiveStatisticalWeight`, `IsClassicalDiscreteEinsteinSolution`, `DetailedBalanceSatisfied`, `SemiclassicalSuppression`, `DynamicalDimensionalReductionPredicate`, `SpectralDimensionFiniteVolumeObstruction`, `LocalGaugeTransformation`, `plaquette_flux`, `gauge_transform_edge`, `scalar_edge_dirichlet_energy`, `CoupledBoltzmannWeightPositivityPredicate`, `MatterBackreactionGeometricCollapseObstruction`, `is_fermion_sign`, `BqnfAverageSignBoundPredicate`, `FermionSignProblemComplexityObstruction`, `kahler_dirac_bundle_dim`, `minimal_dirac_spinor_dim`, `SimplicialBoundaryNilpotencePredicate`, `ProjectorIdempotencePredicate`, `KahlerDiracTopologicalSpinObstruction`, `GinspargWilsonRelationPredicate`, `WilsonTermDoublerDecouplingPredicate`, `GinspargWilsonLocalityObstruction`, `ZolotarevMinimaxErrorPredicate`, `RationalGinspargWilsonResidualBoundPredicate`, `SubcubicComplexityBoundPredicate`, `LowModeDeflationRestoresConvergencePredicate`, `ZolotarevSpectralStiffeningObstruction`, `TopologicalChargeIntegerPredicate`, `TopologicalSusceptibilityScalingPredicate`, `WdwConstraintPreservationPredicate`, `TopologicalSusceptibilityWdwBreachObstruction`, `SuperchargeNilpotentPredicate`, `SusyHamiltonianPositivityPredicate`, `WittenIndexZeroModePredicate`, `WittenIndexTemperatureInvariancePredicate`, `NicolaiMapSignSuppressionPredicate`, `SuperWdwConstraintPreservationPredicate`, `SusyBreakingSignResurgenceObstruction`
- theorem (49): `triangle_inequality_symmetric`, `schlafli_zero_variation`, `bqnf_exact_routes_to_repair`, `bqnf_closure_failure_routes_to_refusal`, `page_wootters_evolution_step`, `discrete_riemann_antisymmetry`, `discrete_first_bianchi_identity`, `discrete_second_bianchi_from_bone_closure`, `lorentzian_cdt_causal_move_routes_to_repair`, `lorentzian_cdt_topology_breach_routes_to_refusal`, `lorentzian_cdt_ctc_routes_to_refusal`, `wick_rotation_positivity`, `stationary_phase_einstein_zero`, `metropolis_detailed_balance_ratio`, `semiclassical_variance_contraction`, `causal_foliation_filter_preserves_lorentzian_structure`, `return_probability_at_zero`, `return_probability_nonnegative`, `dimensional_reduction_witness`, `spectral_dimension_scaling_relation`, `simplicial_u1_gauge_transformation_invariant`, `simplicial_scalar_dirichlet_nonnegative`, `coupled_partition_weight_positive`, `coupled_spectral_dimension_preservation_witness`, `involution_witness_exact_cancellation`, `grassmann_gaussian_scaling_identity`, `bqnf_quotient_norm_bounds_sign`, `kahler_dirac_bundle_dim_eq_16`, `fermion_doubling_species_ratio`, `boundary_nilpotence_simplicial_chain`, `spinor_projector_idempotent`, `spinor_projection_dimension_quotient`, `ginsparg_wilson_algebraic_identity`, `luscher_chiral_invariance_exact`, `overlap_index_theorem_integer_chirality`, `wilson_term_decouples_doublers`, `zolotarev_minimax_error_bound`, `rational_gw_residual_bounded`, `multishift_cg_complexity_subcubic`, `deflation_restores_convergence`, `topological_charge_integer_index`, `topological_susceptibility_volume_scaling`, `instantons_preserve_wdw_constraint`, `supercharge_is_nilpotent`, `susy_hamiltonian_nonnegative`, `witten_index_zero_mode_integer`, `witten_index_beta_invariant`, `nicolai_map_eliminates_sign_fluctuations`, `super_wdw_constraint_satisfied_unbroken`
- structure (12): `Edge`, `MetricAssignment`, `DeficitAngle`, `WdwHamiltonianOperator`, `TimelessGlobalState`, `CdtSandwichComplex`, `WickRotatedAction`, `DiscreteEinsteinGradient`, `ReturnProbabilityProfile`, `SpectralDimensionMeasurement`, `SimplicialU1GaugeField`, `BqnfInvolutionWitness`
- inductive (3): `BqnfReggeDisposition`, `LorentzianSignature`, `CdtSimplexType`

### `Physics/Relativity/VarietyGraphLean.lean`
- imports: (none)
- namespaces: `VarietyGraph`
- def (9): `Adj`, `Within`, `Indiff`, `KLeast`, `RLeast`, `Leibnizian`, `Connected`, `IsAut`, `path3`
- theorem (16): `within_zero`, `adj_irrefl`, `indiff_zero`, `k_ge_one`, `r_ge_one`, `isAut_symm`, `within_map`, `automorphism_indiff`, `within_mono`, `fin_sup`, `exists_all_within`, `aut_of_indiff_all`, `leibnizian_iff_trivial_automorphisms`, `within_one`, `path3_not_indiff_one`, `control_k`
- structure (1): `Graph`
- instance (1): `(anonymous)`

## Fences / not established

- Unfetched: everything outside `fm/lean/Sciences/` except parent `fm/lean` listing + `lean-toolchain`/`lake-manifest.json`/`lakefile.toml`. In particular the 77 unresolved bare import modules, the 4 Aleph modules, all Mathlib modules, and `lean4/TfqmBornReadout` were not fetched; transitive dependence (Mathlib or otherwise) is therefore not established.
- No build, no `#print axioms`, no elaboration: declaration census and token scan are source-level (comment/string-stripped regex), not kernel receipts.
- Lake coverage claim is from `fm/lean/lakefile.toml` only; other packages in the repo may root Sciences files under other srcDirs/toolchains.
- README claims (TFQM/Gleason provenance, Rust counterparts, receipts, absent discipline dirs) are recorded as claims in fetched READMEs, not verified.
- Pinned SHA is the listing `ref=` at fetch time; main may have moved since.
