# AlephExternal census + promotion batch 1 (Track 2 Slice B2)

AuthorityEffect: None. Base main `3d93b2fa0f6f60763463f2448127ca1f35f04017`
(#1623 merged; AlephExternal blob-identical to `e1e9f819`, verified by recursive
index comparison — #1623 did not touch it). Census date 2026-12-25.
Reproduce: `census.py <tree_root> <aleph_top_index.json> <out.json>` in this
directory, over a tree containing `fm/lean/Aleph/AlephExternal/**` fetched at
the pinned SHA (217/217 files fetched sequentially via the GitHub connector,
each byte-size verified against the index; no rate-limit stop).

## Supplied vs recomputed

| quantity | supplied | recomputed |
|---|---|---|
| AlephExternal files | 212 (top level said 105) | 217 recursive = 212 `.lean` + 5 `.md`; 104 `.lean` top-level |
| Lean lines | — | 62777 |
| declarations (regex census) | — | 6281 (4541 theorem/lemma) |
| zero-Mathlib | 121 | **0 transitive-closed**; 118 direct-import-free |
| Mathlib.Tactic-only | 9 | 9 direct; **3 transitive-closed** |
| finite algebra/Rat/matrix | 45 | 118 transitive (see precedence below) |
| continuum | 37 | 38 transitive |
| unresolved imports | — | 53 transitive (94 distinct unresolved module names) |
| Aleph census | 925 modules / 313,390 lines / 18,757 theorems (supplied, build_aleph_dag) | not recomputed here; top level at base: 843 files + 5 dirs. Labelled supplied. |

The supplied split matches a **direct-import** count (tactic-only 9 exact,
zero 121 vs 118 direct), not a transitive closure. Classification here is
transitive within the fetched AlephExternal closure, precedence
unresolved > continuum > finite_algebra > tactic_only > zero_mathlib_closure.
Continuum = reachable Mathlib.Analysis/Topology/MeasureTheory/Geometry or a
Real/Complex module. `sorry` tokens: 1 (a doc comment in
ContinuumDerivationSpine); `admit` tokens: 32 (constructor/word uses, no
`admit` tactic found); `axiom` declarations: 0. Internal import graph: acyclic.

Closure scope fence: imports of Aleph proper (20 distinct modules, 12 files)
and of modules outside AlephExternal (94 distinct names, e.g. `HWKernel`,
`BornGaussRat`, `Tfqm.*`, `Derivation.*`) were **not fetched**; Mathlib
reachability through them is not established. Spot checks: `HWKernel` and
`BornGaussRat` exist at `fm/lean/Math/Algebra/`; `FiniteStateEffectReadout`
and `GenesisComputation` were found only under `atlas/`; `BornGaussianFiniteModel`
was not found by filename search. `fm/lean/lake-manifest.json` has
`"packages": []` — no Mathlib package is pinned, so Mathlib-importing files
do not build in this package as-is. Toolchain `leanprover/lean4:v4.35.0`.

## Headline

No AlephExternal file has a zero-Mathlib, fully-resolved transitive closure
inside AlephExternal. The 104 top-level numbered files chain-import each
other into leaves importing finite Mathlib (Fintype/Finset/ZMod/Cardinal);
their addresses are exactly the gaps in Aleph proper (`0.4.4.0.{12,15,21,25,
48,83,92,106,111,127,128,146}`, `0.4.5.0.0..`), so promotion there is a
porting problem at the leaves, not a move.

## Promotion batch 1 (EXECUTED, 2 files)

The only transitive tactic-only files with no other imports, ported to
core-only `Init.Grind` (statements verbatim modulo `ℚ→Rat` notation):

- `Aleph/AlephExternal/Sciences/Physics/Quantum/PromptDeclaredInterface.lean`
  -> `Aleph/1.1.0.0.207.PromptDeclaredInterface.lean` (next free 1.1.0.0 leaf;
  series was gapless 0..206)
- `Aleph/AlephExternal/Sciences/Physics/Quantum/PromptL1Imports.lean`
  -> `Aleph/1.1.0.0.208.PromptL1Imports.lean`

Duplicate census: filename/namespace search found no owner in Aleph proper
(copies exist in AlephExternal, `fm/lean/Sciences/...` per search index, and
`atlas/ANA-300-TFQM/lean4/` — all fenced, none deleted). Declaration names
are namespaced `QuantumMechanics.PromptDeclaredInterface` /
`QuantumMechanics.PromptL1Imports`, disjoint from the batch itself; joint
co-import compiles (below). This is a name/namespace census, not a
statement-level equivalence proof against the atlas/Sciences copies.

Gates (Lean 4.35.0, `~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean`,
the pinned toolchain):
`lean -R stage/fm/lean -o <olean> <each promoted file>` exit 0;
joint co-import of both modules exit 0; `#print axioms` 5 + 44 prints,
all subsets of {propext, Classical.choice, Quot.sound}, no sorryAx.
Aggregate registration OWED (B1 owner, `fm/lean/Aleph.lean` not edited here):
`import Aleph.«1.1.0.0.207.PromptDeclaredInterface»` and
`import Aleph.«1.1.0.0.208.PromptL1Imports»`.

Deletion ledger (Jeremy's word required, nothing deleted): the two
AlephExternal originals above become duplicate owners once the aggregate
imports land; retirement = delete those two paths in a later change.
No shims were left. Credit/license files: none in AlephExternal (5 `.md`
under Sciences/ untouched).

## Remaining families (PREPARED/FENCED)

- tactic_only remaining: 1 — `Sciences/Physics/Relativity/GravityProxyVsReggeSum.lean`
  (imports `Mathlib.Tactic` + `Aleph.Sciences.Relativity.FiniteQFTAndGravity`;
  port = same Init.Grind treatment once the Aleph.Sciences dependency's
  closure is fetched/verified).
- finite_algebra: 118 files. Porting owners verified to exist:
  `fm/lean/Math/Algebra/ConstructiveRationalHost.lean` (172 lines, imports
  `Init.Grind` + `Aleph.«1.1.0.0.28.FiniteHermitianization»`),
  `fm/lean/Math/Algebra/RawFractionArithmetic.lean` (231 lines, namespace
  `WitnessedDifference.FiniteHermitianization`, core `int_ring` macro),
  finite-matrix owner `fm/lean/Math/Tfqm/MatrixFiniteRecovery.lean`
  (filename-verified; body not fetched). Plan per family: Rat leaves ->
  core `Rat` + `Init.Grind` (batch 1 proves the tactic surface); Fintype/
  Finset/Cardinal leaves (0.4.4/0.4.5 chain roots) -> finite counting must
  be rebuilt on Aleph's own tally/report owners, no Mathlib Fintype;
  Matrix leaves -> MatrixFiniteRecovery / RawFractionArithmetic owners,
  statement-level census before any move. No mass port in this slice.
- continuum: 38 files, FENCED outside Mathlib-free Aleph (listed below).
- unresolved: 53 files; next slice must fetch/resolve the 94 external
  module names (Math/Algebra and Math/Tfqm owners first) before any
  classification promotion. DeclarationTools/Mathlib/LeanGraph remains
  fenced from the zero-Mathlib closure (supplied, not verified here).

Continuum files: `GaugeConnectionMetricChoices.lean`, `GaugeCosmologyWorldlineObstructions.lean`, `GaugeGravityMeasurementObstructions.lean`, `GaugeGroupGravityChecks.lean`, `Sciences/Physics/Quantum/CHSHNormAdmission.lean`, `Sciences/Physics/Quantum/FermionSign/FermionSignImaginaryMuRealDet.lean`, `Sciences/Physics/Quantum/FermionSign/FermionSignLatticeWessZuminoSusy.lean`, `Sciences/Physics/Quantum/FermionSign/FermionSignQcdChemicalPotentialDet.lean`, `Sciences/Physics/Quantum/FermionSign/FermionSignSu2AdjointRealDet.lean`, `Sciences/Physics/Quantum/FermionSign/FermionSignU1WilsonAction.lean`, `Sciences/Physics/Quantum/FermionSign/FermionSignWilsonDiracGamma5.lean`, `Sciences/Physics/Quantum/FermionSign/MajoranaCliffordParity.lean`, `Sciences/Physics/Quantum/Gauge/GaugeActionFoundationChecks.lean`, `Sciences/Physics/Quantum/Gauge/GaugeActionInteractionChecks.lean`, `Sciences/Physics/Quantum/Gauge/GaugeCalibrationAppendixChecks.lean`, `Sciences/Physics/Quantum/Gauge/GaugeChargePhaseDescent.lean`, `Sciences/Physics/Quantum/Gauge/GaugeDarkSectorObstructions.lean`, `Sciences/Physics/Quantum/Gauge/GaugeDeterminantInformationLoss.lean`, `Sciences/Physics/Quantum/Gauge/GaugeFiveSphereObstructions.lean`, `Sciences/Physics/Quantum/Gauge/GaugeFlavorPhaseObstructions.lean`, `Sciences/Physics/Quantum/Gauge/GaugeFormalBayesChecks.lean`, `Sciences/Physics/Quantum/Gauge/GaugeFoundationChecks.lean`, `Sciences/Physics/Quantum/Gauge/GaugeIntroductionChecks.lean`, `Sciences/Physics/Quantum/Gauge/GaugeNeutrinoModeObstructions.lean`, `Sciences/Physics/Quantum/Gauge/GaugePhaseInformationLoss.lean`, `Sciences/Physics/Quantum/Gauge/GaugePrequantizationChecks.lean`, `Sciences/Physics/Quantum/Gauge/GaugeRegularizationAnomalyObstructions.lean`, `Sciences/Physics/Quantum/Gauge/GaugeRenormalizationPredictionObstructions.lean`, `Sciences/Physics/Quantum/Gauge/GaugeRightActionEquivariance.lean`, `Sciences/Physics/Quantum/Gauge/GaugeSpectralDeterminantObstruction.lean`, `Sciences/Physics/Quantum/Gauge/GaugeSpectralFoundationChecks.lean`, `Sciences/Physics/Quantum/Gauge/GaugeSpectralReductionObstructions.lean`, `Sciences/Physics/Quantum/Gauge/GaugeTorsionQuadraticObstruction.lean`, `Sciences/Physics/Quantum/Gauge/GaugeTorusSpectralChecks.lean`, `Sciences/Physics/Relativity/GaugeConnectionMetricChoices.lean`, `Sciences/Physics/Relativity/GaugeCosmologyWorldlineObstructions.lean`, `Sciences/Physics/Relativity/GaugeGravityMeasurementObstructions.lean`, `Sciences/Physics/Relativity/GaugeGroupGravityChecks.lean`

## Per-file census

| file (under AlephExternal/) | lines | class | direct imports | Mathlib reachable | unresolved reachable | theorems |
|---|---|---|---|---|---|---|
| `0.4.4.0.106.Reach.lean` | 216 | finite_algebra | 1 | 3 | 0 | 19 |
| `0.4.4.0.111.Rename.lean` | 172 | finite_algebra | 1 | 3 | 0 | 19 |
| `0.4.4.0.12.Carry.lean` | 173 | finite_algebra | 1 | 3 | 0 | 15 |
| `0.4.4.0.127.State.lean` | 260 | finite_algebra | 1 | 3 | 0 | 39 |
| `0.4.4.0.128.Step.lean` | 196 | finite_algebra | 1 | 3 | 0 | 15 |
| `0.4.4.0.146.Answers.lean` | 266 | finite_algebra | 1 | 3 | 0 | 12 |
| `0.4.4.0.15.Compare.lean` | 126 | finite_algebra | 1 | 3 | 0 | 9 |
| `0.4.4.0.21.Contain.lean` | 249 | finite_algebra | 1 | 3 | 0 | 26 |
| `0.4.4.0.25.Cost.lean` | 350 | finite_algebra | 1 | 3 | 0 | 24 |
| `0.4.4.0.48.Finite.lean` | 230 | finite_algebra | 4 | 3 | 0 | 13 |
| `0.4.4.0.83.Order.lean` | 64 | finite_algebra | 1 | 3 | 0 | 6 |
| `0.4.4.0.92.Paths.lean` | 282 | finite_algebra | 1 | 3 | 0 | 19 |
| `0.4.5.0.0.EleventhCompare.lean` | 75 | finite_algebra | 1 | 3 | 0 | 9 |
| `0.4.5.0.1.EleventhRename.lean` | 67 | finite_algebra | 1 | 3 | 0 | 3 |
| `0.4.5.0.10.FifthReach.lean` | 482 | finite_algebra | 1 | 3 | 0 | 27 |
| `0.4.5.0.11.FifthRename.lean` | 204 | finite_algebra | 1 | 3 | 0 | 12 |
| `0.4.5.0.12.FifthState.lean` | 209 | finite_algebra | 1 | 3 | 0 | 16 |
| `0.4.5.0.13.FifthStep.lean` | 241 | finite_algebra | 1 | 3 | 0 | 18 |
| `0.4.5.0.14.FourteenthCompare.lean` | 136 | finite_algebra | 1 | 3 | 0 | 12 |
| `0.4.5.0.15.FourteenthRename.lean` | 46 | finite_algebra | 1 | 3 | 0 | 3 |
| `0.4.5.0.16.FourteenthState.lean` | 72 | finite_algebra | 1 | 3 | 0 | 3 |
| `0.4.5.0.17.FourteenthStep.lean` | 111 | finite_algebra | 1 | 3 | 0 | 16 |
| `0.4.5.0.18.FourthAnswers.lean` | 198 | finite_algebra | 1 | 3 | 0 | 12 |
| `0.4.5.0.19.FourthCompare.lean` | 119 | finite_algebra | 1 | 3 | 0 | 9 |
| `0.4.5.0.2.EleventhState.lean` | 112 | finite_algebra | 1 | 3 | 0 | 5 |
| `0.4.5.0.20.FourthCost.lean` | 346 | finite_algebra | 1 | 3 | 0 | 27 |
| `0.4.5.0.21.FourthRename.lean` | 280 | finite_algebra | 1 | 3 | 0 | 21 |
| `0.4.5.0.22.FourthState.lean` | 270 | finite_algebra | 1 | 3 | 0 | 35 |
| `0.4.5.0.23.FourthStep.lean` | 243 | finite_algebra | 1 | 3 | 0 | 19 |
| `0.4.5.0.24.H3V7N5QFAnswers.lean` | 191 | finite_algebra | 1 | 3 | 0 | 9 |
| `0.4.5.0.26.H3V7N5QFCost.lean` | 399 | finite_algebra | 1 | 3 | 0 | 43 |
| `0.4.5.0.27.NinthCompare.lean` | 210 | finite_algebra | 1 | 3 | 0 | 18 |
| `0.4.5.0.28.NinthCost.lean` | 234 | finite_algebra | 1 | 3 | 0 | 20 |
| `0.4.5.0.29.NinthReach.lean` | 189 | finite_algebra | 1 | 3 | 0 | 19 |
| `0.4.5.0.3.EleventhStep.lean` | 104 | finite_algebra | 1 | 3 | 0 | 13 |
| `0.4.5.0.30.NinthRename.lean` | 125 | finite_algebra | 1 | 3 | 0 | 16 |
| `0.4.5.0.31.NinthState.lean` | 420 | finite_algebra | 1 | 3 | 0 | 69 |
| `0.4.5.0.32.NinthStep.lean` | 266 | finite_algebra | 1 | 3 | 0 | 20 |
| `0.4.5.0.33.SecondAnswers.lean` | 76 | finite_algebra | 1 | 3 | 0 | 3 |
| `0.4.5.0.34.SecondCost.lean` | 279 | finite_algebra | 1 | 3 | 0 | 31 |
| `0.4.5.0.35.SecondRename.lean` | 549 | finite_algebra | 1 | 3 | 0 | 37 |
| `0.4.5.0.36.SecondStep.lean` | 135 | finite_algebra | 1 | 3 | 0 | 13 |
| `0.4.5.0.37.SeventhCompare.lean` | 120 | finite_algebra | 1 | 3 | 0 | 10 |
| `0.4.5.0.38.SeventhCost.lean` | 184 | finite_algebra | 1 | 3 | 0 | 14 |
| `0.4.5.0.39.SeventhReach.lean` | 170 | finite_algebra | 1 | 3 | 0 | 18 |
| `0.4.5.0.4.FifteenthCompare.lean` | 123 | finite_algebra | 1 | 3 | 0 | 12 |
| `0.4.5.0.40.SeventhRename.lean` | 124 | finite_algebra | 1 | 3 | 0 | 14 |
| `0.4.5.0.41.SeventhState.lean` | 200 | finite_algebra | 1 | 3 | 0 | 27 |
| `0.4.5.0.42.SeventhStep.lean` | 189 | finite_algebra | 1 | 3 | 0 | 14 |
| `0.4.5.0.43.SixteenthCost.lean` | 342 | finite_algebra | 1 | 3 | 0 | 31 |
| `0.4.5.0.44.SixteenthReach.lean` | 227 | finite_algebra | 1 | 3 | 0 | 20 |
| `0.4.5.0.45.SixteenthState.lean` | 495 | finite_algebra | 1 | 3 | 0 | 66 |
| `0.4.5.0.46.SixteenthStep.lean` | 219 | finite_algebra | 1 | 3 | 0 | 20 |
| `0.4.5.0.47.SixthCompare.lean` | 145 | finite_algebra | 1 | 3 | 0 | 12 |
| `0.4.5.0.48.SixthCost.lean` | 734 | finite_algebra | 1 | 3 | 0 | 55 |
| `0.4.5.0.49.SixthReach.lean` | 188 | finite_algebra | 1 | 3 | 0 | 20 |
| `0.4.5.0.5.FifteenthRename.lean` | 43 | finite_algebra | 1 | 3 | 0 | 3 |
| `0.4.5.0.50.SixthRename.lean` | 121 | finite_algebra | 1 | 3 | 0 | 8 |
| `0.4.5.0.51.SixthState.lean` | 134 | finite_algebra | 1 | 3 | 0 | 12 |
| `0.4.5.0.52.SixthStep.lean` | 228 | finite_algebra | 1 | 3 | 0 | 21 |
| `0.4.5.0.53.TenthCompare.lean` | 142 | finite_algebra | 1 | 3 | 0 | 14 |
| `0.4.5.0.54.TenthRename.lean` | 55 | finite_algebra | 1 | 3 | 0 | 2 |
| `0.4.5.0.55.TenthState.lean` | 117 | finite_algebra | 1 | 3 | 0 | 6 |
| `0.4.5.0.56.TenthStep.lean` | 123 | finite_algebra | 1 | 3 | 0 | 11 |
| `0.4.5.0.57.ThirdAnswers.lean` | 154 | finite_algebra | 1 | 3 | 0 | 10 |
| `0.4.5.0.58.Contain.lean` | 163 | finite_algebra | 1 | 3 | 0 | 19 |
| `0.4.5.0.59.ThirdCost.lean` | 279 | finite_algebra | 1 | 3 | 0 | 28 |
| `0.4.5.0.6.FifteenthState.lean` | 72 | finite_algebra | 1 | 3 | 0 | 3 |
| `0.4.5.0.60.ThirdRename.lean` | 205 | finite_algebra | 1 | 3 | 0 | 8 |
| `0.4.5.0.61.ThirdStep.lean` | 148 | finite_algebra | 1 | 3 | 0 | 18 |
| `0.4.5.0.62.ThirteenthCompare.lean` | 75 | finite_algebra | 1 | 3 | 0 | 9 |
| `0.4.5.0.63.ThirteenthRename.lean` | 43 | finite_algebra | 1 | 3 | 0 | 2 |
| `0.4.5.0.64.ThirteenthState.lean` | 110 | finite_algebra | 1 | 3 | 0 | 11 |
| `0.4.5.0.65.ThirteenthStep.lean` | 63 | finite_algebra | 1 | 3 | 0 | 5 |
| `0.4.5.0.66.TwelfthCompare.lean` | 69 | finite_algebra | 1 | 3 | 0 | 8 |
| `0.4.5.0.67.TwelfthRename.lean` | 49 | finite_algebra | 1 | 3 | 0 | 3 |
| `0.4.5.0.68.TwelfthState.lean` | 114 | finite_algebra | 1 | 3 | 0 | 6 |
| `0.4.5.0.69.TwelfthStep.lean` | 126 | finite_algebra | 1 | 3 | 0 | 13 |
| `0.4.5.0.7.FifteenthStep.lean` | 94 | finite_algebra | 1 | 3 | 0 | 13 |
| `0.4.5.0.70.Refusal.lean` | 53 | finite_algebra | 1 | 3 | 0 | 5 |
| `0.4.5.0.8.FifthCompare.lean` | 92 | finite_algebra | 1 | 3 | 0 | 6 |
| `0.4.5.0.9.FifthCost.lean` | 655 | finite_algebra | 1 | 3 | 0 | 64 |
| `1.0.0.0.10.GenesisHottShadow.lean` | 615 | unresolved | 5 | 0 | 4 | 50 |
| `1.0.0.0.11.GenesisHottTruncation.lean` | 464 | unresolved | 10 | 8 | 2 | 34 |
| `1.0.0.0.12.GenesisNoReturn.lean` | 311 | unresolved | 3 | 1 | 2 | 22 |
| `1.0.0.0.13.GenesisOngoingRefinement.lean` | 303 | finite_algebra | 2 | 3 | 0 | 28 |
| `1.0.0.0.14.GenesisOngoingRename.lean` | 523 | finite_algebra | 1 | 3 | 0 | 38 |
| `1.0.0.0.15.GenesisProcessComparison.lean` | 279 | unresolved | 3 | 2 | 1 | 16 |
| `1.0.0.0.16.GenesisReplayRefinement.lean` | 320 | unresolved | 5 | 1 | 4 | 20 |
| `1.0.0.0.20.PregenesisLiftChecklist.lean` | 346 | unresolved | 3 | 1 | 1 | 11 |
| `1.0.0.0.21.PregenesisPresentationLift.lean` | 344 | finite_algebra | 5 | 5 | 0 | 27 |
| `1.0.0.0.22.PromptGenesisImplementation.lean` | 215 | unresolved | 7 | 5 | 2 | 41 |
| `1.0.0.0.23.ProtectedAnswerTransport.lean` | 576 | unresolved | 7 | 5 | 2 | 31 |
| `1.0.0.0.26.SixOperations.lean` | 266 | finite_algebra | 4 | 4 | 0 | 14 |
| `1.0.0.0.27.SnCarrierPfp.lean` | 273 | finite_algebra | 5 | 5 | 0 | 15 |
| `1.0.0.0.33.WdpBridgeObligations.lean` | 250 | finite_algebra | 8 | 8 | 0 | 20 |
| `1.0.0.0.34.WdpDiagnosticRouting.lean` | 450 | finite_algebra | 6 | 6 | 0 | 33 |
| `1.0.0.0.5.GenesisCarrierBridge.lean` | 146 | unresolved | 2 | 0 | 2 | 14 |
| `1.0.0.0.6.GenesisDemandPolicy.lean` | 192 | unresolved | 2 | 1 | 1 | 17 |
| `GaugeBlackHoleRegularityObstructions.lean` | 303 | unresolved | 3 | 1 | 2 | 33 |
| `GaugeConnectionMetricChoices.lean` | 270 | continuum | 5 | 5 | 0 | 32 |
| `GaugeCosmologyWorldlineObstructions.lean` | 269 | continuum | 8 | 8 | 0 | 27 |
| `GaugeGravityMeasurementObstructions.lean` | 258 | continuum | 7 | 7 | 0 | 28 |
| `GaugeGroupGravityChecks.lean` | 109 | continuum | 8 | 8 | 0 | 7 |
| `Sciences/Physics/Quantum/AnyonRibbonRacahGauge.lean` | 306 | finite_algebra | 4 | 4 | 0 | 10 |
| `Sciences/Physics/Quantum/BooleanValuationVsSimplex.lean` | 248 | finite_algebra | 4 | 4 | 0 | 10 |
| `Sciences/Physics/Quantum/BornGaussianFrameRays.lean` | 107 | unresolved | 1 | 3 | 1 | 4 |
| `Sciences/Physics/Quantum/BornGaussianParallelogramRigidity.lean` | 452 | unresolved | 1 | 4 | 1 | 21 |
| `Sciences/Physics/Quantum/BornGaussianRationalFrameObstruction.lean` | 209 | unresolved | 4 | 3 | 1 | 12 |
| `Sciences/Physics/Quantum/BornGaussianRationalNoColouring.lean` | 561 | unresolved | 1 | 3 | 1 | 3 |
| `Sciences/Physics/Quantum/BornGaussianTomographyReduction.lean` | 8603 | unresolved | 2 | 4 | 1 | 556 |
| `Sciences/Physics/Quantum/BornHermitianCarrier.lean` | 516 | unresolved | 17 | 15 | 2 | 42 |
| `Sciences/Physics/Quantum/BornHermitianTraceRepresentation.lean` | 322 | unresolved | 3 | 15 | 4 | 30 |
| `Sciences/Physics/Quantum/BornPairingBoundary.lean` | 156 | unresolved | 2 | 0 | 2 | 10 |
| `Sciences/Physics/Quantum/CHSHNormAdmission.lean` | 2213 | continuum | 3 | 3 | 0 | 114 |
| `Sciences/Physics/Quantum/CarrierTests.lean` | 224 | unresolved | 2 | 0 | 2 | 19 |
| `Sciences/Physics/Quantum/CausalPriceList.lean` | 278 | unresolved | 9 | 0 | 8 | 11 |
| `Sciences/Physics/Quantum/ClassicalActionCounterexamples.lean` | 287 | unresolved | 1 | 0 | 1 | 11 |
| `Sciences/Physics/Quantum/ColorTwinCoverage.lean` | 271 | finite_algebra | 4 | 4 | 0 | 10 |
| `Sciences/Physics/Quantum/ConfK5TorsionReadings.lean` | 245 | finite_algebra | 4 | 4 | 0 | 10 |
| `Sciences/Physics/Quantum/ContinuumDerivationSpine.lean` | 841 | unresolved | 1 | 0 | 1 | 43 |
| `Sciences/Physics/Quantum/ContinuumVolumeInterfaceInventory.lean` | 259 | finite_algebra | 4 | 4 | 0 | 10 |
| `Sciences/Physics/Quantum/DiquarkAntitripletChannel.lean` | 241 | finite_algebra | 5 | 5 | 0 | 10 |
| `Sciences/Physics/Quantum/FermionSign/FermionSignAll.lean` | 43 | unresolved | 24 | 3 | 14 | 1 |
| `Sciences/Physics/Quantum/FermionSign/FermionSignHubbardProtected.lean` | 222 | finite_algebra | 7 | 7 | 0 | 15 |
| `Sciences/Physics/Quantum/FermionSign/FermionSignImaginaryMuRealDet.lean` | 179 | continuum | 6 | 6 | 0 | 16 |
| `Sciences/Physics/Quantum/FermionSign/FermionSignLatticeAnomalyInflow.lean` | 228 | finite_algebra | 2 | 2 | 0 | 18 |
| `Sciences/Physics/Quantum/FermionSign/FermionSignLatticeWessZuminoSusy.lean` | 390 | continuum | 11 | 11 | 0 | 27 |
| `Sciences/Physics/Quantum/FermionSign/FermionSignQcdChemicalPotentialDet.lean` | 352 | continuum | 11 | 11 | 0 | 20 |
| `Sciences/Physics/Quantum/FermionSign/FermionSignSu2AdjointRealDet.lean` | 593 | continuum | 10 | 10 | 0 | 55 |
| `Sciences/Physics/Quantum/FermionSign/FermionSignU1WilsonAction.lean` | 330 | continuum | 6 | 6 | 0 | 19 |
| `Sciences/Physics/Quantum/FermionSign/FermionSignWilsonDiracGamma5.lean` | 380 | continuum | 13 | 13 | 0 | 39 |
| `Sciences/Physics/Quantum/FermionSign/FoliatedFracton2Gauge.lean` | 499 | finite_algebra | 3 | 3 | 0 | 27 |
| `Sciences/Physics/Quantum/FermionSign/MajoranaCliffordParity.lean` | 314 | continuum | 5 | 5 | 0 | 31 |
| `Sciences/Physics/Quantum/FiniteGroupoidConvolutionAlgebra.lean` | 274 | finite_algebra | 4 | 4 | 0 | 10 |
| `Sciences/Physics/Quantum/FiniteHilbertBoundary.lean` | 340 | unresolved | 13 | 0 | 11 | 13 |
| `Sciences/Physics/Quantum/FiniteQcdColorWilsonLoops.lean` | 263 | finite_algebra | 4 | 4 | 0 | 10 |
| `Sciences/Physics/Quantum/FiniteQedElectroweakShadow.lean` | 365 | finite_algebra | 4 | 4 | 0 | 10 |
| `Sciences/Physics/Quantum/Gauge/GaugeActionFoundationChecks.lean` | 137 | continuum | 9 | 9 | 0 | 12 |
| `Sciences/Physics/Quantum/Gauge/GaugeActionInteractionChecks.lean` | 198 | continuum | 6 | 6 | 0 | 16 |
| `Sciences/Physics/Quantum/Gauge/GaugeCalibrationAppendixChecks.lean` | 106 | continuum | 7 | 7 | 0 | 10 |
| `Sciences/Physics/Quantum/Gauge/GaugeChargePhaseDescent.lean` | 62 | continuum | 2 | 2 | 0 | 4 |
| `Sciences/Physics/Quantum/Gauge/GaugeDarkSectorObstructions.lean` | 277 | continuum | 5 | 5 | 0 | 30 |
| `Sciences/Physics/Quantum/Gauge/GaugeDeterminantInformationLoss.lean` | 63 | continuum | 3 | 3 | 0 | 4 |
| `Sciences/Physics/Quantum/Gauge/GaugeFiveSphereObstructions.lean` | 257 | continuum | 12 | 12 | 0 | 20 |
| `Sciences/Physics/Quantum/Gauge/GaugeFlavorPhaseObstructions.lean` | 328 | continuum | 13 | 13 | 0 | 30 |
| `Sciences/Physics/Quantum/Gauge/GaugeFormalBayesChecks.lean` | 200 | continuum | 8 | 7 | 0 | 22 |
| `Sciences/Physics/Quantum/Gauge/GaugeFoundationChecks.lean` | 221 | continuum | 13 | 13 | 0 | 18 |
| `Sciences/Physics/Quantum/Gauge/GaugeIntroductionChecks.lean` | 74 | continuum | 4 | 4 | 0 | 4 |
| `Sciences/Physics/Quantum/Gauge/GaugeNeutrinoModeObstructions.lean` | 148 | continuum | 7 | 7 | 0 | 16 |
| `Sciences/Physics/Quantum/Gauge/GaugePhaseInformationLoss.lean` | 71 | continuum | 4 | 4 | 0 | 5 |
| `Sciences/Physics/Quantum/Gauge/GaugePrequantizationChecks.lean` | 228 | continuum | 5 | 5 | 0 | 25 |
| `Sciences/Physics/Quantum/Gauge/GaugeRegularizationAnomalyObstructions.lean` | 329 | continuum | 2 | 6 | 0 | 41 |
| `Sciences/Physics/Quantum/Gauge/GaugeRenormalizationPredictionObstructions.lean` | 228 | continuum | 5 | 11 | 0 | 23 |
| `Sciences/Physics/Quantum/Gauge/GaugeRightActionEquivariance.lean` | 56 | continuum | 5 | 5 | 0 | 3 |
| `Sciences/Physics/Quantum/Gauge/GaugeSpectralDeterminantObstruction.lean` | 67 | continuum | 7 | 7 | 0 | 5 |
| `Sciences/Physics/Quantum/Gauge/GaugeSpectralFoundationChecks.lean` | 112 | continuum | 4 | 4 | 0 | 10 |
| `Sciences/Physics/Quantum/Gauge/GaugeSpectralReductionObstructions.lean` | 93 | continuum | 6 | 6 | 0 | 8 |
| `Sciences/Physics/Quantum/Gauge/GaugeTorsionQuadraticObstruction.lean` | 103 | continuum | 6 | 6 | 0 | 10 |
| `Sciences/Physics/Quantum/Gauge/GaugeTorsorOriginObstruction.lean` | 55 | finite_algebra | 1 | 1 | 0 | 4 |
| `Sciences/Physics/Quantum/Gauge/GaugeTorusSpectralChecks.lean` | 310 | continuum | 11 | 11 | 0 | 21 |
| `Sciences/Physics/Quantum/GleasonBornCompletion.lean` | 388 | unresolved | 3 | 2 | 1 | 27 |
| `Sciences/Physics/Quantum/GleasonContinuumDevelopment.lean` | 3226 | unresolved | 1 | 0 | 1 | 174 |
| `Sciences/Physics/Quantum/GleasonContinuumShadow.lean` | 947 | unresolved | 1 | 0 | 1 | 63 |
| `Sciences/Physics/Quantum/HWCarrierThread.lean` | 168 | unresolved | 8 | 0 | 8 | 12 |
| `Sciences/Physics/Quantum/HWFullThread.lean` | 262 | unresolved | 17 | 0 | 15 | 12 |
| `Sciences/Physics/Quantum/HWThread.lean` | 59 | unresolved | 6 | 0 | 6 | 2 |
| `Sciences/Physics/Quantum/HilbertWalkAll.lean` | 425 | unresolved | 41 | 0 | 30 | 24 |
| `Sciences/Physics/Quantum/HilbertWalkCircle.lean` | 163 | unresolved | 3 | 0 | 2 | 10 |
| `Sciences/Physics/Quantum/HilbertWalkGleason.lean` | 104 | unresolved | 5 | 0 | 5 | 6 |
| `Sciences/Physics/Quantum/HilbertWalkGleasonExtras.lean` | 437 | unresolved | 12 | 0 | 14 | 17 |
| `Sciences/Physics/Quantum/HilbertWalkGleasonExtrasDropOne.lean` | 211 | unresolved | 4 | 0 | 14 | 18 |
| `Sciences/Physics/Quantum/HilbertWalkGleasonFinish.lean` | 249 | unresolved | 14 | 0 | 15 | 14 |
| `Sciences/Physics/Quantum/IntervalMeasurementEvidence.lean` | 239 | finite_algebra | 4 | 4 | 0 | 10 |
| `Sciences/Physics/Quantum/JordanQubit/CatalogueApplications.lean` | 48 | unresolved | 2 | 7 | 2 | 3 |
| `Sciences/Physics/Quantum/JordanQubit/CatalogueGeometry.lean` | 76 | unresolved | 5 | 4 | 1 | 4 |
| `Sciences/Physics/Quantum/JordanQubit/ClassicalModel.lean` | 146 | unresolved | 2 | 5 | 1 | 15 |
| `Sciences/Physics/Quantum/JordanQubit/ConcreteJordanProducts.lean` | 139 | unresolved | 4 | 3 | 1 | 16 |
| `Sciences/Physics/Quantum/JordanQubit/JordanConeSquares.lean` | 68 | unresolved | 1 | 3 | 1 | 2 |
| `Sciences/Physics/Quantum/JordanQubit/QubitModel.lean` | 129 | unresolved | 1 | 4 | 1 | 11 |
| `Sciences/Physics/Quantum/JordanQubit/SupportedJordanCatalogue.lean` | 126 | unresolved | 3 | 7 | 2 | 7 |
| `Sciences/Physics/Quantum/LatticeDiracDoubling.lean` | 284 | finite_algebra | 4 | 4 | 0 | 10 |
| `Sciences/Physics/Quantum/Majorana/EvaluatorControls.lean` | 250 | finite_algebra | 4 | 4 | 0 | 10 |
| `Sciences/Physics/Quantum/Majorana/TetronHomology.lean` | 232 | finite_algebra | 4 | 4 | 0 | 10 |
| `Sciences/Physics/Quantum/MesonColorChannels.lean` | 255 | finite_algebra | 4 | 4 | 0 | 10 |
| `Sciences/Physics/Quantum/PromptBornBoundaries.lean` | 131 | finite_algebra | 6 | 5 | 0 | 40 |
| `Sciences/Physics/Quantum/PromptBoundaries.lean` | 318 | finite_algebra | 8 | 8 | 0 | 47 |
| `Sciences/Physics/Quantum/PromptDeclaredInterface.lean` | 47 | tactic_only | 1 | 1 | 0 | 5 |
| `Sciences/Physics/Quantum/PromptL1Imports.lean` | 146 | tactic_only | 5 | 4 | 0 | 40 |
| `Sciences/Physics/Quantum/PromptPhaseScope.lean` | 116 | unresolved | 6 | 3 | 2 | 22 |
| `Sciences/Physics/Quantum/PromptResources.lean` | 216 | finite_algebra | 8 | 7 | 0 | 38 |
| `Sciences/Physics/Quantum/QcSelfObstruction.lean` | 298 | unresolved | 3 | 0 | 3 | 10 |
| `Sciences/Physics/Quantum/QuaternionQ8GaugeShadow.lean` | 344 | finite_algebra | 4 | 4 | 0 | 10 |
| `Sciences/Physics/Quantum/QuaternionQ8InSU2.lean` | 272 | finite_algebra | 4 | 4 | 0 | 10 |
| `Sciences/Physics/Quantum/RationalQubitCarrier.lean` | 152 | unresolved | 2 | 0 | 1 | 16 |
| `Sciences/Physics/Quantum/RibbonCategoryCatalog.lean` | 277 | finite_algebra | 4 | 4 | 0 | 10 |
| `Sciences/Physics/Quantum/Su3GribovDiamond.lean` | 273 | finite_algebra | 4 | 4 | 0 | 10 |
| `Sciences/Physics/Quantum/U1PhaseSynthesis.lean` | 270 | unresolved | 7 | 0 | 7 | 9 |
| `Sciences/Physics/Quantum/U1SelectorBoundary.lean` | 85 | unresolved | 2 | 0 | 2 | 6 |
| `Sciences/Physics/Quantum/WeightedFlipChannel.lean` | 115 | unresolved | 2 | 0 | 1 | 10 |
| `Sciences/Physics/Quantum/WilsonSpeciesCount.lean` | 316 | finite_algebra | 5 | 4 | 0 | 10 |
| `Sciences/Physics/Quantum/WorldReconstructionRetraction.lean` | 356 | unresolved | 1 | 0 | 1 | 20 |
| `Sciences/Physics/Quantum/WorldWGOCSealedRefusal.lean` | 218 | unresolved | 1 | 0 | 1 | 11 |
| `Sciences/Physics/Relativity/CosmologicalCouplingReplay.lean` | 287 | finite_algebra | 5 | 5 | 0 | 12 |
| `Sciences/Physics/Relativity/FieldEquationConstraintReplay.lean` | 296 | finite_algebra | 5 | 5 | 0 | 10 |
| `Sciences/Physics/Relativity/GaugeBlackHoleRegularityObstructions.lean` | 301 | unresolved | 3 | 1 | 2 | 33 |
| `Sciences/Physics/Relativity/GaugeConnectionMetricChoices.lean` | 268 | continuum | 5 | 5 | 0 | 32 |
| `Sciences/Physics/Relativity/GaugeCosmologyWorldlineObstructions.lean` | 267 | continuum | 8 | 8 | 0 | 27 |
| `Sciences/Physics/Relativity/GaugeGravityMeasurementObstructions.lean` | 256 | continuum | 7 | 7 | 0 | 28 |
| `Sciences/Physics/Relativity/GaugeGroupGravityChecks.lean` | 107 | continuum | 8 | 8 | 0 | 7 |
| `Sciences/Physics/Relativity/GravityProxyVsReggeSum.lean` | 279 | tactic_only | 2 | 1 | 0 | 10 |
| `Sciences/Physics/Relativity/LossLedgerAssociativity.lean` | 260 | finite_algebra | 7 | 7 | 0 | 10 |
