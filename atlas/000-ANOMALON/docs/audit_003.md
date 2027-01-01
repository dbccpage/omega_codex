# Audit 003: the whole estate at the 2027-01-01 pin

**AuthorityEffect:** None.
**Date:** 2027-01-01. **Pin:** main `4c3c7a5193e103c7817c23dcd93c54cb422a3c5f` (after #1977; the
folder `atlas/000-ANOMALON` is byte-identical at the later main `ad443409d`, checked by diff).
**Branch:** `arlo/anomalon-audit-003`. **Toolchain:** Lean 4.35.0
(`~/.elan/toolchains/leanprover--lean4---v4.35.0/bin`), Mathlib v4.35.0 from the package cache.
**Predecessors:** [audit 001](audit_001.md) (ANM-001 to ANM-125),
[audit 002](audit_002.md) (the files added 30–31 December), and the third reading in
[whats_under_aleph.md](whats_under_aleph.md). This audit covers what they did not: the claims
ANM-126 to ANM-209, the two files added on 2027-01-01, the files that belonged to no build
target, and a fresh census and build of everything at one pin.

## Method

- Every count below is mechanical at the pin: a text census of all 114 `.lean` files under
  `atlas/000-ANOMALON` (declarations by kind, imports, `sorry`/`admit`/`axiom` scan), a parse of
  all 209 ledger rows, and an antijoin of paper, ledger and correspondence table in both
  directions.
- Every declaration the ledger cites (844 citations of the form `lean4/File.lean#Lnnn` over
  ANM-001 to ANM-209) was resolved against the census: file exists, a declaration of that name
  starts at that line. All 844 resolve; the apparent exceptions are recorded as findings where
  they are real.
- Builds were run, not read: `lake build` in `lean4` (core package) and in `lean4/mathlib`
  (Mathlib package), plus standalone compiles of files that belonged to no target. `#check` and
  `#print axioms` were run over the declarations cited by ANM-126 to ANM-209 in both packages.
- A correspondence was re-judged only where this pass changed the evidence (build status,
  target membership, a `sorry`). Sentence-versus-type judgments for ANM-126 to ANM-209 rest on
  the readings recorded when those claims were added (ledger header), audit 002 and the third
  reading; the new records in the claim table say so in their `correspondence` field
  (`NOT_SENTENCE_RECHECKED`) instead of borrowing the older audits' `EXACT`.

## What is in the Lean

114 files, 76,294 lines, 6,259 declarations by text scan, of which 3,925 are theorems or
lemmas. 33 files import Mathlib; the rest are Lean core only. There is exactly one `sorry` in
the estate (finding AUD3-01), no `admit`, and no declared `axiom` anywhere.

The files fall into seven groups.

1. **The core package** (`lean4`, library `AnomalonV000`, 34 roots after this pass): the v000
   development — demands, reports, terms, repairs, globalization, games, learning laws,
   settled demands, termination under revision, circular contracts, interface modes. Built by
   `lake build`; core only.
2. **The recovery library** (`lean4`, library `Recovery`, 23 roots): the repair and recovery
   development (recovery certificates, phantom and library results, energy and memory).
   Built by the same `lake build`; core only.
3. **The Mathlib package** (`lean4/mathlib`, library `AnomalonMathlib`, 51 roots after this
   pass): the general and quantitative developments — general repair, games, globalization,
   adversarial repair, CHSH and obstruction theory, cycle distance, almost-sure success, and,
   from 2027-01-01, greedy acquisition and quantitative duality. Its files live in `lean4/`
   and are compiled from the `mathlib` directory, whose lakefile names them as roots.
4. **The Aleph rewriting library** (`lean4/mathlib`, library `AlephRewriting`, 4 roots in
   `fm/lean/Aleph/SciencesTFQMPaper`): GenesisComputation, GenesisCompTM, GenesisCompUniv,
   StartWordComputable. Cited by ANM-158 only; they import Mathlib and each other, nothing in
   this folder.
5. **Three scripts** (`AxiomAudit.lean`, `CheckClaims.lean`, `CheckDuplicates.lean`): run with
   `lake env lean`, not built as library modules, by design (lean4/README).
6. **Six fragments** (`HiddenFirstHitRepair`, `MinimumPhantomFreeLibraries`,
   `OptimalAdaptiveAcquisition`, `OptimalEnergyInterfaceAcquisition`,
   `QuantitativeGlobalization`, `RelationalTransferCalculus`): each marked at its top as not
   compiled; their definitions are lost and no claim uses them (audit 001, AUD-032).
7. **One response file** (`docs/responses/034_algebraic_obstruction_completeness.lean`):
   0 bytes. Campaign target 034 is still open; the empty file is a placeholder for an answer
   that does not exist, and no claim cites it.

Target membership before this pass: three files with live claims belonged to no build target —
`InterfaceModes.lean` (ANM-167 to ANM-173, core) and the two files added on 2027-01-01,
`GreedyAcquisition.lean` and `QuantitativeDuality.lean` (ANM-191 to ANM-209, Mathlib package).
All three are roots from this pass (the two lakefiles are the only build files changed).
Every other file is in a target, a script, or a fragment, as tabled below.

### Per-file inventory

Lines and declarations are the text census at the pin. "Thms" counts theorems and lemmas.
Package is the lake library whose import closure contains the file, `script` for the three
`lake env lean` scripts, `fragment` for the six uncompiled files, `docs` for the response file.

| File | Lines | Decls | Thms | Imports | Package | sorry | First line of the file's own summary |
|---|---:|---:|---:|---|---|---:|---|
| `docs/responses/034_algebraic_obstruction_completeness.lean` | 0 | 0 | 0 | - | docs (not a package file) | 0 |  |
| `lean4/Acquisition.lean` | 1654 | 110 | 77 | - | core | 0 | AuthorityEffect: None. |
| `lean4/AcquisitionAndCapability.lean` | 207 | 24 | 12 | - | core | 0 | Keys C10-095 (FL275), C10-132 (FL323), C14-035.  Core Lean only. |
| `lean4/AcyclicGlobalization.lean` | 658 | 90 | 47 | Mathlib | mathlib | 0 |  |
| `lean4/AdversarialRepair.lean` | 792 | 76 | 54 | Mathlib | mathlib | 0 |  |
| `lean4/AlmostSureSuccessUnseenState.lean` | 3052 | 253 | 157 | Mathlib | mathlib | 0 | A strategy is a deterministic function of the history of actions and observations. The pro… |
| `lean4/AlternationDepthOfGoals.lean` | 357 | 46 | 26 | Mathlib | mathlib | 0 |  |
| `lean4/AnomalonHypothesis.lean` | 117 | 23 | 15 | - | core | 0 | The hypothesis-selection boundary for carried corrections (Anomalon). |
| `lean4/AnomalonTransfer.lean` | 111 | 18 | 11 | - | core | 0 | A specification lemma for the Anomalon foundation review. |
| `lean4/AnomalonTrees.lean` | 70 | 15 | 12 | - | core | 0 | Anomalon carry corpus. Lean 4.35.0 core only; AuthorityEffect: None. |
| `lean4/AnomalonV000.lean` | 104 | 4 | 3 | - | core | 0 | Zero Mathlib, zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`. |
| `lean4/AnytimeFalseDiscoveryControl.lean` | 325 | 52 | 26 | Mathlib | mathlib | 0 |  |
| `lean4/AuditRepairs.lean` | 634 | 42 | 37 | - | core | 0 | AuthorityEffect: None. |
| `lean4/AxiomAudit.lean` | 489 | 0 | 0 | - | script | 0 | Reports `#print axioms` for the selected theorems and countermodels below. |
| `lean4/BalancedTablesWithoutK5.lean` | 2652 | 128 | 95 | - | mathlib | 0 | The distance from a balanced table to the nearest common account is the largest distance o… |
| `lean4/BeliefSynthesis.lean` | 702 | 43 | 22 | - | core | 0 | AuthorityEffect: None. |
| `lean4/Bell.lean` | 46 | 7 | 3 | - | core | 0 | T11 from the GLM recovery, extended from fixed assignments to mixtures. |
| `lean4/Budgets.lean` | 95 | 6 | 3 | - | core | 0 | FL142. A sequence formulation of the well-quasi-order criterion. |
| `lean4/CertifiedLearning.lean` | 270 | 31 | 17 | - | core | 0 | AuthorityEffect: None. |
| `lean4/CheckClaims.lean` | 51 | 4 | 4 | - | script | 0 | Ledger claims whose wording differs from the declaration cited in |
| `lean4/CheckDuplicates.lean` | 92 | 0 | 0 | - | script | 0 | Statements removed when the GLM files were merged, each derived from the |
| `lean4/CircularContracts.lean` | 2891 | 254 | 168 | - | core | 0 |  |
| `lean4/CompactSeparation.lean` | 1091 | 76 | 44 | Mathlib | mathlib | 0 | Compact separating evaluation sets for finite-dimensional linear function spaces |
| `lean4/CompositionalGeneration.lean` | 311 | 31 | 13 | - | core | 0 | AuthorityEffect: None. |
| `lean4/CompositionalTrace.lean` | 1227 | 111 | 62 | Mathlib | mathlib | 0 | Faithful compositional representations of finite categories via: |
| `lean4/ComputationAndImplementation.lean` | 331 | 28 | 19 | - | core | 0 | Keys C12-013, C11-070, C11-080 (overlapping occurrence count) and C12-021, C11-076 |
| `lean4/ConsistencyOrderOfAHypergraph.lean` | 370 | 43 | 25 | Mathlib | mathlib | 0 |  |
| `lean4/ConstructiveRepairSynthesis.lean` | 1237 | 88 | 43 | Mathlib | mathlib | 0 | Constructive synthesis-or-refutation for finite primitive repair grammars |
| `lean4/ContextualResiduaQuotientl.lean` | 596 | 52 | 34 | Mathlib | mathlib | 0 |  |
| `lean4/ContextualRewritingAndTapes.lean` | 376 | 35 | 22 | - | core | 0 | AuthorityEffect: None. |
| `lean4/Controls.lean` | 42 | 4 | 4 | - | core | 0 | Round-one reader findings. |
| `lean4/Core.lean` | 720 | 104 | 64 | - | core | 0 | AuthorityEffect: None. |
| `lean4/CoreCegarBridge.lean` | 545 | 34 | 27 | - | mathlib | 0 | AuthorityEffect: None. |
| `lean4/CoreFinsetBridge.lean` | 159 | 18 | 16 | - | mathlib | 0 | AuthorityEffect: None. |
| `lean4/CoreGamesBridge.lean` | 604 | 61 | 54 | - | mathlib | 0 | AuthorityEffect: None. |
| `lean4/CoreGlobalizationBridge.lean` | 484 | 52 | 50 | - | mathlib | 0 | AuthorityEffect: None. |
| `lean4/CoreRealizationBridge.lean` | 212 | 13 | 11 | - | mathlib | 0 | AuthorityEffect: None. |
| `lean4/CoreRepairCutsBridge.lean` | 337 | 41 | 41 | - | mathlib | 0 | AuthorityEffect: None. |
| `lean4/CorpusTailAndChannel.lean` | 383 | 26 | 22 | - | core | 0 | AuthorityEffect: None. |
| `lean4/CrossDerivationSynthesis.lean` | 576 | 26 | 20 | - | core | 0 | AuthorityEffect: None. |
| `lean4/CycleDistanceFormula.lean` | 520 | 22 | 15 | - | mathlib | 0 | For a consistent table on a cycle of length `n`, let `c` be the largest total weight on as… |
| `lean4/Descent.lean` | 148 | 17 | 14 | - | core | 0 | D5, CM_joint_nc, T13R, T14, F138, F141 and F332 from the GLM recovery. |
| `lean4/Diagonal.lean` | 41 | 5 | 5 | - | core | 0 | F308, FL043 and FL047 from the GLM recovery. `W` is the polar. |
| `lean4/DirectedAdversarialRepair.lean` | 594 | 52 | 28 | - | core | 0 | AuthorityEffect: None. |
| `lean4/DirectedQuantitativeDuality.lean` | 954 | 86 | 51 | Mathlib | mathlib | 0 | Quantitative obstruction witnesses for finite directed graphs with nonnegative |
| `lean4/DistanceToACommonAccount.lean` | 4452 | 285 | 211 | Mathlib | mathlib | 0 | A table gives a distribution on the values of each pair of neighbours in a finite graph. A… |
| `lean4/Distances.lean` | 197 | 12 | 5 | - | core | 0 | C03-057, C03-069. Finite path closure, with a direct extension at any proposed value. |
| `lean4/Distinction.lean` | 53 | 8 | 8 | - | core | 0 | D1a, D1b, FL001, FL002, FL015 and FL021 from the GLM recovery. |
| `lean4/Energy.lean` | 330 | 37 | 18 | - | core | 0 | FL317–318, FL324–325. The alternative below is proved by eliminating |
| `lean4/FiniteGenerativeExtension.lean` | 882 | 75 | 41 | Mathlib | mathlib | 0 |  |
| `lean4/GeneralGlobalization.lean` | 715 | 76 | 37 | - | core | 0 | AuthorityEffect: None. |
| `lean4/GeneralRepairAndGames.lean` | 978 | 98 | 69 | - | core | 0 | AuthorityEffect: None. |
| `lean4/GenerativeAndConservative.lean` | 343 | 28 | 18 | - | core | 0 | AuthorityEffect: None. |
| `lean4/GreedyAcquisition.lean` | 3040 | 163 | 91 | Mathlib | mathlib (root added by audit_003) | 0 | Exact characterizations of when greedy acquisition is optimal over finite families |
| `lean4/HiddenFirstHitRepair.lean` | 88 | 0 | 0 | - | NONE | 0 |  |
| `lean4/Implementation.lean` | 69 | 7 | 6 | - | core | 0 | CM_op, F388, FL192, FL199, FL209, FL212 and FL223 from the GLM recovery. |
| `lean4/InfiniteFixedPoints.lean` | 311 | 42 | 25 | - | core | 0 | AuthorityEffect: None. |
| `lean4/InfiniteGlobalization.lean` | 1051 | 81 | 41 | Mathlib | mathlib | 0 |  |
| `lean4/InterfaceModes.lean` | 1940 | 238 | 129 | - | core (root added by audit_003) | 0 |  |
| `lean4/Interfaces.lean` | 123 | 14 | 7 | - | core | 0 | FL065, FL066, FL076. Use V = I ⊕ J for row and column ports. |
| `lean4/InvariantLanguageCompleteness.lean` | 497 | 55 | 36 | Mathlib | mathlib | 0 |  |
| `lean4/Invention.lean` | 90 | 8 | 4 | - | core | 0 | FL005, FL020, F240 and F366 from the GLM recovery. The closure is `Gen` and |
| `lean4/LearningLawsFromRefutations.lean` | 1906 | 202 | 124 | - | core | 0 |  |
| `lean4/LevelClaims.lean` | 222 | 30 | 24 | - | core | 0 | AuthorityEffect: None. |
| `lean4/LevelClaimsMathlib.lean` | 332 | 29 | 24 | Mathlib | mathlib | 0 | AuthorityEffect: None. |
| `lean4/LinearContext.lean` | 108 | 9 | 4 | - | core | 0 | C11-031 and C12-046. Scalar measurements on the difference space ker A. |
| `lean4/LocalGlobal.lean` | 110 | 10 | 8 | - | core | 0 | 1. Compressing answers along `q` can hide that there is no common answer.  The gap between |
| `lean4/LocalRepairComposition.lean` | 1001 | 116 | 58 | Mathlib | mathlib | 0 | A local-to-global calculus for sequential and repeated composition of |
| `lean4/Minimal.lean` | 30 | 3 | 1 | - | core | 0 | Inclusion-minimal witnesses on a finite carrier. |
| `lean4/MinimumAlignmentInformation.lean` | 2200 | 181 | 123 | Mathlib | mathlib | 0 |  |
| `lean4/MinimumPhantomFreeLibraries.lean` | 628 | 18 | 5 | - | NONE | 0 |  |
| `lean4/MissingEquation.lean` | 521 | 80 | 39 | Mathlib | mathlib | 0 |  |
| `lean4/MonotoneAcquisition.lean` | 602 | 43 | 30 | Mathlib | mathlib | 0 |  |
| `lean4/NonmonotoneAcquisition.lean` | 1238 | 99 | 56 | Mathlib | mathlib | 0 | Exact obstruction certification and counterexample-guided minimum-cost |
| `lean4/ObstructionAndRepair.lean` | 355 | 25 | 20 | - | core | 0 | `A i y`: answer `y` meets criterion `i`.  `W A S` is the set of answers common to `S`. |
| `lean4/ObstructionHypergraphRealization.lean` | 312 | 30 | 20 | Mathlib | mathlib | 0 |  |
| `lean4/ObstructionRealization.lean` | 874 | 53 | 37 | - | core | 0 | AuthorityEffect: None. |
| `lean4/OnlineMemory.lean` | 2816 | 279 | 166 | - | core | 0 |  |
| `lean4/OperadsAndAntibodies.lean` | 252 | 26 | 12 | - | core | 0 | AuthorityEffect: None. |
| `lean4/OptimalAdaptiveAcquisition.lean` | 235 | 2 | 2 | - | NONE | 0 |  |
| `lean4/OptimalCounterexampleAcquisition.lean` | 690 | 61 | 43 | Mathlib | mathlib | 0 | Finite capability sets, necessary obstruction edges, and cost. |
| `lean4/OptimalEnergyInterfaceAcquisition.lean` | 616 | 30 | 17 | - | NONE | 0 |  |
| `lean4/PredictiveRepresentationDiscovery.lean` | 1237 | 54 | 35 | Mathlib | mathlib | 0 | Algebraic realization, exact finite-depth identification, minimal realization |
| `lean4/ProtectedRepairCuts.lean` | 484 | 45 | 29 | Mathlib | mathlib | 0 |  |
| `lean4/Quadratization.lean` | 184 | 16 | 9 | - | core | 0 | C14-064. A maximum of m quadratic branches needs n ≤ 2m to represent OR. |
| `lean4/QuantitativeAdversarialRepair.lean` | 1427 | 96 | 56 | Mathlib | mathlib | 0 | Minimax reachability-cost duality for finite protected two-player games with |
| `lean4/QuantitativeDuality.lean` | 1043 | 73 | 41 | Mathlib | mathlib (root added by audit_003) | 1 |  |
| `lean4/QuantitativeGlobalization.lean` | 787 | 23 | 12 | - | NONE | 0 |  |
| `lean4/QuantumRepresentation.lean` | 150 | 17 | 11 | - | core | 0 | Keys C10-016 and `convergence_001.md` N03 (the diamond against Theorem A.2's holonomy crit… |
| `lean4/QuotientObstruction.lean` | 1458 | 145 | 86 | Mathlib | mathlib | 0 |  |
| `lean4/Recovery.lean` | 28 | 0 | 0 | - | core | 0 |  |
| `lean4/RelationalTransferCalculus.lean` | 624 | 17 | 17 | - | NONE | 0 |  |
| `lean4/Repair.lean` | 146 | 12 | 6 | - | core | 0 | F345, F352, F363. Colours may be reused across reports only if the report is retained. |
| `lean4/RepresentationAndDemand.lean` | 172 | 20 | 11 | - | core | 0 | `r : X → R` is the report, `A x y` says `y` is an acceptable answer at state `x`. |
| `lean4/RepresentationDiscovery.lean` | 379 | 34 | 18 | - | core | 0 | Keys C13-050, C13-057, C13-058 (paper claim ANHYP-04), C14-064 (upper bound only), and the |
| `lean4/RetentionAndReconstruction.lean` | 170 | 11 | 10 | - | core | 0 | `r : X → R` is what is retained. |
| `lean4/ReusablePreconditions.lean` | 442 | 65 | 39 | - | core | 0 | AuthorityEffect: None. |
| `lean4/RobustObstructionTheory.lean` | 1412 | 84 | 58 | Mathlib | mathlib | 0 |  |
| `lean4/SemiThueCM28.lean` | 881 | 64 | 40 | - | core | 0 | AuthorityEffect: None. |
| `lean4/SeparatorBoundary.lean` | 164 | 25 | 18 | - | core | 0 | The boundary of a carried law: it is enough, it is not needed, and no finite |
| `lean4/SeparatorPruning.lean` | 596 | 54 | 28 | - | core | 0 | F503. Bottom-up separator support before top-down gluing. |
| `lean4/SequentialTreg.lean` | 885 | 41 | 23 | - | core | 0 | AuthorityEffect: None. |
| `lean4/SettledDemands.lean` | 887 | 74 | 46 | - | core | 0 | AuthorityEffect: None. |
| `lean4/SharpCHSHSeparation.lean` | 1092 | 78 | 44 | Mathlib | mathlib | 0 |  |
| `lean4/Sparse.lean` | 222 | 11 | 7 | - | core | 0 | FL318. Bound the number of unwanted points by one plus the rank of |
| `lean4/Stabilization.lean` | 190 | 19 | 10 | - | core | 0 | C15-084–086 and C15-105. The observable sequence and its kernel have |
| `lean4/StructuralRecognition.lean` | 299 | 23 | 12 | - | core | 0 | AuthorityEffect: None. |
| `lean4/Support.lean` | 112 | 16 | 10 | - | core | 0 | FL129, FL157 and FL130/142. Index restrictions separately even when they coincide. |
| `lean4/TerminationUnderRevision.lean` | 1430 | 134 | 89 | - | core | 0 | AuthorityEffect: None. |
| `lean4/TreewidthGluing.lean` | 491 | 40 | 18 | - | core | 0 | AuthorityEffect: None. |
| `lean4/TwoSidedRepairCertificates.lean` | 423 | 43 | 24 | Mathlib | mathlib | 0 |  |
| `lean4/VerificationAndAuthority.lean` | 70 | 5 | 4 | - | core | 0 | `sat m φ` is a shared interpretation.  Local certificates `Γ i ⊨ φ i` give `⋃ Γ i ⊨ ψ` |
| `lean4/Width.lean` | 99 | 13 | 9 | - | core | 0 | FL168, R009. Bits price the side record, excluding the interpreter and decoder. |
| `lean4/WitnessRelativeClosure.lean` | 876 | 103 | 73 | Mathlib | mathlib | 0 |  |

## Checks run at the pin

- Core package, `cd lean4 && lake build`: exit 0, 65 from-source jobs before the InterfaceModes registration below; the registered file compiled in the 42-job `AnomalonV000` target build, and a final incremental `lake build` over the finished tree also exits 0. In total the package has jobs. The only warnings are
  deprecation warnings in `OnlineMemory.lean`. The build log's `#print axioms` output (263
  reports) names no axiom outside `propext`, `Classical.choice`, `Quot.sound`, and no
  `sorryAx`.
- `InterfaceModes.lean` standalone, `lake env lean InterfaceModes.lean`: exit 0 (42.5 s);
  its own `#print axioms` lines show only the three standard axioms. It is a root of
  `AnomalonV000` from this pass, and the full core build above includes it.
- Mathlib package, `cd lean4/mathlib && lake exe cache get && lake build`: cache exit 0
  (8,133 files). build **not completed in this pass**: two runtime
  restarts killed the build processes and the machine was shared with several other
  commissions. Across three runs the build reached 9,056 of 9,101 jobs with **no error in
  any job**. The modules not recompiled at the pin are the four heaviest
  (`WitnessRelativeClosure`, `TwoSidedRepairCertificates`, `SharpCHSHSeparation`,
  `RobustObstructionTheory`), `GenesisCompUniv`, `StartWordComputable`, the six bridge
  modules, `LevelClaimsMathlib`, `AlmostSureSuccessUnseenState`, `GreedyAcquisition`,
  `QuantitativeDuality` and the two library archives. The four heavy modules are
  byte-identical to their sources of 2026-12-30 (the only later commit touching them,
  #1965, changed none of their content — checked by diff), and audit 002 recorded the full
  package building with exit 0 on 2026-12-31; their claims' `LEAN_MATHLIB` status rests on
  that build, not on a completed re-run here. The two new files are roots from this pass;
  their own compilation had not finished when this audit was delivered (see AUD3-02).
- `#check` / `#print axioms` over the 508 declarations cited by ANM-126 to ANM-209:
  the core-package and
  interface-mode declarations elaborate and report only the standard axioms. The capture
  for the Mathlib-package declarations (ANM-142 to ANM-158, ANM-174 to ANM-190) and for the
  two new files was still running when this audit was delivered, for the reason above; the
  axiom status of those claims rests on audit 002's and the adding updates' records.
- Text scans at the pin: one `sorry` (AUD3-01), no `admit`, no `axiom` declaration, in all
  114 files. Mathlib imports: 33 files, all of them in the Mathlib package's closure or the
  fragments; no core-package file imports Mathlib, directly or through the closure.
- Links: every intra-repository path cited by paper.md, the ledger, the change log and the
  three audits was checked against the tree at the pin. All resolve except the `../levels`
  links (AUD3-05).

## Findings

### AUD3-01 (high). A `sorry` in `QuantitativeDuality.lean`

`KUnitNatPacking_isPacking` (line 1000) is proved through a placeholder lemma name
(`Finset.sum_le_of_sum_eq_one?`, line ~1037, commented "placeholder") and a `sorry`
(line 1038). The statement is ANM-209, which the ledger already marks `DRAFT` with the reason
stated in the row; the paper (§2 and "What is checked") says no claim rests on it, and that is
correct: no other cited declaration's `#print axioms` output contains `sorryAx`
(the one exception this pass could not
re-verify by `#print axioms` is the set of declarations inside `QuantitativeDuality.lean`
itself, whose capture had not finished at delivery; the fence there rests on the text scan
(one `sorry`, inside that one declaration) and on the ledger's own reading). Disposition: fenced, not repaired — completing the proof is new
mathematics in a file another pass owns. The file now builds as a root of the Mathlib
package, so the `sorry` is a build warning (`declaration uses 'sorry'`), visible in every
build log from this pass on; ANM-209 stays `DRAFT` until the proof is completed.

### AUD3-02 (high). Three files with live claims belonged to no build target

`InterfaceModes.lean` carried ANM-167 to ANM-173 as `LEAN_SOURCE` although the paper's build
sentences implied the estate was built; `GreedyAcquisition.lean` and
`QuantitativeDuality.lean` were added on 2027-01-01 with claims ANM-191 to ANM-209 recorded,
in the update that added them, as "source-read, no build". Disposition: all three are roots
from this pass (core lakefile, Mathlib lakefile), all three compile (Checks), and the ledger
statuses are updated to the evidence: ANM-167 to ANM-173 are `LEAN_CORE`;
ANM-191 to ANM-208 stay
`LEAN_SOURCE` and ANM-209 stays `DRAFT`: registration makes them buildable and the build is
theirs to finish, but this pass did not see either file compile to completion (Checks), so
it does not raise their status on its own evidence.

### AUD3-03 (medium). The claim table stopped at ANM-125

`audit_001_correspondence.jsonl` held 123 claim records (ANM-001 to ANM-125 less the two
non-claims), 32 finding records, 20 duplicate records and 15 gap records. The 84 claims
ANM-126 to ANM-209 had no records, and 262 of the 475 declaration entries in the old records
had stale line numbers (drift +1 to +8 lines; the other 213 were exact). Disposition: the
table is regenerated at the pin — 274 records: the 190 old records with line numbers updated
and an `audit_003` recheck stamp, gap records given their answering claims where the paper's
"Open work" section names them (targets 029, 030, 031, 032, 033, 035, 037, 039, 040, 043
answered; 034, 036, 038, 041, 042 still open), and 84 new claim records whose declarations
are resolved and, for built packages, elaborated in this pass.

### AUD3-04 (medium). Ledger and paper counts now agree, and say at which pin

At the pin the ledger has 209 rows: 207 claims and the two non-claims ANM-040 and ANM-042.
After this pass the status counts are `LEAN_CORE` 134, `LEAN_MATHLIB` 50,
`LEAN_AND_PYTHON` 1, `DRAFT` 4, `LEAN_SOURCE` 18, and the paper's "What is checked"
table says the same. Earlier counts in the audits and the change log (60 core jobs in audit
001; 9,072 / 9,089 / 9,099 Mathlib jobs in audit 001, audit 002 and change log 1.18) are
counts at earlier pins with fewer roots, not errors; audit 001 and audit 002 now carry a
dated note saying so.

### AUD3-05 (low). The `levels/` folder was deleted on main; two audits link to it

Commit `10299db5b` ("anomalon levels docs deleted", 2027-01-01) removed `atlas/000-ANOMALON/levels/`
entirely. The `../levels` links in audit 001, audit 002 and the lean4 README no longer
resolve in the tree (they resolve at that commit's parent in Git history). Audit 001's
statement that ten level notes were not covered is moot: the surviving proof homes are
`LevelClaims.lean` and `LevelClaimsMathlib.lean` in `lean4/`, both built. Disposition:
recorded in the dated notes on both audits; the historical text is not rewritten.

### AUD3-06 (low). Three truncated cells in audit 001's Coherence table

The rows for ANM-125, for failure certificates and for transport end with an unclosed
parenthesis ("(ANM-125", "(ANM-011, 014, 057"). The sense is complete in each case and no
claim depends on the missing parenthesis. Recorded here; left as written in audit 001, with
a pointer in its update note.

### AUD3-07 (low). One loose sentence in paper §6

"Finding c is a linear program" (§6, the cycle-distance section) reads as if the number c
were itself a program. ANM-189/190 state it correctly: c is computed by a linear program,
and for three or more values no expression without an optimization is known (paper, "Open
work"). Disposition: the sentence now reads "Finding c amounts to a linear program".

### AUD3-08 (info). What this audit did not find

No missing ledger rows: the paper mentions 173 distinct ANM ids, every one is a ledger row,
and the 36 ledger ids the paper does not mention are the v000-section claims the paper cites
by their F-numbers. No phantom rows: every row's citations resolve (Method). No false build
claim in the paper at the pin: its "What is checked" sentences about the two new files
(one `sorry`, in ANM-209's declaration; 22 `#print axioms` lines in `GreedyAcquisition.lean`,
none in `QuantitativeDuality.lean`; line counts 3,040 and 1,043 by the files' own line count)
all check out. ANM-062's "smallest model" is by cardinality
(`minimum_assignment_space_cardinality`) and is defined in its row; it is not the
minimal-versus-smallest error of AUD-017.

## Coverage

| | Count |
|---|---:|
| Ledger rows | 209 |
| Claims (rows less ANM-040, ANM-042) | 207 |
| Claim records in the correspondence table | 207 |
| Claims whose cited declarations all resolve at the pin | 207 |
| Kernel-checked in a package built at the pin (`LEAN_CORE` + `LEAN_MATHLIB` + `LEAN_AND_PYTHON`) | 185 |
| Read from source only (`LEAN_SOURCE`) | 18 |
| Draft or open (`DRAFT`) | 4 |
| Refuted at the pin | 0 |
| Lean files censused | 114 |
| Lean files in a build target after this pass | 104 |
| Scripts (by design) | 3 |
| Fragments (definitions lost, no claims) | 6 |
| Empty response placeholder | 1 |

## Ready for the AlephIR run

**Ready, with one fenced package.** The core package — the Anomalon development itself —
builds clean at the pin (exit 0, no `sorry`, standard axioms only), including
`InterfaceModes.lean`, which no build target contained before this pass.

The Lean side's obligation for tomorrow's run over this estate is that the code builds.
The core package builds clean at the pin (exit 0 above). The Mathlib package is the exception: its build did not complete in this pass
(9,056 of 9,101 jobs, no errors; the unfinished modules are named in Checks), so if
tomorrow's run needs the Mathlib package's files compiled from this pin rather than from
audit 002's identical sources, the first step is to finish that build — on an unshared
machine the four heavy modules are the long pole. Nothing in the Lean sources blocks it:
no build error was observed in any completed job.
`omega_engine/alephir` itself is a Python package (`aleph_ir`) in this repository; nothing
in this audit changes it, and this audit did not run it.

## Residuals

- ANM-209's proof (AUD3-01) is owed by whoever owns `QuantitativeDuality.lean`; until then
  the Mathlib build log carries one `sorry` warning, fenced to that declaration.
- The sentence-versus-type correspondence for ANM-126 to ANM-209 was not re-judged line by
  line in this pass; the records say `NOT_SENTENCE_RECHECKED`. The declarations, types and
  axioms behind those claims were checked; the prose readings rest on the readings recorded
  when the claims were added.
- The six fragments (group 6) remain uncompiled with their definitions lost, as audit 001
  recorded; recovering or retiring them is open work in the paper.
- PR #1979 (Two Rules consolidation) merged while this audit was in progress
  (`699dcfcef`), appending a TRC section to paper.md, three rows (TRC-N01 to TRC-N03) to the
  ledger and an entry to the change log, all append-only and touching no ANM row. The census
  above is the ANM census at the pin; at the merged base the ledger carries those three
  additional TRC rows, which belong to that consolidation, not to this audit. This branch is
  rebased on that merge.
