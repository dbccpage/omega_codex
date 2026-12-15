# A — Aleph/Math inventory, import-boundary audit, migration roadmap data

Date: 2026-12-15. Estate audited: **local stale** `local-2026-12-13-aggregate/discovery_cogops/agg1282/fm/lean/`
(2026-12-13 aggregate), **not** pinned main `d97c65934daf290738ae4ddc93dacef330dae540`.
No GitHub calls made (429 hard stop obeyed). All numbers below are **recomputed**
from local source unless marked supplied/unchecked. No Lean build was run:
this is a textual census (comments and string literals stripped before
import/declaration/forbidden-token counting), not a kernel check.

## 0. Headline

1. **Local Math is Mathlib-free.** Zero `import Mathlib` (statement level) in
   Aleph or Math; `lakefile.toml` has zero `[[require]]` blocks and
   `lake-manifest.json` has `"packages": []`. Pull-in route for local Math is
   therefore **direct move/rename or duplicate-owner retirement**, not
   Mathlib re-derivation and not a bridge. (Current main may differ:
   `Math/AlephMathlibBridge/` exists there by name only, unfetched — fenced, §7.)
2. **The Aleph/Math boundary is already porous in agg1282.** Aleph files import
   47 distinct Math-owned modules (61 occurrences, 51 Aleph files). The
   `Aleph.lean` aggregate transitively reaches **all 67 local Math files**
   plus 22 other-estate files. "Pulling Math into Aleph" locally is thus an
   ownership/namespace/lakefile consolidation, not new content access.
3. **No Mathlib boundary violation locally.** The violations found are
   self-containment leaks: Math (61 occ), Sciences (6), Derivations (7),
   Archive (3), ProofChecks (3), AnomalonCosmos (1), and one external
   `GenesisAtlas.*` import resolved only via a lakefile `srcDir` outside
   `fm/lean`. Core `Init`/`Std` imports (26 occ) are toolchain-shipped
   (see §2.4) — allowed under "core-only", a violation only under an
   Init-only reading.
4. **Duplicate owners already exist and some are already bridged by `rfl`.**
   `RelativeCompression`, `StageRefinement`, `ObserverPairs` (Math) have
   Aleph `*Compat` modules proving definitional equality with the Aleph
   owners; `AuthorizationBoundary` and imported `PrimitiveDifference`
   duplicate Aleph definitions near-verbatim. These need retirement/repointing
   decisions, not pull-in.
5. `Aleph.lean` covers 650/651 Aleph files transitively; sole unreachable
   file is `Aleph/1.1.0.0.35.GenesisConstruction.lean`, which re-enters the
   full closure via `Derivations/Studies/AdmissionReplay.lean`.

## 1. Exact counts (recomputed)

### 1.1 Files

| tree | .lean files | bytes | lines |
|---|---:|---:|---:|
| `Aleph/` | 651 | 8,922,338 | 206,763 |
| `Math/` | 67 | 1,363,225 | 30,479 |
| `Aleph.lean` (aggregate) | 1 | 25,978 | 532 (434 imports, 0 other statements) |

Aleph by directory: top level 628 (614 numbered `N.N.N.N.N.Name.lean` +
14 named: `LggrVIII`, 12× `Research*`, `WorldLGGRWitness`),
`Discovery/` 5, `Discovery/Cogops/` 8, `Discovery/Pfp/` 10.
Discovery imports are Aleph-only (11 + 2 + 6 occurrences respectively).

Math by directory: `WitnessedDifference/` 33, `Computation/` 8,
`InformationTheory/` 5, `OmegaCodex/` 4, `Algebra/` 3, `Reasoning/` 3,
`ProjectionObstruction/DualWitness/` 2, and 1 each in `Contextuality/`,
`FiniteToContinuum/`, `Geometry/`, `Imported/CoordinateWiseAdditivity/`,
`Imported/L1ObstructionFramework/`,
`Imported/WitnessedDifference/WitnessedDifference/`, `Probability/`,
`ProjectionObstruction/Factorization/ProjectionFactor/Fibers/`, `Tfqm/`.
Note: no top-level Math files and no `Math.lean` aggregate locally;
Math modules are addressed without the `Math.` prefix
(e.g. `WitnessedDifference.PointingFloor` = `Math/WitnessedDifference/PointingFloor.lean`),
consistent with lakefile `srcDir = "Math"` targets.

### 1.2 Declaration census (line-start, comment/string-stripped)

| kind | Aleph | Math |
|---|---:|---:|
| theorem | 12,787 | 1,855 |
| lemma | 0 | 0 |
| def | 6,929 | 1,018 |
| structure | 720 | 77 |
| class | 4 | 4 |
| inductive | 571 | 24 |
| abbrev | 268 | 37 |
| instance (all / named) | 119 / 14 | 38 / 18 |
| **named total** | **21,293** | **3,033** |

Census method fence: regex over stripped source, modifiers
(`private/protected/noncomputable/partial/unsafe/scoped/local`) allowed;
declarations whose keyword is not at line start (after attributes on a
previous line, etc.) can be missed. Counts are a census lead, not a
kernel environment dump.

### 1.3 Forbidden tokens (comment/string-stripped, word-boundary)

| token | Aleph | Math |
|---|---|---|
| `sorry` | 0 | 0 |
| `admit` | 31 occ, 1 file — **not the tactic**: constructor `Ev.admit` in `Aleph/1.0.0.0.17.InertDiamond.lean` | 0 |
| `axiom` (declaration/word) | 0 | 0 |
| `native_decide` | 0 | 0 |
| `Float` | 0 | 0 |
| `sorryAx` | 0 | 0 |

Raw `Mathlib` mentions: 67 Aleph files, 12 Math files — all in
comments/strings (statement-level `import Mathlib`: 0 in both trees).
Exemplar: `Aleph/0.4.4.0.75.MathlibBridge.lean` restates a Mathlib-importing
source in a comment and explicitly does not prove/import it.
`#print axioms` lines (textual only, not run): Aleph 3,434, Math 136.

## 2. Import graph audit

Aleph: 992 import occurrences, 551 distinct modules, 444/651 files import
something (207 import nothing). Math: 79 occurrences, 62 distinct,
55/67 files import something (12 import nothing).
Every `Aleph.*` import from Aleph and from Math resolves to a local Aleph
file (0 failures); no import in either tree resolves ambiguously to
multiple local files. No import cycles: SCC analysis of the full local
closure of `Aleph.lean` (740 files) finds 0 SCCs of size > 1.

### 2.1 Aleph imports that are not `Aleph.*` — classification

108 occurrences / 73 distinct modules, classified by where the module
resolves in the local estate:

| class | occ | distinct | importing Aleph files | verdict |
|---|---:|---:|---:|---|
| core `Init`/`Std` | 26 | 11 | 23 | allowed if core = Init+Std (§2.4) |
| **Math-owned** | **61** | **47** | **51** | **boundary leak (main finding)** |
| Sciences | 6 | 6 | 6 | leak |
| Derivations | 7 | 2 | 7 | leak |
| Archive | 3 | 3 | 3 | leak (1 of 3 only from unreachable file, §5) |
| ProofChecks | 3 | 2 | 3 | leak |
| AnomalonCosmos | 1 | 1 | 1 | leak |
| dangling in `fm/lean` | 1 | 1 | 1 | external, see below |

Core detail: `Init` ×5, `Init.Omega` ×2, `Init.Data.List.Perm`,
`Init.Data.List.Nat.Pairwise`, `Init.Data.List.FinRange`,
`Init.Data.Rat.Lemmas`, `Init.Grind.Module.Basic`,
`Init.GrindInstances.Ring.Rat` (13 occ / 8 modules);
`Std` ×11, `Std.Tactic`, `Std.Data.HashSet.Basic` (13 occ / 3 modules).

Math-owned modules imported by Aleph (47): all 3 `Algebra.*`;
`Computation.{AuthorizationBoundary,CanonicalStartWord,DiagonalHalting,
KleeneArithmetic,ReachCertificate,Rewriting}`;
`Contextuality.ContextualModels`; `FiniteToContinuum.DyadicDualThreads`;
`Imported.CoordinateWiseAdditivity.PrimitiveDifference` (×4);
`InformationTheory.{ObserverPairs,RelativeCompression,StageRefinement}`;
`LpCochains`; `OmegaCodex.{Bridge,ReadoutDescent}`; `PricedObservation` (×2);
`ProjectionObstruction.DualWitness.ZeroGap`;
`ProjectionObstruction.Factorization.ProjectionFactor.Fibers.Core`;
`Reasoning.{EncounterClocks,EncounterTestimony,ReportClosure}` (ReportClosure ×3);
`ReportFiberDescent`; `Tfqm.LggrFiniteResults`; and 20
`WitnessedDifference.*` modules (AreaSpectrumLadder, CechContextCohomology,
ClassicalCorner, ComponentHolonomy ×2, Core ×3, CurvatureRefinement,
DaggerObserverPairing, Descent, DropOneImports, ExternalWitness,
FiberMinimaxAcceptor, IdentificationObstruction, LggrIKernelComposition,
NonabelianCurvatureShadow, PointingExtraction, PointingFloor,
RelatedFamily2Groupoid, SimulationCycleCollapse, TwonessSupply ×3,
UniversalImageDescent, WitnessedIdentityGroupoid).
Note `WitnessedDifference.Core` resolves to
`Math/Imported/WitnessedDifference/WitnessedDifference/Core.lean`, and
`Reasoning.ReportDescent` (×6 from Aleph) resolves to
`Derivations/Reasoning/ReportDescent.lean`, **not** Math — same-prefix
modules have different owners; prefix is not ownership.

Other-estate leaks: Sciences — `FiniteQM`, `Majorana.ReadoutObstructions`,
`NoSignallingCore`, `BoxReggeAction`, `BoxSubdivision`, `HappyMincut`;
Derivations — `Reasoning.ReportDescent` ×6, `AdmissionReplay`;
Archive — `Archive.Passage`, `Archive.GrammarDepthCeiling`,
`GenerativeHistoryCompression` (the last only from the unreachable
GenesisConstruction); ProofChecks — `WitnessedDifference.LggrIFiveTraceSource` ×2,
`WitnessedDifference.LggrITwoRateDashboard`;
AnomalonCosmos — `AnomalonCosmos.LGGRPrimitiveDifference`.
Dangling-in-`fm/lean`: `GenesisAtlas.Ch04_HorizonAndEndogenous`
(from `Aleph/0.3.6.0.0.HorizonCertificates.lean`) — resolves in agg1282 only
via lakefile target `GenesisAtlasMssnCrosswalk`
(`srcDir = "../../atlas/papers/000_anomalon_cosmos/ANA-003-GEN/lean4"`),
i.e. an Aleph dependency on a tree outside `fm/lean`.

### 2.2 Math imports

| class | occ | distinct | files |
|---|---:|---:|---:|
| `Aleph.*` | 28 | 20 | 23 |
| Math-owned | 34 | 28 | 27 |
| core `Init`/`Std` | 7 | 6 | 6 |
| Archive | 3 | 3 | 2 |
| Derivations | 4 | 2 | 4 |
| Sciences | 3 | 3 | 3 |
| `Mathlib` | **0** | 0 | 0 |

Core detail: `Init`, `Init.Omega`, `Init.Grind` ×2,
`Init.Data.List.Perm`, `Init.Data.List.Pairwise`, `Std` ×1
(`Math/InformationTheory/ReportFiberDescent.lean`).
Estate leaks from Math: `BehavioralQuotient`, `FiniteDistinction`,
`AdditiveTensorCompletion` (Archive); `Reasoning.WalkHolonomy` ×3
(Derivations; itself importing `Probability.WalkHolonomy` from Math),
`InternalMetatheory` (Derivations/Studies); `AmplitudeBridge`,
`ComponentQuantum`, `BoxReggeAction` (Sciences).

### 2.3 Is local Math Mathlib-free? Route determination

Yes, from source: 0 `import Mathlib`, 0 lake `require`s, empty package
manifest, and every Math import resolves to Aleph / Math / core Init-Std /
named estate trees. So the pull-in route is **direct re-derivation is not
needed; it is move/rename (with import rewriting) or duplicate retirement**.
The only "bridge" cases are (a) duplicate-owner modules where an Aleph
owner already exists (§4), and (b) estate-entangled modules whose
Archive/Sciences/Derivations dependencies must be pulled first, severed,
or left behind a bridge (§6, Tier 4).
Fence: current main has `Math/AlephMathlibBridge/` and many Math subtrees
absent locally (AlgebraicGeometry, AlgebraicTopology, Algorithms, … per
CONTEXT listing) — main's Math may contain genuine Mathlib dependence;
nothing here establishes anything about main.

### 2.4 Std status

`Std` here is not Batteries-from-lake: the pinned toolchain
(`lean-toolchain` = `leanprover/lean4:v4.33.0`) ships `Std.olean` in
`~/.elan/toolchains/leanprover--lean4---v4.33.0/lib/lean/` alongside
`Init.olean`, and the lake manifest has no packages. So `import Std` is
core-toolchain, Mathlib-independent. If Jeremy's "core-only" means
Init-only, the 13 `Std` occurrences in Aleph (11× bare `Std`) and 1 in
Math are the exact remediation list; if it means toolchain-core, they are
compliant. This is a policy call, flagged not decided.

## 4. Duplicate-owner scan

Exact fully-qualified name collisions between Aleph and Math: **0 public**.
(The single textual hit, `private def l5aProvenance`, is module-private in
14 Aleph files and 2 Math files — not a collision.) Namespace tracking is
textual/approximate; a kernel environment dump could refine this.
Raw last-component name collisions: 333 distinct names (of 2,957 distinct
Math raw names) — a lead list only. Per-Math-file collision share is the
useful ranking signal; top: `AuthorizationBoundary` 60/83,
`RelativeCompression` 35/35, `OmegaCodex/Presentation` 22/106,
imported `PrimitiveDifference` 17/81, `DropOneImports` 15/141,
`ChshRepairFloor` 14/117, `ReachCertificate` 11/50.
File-stem overlap Aleph∩Math: none; Math stems matching an Aleph numbered
suffix: `Bridge`, `Core`, `FiniteHermitianization`, `PrimitiveDifference`.

Statement-level samples (domain/codomain/hypotheses compared, not just names):

1. **RelativeCompression (Math) vs Aleph `0.4.4.0.17.Compression` — duplicate,
   already bridged.** Same `List Nat` / `List (Nat → Nat)` domains;
   Aleph `0.2.4.0.15.RelativeCompressionCompat` proves
   `RelativeCompression.SigEq = Compression.SigEq := rfl` and transports
   `pQ_exact`/`pQ_adequate` across `representative_eq`. Relationship:
   definitional duplicate. Verification: checked bridge exists in source
   (build not run here).
2. **StageRefinement (Math) vs Aleph `DiffInterface` — duplicate, bridged.**
   Math `Stage` (live/retained/guarded/obs over `Observer X R`),
   `ActiveObstruction`, `Refines` match DiffInterface's; Aleph
   `0.2.4.0.19.StageRefinementCompat` proves `active_iff`/`refines_iff`
   by `Iff.rfl` modulo the `ofFrozen` observation wrapper. The wrapper is
   the only non-identity term.
3. **ObserverPairs (Math) vs Aleph `ObsDescent` — duplicate, bridged.**
   `0.2.4.0.8.ObserverPairsCompat` checks Math proofs at frozen
   `ObsDescent.*` signatures via `type_of%`.
4. **AuthorizationBoundary (Math, 37,402 B) vs Aleph
   `0.0.0.0.5.AuthIncompleteness` + `0.4.4.0.134.Terminal` — near-verbatim
   duplicate, no compat module found.** E.g. `Packet` (single
   `semanticBit : Bool` field), `AcceptanceComplete`
   (`∀ proposal, valid proposal → terminalize proposal = .authorized`)
   are textually identical modulo `→`/`->`. 60/83 raw-name collisions.
   Needs a bridge-or-retire decision; pulling it in as-is would create a
   second owner inside Aleph.
5. **Imported `PrimitiveDifference` (Math, 30,073 B, no imports) vs Aleph
   `0.0.2.1.1.ZeroEquivalence.Kernel` — same structure, different name.**
   Fields `δ : α → α → β`, `Zero : β → Prop`, `zero_refl/symm/trans`
   identical; `ZeroRel`, `zeroSetoid`, `ResidualQuotient`, `classOf`
   correspond definitionally. But 4 Aleph modules import the Math copy
   directly, so it is currently a load-bearing second owner. Provenance
   header (imported 2026-10-22, sha256 recorded) argues for keeping the
   file as evidence and bridging, not silently deleting.
6. **FiniteHermitianization (Math) — already migrated.** 182 B shim:
   `import Aleph.«1.1.0.0.28.FiniteHermitianization»` with a compatibility
   comment. The pattern to reuse for retirements.
7. **WalkHolonomy chain — split ownership.** `Math/Probability/WalkHolonomy`
   (no imports) ← `Derivations/Reasoning/WalkHolonomy`
   (`Reasoning.WalkHolonomy`) ← 3 Math importers. One subject, three trees.

## 5. Lakefile and aggregate coverage

- `lakefile.toml`: 58 `[[lean_lib]]` targets, 871 roots, **643 roots do not
  resolve to a file in the local estate** (e.g. `MathDuplicateHomes` 26/26
  missing, `SpineReferenceModules` 366/396 missing, `CheckpointMath` 9/18,
  `AnomalonCosmosMathWD` 31/64, `AlephSrcMath` 11/27). This confirms
  agg1282 is a **subset** of the tree the lakefile describes; lakefile
  conclusions are about the local copy only.
- **Aleph aggregate target exists**: `[[lean_lib]] name = "Aleph"`,
  `srcDir = "."`, `roots = ["Aleph"]` (i.e. `Aleph.lean`). It is **not** in
  `defaultTargets` (CosmosCheckpoint, SpineReplays, U1Foundations,
  GenesisFoundations, GenesisPrototype, U1ContactChecks, LegacyU1Imports).
  Other Aleph-named targets: AlephSrcMath, AlephSrcProofChecks,
  AlephProjectionBridge, AlephDualWitnessSources, AlephCochainConsumerSources,
  AlephAbsorbedInit, AlephQubitMatrixSource, AlephReggeSource.
  Math-facing targets include CheckpointMath, AnomalonCosmosMathWD(+Core),
  MathDuplicateHomes, FiniteReportMeasures, PricedObservation,
  ReportFiberDescent, EschatonRelativeCompression, LpCochains,
  ProjectionObstructionInit, AlephDualWitnessSources.
- `Aleph.lean`: 434 direct imports, all `Aleph.*`, all resolve.
  Transitive Aleph-only closure: **650/651** files (216 reachable only
  transitively). Sole unreachable: `Aleph/1.1.0.0.35.GenesisConstruction.lean`
  (imports `GenerativeHistoryCompression` from Archive). It re-enters the
  full local closure because Aleph `1.2.0.0.10.BoundaryReceipt` imports
  Derivations `AdmissionReplay`, which imports GenesisConstruction.
- Full local transitive closure of `Aleph.lean`: 740 files =
  651 Aleph + **67 Math (all of local Math)** + 22 other estate
  (Archive 7, Sciences 8, Derivations 4, ProofChecks 2, AnomalonCosmos 1),
  plus core Init/Std modules and the one external GenesisAtlas import.
  47 Math files are imported directly by reachable Aleph files; the other
  20 enter via Math→Math dependencies.

## 6. Migration candidates / roadmap data

Ranking criteria: core-only already, few deps, no Aleph duplicate
(collision share), size. "Already imported by Aleph" means the move is a
rename + import rewrite with existing consumers as regression tests.
Terms for every candidate: `AuthorityEffect: None`; exact int/rational
already satisfied textually (0 Float); no sorry/axiom/native_decide
textually; build + `#print axioms` replay owed per module before any
claim is promoted (not run in this audit).

### Tier 0 — retire/repoint, do not pull in (duplicate Aleph owner exists)
| module | size | deps | evidence |
|---|---:|---|---|
| Math/WitnessedDifference/FiniteHermitianization | 182 B | Aleph shim | already migrated; delete shim when callers repoint |
| Math/InformationTheory/RelativeCompression | 16,270 B | 3 Aleph | rfl bridge in Aleph Compat (§4.1); 35/35 collisions |
| Math/InformationTheory/StageRefinement | 4,353 B | 1 Aleph | Iff.rfl bridge (§4.2) |
| Math/InformationTheory/ObserverPairs | 3,843 B | 1 Aleph | frozen-signature bridge (§4.3) |
| Math/Computation/AuthorizationBoundary | 37,402 B | 1 Aleph | near-verbatim duplicate (§4.4); bridge first |
| Math/Imported/CoordinateWiseAdditivity/PrimitiveDifference | 30,073 B | none | Kernel duplicate (§4.5); provenance header — bridge, keep evidence |

### Tier 1 — pull-in ready (no imports or core-only, low collision)
| module | size | decls | deps | coll | Aleph consumer already? |
|---|---:|---:|---|---:|---|
| Math/Computation/Rewriting | 2,288 B | 9 | none | 4/9 | yes (ReachCheckerAsReach) |
| Math/Algebra/RawFractionArithmetic | 9,422 B | 26 | none | 9/27 | yes (FiniteHermitianization) |
| Math/InformationTheory/PricedObservation | 67,395 B | 154 | none | 9/155 | yes ×2 — largest Tier-1, highest value |
| Math/InformationTheory/ReportFiberDescent | 2,226 B | 7 | Std | 1/7 | yes (ObserverBridge) |
| Math/Algebra/ConstructiveOrderedField | 5,205 B | 22 | Init.Grind | 4/28 | yes (LocalCalculus) |
| Math/Imported/L1ObstructionFramework/LpCochains | 8,484 B | 37 | Init.Omega | 3/37 | yes (CirculationBounds) |
| Math/Imported/WitnessedDifference/WitnessedDifference/Core | 5,423 B | 20 | Init | 7/26 | yes ×3 — name clash risk with Aleph Core suffix |
| Math/WitnessedDifference/AreaSpectrumLadder | 4,364 B | 11 | none | 0/11 | yes |
| Math/WitnessedDifference/IdentificationObstruction | 7,984 B | 18 | none | 9/18 | yes |
| Math/WitnessedDifference/ComponentReports | 17,567 B | 56 | none | 5/56 | via FiberMinimaxAcceptor |
| Math/WitnessedDifference/DiagonalFlip | 7,349 B | 14 | none | 0/14 | via DiagonalHalting |
| Math/Probability/WalkHolonomy | 8,620 B | 31 | none | 9/31 | via Derivations wrapper (§4.7) |
| Math/ProjectionObstruction/DualWitness/{DiscreteLinearSystem,ZeroGap} | 3,147+4,807 B | 8+10 | chain of 2 | 3/8, 0/10 | ZeroGap yes |
| Math/ProjectionObstruction/Factorization/ProjectionFactor/Fibers/Core | 2,942 B | 22 | none | 7/22 | yes (PDBridge) |
| Math/Tfqm/LggrFiniteResults | 8,817 B | 31 | none | 5/31 | yes |

16 Math files are core-only/no-import; 32 are Aleph+core only (no Math or
estate deps) — those 32 are the natural first two waves.

### Tier 2 — Aleph+core only, larger or collision-check owed
`CechContextCohomology` (32,308 B, 0/78 coll), `ChshRepairFloor`
(40,232 B, 14/117), `ExternalWitness` (27,772 B), `NaturalSectionHolonomy`
(41,026 B, 8/99), `PathAction` (14,966 B), `PointingFloor` (19,457 B),
`PresentationIdentity` (11,219 B, 9/36), `OmegaCodex/Recovery`
(14,882 B, 1/42), `DyadicDualThreads` (8,265 B, 0/16),
`EncounterTestimony` (3,086 B). Defer/split:
`Geometry/CayleyMengerSchlafli` (165,239 B, 212 decls — 12% of local Math
by bytes, single Aleph dep; pull-in is mechanical but review is not).

### Tier 3 — Math-internal chains (move as a chain, leaves first)
Computation: Rewriting → {DiagonalHalting, TuringRewriting, ReachCertificate}
→ KleeneDeciders → KleeneArithmetic → CanonicalStartWord.
WitnessedDifference holonomy/groupoid: PointingFloor → LocatedCellPrices →
{PointingExtraction, TwonessSupply}; PresentationIdentity →
WitnessedIdentityGroupoid → CoherentPresentation2Groupoid;
NaturalSectionHolonomy → {ComponentHolonomy, FamilyRelations} →
RelatedFamily2Groupoid; Descent → UniversalImageDescent;
PathAction → PathSum → LggrIKernelComposition;
ComponentReports → FiberMinimaxAcceptor.
OmegaCodex: Presentation → ReadoutDescent → Bridge (but Presentation has
Archive deps — Tier 4 entanglement).

### Tier 4 — bridge-only until estate deps are pulled/severed
`ClassicalCorner` (Sciences AmplitudeBridge), `DaggerObserverPairing`
(Archive AdditiveTensorCompletion), `DropOneImports` (Sciences
ComponentQuantum; 57,441 B), `FiniteGravityObstructions` (Sciences
BoxReggeAction), `SimulationCycleCollapse` (Derivations InternalMetatheory),
`OmegaCodex/Presentation` (Archive BehavioralQuotient + FiniteDistinction;
22/106 coll), `Reasoning/{EncounterClocks,ReportClosure}` +
`GraphTallyCohomology` (Derivations Reasoning.WalkHolonomy),
`CurvatureRefinement` (113,473 B; via CayleyMengerSchlafli),
`NonabelianCurvatureShadow` (via FiniteGravityObstructions+GraphTally),
`Contextuality/ContextualModels` (via ChshRepairFloor).
Needs-rederivation: **none on Mathlib grounds locally**; rederivation is
only the Tier-0 duplicate-owner question.

Suggested order: Tier 0 retirements (smallest, removes leaks) → Tier 1
leaves → Tier 2 → Tier 3 chains → Tier 4 after estate-owner decisions.
Each step: move file under `Aleph/` with numbered name or keep module name
with a shim (FiniteHermitianization pattern), rewrite imports, add to
`Aleph.lean`, replay build + `#print axioms`, keep Math copy as shim until
callers repoint. Deletion/retirement remains Jeremy's call.

## 7. Fences — what this does not establish

- **Stale estate.** agg1282 (2026-12-13) vs pinned main `d97c6593`
  (2026-12-15): main's `fm/lean/Math` has subtrees absent locally
  (AlephMathlibBridge/, Algebra/, AlgebraicGeometry/, AlgebraicTopology/,
  Algorithms/, …) and total count unknown (listing truncated, supplied via
  CONTEXT.md). Local 67-file Math is a subset; 643/871 lakefile roots
  missing locally corroborates subset status. No conclusion here transfers
  to main without re-running on main.
- **No build, no kernel check.** Declaration/import/token counts are
  textual (comment/string-stripped). Axiom-freedom, typechecking, and the
  rfl bridges in §4 are as-written in source, not replayed.
- **Name collision ≠ equivalence; collision absence ≠ independence.**
  §4 samples were statement-compared; the other ~320 raw collisions were not.
- Std-as-core (§2.4) is a toolchain fact plus a policy question left open.
- GenesisAtlas resolution depends on agg1282 layout outside `fm/lean`;
  on main the corresponding srcDir may or may not exist (unchecked).

## 8. Exact commands / method

```bash
# estate layout + lakefile/toolchain
ls local-2026-12-13-aggregate/discovery_cogops/agg1282/fm/lean/
cat local-2026-12-13-aggregate/discovery_cogops/agg1282/fm/lean/lakefile.toml
cat local-2026-12-13-aggregate/discovery_cogops/agg1282/fm/lean/lake-manifest.json   # "packages": []
ls ~/.elan/toolchains/leanprover--lean4---v4.33.0/lib/lean/ | grep -E '^(Std|Init|Mathlib|Batteries)'

# spot greps (statement-level import check)
grep -rn --include='*.lean' -E '^\s*import\s+(Std|Init|Mathlib|Batteries|Lean)' \
  local-2026-12-13-aggregate/discovery_cogops/agg1282/fm/lean/Aleph local-2026-12-13-aggregate/discovery_cogops/agg1282/fm/lean/Math
grep -rn --include='*.lean' -E '^\s*import\s+' .../Aleph | grep -v 'import Aleph'
grep -c '^import' .../Aleph.lean        # 434
grep -rn 'l5aProvenance' .../Aleph .../Math
grep -r --include='*.lean' -c '#print axioms' .../Aleph .../Math
```

Full census: two Python 3 scripts (run from `/tmp`, not retained) that
(1) strip Lean line/block comments (nested) and string literals while
preserving line structure, (2) count files/bytes/lines by directory,
(3) regex-count declarations and forbidden tokens on stripped source,
(4) extract `import` lines, normalise `Aleph.«a.b.C»` → `Aleph.a.b.C`,
resolve each module against every suffix of every local `.lean` path under
`fm/lean` (0 ambiguous resolutions), classify by resolving tree,
(5) compute Aleph.lean direct/transitive closure, full local closure,
and SCCs (Tarjan), (6) track namespaces textually for FQ-name collisions
and raw last-component collisions per file, (7) parse lakefile
`[[lean_lib]]` blocks/roots and test root-file existence under each
`srcDir` (appending `.lean`, not `with_suffix`, because Aleph filenames
contain dots). Statement samples in §4 were read directly with
`head`/`sed`/`grep -A` on the named files.
