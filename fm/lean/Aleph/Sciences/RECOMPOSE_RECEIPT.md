# Sciences → Aleph recompose receipt (Slice C)

- AuthorityEffect: None. **Nothing pushed.** No modified `Aleph.lean` staged.
- Origin: `fm/lean/Sciences/` at `dbccpage/omega_codex` pin
  `5eb6fab6adefea30ec142e2a336baf157911a226` (sources in
  `sources/Sciences/`, inventory `SCIENCES_INVENTORY.md`, census
  `SCIENCES_CENSUS.json`, Aleph owners `ALEPH_OWNERS.md`).
- Staged tree: `stage/fm/lean/Aleph/Sciences/` (58 modules + `README.md`)
  and annex aggregate `stage/fm/lean/Aleph/Sciences.lean`.
- Headline: the Mathlib-free residue is **not tiny** — 58/166 files form a
  closed subset, and **all 58 compile on both Lean 4.33.0 and 4.35.0**
  with zero mechanical fixes beyond banner + 2 import rewrites.

## 1. Transitive closure (candidate determination)

Method: parsed all 621 import lines of the 166 Lean files (counts
reconcile exactly with the inventory: Mathlib 400, unresolved 151,
Sciences-internal 61, core/Std 5, Aleph 4). Internal resolution by bare
stem / srcDir-relative dotted name; no ambiguous module names. Fixpoint:
a file is a candidate iff it has no Mathlib import, no unresolved import,
and every Sciences-internal import is itself a candidate (core/`Init`/
`Std` and `Aleph.*` imports allowed).

| class | files |
|---|---:|
| **Candidate closure (staged)** | **58** |
| Excluded: direct Mathlib import | 75 |
| Excluded: direct unresolved bare import (no Mathlib) | 22 |
| Excluded: transitive only (imports an excluded Sciences file) | 11 |
| Total | 166 |

Candidate composition: 54 import nothing, 2 import core `Std`
(`FermionSign/KitaevSectorBlock`, `FermionSign/LaughlinRootAmbiguity`),
1 imports another candidate (`Relativity/PatchInterval` → `HappyMincut`),
1 imports a candidate + an Aleph module (`Quantum/QuantumReadouts` →
`DerivationDagQMClosure`, `Aleph.«1.2.0.0.16.CoupledRelationalProjectors»`).
By directory: Quantum direct 34, FermionSign 8, Majorana 7, Gauge 2,
Relativity 7, **JordanQubit 0** (all 7 excluded: 3 direct Mathlib —
`CatalogueGeometry`, `ClassicalModel`, `ConcreteJordanProducts`, the
first and third also importing unresolved `ReconstructionGeometry`/
`ReconstructionArithmetic` — and 4 transitive:
`CatalogueApplications`, `JordanConeSquares`, `QubitModel`,
`SupportedJordanCatalogue`). Candidate size: 14,178 lines / 563,215 bytes;
census declarations: 713 def, 1,017 theorem, 0 lemma, 101 structure,
21 instance, 186 abbrev, 54 inductive, 1 example, 0 axiom/opaque/class.

Unresolved imports fenced: 77 distinct bare modules (151 lines, 29 files
incl. 7 that also import Mathlib). Owner search: none of the 77 names
appears as an Aleph owner in `ALEPH_OWNERS.md` (sole textual hit
`NoSignalling`, in its absent-by-name list), and no `.lean` file with any
of those 77 stems exists anywhere under `~/workspace` (searched
excluding `.git`/`node_modules`/`.lake`). They presumably live in
unfetched `fm/lean/Math`, Derivations, or another srcDir library —
**unresolved here, not asserted missing from the repo**; all importers
excluded. Largest unresolved blockers: `HWKernel`×12,
`FreeLinearization`/`InterferenceNonDescent`/`ReversibilityGate`×7,
`ContinuousDynamicsFork`/`HilbertWalkPhaseBlindPresentation`/
`TensorCompositionBoundary`×6 — the HilbertWalk thread is the main
casualty (its files are otherwise Mathlib-free).

Transitive-only exclusions (11, would enter if their deps were
recomposed): `BornGaussianFrameRays`, `BornGaussianRationalNoColouring`
(→ `BornGaussianRationalFrameObstruction`: Mathlib + `BornGaussRat`),
`BornGaussianParallelogramRigidity` (→ `BornGaussianTomographyReduction`:
Mathlib), `ContinuumDerivationSpine` → `GleasonContinuumDevelopment` →
`GleasonContinuumShadow` (unresolved import), JordanQubit
`CatalogueApplications`, `JordanConeSquares`, `QubitModel`,
`SupportedJordanCatalogue`, `WeightedFlipChannel` (→
`RationalQubitCarrier`: unresolved + `Std`; also imports
`Aleph.«1.2.0.0.6.BinaryChannel»`), `WorldWGOCSealedRefusal` (→
`WorldReconstructionRetraction`: unresolved).

## 2. Staging

`stage/fm/lean/Aleph/Sciences/` mirrors `Sciences/Physics/` with
`Physics` dropped: `Quantum/*.lean`, `Quantum/FermionSign/`,
`Quantum/Gauge/`, `Quantum/Majorana/`, `Relativity/`. Module names
`Aleph.Sciences.Quantum.*`, `…Quantum.FermionSign.*`, `…Quantum.Gauge.*`,
`…Quantum.Majorana.*`, `…Relativity.*`. Per file: origin banner
(path + pin) prepended; the only import rewrites are
`import DerivationDagQMClosure` → `import Aleph.Sciences.Quantum.DerivationDagQMClosure`
and `import HappyMincut` → `import Aleph.Sciences.Relativity.HappyMincut`.
No namespace changes, no statement changes. Annex aggregate
`Aleph/Sciences.lean` imports all 58 (compiles on both toolchains).
`Aleph/Sciences/README.md` proposes the aggregate change — recommended
single line `import Aleph.Sciences`, alternative 58 explicit lines —
as a parent decision (aggregate already 467 imports, 336 files outside
it); **no modified `Aleph.lean` staged**.

## 3. Compile receipts

Standalone `lean --root=stage/fm/lean -o <olean>` per module in
dependency order, `LEAN_PATH` = fresh build lib (oleans in `/tmp`, not
staged). Both toolchains present in `~/.elan/toolchains`
(4.33.0 = Aleph pin; 4.35.0 also checked).

| toolchain | compiled | wall (sum of per-file) | slowest |
|---|---:|---:|---|
| Lean 4.33.0 | **58/58** | ≈280 s | HappyMincut 88.6 s, CabelloVertexData 65.4 s, FiniteQM 18.1 s |
| Lean 4.35.0 | **58/58** | ≈224 s | CabelloVertexData 60.7 s, HappyMincut 59.5 s, FiniteQM 16.2 s |

Zero failures, zero stderr/warnings on either toolchain. No mechanical
fixes were needed at all (banner + import rewrite only; `import Std`
resolves to core `Std` on both toolchains — verified independently).

Fence — `QuantumReadouts`: its Aleph dependency
`Aleph.«1.2.0.0.16.CoupledRelationalProjectors»` was not fetched at the
pin in either slice. It was compiled against a **stale local copy**
(`~/workspace/discovery_po/work_rebase/agg/fm/lean/Aleph/…`, dated
2026-12-13, toolchain 4.33.0; that dep itself compiles clean on both
toolchains, 20.6 s / 28.1 s; QuantumReadouts then 7.9 s / 7.6 s). So
57/58 are verified against pin-exact sources alone; QuantumReadouts is
verified modulo that one Aleph module not having drifted since
2026-12-13. Re-verify on landing against the real tree (where the
import is native).

## 4. Axiom audit (Lean 4.33.0)

Method: audit file importing all 58 staged modules; environment
enumeration of every constant whose module is `Aleph.Sciences.*`, with
`collectAxioms` (the `#print axioms` mechanism) for every theorem.
Environment census: 3,548 theorems, 3,645 defs, 159 inductives,
274 constructors, 159 recursors, **0 axiom declarations, 0 opaques**
(generated equation/injEq/sizeOf/match lemmas and private auxiliaries
account for env counts exceeding source census counts).

Reconciliation: all **1,017/1,017** census source theorems matched
uniquely to environment theorems (0 ambiguous, 0 unmatched). Their
axiom sets:

| axiom set | source theorems |
|---|---:|
| none (axiom-free) | 472 |
| `propext, Quot.sound` | 240 |
| `propext, Classical.choice, Quot.sound` | 186 |
| `propext` | 117 |
| `Quot.sound` | 2 |

No `sorryAx`, no non-standard axiom anywhere in the 3,548 environment
theorems (1,595 axiom-free; rest subsets of
{`propext`, `Classical.choice`, `Quot.sound`}). Token census over the
58 sources (stripped code): `sorry` 0, `axiom` 0, `native_decide` 0,
`Float` 0, `sorryAx` 0; `admit` 3 = the `PreGenOp.admit` inductive
constructor in `DerivationDagQMClosure`, not the tactic.

## 5. Import-boundary self-check

Grep of the staged tree (59 `.lean` incl. annex) for the boundary
checker's forbidden namespaces (`Mathlib`, `Batteries`, `Aesop`, `Qq`,
`ProofWidgets`, `Plausible`, `LeanSearchClient`, `ImportGraph`,
`AlephExternal`): **none**. All 63 import lines: 61 `Aleph.*`
(58 annex + 2 internal + 1 pre-existing numbered Aleph) and 2 `Std`
(boundary-allowed unresolved/core). The real
`Aleph/check_import_boundary.py` was not run (no checkout; staged tree
is a subtree) — this is a grep-level self-check, and on landing these
files become boundary seeds automatically.

## 6. Fences / what this does not establish

- Landing shape (numbered reading addresses vs `Aleph/Sciences/`
  subtree, aggregate inclusion) is undecided — Aleph is flat/numbered;
  this staging preserves Sciences structure for review.
- Duplicate-owner risk vs existing Aleph numbered modules was not
  checked declaration-by-declaration (owners slice was module-level);
  namespaces are unchanged from Sciences, so collisions would surface
  as duplicate-declaration errors only if a name already exists in the
  aggregate closure — not tested without the full Aleph tree.
- QuantumReadouts dep fence above. Unresolved-import files (22 + 11
  transitive) remain fenced pending fetching their owners
  (`fm/lean/Math` etc.); the HilbertWalk/BornGaussian/JordanQubit
  threads are the obvious next slice.
- Compile is per-module standalone, not a lake build of `fm/lean`;
  lakefile lib/roots changes on landing are parent scope.
## 6. Single-owner migration receipts (PR #1428 review response, 2026-12-15)

Review verified at head `5735441711eb5f11d5d3fc7da4bdac62e846e567`:
65 changed files, annex copies identical to originals modulo banner/imports
(58/58 programmatic strip-and-compare; all 58 originals blob-identical to
pin sources at head), `Aleph.lean` (467 imports) reaches bare `FiniteQM`
via `Aleph.«0.5.0.0.0.QubitReadout»`. Duplicate-owner finding confirmed.
Resolution: annex canonical, 58 Sciences originals replaced by forwarding
shims, `import Aleph.Sciences` added to `Aleph.lean`; lakefile gains two
additive shim libraries (see item 4).
Per-module ledger: `SINGLE_OWNER_MIGRATION.md`.

Verification (scope stated per item; none is an exact-tree full build):

1. **Exact annex+shim compile, both toolchains.** Tree: annex 58 +
   `Aleph/Sciences.lean` + `Aleph.«1.2.0.0.16.CoupledRelationalProjectors»`
   fetched at PR head (blob `d5b5e2e7…`, closing the §3 stale-dependency
   fence for QuantumReadouts) + 58 shims. `lean --root` per module in
   dependency order: 58/58 annex, aggregate, and 58/58 shims compile on
   Lean 4.33.0 and 4.35.0. Joint co-import file
   (`import Aleph.Sciences`, `import FiniteQM`,
   `import DerivationDagQMClosure`, `import HappyMincut`,
   `import PatchInterval`, `#check @FiniteQM.p2_sq_eq_p4_add_two_p22`)
   elaborates on both — the previously obstructed combination.
2. **Axiom audit, both toolchains.** Environment enumeration of constants
   in `Aleph.Sciences.*` modules: 4.33.0 total 7,785, axiom-free 5,397,
   `sorryAx` 0; 4.35.0 total 7,737, axiom-free 5,342, `sorryAx` 0.
   Footprints are subsets of {propext, Classical.choice, Quot.sound} on
   both. Census theorems: 1,018 source theorems (1,002 public + 16
   private; §1/§4 count 1,017 missed `@[ext] GaussRat.ext`); public
   audit found 1,002/1,002, axiom-free 468 (4.33.0) / 465 (4.35.0),
   `sorryAx` 0. Private theorems are covered by the environment audit.
   Prior §4 headline (1,017/1,017, 472 axiom-free) is superseded by
   these recomputed counts.
3. **Synthetic Lake miniature** replicating library structure
   (`Aleph` srcDir="." roots=["Aleph"]; `AlephQubitMatrixSource` and
   `QuantumPhysics` srcDir="Sciences/Physics/Quantum", no `needs`):
   duplicate-owner positive control fails on both toolchains with
   `environment already contains 'FiniteQM.p2' from
   Aleph.Sciences.Quantum.FiniteQM`; shim version passes
   `lake build Aleph`, each shim library alone from clean, and a
   bare-`import FiniteQM` consumer, on both toolchains.
4. **Lake ownership gap + shim libraries.** Real lakefile analysis:
   16/58 bare shim names rooted by an owning srcDir, 5 rooted in
   `SpineReferenceModules`/`SpineReplays` (`srcDir="."`, missing
   `fm/lean/<Name>.lean`), 37 unrooted. Added `SciencesQuantumShims`
   (51 roots) + `SciencesRelativityShims` (7 roots); in the assembled
   tree `lake build SciencesQuantumShims SciencesRelativityShims`
   PASS (120 jobs, 4.33.0), and a 16-shim + `Aleph.Sciences` co-import
   check passed (78 jobs). Follow-up on this PR: those libraries no
   longer repeat the 16 bare names an owning-srcDir library already
   roots (`SciencesQuantumShims` 38, `SciencesRelativityShims` 4).
   Lookup of the 16 is unchanged, because those owners are registered
   after the stale `srcDir="."` roots and Lake selects the last owner.
5. **Assembled-closure aggregate build (stale, labelled).** Copy of a
   2026-12-13 local aggregate (Aleph.lean 440 imports vs current 467)
   overlaid with annex + 58 shims + `import Aleph.Sciences`:
   `lake build Aleph` PASS, 812 jobs, Lean 4.33.0. This is not the
   exact PR tree and does not establish the current aggregate builds.
6. **Collision/consumer sweep.** 162 sequential `search_code` queries on
   main: no exact namespace collision between annex and pre-existing
   Aleph (shared parents WitnessedDifference/ObserverWorld/
   QuantumMechanics/Reasoning with disjoint sub-namespaces); bare-name
   consumers enumerated in `SINGLE_OWNER_MIGRATION.md`, all preserved
   by shims.

Fences: full exact-tree `lake build Aleph` not run locally (no checkout;
910-file Aleph tree not fetched); CI check-runs unreadable via connector
(403) and prior CI logs BlobNotFound, so CI is unverified, not passing.
Merge, shim deletion, and bridge/fenced remainder remain Jeremy's.
