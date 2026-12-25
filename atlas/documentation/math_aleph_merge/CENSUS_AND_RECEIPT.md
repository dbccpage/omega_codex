# Math → Aleph consolidation — census and receipt (tranche 1 of N)

Base: `dbccpage/omega_codex` main `51e744d816eeb9d7d52ec96d4246f60d023d2ab7`
(verified live 2026-12-25; main had moved past the PR numbers in the commission —
#1593/#1622 are no longer open). Toolchain: fm/lean `lean-toolchain` pins
`leanprover/lean4:v4.35.0`; all compiles below used local Lean 4.35.0.

## Collision check (open PRs at base)

Open PRs: #1654, #1655, #1656, #1657. Changed-file lists of all four contain
**zero** files under `fm/lean/Math` or `fm/lean/Aleph` — no collision with this
commission. (PR #1655's title mentions fm/lean consolidation into ANA-000, but
its 30 changed files touch no fm/lean paths.)

## Inventory at base (directory listings, connector-verified)

| Source | Files | Bytes | Disposition |
|---|---|---|---|
| `fm/lean/Math/OmegaCodex/` | 4 | 89,535 | **TRANCHE 1 — moved to `fm/lean/Aleph/OmegaCodex/`** |
| `fm/lean/Math/LGGR/LggrVII.lean` | 1 | 13,620 | **NOT moved — duplicate + Classical.choice (below)** |
| `fm/lean/Math/Imported/` (3 subdirs) | 6 | 123,832 | Residual tranche 2 |
| `fm/lean/Math/WitnessedDifference/` (+F2, LggrRecovery/Batch01) | 289 | 5,904,755 | Residual tranche 2+ |
| `fm/lean/Math/ProjectionObstruction/` (+8 subdirs, 3 nested unlisted) | ≥44 | ≥416,789 | Residual tranche 3 |
| RH named files in `fm/lean/Math/` root | 3 | 17,470 | **TRANCHE 1 — moved to `fm/lean/Math/RiemannHypothesis/`** |
| `fm/lean/Math/ZetaBounds.lean` | 1 | 172,138 | Residual — RH-adjacent candidate, not fetched |

Imported detail: CoordinateWiseAdditivity 2 files / 88,362 B; L1ObstructionFramework
2 / 15,062 B; WitnessedDifference/WitnessedDifference 2 / 20,408 B.
WitnessedDifference detail: 280 top-level files / 5,665,649 B; F2 6 / 218,707 B;
LggrRecovery/Batch01 3 / 20,399 B.
ProjectionObstruction detail (top + listed subdirs): 6 files / 72,796 B at top
(incl. `ClaimCoverage.md`); CAQD 7/19,405; Curvature 5/63,770; DualWitness
7/123,165 + `ZeroGap/` unlisted; Factorization 6/79,228 + `AuthorizationBoundary/`,
`ProjectionFactor/` unlisted; GaugeRigidity 5/28,178; HigherCell 4/10,355;
OperatorNorm 1/8,146; Presheaf 3/11,495. Inventory of the 3 nested subdirs is
PARTIAL — counts above are floors.

## Tranche 1 — what is staged (8 repo files)

Moves are byte-identical (SHA-256 verified staged copy = fetched source):

| Old path | New path | Git blob SHA (base) | SHA-256 |
|---|---|---|---|
| `fm/lean/Math/OmegaCodex/Bridge.lean` | `fm/lean/Aleph/OmegaCodex/Bridge.lean` | 69e9569233e1 | e26cd90a7152ee2c… |
| `fm/lean/Math/OmegaCodex/Presentation.lean` | `fm/lean/Aleph/OmegaCodex/Presentation.lean` | 5590256f9ee1 | 04a1d40e538608a9… |
| `fm/lean/Math/OmegaCodex/ReadoutDescent.lean` | `fm/lean/Aleph/OmegaCodex/ReadoutDescent.lean` | facff9e7acd2 | 78b5d0bb0b8dcc4c… |
| `fm/lean/Math/OmegaCodex/Recovery.lean` | `fm/lean/Aleph/OmegaCodex/Recovery.lean` | 61817e30344a | 5ba50c9262f2bbcd… |
| `fm/lean/Math/RiemannHypothesis.lean` | `fm/lean/Math/RiemannHypothesis/RiemannHypothesis.lean` | d61564428c03 | 7699274d57b7af38… |
| `fm/lean/Math/RiemannZetaAbelContinuation.lean` | `fm/lean/Math/RiemannHypothesis/RiemannZetaAbelContinuation.lean` | 76fb9d783f9a | bea6fcfee6d8789b… |
| `fm/lean/Math/QuasiRiemannHypothesis.lean` | `fm/lean/Math/RiemannHypothesis/QuasiRiemannHypothesis.lean` | 844505df7a7e | 6b2753c8e3c7c395… |

Plus `fm/lean/lakefile.toml` (edited, see below). Old-path deletions are listed in
`DELETION_LEDGER.md` — the connector push cannot delete; deletions execute at
landing and the PR must not merge until they are applied (otherwise the
OmegaCodex modules would have two homes).

### lakefile.toml change (exactly this, TOML-parse verified, 54 libs)

- `AnomalonCosmosMathWD` (srcDir `Math`): removed the 4 roots
  `OmegaCodex.Presentation`, `OmegaCodex.ReadoutDescent`, `OmegaCodex.Recovery`,
  `OmegaCodex.Bridge` (roots 59 → 55).
- New lib `AlephOmegaCodex`, srcDir `Aleph`, roots = the same 4 module names.
  Module names are unchanged, so every importer (`import OmegaCodex.*`) resolves
  identically; no shim, no forwarding module.
- `SourceWalkShared`'s root `OmegaCodex.HistogramDescent` is untouched: that
  module already lives at `fm/lean/Aleph/0.4.4.0.61.HistogramDescent.lean`.

## Declaration census — OmegaCodex tranche

- Text scan of the 4 files: no `import Mathlib`, no `sorry`/`admit`/`axiom`/
  `native_decide`. The single `Classical.choice` hit in Presentation.lean is a
  comment stating a previous version used it and is *not* in this module.
- Compiled closure (assembled, 11 files: the 4 OmegaCodex modules + Aleph
  `0.4.4.0.23.Core`, `1.1.0.0.198.FiniteDistinction`,
  `1.1.0.0.203.AdditiveTensorCompletion`, `1.1.0.0.204.BehavioralQuotient`,
  `1.1.0.0.34.GaussianIntQuantumReadout`, `1.2.0.0.33.LocalToGlobalConfluence` +
  `WitnessedDifference.DaggerObserverPairing`): **all 11 compile, Lean 4.35.0,
  exit 0**. This is an assembled-closure compile, NOT a `lake build` of the
  exact fm/lean tree — aggregate build remains owed at landing.
- Axiom audit (elaborated environment, every constant under `OmegaCodex.*`,
  782 constants including generated): **sorryAx 0, Classical.choice 0**.
  Footprints: 342 `[]`, 351 `[propext, Quot.sound]`, 57 `[propext]`,
  32 `[Quot.sound]`. Full table: `omegacodex_axiom_audit.txt` in this stage.
  → For this tranche, Mathlib elimination and Classical.choice elimination are
  not "attempted" — both are already absent at base; the audit proves it.
  propext/Quot.sound remain and are named, not hidden.
- Duplicate census: no other file at base declares the namespaces
  `OmegaCodex.Bridge/Presentation/ReadoutDescent/Recovery` (code search);
  `Aleph/0.4.4.0.61.HistogramDescent.lean` declares the distinct leaf
  `OmegaCodex.HistogramDescent`. The move creates no second owner.

## LGGR — why LggrVII.lean is NOT in this tranche

1. **Byte-identical duplicate**: `fm/lean/Math/LGGR/LggrVII.lean` is blob
   `ebe6139075d3`, byte-identical to `atlas/ANA-096-LGGR-VII/lean4/LggrVII.lean`
   (SHA-256 bfa2af7f8da648ea…). Moving the Math copy into Aleph would create a
   *third* owner of namespace `LggrVII`, violating single-owner. The correct
   operation is a consolidation decision (which home survives; the other two
   are deleted), not a move.
2. **Classical.choice present**: standalone compile (Lean 4.35.0, Init-only,
   exit 0); axiom audit of 43 constants: 22 `[]`, 17 `[propext, Quot.sound]`,
   and 2 theorems — `LggrVII.every_prefix_strictly_stronger_than_endpoint`,
   `LggrVII.local_steps_do_not_imply_endpoint_bound` — depend on
   `[propext, Classical.choice, Quot.sound]`. Elimination is not earned in
   this pass; the exact fence is these two names. Full table:
   `lggrVII_axiom_audit.txt`.

## RH tranche — fence

The three RH files are **not** lakefile roots (orphans in the Math root) and
are Mathlib/external-project bound with `sorry` present:
`RiemannHypothesis.lean` imports `FormalConjecturesUtil`, sorries at lines
60/91/126 (text scan); `RiemannZetaAbelContinuation.lean` imports
`PrimeNumberTheoremAnd.*`; `QuasiRiemannHypothesis.lean` is `import Mathlib`
+ one theorem proved by `sorry`. They are moved **within Math** to the new
`fm/lean/Math/RiemannHypothesis/` folder exactly as commissioned, byte-identical,
and are **not** absorbed into Aleph: Mathlib/sorry elimination for them is NOT
earned and NOT claimed. They must never enter the Aleph aggregate in this state.

## Residual tranches (named, not silently dropped)

- **Tranche 2 — Imported → Aleph/Discovery** (6 files / 123,832 B): mechanics
  identified — `AnomalonCosmosMathWD` root
  `Imported.CoordinateWiseAdditivity.PrimitiveDifference`, lib
  `AnomalonCosmosMathWDCore` srcDir `Math/Imported/WitnessedDifference`,
  lib `LpCochains` srcDir `Math/Imported/L1ObstructionFramework` all need
  srcDir/root migration; per-file Mathlib/Classical census not yet run.
- **Tranche 2+ — WitnessedDifference → Aleph** (289 files / 5,904,755 B):
  ~100+ lakefile roots across `AnomalonCosmosMathWD` (srcDir `Math`) and
  `AlephSrcMath` name `WitnessedDifference.*` modules — this is the PR #1584
  lakefile finding surface: roots must migrate per-module with the files, and
  15+ files under `fm/lean/Aleph/` currently `import WitnessedDifference.*`
  from the Math srcDir. Text-mention scan: 52 files under
  `Math/WitnessedDifference` mention `Classical.choice` (mention ≠ axiom
  dependence; per-file elaborated audit owed). Aleph already owns canonical
  `WitnessedDifference.{Core,Descent,Obstruction}` counterparts
  (`Aleph/1.1.0.0.11.Difference.lean` etc. import them), so a declaration-level
  duplicate census against Aleph owners must precede any move — a blind move
  would duplicate owners at scale.
- **Tranche 3 — ProjectionObstruction → Aleph/Discovery**: mechanics are a
  clean 3-lib srcDir change (`ProjectionObstructionInit`,
  `AlephProjectionBridge`, `AlephDualWitnessSources`: srcDir `Math` →
  `Aleph/Discovery`, module names unchanged), BUT `Aleph/Discovery/` already
  contains a `ProjectionObstruction/` folder (absorb receipts/audits from
  PR #1531 work) — landing path collision must be resolved first (suggested:
  `Aleph/Discovery/ProjectionObstruction/` for receipts stays; Lean sources
  land at `Aleph/Discovery/ProjectionObstructionSrc/` or the receipts move —
  Jeremy's call). 9 files mention `Classical` (text scan). Nested subdirs
  `ZeroGap/`, `AuthorizationBoundary/`, `ProjectionFactor/` inventory PARTIAL.
- **ZetaBounds.lean** (172,138 B): RH-adjacent; not fetched this pass. Decide
  with CriticalStripMass.lean / DirichletSevenEighths.lean as an RH candidate
  set for the `Math/RiemannHypothesis/` folder.

## Changed-file list (this stage, repo paths only)

```
fm/lean/Aleph/OmegaCodex/Bridge.lean            (new, byte-identical move)
fm/lean/Aleph/OmegaCodex/Presentation.lean      (new, byte-identical move)
fm/lean/Aleph/OmegaCodex/ReadoutDescent.lean    (new, byte-identical move)
fm/lean/Aleph/OmegaCodex/Recovery.lean          (new, byte-identical move)
fm/lean/Math/RiemannHypothesis/RiemannHypothesis.lean              (new, byte-identical move)
fm/lean/Math/RiemannHypothesis/RiemannZetaAbelContinuation.lean    (new, byte-identical move)
fm/lean/Math/RiemannHypothesis/QuasiRiemannHypothesis.lean         (new, byte-identical move)
fm/lean/lakefile.toml                           (edited: −4 roots, +1 lib)
```
No root-level files. Deletions owed: see `DELETION_LEDGER.md` (7 files).
Not run: `lake build` on the exact fm/lean tree (aggregate), CI.
