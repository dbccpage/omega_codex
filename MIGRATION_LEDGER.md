# Relativity migration ledger — pin abc966fa, AuthorityEffect: None

No shims (Jeremy, 2026-12-16, emphatic): migrations rewire importers to
the canonical owner and delete the old module. Nothing here is pushed;
deletions are owed because the connector stage cannot delete, and
deletion/retirement is Jeremy's call. Repo-wide grep at the landing head
is still owed before any deletion (search-index results below are
main-index, recheck at absorb time).

## Staged in this package (preserving repo paths)

1. Core-only ports (canonical owners):
   `fm/lean/Aleph/Sciences/Relativity/{CosmologicalCouplingReplay,FieldEquationConstraintReplay,LossLedgerAssociativity,GravityProxyVsReggeSum}.lean`
2. Aggregate wiring: `fm/lean/Aleph/Sciences.lean` (+4 import lines,
   header 58→62; diff verified line-exact).
3. Bridge-external: `fm/lean/Aleph/AlephExternal/Gauge{BlackHoleRegularityObstructions,ConnectionMetricChoices,CosmologyWorldlineObstructions,GravityMeasurementObstructions,GroupGravityChecks}.lean`
   (verbatim + banner; GaugeBlackHole bare imports qualified).
4. Importer rewires (existing 7 annex shims' consumers, 1 line each,
   diff-verified): see table below.
5. `fm/lean/lakefile.toml`: removes exactly the two Relativity shim libs
   `AlephReggeSource` (roots BoxReggeAction/BoxSubdivision/HappyMincut)
   and `SciencesRelativityShims` (roots FiniteQFTAndGravity/PatchInterval/
   ReggeWdwCore/VarietyGraphLean). No other target touched.
6. `controls/controls.py` exact-rational controls (not a repo path).

## Importer rewires staged (shim consumers → canonical owner)

| consumer | was | now |
|---|---|---|
| fm/lean/Aleph/0.6.2.0.0.ZoneStationarity.lean | `import BoxReggeAction` | `import Aleph.Sciences.Relativity.BoxReggeAction` |
| fm/lean/Math/WitnessedDifference/FiniteGravityObstructions.lean | `import BoxReggeAction` | `import Aleph.Sciences.Relativity.BoxReggeAction` |
| fm/lean/Aleph/1.1.0.0.145.ReggeRenormalizationGate.lean | `import BoxSubdivision` | `import Aleph.Sciences.Relativity.BoxSubdivision` |
| fm/lean/Aleph/1.1.0.0.27.FiniteCorrespondenceGate.lean | `import HappyMincut` | `import Aleph.Sciences.Relativity.HappyMincut` |
| fm/lean/Derivations/BlackHoles/HappyThreeReadings.lean | `import HappyMincut` | `import Aleph.Sciences.Relativity.HappyMincut` |
| fm/lean/Sciences/Physics/Quantum/FermionSign/FermionSignAll.lean | `import ReggeWdwCore` | `import Aleph.Sciences.Relativity.ReggeWdwCore` |
| (ported) GravityProxyVsReggeSum | `import FiniteQFTAndGravity` | `import Aleph.Sciences.Relativity.FiniteQFTAndGravity` |

No consumers found for `import PatchInterval` (only a receipt .md) or
`import VarietyGraphLean` (0 hits). No importers of any of the 9 residue
modules found (`import <Name>` = 0 hits each), so the 4 ports and 5
external files need no consumer rewires.

## Deletions owed (Jeremy's call; connector cannot delete)

Sciences originals, once staged files land:
- 7 existing shims: `fm/lean/Sciences/Physics/Relativity/{BoxReggeAction,BoxSubdivision,FiniteQFTAndGravity,HappyMincut,PatchInterval,ReggeWdwCore,VarietyGraphLean}.lean`
- 4 ported originals: `{CosmologicalCouplingReplay,FieldEquationConstraintReplay,LossLedgerAssociativity,GravityProxyVsReggeSum}.lean` (same dir)
- 5 bridge-external originals: `Gauge{BlackHoleRegularityObstructions,ConnectionMetricChoices,CosmologyWorldlineObstructions,GravityMeasurementObstructions,GroupGravityChecks}.lean` (same dir)
That empties `fm/lean/Sciences/Physics/Relativity/` (16/16 accounted).
- Annex shell candidate: `fm/lean/Aleph/Sciences/Relativity/PatchInterval.lean`
  (9 lines, 0 decls, imports HappyMincut, two `#eval`s) — retirement
  candidate already flagged; if deleted, also drop its aggregate import.
- Atlas byte-identical duplicates of the 9 residue files under
  `atlas/papers/006_quantum_mechanics_and_gravity/010_theory_of_finite_quantum_mechanics/lean4/`
  — rewire-or-retain is Jeremy's call, not staged.
- Stale bare roots in lakefile (not staged, exact lines at pin):
  `SpineReplays` roots `"HappyMincut"` (line 94), `"PatchInterval"`
  (line 96); SpineReferenceModules-area roots `"BoxReggeAction"` (175),
  `"BoxSubdivision"` (176), `"FiniteQFTAndGravity"` (284) — srcDir "."
  roots expecting nonexistent `fm/lean/<Name>.lean`; removing them is
  part of shim deletion, verify against full lakefile at landing head.

## Build fence for the 5 AlephExternal files + rooting proposal

fm/lean cannot build them: lakefile has zero `require` (no Mathlib),
toolchain v4.33.0, and AlephExternal is unrooted there (15 existing
AlephExternal files already import Mathlib unrooted — same fence).
Adding `require mathlib` to fm/lean would break the Aleph core-only
boundary; do not.

Additive proposal (not staged into the bridge package): in
`fm/lean/Math/AlephMathlibBridge/lakefile.lean` (mathlib4 @ d13f23b7,
toolchain v4.34.1) add

```lean
lean_lib RelativityExternal where
  srcDir := "../.."
  roots := #[
    `Aleph.AlephExternal.GaugeBlackHoleRegularityObstructions,
    `Aleph.AlephExternal.GaugeConnectionMetricChoices,
    `Aleph.AlephExternal.GaugeCosmologyWorldlineObstructions,
    `Aleph.AlephExternal.GaugeGravityMeasurementObstructions,
    `Aleph.AlephExternal.GaugeGroupGravityChecks
  ]
```

`srcDir := "../.."` is fm/lean, so `Math.Probability.EntropyDichotomy`
and `Math.QuantumInfo.NoSignalling` also resolve. Unverified: whether
the 5 files compile against mathlib @ d13f23b7 / Lean v4.34.1 (they were
written against an unknown Mathlib rev; `import Mathlib` whole-library
in GaugeBlackHole is the likeliest drift site), and whether
EntropyDichotomy's own Mathlib imports resolve at that rev. First build
there is the check; statement fixes, if any, are a follow-up slice.

## Owed / fences

- Full declaration-level duplicate census vs the whole Aleph aggregate
  closure (only annex + sampled namesakes done here).
- Exact-tree aggregate build (`lake build Aleph`) not run: no checkout;
  joint co-import of annex-7 + ported-4 assembled closure is the local
  substitute (README receipts).
- Consumer search is search-index based; repo-wide grep at landing head
  owed before shim/original deletion.
- Intra-residue duplicate defs (symTensorComponents/symmetricTensorComponents,
  standardSimplexCount/simplexFaceCount, private chooseCore ×2,
  sq helpers ×3) preserved; consolidation separate slice.
