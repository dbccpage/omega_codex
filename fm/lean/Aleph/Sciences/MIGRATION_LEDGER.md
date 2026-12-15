# Sciences migration ledger (Slice D)

- Pin `5eb6fab6adefea30ec142e2a336baf157911a226`; companion `CROSSWALK.md`
  (method, relationship vs verification status, bridge/fence counts).
- `AuthorityEffect: None`. **Nothing here authorises a move or deletion.**
  Deletion/retirement is Jeremy's call, per subdir and per file.
- **Repo-wide reference grep is owed before any move/delete**: Sciences
  modules are imported by bare name (`import FiniteQM`,
  `import Majorana.GinAndKitaev`), 18 root modules are lake roots in
  `fm/lean/lakefile.toml`, other libs root outside `fm/lean`, and
  77 unresolved bare modules imported *by* Sciences may live in
  `Math`/Derivations/atlas. Grep by bare module name, by namespace, and
  by declaration name, repo-wide, at the then-current head — this ledger
  did not do it (no checkout; connector listings only in prior slices).
- No build, no axiom audit (`#print axioms` not run; token census only:
  0 `sorry`/`axiom`/`native_decide`/`Float` in stripped code).

Vocabulary: **preserved** = keep as Sciences owner, unchanged home;
**replaced** = superseded by a named owner (only where equivalence is
shown — currently *none* cross-tree); **retired** = candidate for
Jeremy-approved removal; **residue** = no Aleph owner, Sciences remains
owner, possibly bridge-external/fenced per CROSSWALK §7.

## Per-subdir ledger

### Quantum — 90 direct (+README)
- Preserved/residue: Born/Gleason cluster (17), FiniteQM/ComponentQuantum/
  RationalQubitCarrier carriers, NoSignallingCore/CHSH/Contextuality,
  DerivationDagQMClosure + HilbertWalk threads, dynamics/continuum,
  entropy/causal/tensor/U1, World*/Prompt* fences, TFQ-ledger files.
- Extension (keep downstream of Aleph): `WeightedFlipChannel`
  (→`1.2.0.0.6.BinaryChannel`, statement-compared),
  `QuantumReadouts` (thin replay), `WilsonSpeciesCount` (explicit
  non-equivalence fence vs `1.0.0.0.18` — preserve the fence, do not
  "simplify" the import away).
- Replaced: none. `RefinementSubsystemTower` is **not** replaced by
  `0.0.0.0.4.Refinement` (namesake, divisibility only).
- Retired candidates (Jeremy's): none asserted. Intra-Sciences carrier
  dedupe first (GaussRat ×6, GaussInt ×5, Mat2 ×14 — CROSSWALK §6);
  that is a Sciences-internal consolidation, not an Aleph migration.
- Mathlib: 28 direct (21 tactic-only fence, 7 substantive bridge).
  133 unresolved-import lines — transitive fence owed.

### FermionSign — 19
- Preserved/residue: determinant-reality cluster, anomaly/braiding,
  Meron/Kitaev/Laughlin/MajoranaCliffordParity.
- Extension-candidate: `FermionSignCore` re-base onto
  `0.0.0.0.1.Relation` *iff* Aleph-body comparison shows `Setting`
  ≡ Aleph relation carrier; until then preserved as-is.
- Replaced/retired: none. `FermionSignAll` aggregator preserved
  (its 14 unresolved imports are a fence, not a deletion reason).
- Mathlib: 10 direct (1 tactic fence, 8 bridge, 1 shim-fence).

### Gauge — 25
- Preserved/residue, mostly **bridge-external**: spectral, anomaly,
  dark-sector/flavor/neutrino obstruction checks, foundation/action/
  prequantization/Bayes checks. Pattern matches existing
  `GaugeClassificationMathlib` outside Aleph — do not pull into Aleph.
- Namesake fences preserved: `GaugeChargePhaseDescent`,
  `GaugeTorsorOriginObstruction`, `GaugePhaseInformationLoss`,
  `GaugeDeterminantInformationLoss`, `GaugeAuthorForcingCore`
  (core-only; holonomy namesake), `RaveraDfmFiniteToContinuum`
  (core-only).
- Replaced by gauge pair (`0.4.1.11.3/11.4`, `0.4.1.3.0/6.0`): **none** —
  no statement equivalence shown.
- Mathlib: 23 direct (16 bridge, 7 full/shim fence-unresolved,
  0 tactic-only). Shim owner (`Mathlib.Basic.*`) must be found before
  classifying those 7.

### JordanQubit — 7
- Preserved/residue: whole subdir (Bloch-ball/Jordan catalogue).
  `QubitModel` transitively Mathlib-typed via `CatalogueGeometry`
  despite no direct Mathlib import — fence accordingly.
- Replaced/retired: none. Aleph `0.5.0.0.0.QubitReadout` does not
  replace it.
- Mathlib: 3 direct, all substantive bridge; 4 no-direct (transitive
  check owed).

### Majorana — 9
- Preserved/residue: whole subdir; most portable (7 no-direct,
  2 tactic-only fence, 0 bridge). Lake roots already exist
  (`MajoranaQuantum`, 7 roots).
- Extension-candidate: `ReadoutObstructions`/`ReadoutControls` vs
  `0.4.1.13.10.CochainBoundary` + `0.2.3.1.2.ObservationalAdequacy`
  — compare Aleph bodies before claiming.
- Replaced/retired: none.

### Relativity — 16
- Preserved/residue: Regge core (`BoxReggeAction`, `BoxSubdivision`,
  `ReggeWdwCore`, `GravityProxyVsReggeSum`, `HappyMincut`),
  `FiniteQFTAndGravity`, replay/ledger files, `VarietyGraphLean`.
- Bridge-external: 5 gauge-gravity files (substantive Mathlib),
  1 full-`Mathlib` fence (`GaugeBlackHoleRegularityObstructions`),
  3 tactic-only fence.
- Retired candidate (Jeremy's, only one in tree): `PatchInterval.lean`
  — 5 lines, 0 declarations, imports `HappyMincut`. Even this needs the
  repo-wide grep (something may import `PatchInterval`).
- Replaced: none (`1.1.0.0.145.ReggeRenormalizationGate` is a gate,
  not the Regge owner).

## Totals

| Disposition | Count |
|---|---:|
| Preserved / residue (Sciences remains owner) | 165 of 166 files |
| Extension downstream of Aleph (proven) | 1 (`WeightedFlipChannel`) + 1 thin replay + 1 fence + 1 aggregator |
| Replaced by Aleph owner (equivalence shown) | **0** |
| Retired candidates | 1 empty shell (`PatchInterval`), Jeremy's call |
| Bridge-external (substantive Mathlib) | 39 |
| Fence (27 tactic-only + 9 full/shim-unresolved) | 36 |
| No direct Mathlib (transitive check owed on unresolved imports) | 91 |

## Owed before any migration step

1. Repo-wide reference grep (bare module, namespace, declaration) at
   current head; re-pin — main moves (pin commit itself was a
   sheaf/Born/causal crosswalk refuting bridges).
2. Aleph-body statement comparison for the 5 extension-candidates
   (FermionSignCore, Majorana readout, NoSignallingCore, BoxReggeAction,
   AmplitudeBridge holonomy) — currently Sciences-side only.
3. Resolve `Mathlib.Basic.*` shim owner + 77 unresolved bare modules;
   only then certify a Mathlib-free subset.
4. Build/axiom audit in a real checkout (Lean 4.33.0; Gleason continuum
   pair reportedly 4.35.0+Mathlib elsewhere — separate package).
5. Intra-Sciences carrier dedupe decision (GaussRat/GaussInt/Mat2/QPhi)
   before any cross-tree move, or duplicates migrate with the files.
## Update 2026-12-15 — single-owner migration (PR #1428 review)

The 58 Mathlib-free closure modules are now **replaced** in Sciences by
compatibility shims; canonical owner is `Aleph.Sciences.*`
(`SINGLE_OWNER_MIGRATION.md` per-module table). This supersedes the
"nothing authorises a move" stance above for exactly those 58 files,
under Jeremy's forwarded review requirement; no file deleted. The
repo-wide bare-name grep owed above was performed via `search_code`
(162 queries, main): consumers enumerated in the migration ledger, all
preserved by shims. All other ledger rows (bridge-external, fenced,
residue) unchanged; deletion/retirement remains Jeremy's call.
