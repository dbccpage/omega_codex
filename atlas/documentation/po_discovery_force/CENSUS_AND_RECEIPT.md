# Census and receipt — ProjectionObstruction force-move, tranche 1

Commission: force `ProjectionObstruction` from `fm/lean/Math` into
`fm/lean/Aleph/Discovery/ProjectionObstruction`, eliminate Mathlib and
Classical.choice. Canonical manuscript
`atlas/ANA-008-PROJ-OBS/000_projection_obstruction` unmodified (F5).

- Base main: `2344d7fe4f1911c9adecae4f20748e7c2af71047` (re-pinned live at start of pass)
- Toolchain: Lean v4.35.0 (`~/.elan/toolchains/leanprover--lean4---v4.35.0/bin/lean`)
- Stage: `~/workspace/po_discovery_force/stage/` — coordinator did not push.

## Census (at base)

- `fm/lean/Math/ProjectionObstruction/**` + root `ProjectionObstruction.lean`:
  **55 files** (53 `.lean`, 2 `.md`), **1,189 declarations** (line-regex census:
  theorem/lemma/def/structure/inductive/abbrev/instance/class).
- Direct Mathlib imports: **7 files** (102 declarations). Transitive Mathlib
  taint within the PO import graph: exactly those 7 — no other PO file imports
  them. See OPEN_FENCES F1.
- `sorry` / `admit` / `axiom` in the 53 Lean files: **0 / 0 / 0**.
- Literal `Classical` tokens: only in comments/docstrings in the clean set,
  plus one real use inside F1's `DirectedCoordinateAdditivity.lean:219`.
- Pre-existing landing: `fm/lean/Aleph/Discovery/ProjectionObstruction/`
  already exists (PR #1531 absorb receipts) but contains only audit documents
  and one unrelated file (`AbsorbResidue.lean`) — **no filename collides** with
  any incoming file. Single-owner merge = incoming files join that directory;
  no Discovery file is overwritten or deleted.
- Module names are preserved exactly (`ProjectionObstruction.*`): the move is
  a lakefile `srcDir` re-point, not a rename. External importers
  (`fm/lean/Aleph/0.4.4.0.84.PDBridge.lean`,
  `lean/OAI/Analysis/IrrationalRotation/Product/ProductRealizationAssembly.lean`)
  need no edits.

## What landed in the stage

**47 files moved** (45 `.lean` + `ClaimCoverage.md` + `CAQD/README.md`) to
`fm/lean/Aleph/Discovery/ProjectionObstruction/…` with identical relative
structure; root umbrella to `fm/lean/Aleph/Discovery/ProjectionObstruction.lean`.
45 files are byte-identical to base. Two files differ by exactly one line:

- `DualWitness/CombinatorialCertificates.lean`, `DualWitness/LinearCertificates.lean`:
  line 1 `import WitnessedDifference.EmpiricalRepair` →
  `import Aleph.«1.2.0.0.20.EmpiricalRepair»`. The old module has **no file
  anywhere at base** (the Math lakefile resolves it from a repo-root `lean4/`
  tree that does not exist); the Aleph file is the absorbed canonical owner of
  namespace `WitnessedDifference.EmpiricalRepair` (same `sum` API the files
  use). This is a rewire to the canonical owner, not a shim.

**Lakefile edits (staged):**
- `fm/lean/lakefile.toml`: `srcDir = "Math"` → `"Aleph/Discovery"` in exactly
  three libs — `ProjectionObstructionInit`, `AlephProjectionBridge`,
  `AlephDualWitnessSources`. TOML re-parsed OK, 54 libs.
- `fm/lean/Math/lakefile.lean`: `lean_lib projection_obstruction` glob removed
  (replaced by an explanatory comment); the Math package no longer claims the
  moved modules.

**Deletions:** 47 old paths, in `DELETION_LEDGER.md` with base blob SHAs,
abort-if-differ. The PR must not merge until they are applied, or
ProjectionObstruction gets two homes.

## Verification (staged tree)

- Assembled closure of **70 modules** (45 moved PO + 23 Aleph dependencies +
  `WitnessedDifference.ChordSquareRepairPrice`,
  `WitnessedDifference.NaturalSectionHolonomy`) compiled with `lean -o`,
  Lean 4.35.0: **70/70 exit 0**. This is an assembled closure, **not** an
  exact-tree `lake build` (F4).
- Axiom audit (`#print axioms`, all declarations extracted from the 45 moved
  files): **1,076 declarations audited** —
  640 `[]`, 191 `[propext]`, 7 `[Quot.sound]`, 229 `[propext, Quot.sound]`,
  9 `[propext, Classical.choice, Quot.sound]`, **`sorryAx` 0**.
  (Line-regex census counts 1,087 declaration headers in the moved files; the
  audit extractor resolved 1,076 fully-qualified names — the 11-name gap is
  extractor scope: attribute-prefixed and structure-projection headers.
  The 9 choice-carrying declarations are fenced individually in F3.)
- Mathlib in the moved set: **0 imports, direct or transitive** (import graph
  computed over all 53 files before the move).

## Residuals

OPEN_FENCES.md: F1 seven Mathlib files stay in Math (102 declarations);
F2 PaperCore stays (dangling deposit imports, sources absent at base);
F3 nine choice-carrying theorems fenced per-theorem; F4 exact-tree lake build
owed. Tranche 2 = F1 ports (per-file, analytic content) and F3 constructive
repairs, each its own bounded pass.
