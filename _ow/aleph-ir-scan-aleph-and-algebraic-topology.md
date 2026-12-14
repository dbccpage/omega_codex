# Aleph IR inventory: Aleph and AlgebraicTopology

AuthorityEffect: None. No existing Lean file was edited.
No Lake build was started. No `.olean` was produced.

Worktree `1cf5bafb2f8f5910885ec362880c7edfb8edf11e`.
`fm/aleph_ir` and `fm/lean/Math/AlgebraicTopology` match
`origin/main` `7842090812c48efee0efc696d771aa87bd70e5de`.
Pinned toolchain on every row: `leanprover/lean4:v4.33.0`,
from `fm/lean/lean-toolchain`.
The checked toolchain field is empty, because Lean was not run.

Tool: `python -m aleph_ir.inventory`.
Package `Aleph` for the first root.
Package `AlgebraicTopology` for the second.
Databases, outside the repo:

- `C:\Users\a343o\AppData\Local\Temp\aleph_ir_aleph_inventory.db`
- `C:\Users\a343o\AppData\Local\Temp\aleph_ir_at_inventory.db`

`ok` means the path ends in `.lean` and the pinned and checked
toolchain fields do not disagree.
Every row has `compile_status = not_attempted` and
`extraction_status = not_attempted`.

## Historical scan boundary

The counts and module spellings below describe the original inventory
implementation at the recorded revision, not a replay of the subsequent
module-identity repair. The repaired scanner preserves quoted dotted
components, accepts an explicit `--module-root`, and excludes non-Lean
files from import resolution. A fresh scan is required before reporting
updated resolution counts. None of these changes constitutes extraction
or Lean verification.

## fm/lean/Aleph

First scan: seen 943, processed 943, skipped 0, missing 0,
deleted 0, stale 0, discovery complete.

| Classification | Count |
| --- | ---: |
| `ok` (`.lean`) | 881 |
| `unsupported` | 62 |

Second scan, same revision and toolchain:
seen 943, processed 0, skipped 943.

Lean bytes: 12,101,206.
Unique canonical module names: 881.
Duplicate canonical names: 0.
Imports per Lean file: min 0, max 188, average 1.63.
Files with no import: 214.
Distinct import-closure digests: 544.
The 214 empty-import files share the empty digest.

The 62 unsupported files are not Lean:
33 `.py`, 20 `.md`, 5 `.tsv`, 3 `.json`, 1 `.txt`.
They include `README.md`, `Education/`, `Discovery/`,
and `Woland/README.md`.

Module names are paths relative to the scan root.
`0.8.1.0.2.LastLiteralReport.lean` is stored as
`0.8.1.0.2.LastLiteralReport`.
The source says `import Aleph.«0.8.1.0.0.FiniteReportIR»`.
On that comparison the scanner matches 84 import edges.
584 Lean files have at least one unmatched import.
1,066 unmatched edges are `Aleph...` names of files in this directory.

Counting both the relative name and `Aleph.` plus that name
matches 1,150 edges.
187 names stay outside the directory.
A path-suffix search under `fm/lean` finds 95 of them in one file each:

- 78 under `Math`
- 6 under `Derivations`
- 5 under `Sciences`
- 3 under `Archive`
- 2 under `ProofChecks`
- 1 under `AnomalonCosmos`

Two names are ambiguous.
Bare `Core` hits many files.
`NoSignallingCore` is both
`Math/QuantumInfo/NoSignallingCore.lean` and
`Sciences/Physics/Quantum/NoSignallingCore.lean`.

Ninety names have no project file:
31 `Mathlib...`, 16 `Init` or `Init...`, 3 `Std` or `Std...`,
34 `Derivation...`, plus `EmbeddedLimits`,
`GenesisAtlas.Ch04_HorizonAndEndogenous`,
`GenesisComputation`,
`Imported.SymmetricGroupPresentations.SnOffImage`,
`SecondRun.Run`, and `wiring`.

Fourteen Aleph files import Mathlib.
All fourteen are under `AlephExternal\`.
There is no `fm/lean/Math/Mathlib` tree.

### Last-literal lane, Aleph only

`fm/aleph_ir/llr/reference_sweep.py` did not call Lean.
Result: pass.
7,381 row lists, 1,765 consistent, 5,616 conflicting,
0 property failures.
The reference word for `[7, 9, 7]` is `([1, 0, 1], [9, 7])`.
All seven candidate certificates differ from that word.

`fm/aleph_ir/llr/import_audit.py` from
`0.8.1.0.4.LastLiteralReportReadout.lean` exited 0.
Closure: 23 files, 0 Mathlib hits, 0 ambiguous imports,
0 missing imports.
Twenty-two files are under `fm/lean/Aleph`.
The other is
`fm/lean/Math/InformationTheory/RelativeCompression.lean`.

## fm/lean/Math/AlgebraicTopology

This directory is local project Lean, 637 files, 6,774,424 bytes.
It is not a vendored Mathlib `AlgebraicTopology` library.
`FiniteCochain.lean` is a three-vertex integer cochain
with `d1 (d0 a) = 0`.

First scan: seen 637, processed 637, `ok` 637, `unsupported` 0,
missing 0, discovery complete.
Second scan: seen 637, processed 0, skipped 637.

Unique canonical module names: 637.
Duplicate canonical names: 0.
Imports per file: min 0, max 15, average 3.19.
Files with no import: 4.

Edges that match a file in this directory, using the relative name
or `AlgebraicTopology.` plus that name: 1,105.
External edges by root:

| Root | Edges |
| --- | ---: |
| Mathlib | 617 |
| AlgebraicGeometry | 115 |
| Analysis | 75 |
| Algebra | 52 |
| Geometry | 32 |
| Topology | 17 |
| CategoryTheory | 6 |
| Init | 4 |
| GroupTheory | 3 |
| LinearAlgebra | 2 |
| MinimaxRecovery | 2 |
| WitnessedDifference | 2 |
| RationalDuality | 1 |

274 of the 637 files import Mathlib.
Those 617 edges name 306 distinct Mathlib modules.
Twenty of those modules are `Mathlib.AlgebraicTopology...`,
across 44 edges.
The most frequent are
`SingularHomology.HomotopyInvariance` (7),
`SingularHomology.Basic` (5),
and `SimplicialSet.TopAdj` (5).
Those modules are not files in this directory.

Zero files here import `Aleph`.

## Cross-check

Shared canonical module names between the two scans: 0.

Aleph edges whose import text points at this tree
or at `Mathlib.AlgebraicTopology`: 3, in 2 files.

- `AlephExternal/1.0.0.0.10.GenesisHottShadow.lean` imports
  `AlgebraicTopology.FiniteCochain` and uses
  `FiniteCochain.d0`, `FiniteCochain.d1`, and
  `FiniteCochain.d1_d0_zero` on the point `⟨0, 1, 2⟩`.
- `AlephExternal/1.0.0.0.11.GenesisHottTruncation.lean` imports
  `Mathlib.AlgebraicTopology.SimplicialSet.Basic` and
  `Mathlib.AlgebraicTopology.SimplicialSet.Nerve`.

No other Aleph file imports `AlgebraicTopology`
or `Mathlib.AlgebraicTopology`.

## Normal forms

`aleph_ir.detect` was not run.
It reads elaborated declaration JSONL from `lean/ExportIR.lean`
over same-version `.olean` files.
Neither tree has those artifacts.
The usual Lake output paths for Aleph are absent.
No candidate pairs, law hits, joined profiles, subterm pairs,
or checked edges were emitted for either corpus.

A normal form in this package is a syntactic lead on elaborated
type and body trees: an exact normalized-tree match, or one of
the eight law patterns, later replayed in Lean.
Inventory file counts and import strings are not that lead.
Nothing in these two scans is a new IR normal form,
and nothing here compresses the Mathlib modules named above
into an Aleph declaration.

What the scans do show: this AlgebraicTopology tree still depends
on Mathlib, including twenty `Mathlib.AlgebraicTopology` modules,
and it does not import Aleph.
The one link the other way is a finite three-vertex cochain used
from `AlephExternal`, plus two Mathlib simplicial-set imports
in another `AlephExternal` file.
