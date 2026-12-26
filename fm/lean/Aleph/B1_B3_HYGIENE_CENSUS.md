# Track 2 Slice B1 + B3 hygiene census (2026-12-24)

AuthorityEffect: None. Census pinned at
`e1e9f8199980cc57e7a88d36ba918d95305be893` (main after #1621 merged;
zero open PRs at 23:47–23:51 ET checks), then reconciled onto
`3d93b2fa0f6f60763463f2448127ca1f35f04017` after PR #1623
"Alephir and oe" (214 files) merged. Reconciliation re-verified every
premise below against the landed tree; B3 counts are census-pin
counts, and #1623's file list touches none of the B3 files
(ActivationReal, LpWeakDuality_legacy, either AxiomAudit, any
Derivation.* importer), so they stand unchanged on the new base.

Post-#1623 reality, verified live at `3d93b2fa`:

- `fm/lean/AlephIR/` exists: `DemandCheck`, `ExportIR`,
  `FiniteLiftObstruction`, `MarkedPartition`, `ReconstructIR` are
  roots of a new `AlephIR` lakefile library (+ `aleph-demand-check`
  exe on DemandCheck; not in `defaultTargets`); `Pilot/`,
  `Fixtures/`, `DeclarationTools/` are present but are **not**
  lakefile roots. #1623 did not touch `fm/lean/Aleph.lean`, did not
  create `Aleph/0.8.1.0.9.MarkedPartition.lean` or this census, and
  its only Aleph-side edits were one header line in
  `Aleph/Discovery/FiniteLiftObstruction.lean` (source path updated
  to the AlephIR copy), one line in `Aleph/IDEA_DEDUPLICATION.md`,
  the lakefile AlephIR target, and one path in
  `verification/check_lean_statements.py` (Pilot/Bridge). No
  conflict with this slice; the Aleph.lean registration line applies
  to the new main unchanged (blob-verified: main `Aleph.lean`
  `467de6db…` differs from this branch's only by that line).
- cp3 source deletion is **already done by #1623**: 
  `omega_engine_one_aleph_ir/distinctions/cp3/MarkedPartition.lean`
  was renamed to `fm/lean/AlephIR/MarkedPartition.lean` (likewise
  `omega_engine_one_aleph_ir/lean/FiniteLiftObstruction.lean` →
  `fm/lean/AlephIR/FiniteLiftObstruction.lean`, and the old
  `omega_engine_one_aleph_ir/lean/` lakefile/manifest/toolchain were
  removed). Both AlephIR copies carry CRLF line endings; normalized
  diffs show content identical to their pre-#1623 sources modulo
  line endings (MarkedPartition blob `a7adaca7…` vs cp3
  `a2a443a9…`; FiniteLiftObstruction blob `d29296fb…` vs old IR
  `7e5bf3b8…`). Declaration-level identity with the copies below is
  therefore unchanged.
- `aleph_ir_full_rust_and_aleph_compression_plan.md` did **not**
  land in #1623 (absent from its 214-file list; repo search 0 hits
  at `3d93b2fa`). It remains supplied-in-chat only (plan text, no new
  content per Jeremy); nothing here depends on it.
- DeclarationTools fence — **VERIFIED fenced** at `3d93b2fa`:
  `fm/lean/AlephIR/DeclarationTools/` has its own `lakefile.toml`
  (requires `leanGraph`, `mathlib`, `Cli` at pinned revs; lib
  `AlephAuditProbes`, roots GraphAuditProbe + DuplicateAuditProbe),
  its own `lake-manifest.json` (packages non-empty: Cli, mathlib,
  leanGraph + transitives) and `lean-toolchain` v4.35.0. The probes
  import `Mathlib.Tactic.DuplicateDecls` / `LeanGraph.*`. The parent
  `fm/lean/lakefile.toml` has zero `[[require]]` and
  `fm/lean/lake-manifest.json` still has `"packages": []`; the
  `AlephIR` library roots import only Lean core (`Lean`,
  `Lean.Data.Json`) or nothing (MarkedPartition,
  FiniteLiftObstruction). DeclarationTools is not a root, target, or
  import of any AlephIR/Aleph module (search `AlephIR.DeclarationTools`
  0 hits), so no Mathlib/LeanGraph edge enters the zero-Mathlib
  AlephIR or Aleph closure. Caveat: the nested package sits inside
  the parent `srcDir = "."` tree; the fence is the explicit root
  list, so adding a glob root or a DeclarationTools import would
  break it — do not.
- Gemini's supplied verification (lake build AlephIR 9/9, DAG 925
  files, cargo 33/33, Python batches) remains **supplied, not
  recomputed** here.

Method: GitHub connector reads/search at the pinned base (search-index
census; fragments can truncate, so import counts are lower bounds
unless stated exact), plus local Lean elaboration of fetched files
(assembled closure, labelled as such — not an exact-tree lake build).
No local checkout build was run.

## B1a. MarkedPartition absorption — EXECUTED (duplicate-owner fence)

Source at census pin: `omega_engine_one_aleph_ir/distinctions/cp3/MarkedPartition.lean`
— 552 lines, 6 defs, 20 theorems, zero imports, zero sorry. At
`3d93b2fa` the same content (CRLF only) is
`fm/lean/AlephIR/MarkedPartition.lean`, a root of the `AlephIR`
library; normalized diff vs the absorbed 0.8.1.0.9 copy is header +
`#print axioms` census only, declarations verbatim.
Recomputed: standalone `lean` v4.35.0 (pinned toolchain
`leanprover/lean4:v4.35.0`) exit 0; `#print axioms` for all 20
theorems exactly once: every theorem ⊆ {propext, Quot.sound}
(4 propext-only), zero Classical.choice. Supplied claim verified.

Duplicate census vs Aleph owners (statement level):

- Nearest owner `Aleph.«0.8.1.0.8.PartitionAppendObstruction»`
  (namespace `Aleph.FiniteReport.IR`; source header's
  "Discovery/PartitionAppendObstruction.lean" address is stale):
  last-literal partition word, recovery from append observations for
  **all** literals, unmarked obstruction. No probe subset `P`, no
  marked report, no `~_P` characterization. Declaration names
  disjoint from MarkedPartition's 26.
- Distinctive-name search in `fm/lean/Aleph` at pin:
  `marked_eq_iff_all_futures`, `universal_coarsest`,
  `injective_of_at_most_one_unprobed`, `firstLabels`, `firstIdx`,
  `marked_refines_k`, `fresh_unprobed_failure` — 0 files each.
  `KEq` hits 3 files (WolandSwarm, EngineObstructionGate,
  FixedInterpreter) — namesake token, not this definition (no
  `MarkedPartition` namespace or statement match).
- `fm/lean/Math/.../MarkedPartitionNumerator.lean` is a different
  object (measure-theoretic numerator), not an owner.

Verdict: no owner covers it. Absorbed as
`fm/lean/Aleph/0.8.1.0.9.MarkedPartition.lean` — next leaf in the
0.8.1.0 finite-report sequence (0.0 FiniteReportIR … 0.8
PartitionAppendObstruction), per the numeric-address convention in
`_aleph_tree.json`. Namespace `MarkedPartition`, statements and proofs
verbatim; only header + axiom census (7 → 20) differ. Registered in
aggregate `fm/lean/Aleph.lean` immediately after the 0.8.1.0.8 import
(sole Aleph.lean change in this slice).

Joint co-import (assembled closure, 19 modules fetched at pin,
topological `lean --root` compile, each exit 0): co-import of
0.8.1.0.8 + 0.8.1.0.9 + `Aleph.Discovery.FiniteLiftObstruction`
exit 0. Aggregate `Aleph.lean` itself (489 imports) was **not**
compiled — NOT_RUN.

Importer census of the source copy (repo-wide search, re-run at
`3d93b2fa`): zero Lean importers (`import MarkedPartition` and
`import AlephIR.MarkedPartition` both 0 hits); its only build entry
is the `AlephIR` lakefile root. References are docs invoking it as a
standalone file. No rewire needed; no shim created.

Deletion ledger — **EXECUTED (2026-12-25, consolidation branch)**:
`fm/lean/AlephIR/MarkedPartition.lean` and its `AlephIR` lakefile root line
have been deleted. Canonical owner: `Aleph.«0.8.1.0.9.MarkedPartition»`.
Co-import is now unobstructed.

## B1b. FiniteLiftObstruction duplicate — verdict EXECUTED, deletion FENCED

Copies: `fm/lean/Aleph/Discovery/FiniteLiftObstruction.lean`
(55 lines; #1623 updated its header source path to the AlephIR copy,
declarations untouched) and, at `3d93b2fa`,
`fm/lean/AlephIR/FiniteLiftObstruction.lean` (51 lines, CRLF;
content identical modulo line endings to the pre-#1623
`omega_engine_one_aleph_ir/lean/` copy, normalized-diff verified). Declaration-by-declaration: **identical** bodies — same
4 defs (`localLift`, `edgeOf`, `residual`, `reproduces`) and same
5 theorems with same statements/proofs/`#print axioms`. Differences
are header text and namespace: the fm/lean copy is
`Aleph.Discovery.FiniteLiftObstruction` and calls itself canonical;
the IR copy is root-namespace and calls itself "compatibility copy
pending import migration" naming the fm/lean copy canonical.

Importer census (re-run at `3d93b2fa`): zero Lean importers of
either copy (`import AlephIR.FiniteLiftObstruction` 0 hits;
`Discovery.FiniteLiftObstruction` only the files' own headers and
the IDEA_DEDUPLICATION row #1623 updated). The AlephIR copy's only
build entry is its `AlephIR` lakefile root. Remaining references are docs/ledger
and a Python test of the Python bridge, not the Lean module.

Verdict: canonical owner is `fm/lean/Aleph/Discovery/FiniteLiftObstruction.lean`
(dependency direction: Aleph-side, namespaced, self-declared canonical
in both headers). It compiled exit 0 in the assembled closure above;
`circulation_has_no_global_potential` axioms [propext, Quot.sound].
No third copy added; nothing to rewire. Deletion ledger — **EXECUTED (2026-12-25, consolidation branch)**:
`fm/lean/AlephIR/FiniteLiftObstruction.lean` and its `AlephIR` lakefile root
line have been deleted. Canonical owner:
`fm/lean/Aleph/Discovery/FiniteLiftObstruction.lean`
(`Aleph.Discovery.FiniteLiftObstruction`).

## B3a. Mathlib in active Aleph — census EXECUTED, resolution FENCED

Search `"import Mathlib" path:fm/lean/Aleph` at pin: 101 files, of
which 93 under `Aleph/AlephExternal/` (another worker's territory,
untouched) and 6 non-import mentions (README/CROSSWALK/RECOMPOSE/
SCIENCES_INVENTORY docs; comment mentions in 1.1.0.0.76/77). Exactly
**2 active-Aleph .lean files import Mathlib**, confirming the
supplied claim:

1. `Aleph/0.6.3.0.3.ActivationReal.lean` — 5 Mathlib imports
   (Deriv.MeanValue, SpecialFunctions.Sqrt, Linarith, FieldSimp, Ring)
   + `Aleph.«0.6.3.0.2.SingleCrossing»`; namespace
   `ExternalHosts.ActivationReal`; header says external real host for
   OWE-204, Mathlib v4.33.0. No Lean importer found (references:
   README, _aleph_tree, dag docs/json). Not in Aleph.lean aggregate
   or lakefile roots.
2. `Aleph/1.2.0.0.62.LpWeakDuality_legacy.lean` — 2 Mathlib imports
   (Algebra.Order.Field.Basic, Data.Matrix.Mul); header states it
   does not elaborate on the no-Mathlib package and declarations were
   not typechecked; duplicate of `atlas/ANA-300-TFQM/lean4/LpWeakDuality.lean`
   (same original sha256 in both headers). No Lean importer found.
   Not in aggregate or lakefile roots.

Both violate the boundary `Aleph/check_import_boundary.py` encodes
(seeds = Aleph minus AlephExternal; Mathlib forbidden) — that checker
was read, not run (needs full tracked tree; NOT_RUN). Resolution is
not bounded inside this slice: ActivationReal needs a Mathlib host
home (AlephExternal or External) or retirement — Jeremy's call;
LpWeakDuality_legacy is a legacy duplicate whose Aleph copy carries
no checked evidence. Exact obstruction: any in-place fix would
require importing Mathlib into Aleph (forbidden) or deleting/moving
Jeremy's files (his call). FENCED with this ledger. Aleph stays
Mathlib-independent in everything this slice adds (zero imports).

## B3b. AxiomAudit stem fork — namesake only, no action

- `fm/lean/Aleph/AxiomAudit.lean` (108 lines): imports `Aleph.IRSource`
  + `Lean`; 75 `#print axioms` over Foundation/Exhaustion/Comparison/
  IR/Counterexamples/TwoShipMemory plus a `run_cmd` environment sweep
  allowing {propext, Classical.choice, Quot.sound}. Importer:
  `Aleph/OnePhysics.lean`. Not in aggregate/lakefile roots.
- `fm/lean/Aleph/Woland/Operads/AxiomAudit.lean` (180 lines): imports
  the five Operads modules; 148 `#print axioms`, namespace
  `Aleph.Woland.Operads.AxiomAudit`, claims zero Classical.choice.
  Importer: `Aleph/Woland/Operads.lean`.
- Further namesakes outside Aleph: `Math/ProjectionObstruction/HigherCell/AxiomAudit.lean`,
  CAQD AxiomAudit. Disjoint scopes, distinct module paths, no
  declaration collision. Neither file was compiled here (NOT_RUN;
  the Aleph one needs IRSource closure + Lean meta import).
  Verdict: stem fork is benign; rename would be churn. No mass rename.

## B3c. Derivation.* imports — recount EXECUTED, resolution FENCED

Search `"import Derivation" path:fm/lean` at pin: 30 files, 29 with
Derivation imports (16 Aleph root, 5 AlephExternal, 8
Derivations/Reasoning; 1 Sciences receipt doc). Distinct modules
from search fragments: **42 `Derivation.*`** plus bare `Derivation`.
The supplied "51" is not reproduced as a distinct-module count; it is
consistent with an import-line count, which search fragments
undercount — exact line count NOT established.

Classification by stem against the Aleph root listing (835 .lean at
pin): 41/42 have a numbered Aleph stem owner (e.g.
`Derivation.Erasure` → `0.4.4.0.42.Erasure`,
`Derivation.IsoCanon` → `0.4.4.0.68.IsoCanon`; `Derivation.Basic`
ambiguous between `0.4.4.0.5.Basic`, which itself imports
`0.0.2.3.3.DerivationBasic`, and DerivationBasic). Only
`Derivation.MinimalityF` has no Aleph stem (genuinely missing; its
source is `Imported.GenesisDerivation.Derivation.MinimalityF` per
`0.4.4.0.28.Derivation.lean` header).

Stem-resolvable ≠ importable: the importers are parked pfp modules
whose headers state the obstruction exactly — the pfp `Derivation`
modules declare the same `Derivation` namespace names as
`Aleph.«0.0.2.3.3.DerivationBasic»`, so the joint environment does not
support the load (see `0.4.4.0.34.IsoBridge.lean` header and
Aleph.lean tail note). Rewiring 16 Aleph-root importers to numbered
stems requires namespace-collision resolution across the Derivation
family — not bounded in this slice. FENCED; no import lines changed.

## B3d. Repeated theorem names — top families sampled, full recount FENCED

Supplied 93 not recomputed: a declaration-level recount needs all
835 Aleph-root .lean files (12.4 MB) elaborated or parsed; connector
search cannot enumerate leaf names, and no exact-tree checkout build
was run. Search-index family probes (files containing the pattern,
lower bounds): `theorem mem_` 90 files, `theorem length_` 40 files,
`theorem eq_self` 0. Repeated leaf names across distinct namespaces
are not collisions unless co-imported under one namespace (the
Derivation family in B3c is the live example). No mass rename;
full recount owed to a checkout-based census. FENCED.

## Gates run / not run

- `lean` v4.35.0 standalone on absorbed MarkedPartition: exit 0,
  20/20 axiom lines ⊆ {propext, Quot.sound}. EXECUTED.
- Assembled-closure co-import (19 modules, fetched at pin,
  topological compile): all exit 0, co-import exit 0. EXECUTED,
  labelled assembled closure, not exact tree.
- Reconciliation gates at `3d93b2fa` (regenerated): standalone
  `lean` v4.35.0 on the reconciled 0.8.1.0.9 file exit 0, 20/20
  axiom lines ⊆ {propext, Quot.sound}; standalone compile of the
  AlephIR source copy (CRLF as landed) exit 0. See PR body for the
  exact receipt.
- `fm/lean/lake-manifest.json` at `3d93b2fa`: `"packages": []`.
  Verified by read (blob `9610baea…`).
- `fm/lean/lean-toolchain` at `3d93b2fa`: `leanprover/lean4:v4.35.0`.
  Verified. DeclarationTools toolchain is the same pin; its manifest
  packages are non-empty and fenced (above).
- lake build (any target): NOT_RUN (no exact-tree checkout).
- `fm/lean/verification/check_lean_statements.py`: read, NOT_RUN
  (needs repo tree + Education/build_aleph_dag; Gemini's supplied
  LEAN_STATEMENTS_PASS is supplied, not recomputed). Note: supplied
  relocation updates its bindings — recheck after that PR lands.
- `Aleph/check_import_boundary.py`: read, NOT_RUN (needs git ls-files
  over full tree).
- Aggregate `Aleph.lean` compile: NOT_RUN.
- DeclarationTools fence: VERIFIED at `3d93b2fa` (above). Plan .md:
  not in repo, supplied-in-chat only (above).

---

## Addendum (absorption Phase 1, 2026-12-25)

`fm/lean/Aleph/Discovery/` no longer exists. Its 14 Lean modules were absorbed into numbered Aleph addresses with namespaces preserved (`Aleph.Discovery.*` declaration names unchanged): the gauge/claim modules at `0.4.1.14.0`–`0.4.1.14.12`, and the canonical `FiniteLiftObstruction` — whose verdict above named `fm/lean/Aleph/Discovery/FiniteLiftObstruction.lean` — is now at `fm/lean/Aleph/0.8.1.0.10.FiniteLiftObstruction.lean`, registered in `Aleph.lean` after `0.8.1.0.9.MarkedPartition`. The 22 non-Lean audit artifacts moved to `fm/lean/verification/projection_obstruction/`. Historical path mentions above are left as written; this addendum is the current-state pointer.
