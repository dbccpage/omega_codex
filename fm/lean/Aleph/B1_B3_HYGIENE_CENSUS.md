# Track 2 Slice B1 + B3 hygiene census (2026-12-24)

AuthorityEffect: None. Base pinned at census time:
`e1e9f8199980cc57e7a88d36ba918d95305be893` (main after #1621 merged;
zero open PRs at 23:47–23:51 ET checks).

Premise corrections, verified live:

- `fm/lean/AlephIR/` did **not** exist on the pinned main. Jeremy
  (23:51 ET) reports Gemini executed the AlephIR relocation locally and
  a PR "should be up and merged here in a minute"; it had not landed at
  the last check before this census was written. This slice does not
  redo or compete with that relocation: it touches only
  `fm/lean/Aleph/**` + one registration line in `fm/lean/Aleph.lean`,
  so it stacks cleanly before or after the relocation PR. B1 sources
  are named by both their pinned-main path and their post-relocation
  path (`fm/lean/AlephIR/MarkedPartition.lean`,
  `fm/lean/AlephIR/FiniteLiftObstruction.lean`, supplied).
- Whether `aleph_ir_full_rust_and_aleph_compression_plan.md` lands in
  that PR: **not established** (PR not on main at census time).
- Gemini's supplied verification (lake build AlephIR 9/9, DAG 925
  files, cargo 33/33, Python batches) is **supplied, not recomputed**
  here. The DeclarationTools Mathlib/LeanGraph fence (own
  lakefile/manifest/toolchain under `AlephIR/DeclarationTools/`, no
  import edge into the zero-Mathlib AlephIR library closure) likewise
  could not be verified against main because the tree was absent;
  recheck against the landed PR before relying on it. FENCED.

Method: GitHub connector reads/search at the pinned base (search-index
census; fragments can truncate, so import counts are lower bounds
unless stated exact), plus local Lean elaboration of fetched files
(assembled closure, labelled as such — not an exact-tree lake build).
No local checkout build was run.

## B1a. MarkedPartition absorption — EXECUTED (duplicate-owner fence)

Source at pin: `omega_engine_one_aleph_ir/distinctions/cp3/MarkedPartition.lean`
— 552 lines, 6 defs, 20 theorems, zero imports, zero sorry.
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

Importer census of the source copy (repo-wide search): zero Lean
importers (`import MarkedPartition` 0 hits); references are docs
(distctions README/REPORT/CHECKPOINTS/PROOF, atlas merged_final)
invoking it as a standalone file. No rewire needed; no shim created.

Deletion ledger (Jeremy's call, not executed): after this PR and the
relocation PR both land, `fm/lean/AlephIR/MarkedPartition.lean`
(pre-relocation: `omega_engine_one_aleph_ir/distinctions/cp3/MarkedPartition.lean`)
is a duplicate owner of the same 26 declarations and should be
deleted, with doc references updated to
`Aleph.«0.8.1.0.9.MarkedPartition»`. Until then: duplicate-owner fence.

## B1b. FiniteLiftObstruction duplicate — verdict EXECUTED, deletion FENCED

Copies at pin: `fm/lean/Aleph/Discovery/FiniteLiftObstruction.lean`
(55 lines) and `omega_engine_one_aleph_ir/lean/FiniteLiftObstruction.lean`
(51 lines; post-relocation `fm/lean/AlephIR/FiniteLiftObstruction.lean`,
supplied). Declaration-by-declaration: **identical** bodies — same
4 defs (`localLift`, `edgeOf`, `residual`, `reproduces`) and same
5 theorems with same statements/proofs/`#print axioms`. Differences
are header text and namespace: the fm/lean copy is
`Aleph.Discovery.FiniteLiftObstruction` and calls itself canonical;
the IR copy is root-namespace and calls itself "compatibility copy
pending import migration" naming the fm/lean copy canonical.

Importer census: zero Lean importers of either copy
(`import FiniteLiftObstruction` 0 hits; `Discovery.FiniteLiftObstruction`
only the two files' own headers). Remaining references are docs/ledger
and a Python test of the Python bridge, not the Lean module.

Verdict: canonical owner is `fm/lean/Aleph/Discovery/FiniteLiftObstruction.lean`
(dependency direction: Aleph-side, namespaced, self-declared canonical
in both headers). It compiled exit 0 in the assembled closure above;
`circulation_has_no_global_potential` axioms [propext, Quot.sound].
No third copy added; nothing to rewire. Deletion ledger (Jeremy's
call, outside this slice's fm/lean/Aleph scope): delete the IR copy
(post-relocation `fm/lean/AlephIR/FiniteLiftObstruction.lean`) or
record why AlephIR keeps a root-namespace duplicate. Note it is not
registered in `Aleph.lean` aggregate or lakefile roots at pin.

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
- `fm/lean/lake-manifest.json` at pin: `"packages": []`. Verified by read.
- `fm/lean/lean-toolchain` at pin: `leanprover/lean4:v4.35.0`. Verified.
- lake build (any target): NOT_RUN (no exact-tree checkout).
- `fm/lean/verification/check_lean_statements.py`: read, NOT_RUN
  (needs repo tree + Education/build_aleph_dag; Gemini's supplied
  LEAN_STATEMENTS_PASS is supplied, not recomputed). Note: supplied
  relocation updates its bindings — recheck after that PR lands.
- `Aleph/check_import_boundary.py`: read, NOT_RUN (needs git ls-files
  over full tree).
- Aggregate `Aleph.lean` compile: NOT_RUN.
- DeclarationTools fence / AlephIR tree / plan .md: FENCED pending
  relocation PR landing (absent at pin).
