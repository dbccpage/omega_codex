# Math Silos Team — Consolidated Report

**Base (live main, re-verified by all three workers):** `e542457b752848fd76822134d08961dd977583fa` ("fixed govt folders (#1701)", 2026-12-27T02:18:12Z)
**Repo:** `dbccpage/omega_codex` · **Toolchain:** Lean v4.35.0 · **AuthorityEffect: None**

Jeremy's supplied pins were used as references only. The source pin `be71ab77…` does **not** equal live main; every census below is at `e542457b`. No HTTP 429 hit. Nothing pushed; merging is Jeremy's.

Per-worker detail: [workerA_lggr.md](workerA_lggr.md) · [workerB_po.md](workerB_po.md) · [workerC_imported.md](workerC_imported.md)

---

## Headline results

1. **LGGR is one file, and it is a duplicate.** `fm/lean/Math/LGGR` holds exactly `LggrVII.lean`, byte-identical to the atlas owner. No LGGR move is proposed — retire the `fm/` copy (Jeremy's call) or, fallback only, AlephExternal.
2. **PR #1668 never deleted anything from Math.** Its 47-file deletion ledger was never applied, before or after merge (PR shows +9,349 / −4). `Math/ProjectionObstruction` still holds 54 files, 44 of them duplicates of the Discovery owners. The open question from Dec 25 is resolved: **deletions not applied.**
3. **Imported moves staged clean:** all 6 files from the three Imported directories staged byte-identical into `Aleph/Discovery`, **zero declaration-level duplicates**, lakefile + 9 importers rewired, 5/6 compile in assembled closure, deletion ledger written. Two near-duplicate *namesakes* (not duplicates — statements differ) documented below.

---

## Silo A — LGGR (study only, nothing moved)

`fm/lean/Math/LGGR` at live main: **exactly 1 file**.

| File | Bytes | Blob | Decls | Imports | Class |
|---|---|---|---|---|---|
| `LggrVII.lean` | 13,620 | `ebe6139075d3494ab2a4227af2a8cf11ebee83e5` | 28 (13 def, 15 thm) | **none** | (iii) duplicate; (ii) AlephExternal at file level |

- **Mathlib taint: none, verified negative** — zero imports at all; transitive closure is the Lean core prelude only.
- **Kernel axiom audit** (real `#print axioms`, Lean v4.35.0, on the blob-verified file; compiles exit 0): `sorryAx` none; **exactly 2/15 theorems depend on `Classical.choice`** — `local_steps_do_not_imply_endpoint_bound`, `every_prefix_strictly_stronger_than_endpoint`; 8/15 use only `propext`+`Quot.sound`; 7/15 use no axioms. The file's text contains zero occurrences of `Classical`/`sorry`/`axiom` — choice enters via `dsimp`+`omega` proof terms, so a text scan alone would have misclassified it.
- **PR #1662 evidence re-verified from primary sources, both claims hold:** blob identity with `atlas/ANA-096-LGGR-VII/lean4/LggrVII.lean` recomputed locally (git blob SHA-1 over fetched text = `ebe6139075…`, exact), and the 2 choice-dependent theorems confirmed and now named.
- **Duplicate owner:** `atlas/ANA-096-LGGR-VII/lean4/LggrVII.lean` — it carries the apparatus the `fm/` copy lacks (`CheckAxioms.lean`, README, lakefile, paper); `code/rust/lggr/repo.rs` maps `lean4/LggrVII.lean` → the `fm/` path, i.e. the `fm/` copy is recorded in-repo as derived (direction is an inference from that mapping + apparatus; byte identity is recomputed fact).

**Classification:** (i) Aleph-ready **0** · (ii) AlephExternal **1** · (iii) duplicate **1** (same file).

**Exact move list (future pass, NOT executed):**
- Primary: **no move.** Retire `fm/lean/Math/LGGR/LggrVII.lean` in favour of the atlas owner; `fm/lean/Math/LGGR/` then goes away. Deletion is Jeremy's.
- Fallback (only if an `fm/lean` copy must remain): `fm/lean/Math/LGGR/LggrVII.lean` → `fm/lean/AlephExternal/LGGR/LggrVII.lean`. No Aleph-ready destination proposed in either branch.
- Per-theorem note for a possible repair pass: 13/15 theorems are already choice-free; choice-remediation of the 2 flagged proofs was **not** tested and is not claimed.

**Fences:** no aggregate `fm/lean/Math` lake build run (unnecessary for a zero-import file; audited artifact blob-matched to live main). Out-of-scope lead: `fm/lean/LGGR/LggrVIII.lean` exists (per `repo.rs`) but is not under `Math/LGGR` and was not censused.

---

## Silo B — ProjectionObstruction (study only, nothing moved)

**Residue in `fm/lean/Math/ProjectionObstruction` at live main: 54 files** (52 `.lean`, 1,184 regex-counted declarations, 0 `sorry`/`admit`/`axiom` declarations by text search).

| Class | Count |
|---|---|
| (iii) Duplicate of an existing `Aleph/Discovery/ProjectionObstruction` owner | **44 `.lean` + 2 `.md`** |
| (ii) AlephExternal-bound — stays in Math (fence F1) | **7 `.lean`** |
| (i) Aleph-ready with no existing owner | **0** |
| Unbuildable, unclassified (fence F2) | **1** (`PaperCore.lean`) |

- **Duplicates:** 42 `.lean` + both `.md` (`ClaimCoverage.md`, `CAQD/README.md`) are **byte-identical blobs** in both trees. The other 2 — `DualWitness/CombinatorialCertificates.lean`, `DualWitness/LinearCertificates.lean` — differ from their Aleph copies in exactly line 1: the Math copies import `WitnessedDifference.EmpiricalRepair`, a module with **no source file anywhere in the repo** (unresolved, UNCHECKED, unbuildable as Math modules); the Aleph copies import the existing `Aleph.«1.2.0.0.20.EmpiricalRepair»` and are the real owners. The Aleph landing has no Aleph-only files; every Aleph file has a Math counterpart.
- **F1 HOLDS, unchanged.** Exactly the 7 OPEN_FENCES files are the Math-only residue, direct Mathlib imports re-read live: `GaugeClassificationMathlib` (Hahn–Banach), `GaugeCycleBridge`, `AlephMathlibBridge` (transitive taint verified from source — Jordan.lean imports Mathlib; Holder.lean and DerivSinSubMul.lean `import Mathlib` full), `Factorization/LocalDifferentiableRetraction` (FDeriv), `GaugeRigidity/{DirectedCoordinateAdditivity, PowerGauge, RealCoordinateAdditivity}` (`Real.rpow`, NNReal). New detail: `Imported.CoordinateWiseAdditivity.Gs003CoordinateL1` had no file in the repo under that module name, so PowerGauge / RealCoordinateAdditivity / AlephMathlibBridge additionally carried an unresolved import (see Worker C §5 — the module exists as a file under `Math/Imported/…` but was rooted only via `fm/lean/Math/lakefile.lean`, not the `fm/lean` lakefile; Worker C's staged rewire drops the `Imported.` prefix in both files).
- **F2 HOLDS.** `PaperCore.lean` (927 B, 0 decls) still imports `ProjectionBounds`, `po000_l001_projection_transfer`, `po000_l001_replica_hierarchy`, `po000_l002_affine_obstruction`; code search at live main finds no `.lean` source for any `po000_*` module and no root `ProjectionBounds` module. Unbuildable; stays/retire is Jeremy's call.
- **F3 HOLDS as fenced, not re-run.** The 9 choice-carrying theorems (3 in `Curvature/GroupPlaquetteHolonomy`, 6 in `DualWitness/CombinatorialCertificates`) sit in files duplicated in both trees, so the fence binds both copies. Text re-verification: no literal `Classical.choice` in either file (choice enters via core lemmas); the dependence itself rests on #1668's `#print axioms` audit — prior evidence, labelled, not re-run (Worker B is text-level only). The residue's only literal `Classical.choice` in code is in F1 file `DirectedCoordinateAdditivity.lean:219` (plus literal `Quot.sound` at :190); all other hits are docstrings asserting absence.
- **F4 still open:** #1668's verification was an assembled-closure compile; exact-tree `lake build` still owed.

**Exact move list (next pass, NOT executed) — deletions only, destinations already exist and are verified:**
1. Delete the 44 duplicate `.lean` + 2 duplicate `.md` from `fm/lean/Math/ProjectionObstruction/` (every (iii) row in Worker B's per-file table). This is #1668's un-executed deletion ledger, updated to live main.
2. Before deleting, run the repo-wide importer census for the Math PO modules (outside-tree consumers — Math lakefile globs, the `AlephMathlibBridge` package, atlas docs — were **not** censused in this study; owed in the move pass).
3. Do not touch: the 7 F1 files, PaperCore, the canonical PO manuscript, any Aleph-side file. F3 remains fenced against the Aleph copies after deletion — deletion does not close F3.

---

## Silo C — Imported moves (EXECUTED, staged only)

Source dirs held **6 files, all `.lean`; no license/credit files exist in them — nothing held.**

### Census and duplicate check
Declaration-level check against all 47 `Aleph/Discovery` files plus the `Aleph` top-level tree (~700 files listed), with statement-level comparison of candidate owners. **No file is a declaration-level duplicate of an existing Aleph owner — all 6 staged.** Two near-duplicate collisions, both name matches that are **not** statement-equivalent (staged, owners kept):

| Imported file | Aleph namesake | Evidence they differ |
|---|---|---|
| `WitnessedDifference/WdpBatch5.lean` (37 decls) | `fm/lean/Aleph/1.1.0.0.184.WdpBatch5.lean` | All 37 names coincide, same namespace, but statements restated `Rat`→`Int` (e.g. `gaussian_rat_one_plus_i_inverse` `=1` over Rat vs `=2` over Int + new `_exact` theorem); body similarity 0.817 |
| `CoordinateWiseAdditivity/PrimitiveDifference.lean` (81 decls) | `fm/lean/Aleph/LGGRPrimitiveDifference.lean` | 80/81 names coincide, but outer namespace renamed `ObstructionCore`→`OmegaCore` (fully-qualified names differ), `DifferenceKernel` dropped, ~209 extra lines appended; similarity 0.860 |

WD Core note: Aleph's `0.4.4.0.23.Core.lean` shares **zero** declaration names with the Imported WD Core, and `fm/lean/Math/WitnessedDifference/` (290 entries) has **no** `Core.lean` — the Imported Core is the sole in-`fm/lean` owner of module `WitnessedDifference.Core`. No second copy is being created.

### Staged package (`~/workspace/math_silos_team/stage/`, 16 files + ledger)
- **6 moved files**, byte-identical, git-blob-verified against base (all `blob_match True`):

| Destination (under `fm/lean/Aleph/Discovery/`) | Base blob SHA | Classification |
|---|---|---|
| `CoordinateWiseAdditivity/PrimitiveDifference.lean` | `e4a18dc1…` | **Aleph-ready** |
| `CoordinateWiseAdditivity/Gs003CoordinateL1.lean` | `a7c7eba9…` | AlephExternal-bound |
| `L1ObstructionFramework/LpCochains.lean` | `8567d9cd…` | **Aleph-ready** |
| `L1ObstructionFramework/LpGeneralCertificate.lean` | `6beddec6…` | AlephExternal-bound |
| `WitnessedDifference/WitnessedDifference/Core.lean` | `7fd6ba0d…` | AlephExternal-bound |
| `WitnessedDifference/WitnessedDifference/WdpBatch5.lean` | `54fd7599…` | AlephExternal-bound |

- **Edited `fm/lean/lakefile.toml`** (4 changes, no shims): removed `Imported.…PrimitiveDifference` root from `AnomalonCosmosMathWD`; `AnomalonCosmosMathWDCore` srcDir → `Aleph/Discovery/WitnessedDifference` with module name `WitnessedDifference.Core` **preserved** (so the many `import WitnessedDifference.Core` consumers need no rewire); `LpCochains` lib srcDir → `Aleph/Discovery/L1ObstructionFramework`, roots now `["LpCochains", "LpGeneralCertificate"]` (**flagged addition** — base rooted only `LpCochains`; keep-or-drop is the PR author's call); new lib `DiscoveryCoordinateWiseAdditivity` (Gs003 had no root at all in the base `fm/lean` lakefile).
- **9 rewired importers** (one import line each, full files staged): 7 Aleph files that imported `Imported.…PrimitiveDifference`, and the 2 Math PO files (`PowerGauge`, `RealCoordinateAdditivity`) that imported `Imported.…Gs003CoordinateL1`.
- **[DELETION_LEDGER.md](stage/DELETION_LEDGER.md)** — 6 old paths with base blob SHAs, abort-if-differ. **The PR must not merge until these deletions are applied.**

### Compile + axiom receipts (Lean v4.35.0, ASSEMBLED CLOSURE — not an aggregate lake build)
- **PASS:** PrimitiveDifference, LpCochains, LpGeneralCertificate, WD Core, WdpBatch5 (exit 0).
- **NOT COMPILED:** Gs003CoordinateL1 — `unknown module prefix 'Mathlib'` (Mathlib absent from the `fm/lean` environment; it was never rooted in that lakefile). AlephExternal-bound on imports alone.
- **Axiom audit (kernel `#print axioms`):** PrimitiveDifference (57 thms) and LpCochains (8 thms) ⊆ {propext, Quot.sound}, no `Classical.choice` → Aleph-ready. Choice-dependent: LpGeneralCertificate 3 thms, WD Core 4 thms, WdpBatch5 7 thms → AlephExternal-bound. Gs003: text-level audit only (no sorry/axiom/Classical tokens); transitive axiom status unknown while Mathlib is in its closure. No `sorry`/`admit`/`axiom` in any of the 6 source files.
- Classification is study output for the next pass only — **all 6 land in Discovery in this pass**, per the commission.

### Residuals for PR assembly (Worker C)
1. **3 internal import lines** inside the moved files still name the retired `Imported.*` modules (staged copies are byte-identical by design); rewire at PR assembly together with the deletions: Gs003→`CoordinateWiseAdditivity.PrimitiveDifference`, LpGeneralCertificate→`LpCochains`, WdpBatch5→`WitnessedDifference.Core`.
2. `fm/lean/Math/lakefile.lean` and `fm/lean/Math/AlephMathlibBridge/lakefile.lean` still root both `Imported.CoordinateWiseAdditivity.*` modules — they will dangle after the move; separate rewire owed.
3. Atlas lake projects importing the same `Imported.*` module names are untouched (separate lake projects, out of scope; flagged).
4. The two namesake pairs remain double-owned by design of this pass; consolidation is Jeremy's separate decision (statements genuinely differ).

---

## What remains for the next pass

1. **PO deletion pass (biggest item):** apply the 44+2 duplicate deletions in `Math/ProjectionObstruction` after a repo-wide importer census; then exact-tree `lake build` (F4). F1 (7 files) and F2 (PaperCore) stay; F3 stays fenced.
2. **LGGR:** Jeremy's decision — retire the `fm/` LggrVII copy in favour of the atlas owner (or fallback AlephExternal move). Optional: test choice-remediation of the 2 flagged theorems.
3. **Imported PR assembly:** apply the 3 internal import rewires + 6 ledger deletions; decide keep/drop on the `LpGeneralCertificate` root addition; rewire the two dangling Math-side lakefiles.
4. **Discovery → Aleph / AlephExternal promotion pass** (the study output is ready): Aleph-ready = CWA `PrimitiveDifference`, `LpCochains`; AlephExternal-bound = Gs003, LpGeneralCertificate, WD Core, WdpBatch5, plus (fallback) LggrVII. PO contributes nothing new — its Aleph-ready material already has Discovery owners.
5. **Cross-silo note:** Worker B found the F1 files PowerGauge/RealCoordinateAdditivity importing a Gs003 module name with no `fm/lean`-lakefile root; Worker C's move + rewire is what makes that import resolve under the new `CoordinateWiseAdditivity.Gs003CoordinateL1` name — the two passes are consistent, and the PO deletion pass should land after (or with) the Imported PR so importers are never left pointing at deleted paths.
