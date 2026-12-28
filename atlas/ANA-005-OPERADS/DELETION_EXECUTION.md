# ANA-054-OPERADS — Deletion Execution List (follow-up to PR #1767)

**AuthorityEffect:** None.
**Live main (re-pinned this pass):** `c96227ade86a02c7a91cdf4ccf99068822071dee`
("Arlo/wdp phase2 completion 4 (#1769)", 2026-12-28T02:29:39Z).
**Census base:** `9b3d51bf65e3898bcbc21edf6162d2fdccd7a4d6`.
**Sources:** `census/d1_rust_crosswalk.md` (D1), `census/d2_lean_crosswalk.md` (D2),
`census/d4_importer_census.md` (D4), staged `DELETION_LEDGER.md` (finalized at
zero entries before D1 landed).

**Blob verification:** every file on the delete list below was re-read at live
main `c96227ad` via the GitHub connector (directory listings, this pass) and its
full blob SHA is **identical** to the census-base value. This also resolves the
divergence fence left open in D1 §5 (tree-level UNVERIFIED there): for all
files in scope of this list, `9b3d51bf` ≡ `c96227ad`. **Each deletion is
abort-if-differ against the SHA in this table** — if a SHA has moved by
execution time, stop on that file.

**Absorption verification (this pass, local, at census base):** staged crate
files under `stage/atlas/ANA-054-OPERADS/rust/` were diffed against the source
blobs: `types.rs`, `subcolour.rs`, `render.rs`, `compose.rs` byte-identical;
`subcolours.rs` differs by exactly the one line D1 claims; `canon.rs` →
`tests/canon.rs` and `lib.rs` → `src/lib.rs` differ only by the adaptations D1
lists; `operad_canon.json` regeneration differs by exactly the `generated_by`
line of D1 finding 2. Both `mergedrust.rs` declaration censuses were
**reproduced independently this pass**: canon 128 pub names, merged-only = 0
(sibling union 130); pfp 411 pub names, merged-only = 0.

---

## 1. DELETE LIST — 11 files

### Tree 3 — `src/omega_engine/operad_canon/` (8)

Importer gate (D4 §3): zero Rust/Python/Lean/CI importers of any T3 file
repo-wide. The only external hits are directory-level: the
`src/omega_engine/Cargo.toml` member entry `"operad_canon"` and the
`src/omega_engine/Cargo.lock` package. 15 T3 files remain held in place
(§2), so the directory and its member entry still resolve; the member/lock
edits D4 names are required only at whole-tree deletion. Note: `lib.rs`
(the crate root) is on this list, so the member crate loses its root —
the `src/omega_engine` workspace is already broken at base for unrelated
reasons (phantom members `operad`/`operads`, D4 §2 fence) and T3 has no
`Cargo.toml` of its own; no live build is affected.

| # | Path | Blob SHA at live main (abort-if-differ) | Coverage evidence |
|---|---|---|---|
| 1 | `src/omega_engine/operad_canon/lib.rs` | `af7e4139044efc985315be30bd2e9fabe38897c9` | Absorbed (adapted) → ANA-054 `rust/src/lib.rs`; D1 Tree A table + §1; adaptation = module list + `ddc::DdcOp` re-export; diff verified this pass. Declares only `render`/`subcolour`/`types`, all deleted with it (rows 6–8). |
| 2 | `src/omega_engine/operad_canon/types.rs` | `4c557c1e1bfb0b911e11788eb679d64d2625d27d` | Absorbed verbatim → `rust/src/types.rs` (OPERAD_TYPES registry); byte-identical, verified this pass. |
| 3 | `src/omega_engine/operad_canon/subcolour.rs` | `b84d85061345a494adf57c6016e537213af81ae2` | Absorbed verbatim → `rust/src/subcolour.rs` (SUBCOLOUR_SCHEMAS); byte-identical, verified this pass. |
| 4 | `src/omega_engine/operad_canon/render.rs` | `8957397204fb195cda24fb2f83b7649544456dc7` | Absorbed verbatim → `rust/src/render.rs`; byte-identical, verified this pass. |
| 5 | `src/omega_engine/operad_canon/compose.rs` | `b47fe1d95ba9c7074ecd3795e0dca42bc606d7ce` | Absorbed verbatim → `rust/src/compose.rs`; byte-identical, verified this pass. **Accompanying mechanical edit (trivial):** held `operads_lib.rs` line 2 declares `pub mod compose;` — remove that one line in the same PR. `operads_lib.rs` is not a live root (nothing declares it; the crate root is `lib.rs`), so no live importer dangles. |
| 6 | `src/omega_engine/operad_canon/canon.rs` | `b567e3f7852fafec320979f12f23834f9e04f273` | Absorbed (adapted) → `rust/tests/canon.rs`; D1 Tree A table; adaptation = crate name + rendering check repointed at `rust/data/`; diff verified this pass. Not declared as a module by `lib.rs`. |
| 7 | `src/omega_engine/operad_canon/operad_canon.json` | `0d78b7094c76814bed6f22cf81577d583101d58b` | Absorbed by regeneration → `rust/data/operad_canon.json`, produced by the absorbed `render::to_json()`; staged file differs from source by exactly the `generated_by` provenance line (D1 finding 2, diff verified this pass). That one line is a stale generator string naming the old crate path — recorded here, not silently dropped. |
| 8 | `src/omega_engine/operad_canon/mergedrust.rs` | `5d86d0fc1f11768bcf59c8c3860320e461c6c7b5` | Already-owned: exact declaration-level duplicate of the split siblings — 128 pub declaration names, merged-only = 0 against the 130-name sibling union (D1 finding 1; **reproduced this pass**). Every declaration survives in a sibling that is either on this delete list (absorbed) or held in place. Not declared by `lib.rs` or `operads_lib.rs`. |

### Tree 2 — `src/omega_engine/pfp_operads/` (1)

Importer gate (D4 §2): zero importers of any kind into T2; the
`src/omega_engine/Cargo.toml` member entry and lockfile package name the
directory (174 files remain held in place), not this file. No edit needed.

| # | Path | Blob SHA at live main (abort-if-differ) | Coverage evidence |
|---|---|---|---|
| 9 | `src/omega_engine/pfp_operads/mergedrust.rs` | `97c497b69ca71a996a1cad14de5a1b91dacfbb31` | Already-owned: exact declaration-level duplicate of the split siblings — 411 pub declaration names, merged-only = 0 (D1 finding 1; **reproduced this pass**). All siblings remain in place (held, §2), so every declaration survives in-tree. Not among the 21 modules declared by `lib_1.rs` (verified this pass). |

### Tree 4 — `code/rust/omega_engine/moscow/operads/` (2)

Importer gate (D4 §4): zero importers of any kind repo-wide; in-repo record
(`experiments/omega_engine/moscow/woland/merged_final.md`) independently
states the crate "has no caller". **Required accompanying mechanical edits
(D4 §4), same PR:** remove the member entry `"omega_engine/moscow/operads"`
from `code/rust/Cargo.toml` and regenerate/prune the `omega_moscow_operads`
package in `code/rust/Cargo.lock`. No package in that lockfile depends on it.

| # | Path | Blob SHA at live main (abort-if-differ) | Coverage evidence |
|---|---|---|---|
| 10 | `code/rust/omega_engine/moscow/operads/Cargo.toml` | `4c3a7d71faf28673e5084f072c599ece56651c60` | Absorbed (adapted) → ANA-054 `rust/Cargo.toml`: edition `2021` and the `PolyForm-Noncommercial-1.0.0` license identifier carried over (verified this pass); the 7 path dependencies dropped per the collision fence (staged crate has zero path deps); provenance recorded in `rust/NOTICE.md`. **Custody note:** this is a package manifest carrying a license *identifier field*, not a license/credit/attribution file — the staged ledger §C scan found no LICENSE/NOTICE/AUTHORS file anywhere in this tree, and the full PolyForm text survives untouched at `code/rust/math/operad_theory/LICENSE` (outside deletion scope). Flagged here as the one judgment call on this list: if Jeremy reads a manifest bearing the license identifier as a custody file, pull this row and the crate deletion waits for the remaining held files. |
| 11 | `code/rust/omega_engine/moscow/operads/src/subcolours.rs` | `29fd1f5db8ea3832582e911f9375d977531e8613` | Absorbed → `rust/src/subcolours.rs` with exactly the one-line adaptation D1 claims (`omega_operad_canon::` → `crate::`), diff verified this pass. **Named consequence:** held facade `src/lib.rs` declares `pub mod subcolours;` (line 16) and a `pub use subcolours::{…}` block (line 46). Once rows 10–11 land, the remnant (`lib.rs`, `parity.rs`, `tests/parity_vectors.rs`) is not a crate (no manifest, member entry removed), so nothing compiles the dangling lines; the mechanical fix, if the remnant is ever re-crated, is to drop those two declarations from `lib.rs`. |

---

## 2. HELD — every other D1-mentioned file (194 of 205)

### 2a. Held from D1's covered set — coverage claim does NOT meet the gate (2)

| Path | Why held |
|---|---|
| `code/rust/omega_engine/moscow/operads/src/woland_swarm_operad.rs` | D1 dispositioned it "already-owned" on the strength of PR #1667 / `src/omega_engine_v0/MOSCOW_OPERADS_DETERMINATION.md`. That determination is a **responsibility-level** mapping (e.g. blind handoff → `_v0` `domain::retinue`/`domain::opposition`/`domain::stage_graph` under different declarations), not declaration-level coverage. Verified this pass at census base: `SwarmStage`, `SwarmWing`, `WolandSwarmError`, `SeatOutcome`, `validate_stage_sequence`, `validate_ddc_trace`, `validate_ddc_motif`, `screen_with_immune_port`, `select_bounded_skill_operands` have **zero** occurrences in `src/omega_engine_v0`, and the determination expressly marks DDC trace/motif validation and `SwarmSpecialization::narrow_to` **NOT INTEGRATED** — i.e. that content is carried nowhere. Determination/citation-level ownership does not satisfy the deletion gate. Held until a declaration-level crosswalk against `_v0` (or an absorption) exists. |
| `code/rust/omega_engine/moscow/operads/tests/woland_swarm_operad.rs` | Held with its source file: the tests bind to the moscow crate's own declarations (the ones above), which `_v0` does not carry; D1's "carried with that owner" inherits the same determination-level basis. |

### 2b. Held per D1's own dispositions (192)

**Tree 3 `operad_canon` — operads_lib application slice (15),** held for a
follow-on slice with the `src/math/operad_theory` dependency named (D1 §6);
each depends on workspace crates outside the tree (`operad`, `type`,
num-bigint/num-rational, sha2) and on the `operads_lib` root:
`estate.rs`, `graph.rs`, `immune_guards.rs`, `immune_ports.rs`,
`op_inventory.rs`, `operad_canon.rs` (binary CLI hard-wired to the source
repo layout; its check function is carried as `rust/tests/canon.rs`),
`operad_runtime.rs`, `operads_lib.rs` (second root, held with its modules),
`planar.rs` (its operad operation is owned by `src/math/operad_theory`),
`policy.rs`, `skill_garden.rs`, `skill_listing.rs`, `wire_reader.rs`
(dependency exception — canon + serde only — held because its consumers
are the held runtime/host modules), `workflow.rs`, `workflow_quotient.rs`.

**Tree 4 moscow crate — facade + parity (3):** `src/lib.rs` (re-export
façade, carries nothing unique), `src/parity.rs` (no `_v0` consumer; its
fixture `parity_vectors.json` lives outside the tree in
`experiments/pfp/operads/code/tests/`), `tests/parity_vectors.rs` (held
with `parity.rs`).

**Tree 2 `pfp_operads` — the PFP workflow host (174),** held as one slice
per D1 §6 / Tree C table: it is an application (ledger/judge/mining/repair/
workshop host), not foundational operad core, and cannot be absorbed
before three rulings no source records: (i) base vs `_1` authority per
stem (inverted for every stem sampled — `families`/`host`/`repair`/`graph`
base files are consumer slices, the `_1` files are the module sources);
(ii) renames for root-declared modules existing only as `_1`/`_2`;
(iii) whether a workflow host belongs in the foundational layer at all
(D1's ruling: no). Contents: `README_1.md` (prose for the host);
`lib_1.rs` (the crate root, surviving only as `_1`, declaring 21 modules);
the binary front-end `pfp_operad.rs`; 19 committed run/judge/witness
artifacts held as run history, not source (`answer.json`, `check.json`,
`control.json`, `envelope.json`, `failure.json`, `family_judge.json`,
`family_next.json`, `grounding.json`, `judge.json`, `laws.json`,
`load.json`, `loaded.json`, `mining.json`, `request.json`, `run.json`,
`trial.json`, `witness.json`, `witness_turn.json`,
`ledger_after_first_run.jsonl`); and the remaining 152 host module files
(the base/`_1` module pairs and singletons enumerated row-by-row in D1's
Tree C table: attempts, cochain, datum, domains, duality, envelope, exact,
families, fence, graph, grounding, host, immune, immune_port, judge,
labelled, laws, layer4, layer5, layer678, layers678, learning, ledger,
loading, mining, monic, patch, pattern, perm, reading, repair, running,
sealed, term, turns, wf06–wf51 series, workshop, xor, and their `_1`/`_2`
twins).

**Tree 1 `omega_engine_operads/` (4,066 files)** is not a D1 tree and is
untouched by this list: fully held per D4 §1/§7 (344 Python import lines in
177 external files, no surviving Python rewire target).

**Custody re-confirmation (qualifying set only):** none of the 11 files on
the delete list is a LICENSE, COPYING, NOTICE, AUTHORS, credit, or
attribution file; the single license-bearing item is the manifest
identifier field handled in row 10's custody note. D1's trees contain no
other credit/license files (§C scan of the staged ledger, re-confirmed
against D1's per-file tables for the 13 covered files).

---

## 3. Reconciliation note — for updating PR #1767's DELETION_LEDGER.md

> **Post-finalization update (D1 landed after the ledger closed).** The
> ledger's zero-entry outcome was correct at finalization: D1 (the Rust
> crosswalk) had not been received, and §H3 rightly held all 186
> Trees 2–3 + `code/rust/omega_engine` files pending it. With D1 now
> landed and independently re-verified (absorption diffs + both
> mergedrust declaration censuses reproduced; all candidate blobs
> identical at live main `c96227ad`), **11 files move from §H3-held to
> deletion-eligible** — 8 in `src/omega_engine/operad_canon/`, 1 in
> `src/omega_engine/pfp_operads/`, 2 in
> `code/rust/omega_engine/moscow/operads/` — per DELETION_EXECUTION.md
> (the execution list, with abort-if-differ SHAs and the accompanying
> mechanical manifest edits from D4). **Two files D1 marked covered stay
> held:** the moscow `woland_swarm_operad.rs` and its test — their
> "already-owned in `src/omega_engine_v0`" basis is the responsibility-
> level MOSCOW_OPERADS_DETERMINATION, not declaration-level coverage
> (several components are expressly NOT INTEGRATED there). §H1, §H2, §H4
> and the §C custody scan are unchanged. Count correction to D1's header:
> its per-file tables sum to absorbed 9 · already-owned 4 · held 192
> (total 205), not the header's 9 · 3 · 193; the tables govern. Of the 4
> already-owned, 2 (both `mergedrust.rs`) are deletion-eligible and 2
> (the woland pair) are held per above — so the eligible total is
> 9 absorbed + 2 already-owned = **11**, not 13.
