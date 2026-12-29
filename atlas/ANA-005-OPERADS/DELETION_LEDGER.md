# ANA-054-OPERADS — Deletion Ledger

**AuthorityEffect:** None.
**Scope:** Trees 1–3 (`omega_engine_operads/`, `src/omega_engine/operad_canon/`, `src/omega_engine/pfp_operads/`) and `code/rust/omega_engine/` **only**. Trees 4–7 are review-only and out of scope; Tree 4 survives untouched.
**Base:** `9b3d51bf65e3898bcbc21edf6162d2fdccd7a4d6`. All blob SHAs below and in the appendices are full SHAs at that base, from the census inventories and `git ls-tree -r -l` in the local clone `~/workspace/rn011_022/repo`.
**Gate:** a file enters this ledger ONLY if the crosswalk shows declaration/content-level coverage (absorbed into a staged path, or already owned by a named owner with evidence). Citation in the paper is not coverage.

## Ledger entries

**None. Zero files are deletion-eligible in this pass.**

That is the honest outcome of the gate, not an oversight:

- Tree 1's Python declarations are covered declaration-for-declaration by **no** staged or existing owner; the paper cites its honest artefacts and admissions, which is citation, not coverage. Its receipts are run history (§H1).
- Trees 2–3's **contents were never established** (census tree2_3: inventory complete, bodies unread, GitHub HTTP 429 hard stop). No declaration-level coverage can be shown for a file whose declarations are unknown.
- `code/rust/omega_engine/`'s 7 files await the D1 Rust crosswalk, which was not received at finalization (§H3).

A later pass — with the D1/D2 crosswalks landed and a content census of Trees 2–3 — may move individual files into this ledger. Until then, deleting any of these files on the strength of this package would be deleting on citation or on inventory alone, which the gate forbids.

## §C — Custody exception (credit / attribution / license)

Rule: any credit/attribution/license file in the deletion-scoped trees is HELD for Jeremy's explicit word even if covered, and is listed here separately.

Findings of the custody scan (path-name scan over the full per-file inventories at base, `licen|credit|attribution|notice|authors|copyright|contributors`):

- **No LICENSE, COPYING, NOTICE, AUTHORS, or attribution file exists in Trees 1–3 or `code/rust/omega_engine/`** (consistent with census tree2_3: "zero license files" in Trees 2–3). There is therefore no custody-held file to list in this pass — the exception is recorded as *scanned, none found*, not skipped.
- Name-collision non-matches, recorded so the scan is auditable: Tree 1's `compile_licensed_term*.py` / `licensed_term_result_dto.py` / `compile_licensed_term_request.py` are code about licensed *terms* (capability licensing), not license texts; `patterns/anti/markdown/AP_MD_031_enumeration_baseline_credits_cochain.md` is a pattern-catalogue document whose name contains "credits", not an attribution file. All are held anyway under §H1/§H4.
- Out of scope but noted: the PolyForm-Noncommercial-1.0.0 `LICENSE` file at `code/rust/math/operad_theory` (Required Notice, Jeremy H. Carroll) is **not** in a deletion-scoped tree and is untouched by this package.

## §H1 — HELD: Tree 1 receipts and run artifacts (1,576 files)

`omega_engine_operads/receipts/` — 1,576 files, 21,075,220 B (68% of Tree 1's bytes): verdict/manifest/mutation JSONs (699), stdout/stderr logs (524), `.snapshot` source copies (169), Markdown reviews (76), Python snapshots (52), `.gitattributes` (28), XML (8), SQLite (4), zip (4), gz (1), and loose top-level run files. **Reason:** receipts are run history, not mathematics; their content is not covered by absorption into paper or code, and none was recomputed or re-verified in the censuses. Some are genuinely adversarial artefacts (mutation/bypass logs) — a reason to retain, not to delete. Per-file list: `crosswalk_appendix_tree1.md`.

## §H2 — HELD: Tree 3 committed run artifacts (19 files)

`src/omega_engine/pfp_operads/` JSON/JSONL outputs (`answer.json`, `check.json`, `control.json`, `envelope.json`, `failure.json`, `family_judge.json`, `family_next.json`, `grounding.json`, `judge.json`, `laws.json`, `load.json`, `loaded.json`, `mining.json`, `request.json`, `run.json`, `trial.json`, `witness.json`, `witness_turn.json`, `ledger_after_first_run.jsonl`). **Reason:** run/judge/witness outputs committed inside a source tree — run history, not covered by absorption; additionally their contents are NOT ESTABLISHED (census tree2_3). Per-file list: `crosswalk_appendix_trees23_code.md`.

## §H3 — HELD: Trees 2–3 source files and `code/rust/omega_engine/` (186 files)

- Trees 2–3 non-artifact sources: 179 files (23 + 175 − 19 run artifacts). **Reason:** content NOT ESTABLISHED; no declaration-level coverage can be shown; inventory-level slop flags (mergedrust monoliths, `_1` duplication, competing/absent roots) are grounds for a content census, not for deletion.
- `code/rust/omega_engine/moscow/operads/` (7 files at base). **Original status:** PENDING D1 Rust crosswalk. **Post-finalization disposition:** `Cargo.toml` and `src/subcolours.rs` were absorbed into `rust/` and deleted in PR #1771; the remaining 5 files (`src/{lib,parity,woland_swarm_operad}.rs`, `tests/{parity_vectors,woland_swarm_operad}.rs`) were absorbed into `code/` (`omega_moscow_operads`) on 2026-12-28 and `code/rust/omega_engine/` deleted.

## §H4 — HELD: Tree 1 non-receipt files (2,490 files)

All Tree 1 files outside `receipts/`. **Reasons, by group** (detail in CROSSWALK.md §1): Python declarations with no staged or existing declaration-level owner (domain, skill_operad, application, infrastructure, frontend, controllers, structurebench, contracts, hooks, registry, data, migration, manifests, governance, root); a test surface (211 files under `tests/`, 1,649 `test_*` definitions tree-wide) for a tree that does not stand alone — its imports leave the tree (census F1), so the tests cannot be re-homed by citation and were never executed in census; and a human-facing content estate (skills 627, patterns 210, catalog, rules, documentation, workflows) that the paper cites at group level but does not absorb. Five files additionally carry census status "inventoried, not content-summarised" (census §9). Per-file list: `crosswalk_appendix_tree1.md`.

## Held totals

| Scope | Files held | Deleted-ledgered |
|---|---:|---:|
| Tree 1 `omega_engine_operads/` | 4,066 (§H1: 1,576; §H4: 2,490) | 0 |
| Tree 2 `operad_canon/` | 23 (§H3) | 0 |
| Tree 3 `pfp_operads/` | 175 (§H2: 19; §H3: 156) | 0 |
| `code/rust/omega_engine/` | 0 remaining (2 deleted in PR #1771; 5 moved to `code/` and source deleted 2026-12-28) | 7 (2 `rust/`, 5 `code/`) |
| **Total in scope** | **4,264** | **7** |
| Custody-held (§C) | 0 found | — |
