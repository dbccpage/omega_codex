# ANA-054-OPERADS

**AuthorityEffect:** None.

Foundational operads package for the Omega Codex atlas. ANA-054 states which
operad convention the estate's foundational layer follows — the concrete
**planar coloured kernel** kernel-checked in Lean at
`fm/lean/OmegaEngine/Moscow/Operads/` (332 column-0 declarations) — and fences
every other structure the estate calls an "operad": the symmetric contract
definition (government contracts, ShapeOnly), Tree 1's Python coloured
multicategory that calls itself an operad (by its own OWNERSHIP.md admission),
the Rust general-theory owners (canon ruling undecided), and the inventory-only
Trees 2–3 whose content is not established. The operator ≠ operad naming
firewall from the government contracts is adopted as this package's naming law.

## Contents

| File | What it is |
| --- | --- |
| `paper.md` | The paper: definition landscape with conflicts presented, the §3 convention ruling, per-source contributions, gaps as obligations |
| `paper_claim_ledger.md` | Every paper claim (`ANA054-C01`…`ANA054-C36`) mapped to evidence with its evidence class and a does-not-establish line |
| `paper_change_log.md` | Change log, ANA-057 model |
| `CROSSWALK.md` | Per-source disposition of every file/file-group: absorbed / already-owned / cited-in-paper-only / held |
| `crosswalk_appendix_tree1.md` | Per-file disposition for all 4,066 Tree 1 files (bytes + full blob SHA at base) |
| `crosswalk_appendix_trees23_code.md` | Per-file disposition for Trees 2–3 (198 files) and `code/rust/omega_engine/` (7 files) |
| `DELETION_LEDGER.md` | Deletion ledger for Trees 1–3 + `code/rust/omega_engine/`: **0 entries this pass**; held sections with reasons and counts; custody scan recorded |
| `code/` | Integrated `omega_moscow_operads` Rust crate (`Cargo.toml`, `src/{lib,parity,woland_swarm_operad}.rs`, `tests/{parity_vectors,woland_swarm_operad}.rs`) moved from `code/rust/omega_engine/moscow/operads/` (2026-12-28); `subcolours` re-exported from `rust/` (`ana054_operads`) |
| `rust/` | Staged `ana054_operads` crate (`Cargo.toml`, `NOTICE.md`, `src/`, `tests/canon.rs`, `data/operad_canon.json`) |

## Status (v0.1.0)

- Base commit for all censuses: `9b3d51bf65e3898bcbc21edf6162d2fdccd7a4d6`.
- Tree 4 (`src/math/operad_theory`) survives untouched and is out of deletion scope.
- **PENDING:** the D1 Rust and D2 Lean workers' crosswalks were not received at
  finalization; the sections depending on them are marked PENDING in the paper,
  crosswalk, and ledger, and no staged code coverage is claimed for them.
- Nothing in this package mints, promotes, or certifies authority.
