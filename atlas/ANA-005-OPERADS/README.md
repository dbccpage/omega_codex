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
| `paper.md` | Consolidated foundational paper (v0.2.0): 3-role calculus, 6 concepts + `Anti-Rule` dissolution, EIS/Operad/Woland/AlephIR integration, 10 real acceptance examples, Rust/Python V0 correspondence |
| `paper_claim_ledger.md` | Preserved historical claims `ANA054-C01`…`ANA054-C36` plus `ANA005-C37`…`ANA005-C49` mapped to witnesses and evidence limits |
| `paper_lean_reference_map.yaml` | Machine-readable mapping from `ANA005-*` claims to `Ana054Operads` and `OmegaEngine.Moscow.Operads` Lean modules |
| `paper_rust_reference_map.yaml` | Machine-readable mapping from audited source pins `A`–`I` and live Rust/Python owners to V0 concepts |
| `paper_change_log.md` | Change log through v0.2.0 |
| `lean/` | Lean 4 kernel glue & foundations (`Crosswalk.lean`, `PlanarGraftSystem.lean`, `SymmetricOperadSpec.lean`, `Foundations.lean`, `AxiomAudit.lean`) verified via `lake build Ana054Operads` |
| `CROSSWALK.md` | Per-source disposition of audited source trees |
| `crosswalk_appendix_tree1.md` | Per-file disposition for all 4,066 Tree 1 files (bytes + full blob SHA at base) |
| `crosswalk_appendix_trees23_code.md` | Per-file disposition for Trees 2–3 (198 files) and `code/rust/omega_engine/` (7 files) |
| `DELETION_LEDGER.md` | Deletion ledger for Trees 1–3 + `code/rust/omega_engine/`: **0 entries this pass**; held sections with reasons and counts |
| `code/` | Integrated `omega_moscow_operads` Rust crate (`Cargo.toml`, `src/{lib,parity,woland_swarm_operad}.rs`, `tests/{parity_vectors,woland_swarm_operad}.rs`) moved from `code/rust/omega_engine/moscow/operads/` (2026-12-28); `subcolours` re-exported from `rust/` (`ana054_operads`) |
| `rust/` | Staged `ana054_operads` crate (`Cargo.toml`, `NOTICE.md`, `src/`, `tests/canon.rs`, `data/operad_canon.json`) |

## Status (v0.2.0)

- Base commit for historical consolidation: `origin/main` (`bb57ce990d`); pins `A`–`C`, `E`–`I` verified zero byte divergence against `origin/main`, and pin `D` (`skills/`) updated only in `skills/woland/` by PR #2010.
- Lean formalization `Ana054Operads` (`Crosswalk`, `PlanarGraftSystem`, `SymmetricOperadSpec`, `Foundations`, `AxiomAudit`) builds cleanly under `leanprover/lean4:v4.35.0` (`lake build Ana054Operads`, 14 jobs, axiom footprint `⊆ {propext, Quot.sound}`).
- Local inspection closes prior HTTP-429 retrieval gaps on `omega_engine/crates_rs/pfp_operads`, `omega_operad_canon`, `omega_operad_theory`, `omega_epistemic_immune_system`, `omega_operads`, and `omega_symbol_game_runtime`.
- Nothing in this package mints, promotes, or certifies authority.
