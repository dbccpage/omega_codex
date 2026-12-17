# ANA-667-ALEPH-IR Change Log

**AuthorityEffect:** None.  
**Disposition:** SLICE 0.

| Date | Change | Author / Source |
| --- | --- | --- |
| `2026-12-13` | Initialized `ANA-667-ALEPH-IR` layout (`code/`, `code/tests/`, `docs/`, `lean4/`, `paper.md`, `paper_claim_ledger.md`, `paper_change_log.md`). | Antigravity |
| `2026-12-13` | Replaced `paper.md` from `_ow/paper.md` (*When must Aleph remember a distinction? — Aleph IR research plan and decisions B1–B6*) and moved 8 supporting files (`ideas.md`, `ideas_prompts.md`, `ideas_review_plan.md`, `ir_0.md`, `ir_1.md`, `ir_2.md`, `MUSE-IR-005.md`, `MUSE_IR_005_oracle.py`) from `_ow/ir/` into `docs/`. | Antigravity |
| `2026-12-13` | Aligned `paper_claim_ledger.md` (`AIR-C01`–`AIR-C06`) and `paper_change_log.md` to the moved `paper.md` and `docs/` contents. | Antigravity |
| `2026-12-13` | Slice 0: five-path component boundary in `lean4/ComponentBoundary.lean`, `omega_engine_one_aleph_ir/aleph_ir/component_boundary.py`, and `src/aleph/ir`. `canon_module` is unchanged. The sealed answer key `docs/MUSE_IR_005_oracle.py` stays out of the commit. | Jeremy, via this session |
| `2026-12-13` | Consolidated the five notes into [docs/aleph_ir_notes.md](docs/aleph_ir_notes.md). The former paths are sections: [ir_0.md](docs/aleph_ir_notes.md#source-ir-0), [ir_1.md](docs/aleph_ir_notes.md#source-ir-1), [ir_2.md](docs/aleph_ir_notes.md#source-ir-2), [ideas.md](docs/aleph_ir_notes.md#source-ideas), [MUSE-IR-005.md](docs/aleph_ir_notes.md#source-muse-ir-005). | Jeremy, via this session |
| `2026-12-15` | Recorded the repaired-parser source inventory at `079cb43ad88` as `AIR-C07` and `AIR-C08`. Aleph: 920 files, 536 complete certificates. bignum-main: 42 files, 16 complete certificates. External `import all`: 218 lines in 127 files, text parse only. No elaboration and no External union rebuild. | this session |
| `2026-12-15` | Elaborated the two size-2 pairs with Lean 4.33.0 (`d8b18978322de05a8f3dba51ef03cf5461676c17`) as `AIR-C09`. Four files, exit 0, `.olean` files outside the repository. `finite_nested_attains_infCriterion` and four bignum theorems depend on `propext`, `Classical.choice`, and `Quot.sound`. No `lake` build, no detect, no verify, no External union rebuild. | this session |
