# ANA-000-PREGEN Change Log

**AuthorityEffect:** None.

---

## 2026-12-15 — Verbatim audio transcripts removed

- Removed the five files under `education/audio_transcripts/`. §5 of [`docs/pre_genesis_sources_and_listed_history.md`](docs/pre_genesis_sources_and_listed_history.md) remains the record of those four discussions.

## 2026-12-15 — Checker move

- Moved [`code/check_pre_genesis.py`](code/check_pre_genesis.py) out of `education/code/` and [`code/test/test_pre_genesis_grammar.py`](code/test/test_pre_genesis_grammar.py) out of `education/code/tests/`. The checker now resolves `grammar/` from `ANA-000-PREGEN/`.

## 2026-12-14 — Audio condensation and listed-history Lean move

- Condensed the four `education/audio_transcripts/` discussions into §5 of [`docs/pre_genesis_sources_and_listed_history.md`](docs/pre_genesis_sources_and_listed_history.md), leaving the verbatim files in place, and moved [`ListedHistorySummary.lean`](lean4/ListedHistorySummary.lean) out of `education/lean4/` (`leanprover/lean4:v4.35.0`) into [`lean4/`](lean4/lakefile.toml) beside `PreGenesisOwe05Bridge.lean` (`leanprover/lean4:v4.33.0`) as a second library root. The `v4.35.0` receipt was not re-run after the move.

## 2026-12-11 — Aleph ownership

- Active mathematics is `fm/lean/Aleph`. The bridge file stays historical.
- The paper now starts from `Aleph.Mark.Presentation`, separates Requirement A from `UniqueFibers`, and explains `Denotes` as spelling plus uniqueness.
- `OWE-05` stays `OPEN`. Three collision witnesses stay distinct. Transcripts were not rewritten.



## 2026-12-07 — Initial Folder Skeleton

- Created `atlas/papers/000_anomalon_cosmos/ANA-000-PREGEN/` with `lean4/`, `code/`, `code/test/`, and `docs/` placeholders.
- Added skeleton [`paper.md`](paper.md), [`paper_claim_ledger.md`](paper_claim_ledger.md), and `paper_change_log.md`.
- Kept `ANA-000` scoped to Pre-Genesis; `S(n)` and `MSS-N` capacity material lives in [`../ANA-001-SN/`](../ANA-001-SN/paper.md) pending downstream split/integration review with [`../ANA-002-MSSN/`](../ANA-002-MSSN/paper.md).

## 2026-12-07 — Relocate `education/001_pregenesis/` to `ANA-000-PREGEN/education/`

- **Moved educational Pre-Genesis strand (`22` files) via `git mv`:** `education/001_pregenesis/` -> [`education/`](education/README.md).
- **Updated depth-sensitive Python repo-root lookup after moving from depth 2 to depth 5:**
  - [`education/code/check_pre_genesis.py`](education/code/check_pre_genesis.py) — replaced fixed `HERE.parents[2]` with `_find_repo_root` scanning ancestor directories for `atlas/papers/000_genesis/code/grammar`.
- **Updated active navigation links:** [`../README.md`](../README.md), [`paper.md`](paper.md), and former top-level `education/README.md` (since retired), leaving historical provenance manifests, `dag/`, `000_genesis/`, and experimental logs untouched.
- **Local verification after move:** Checked `education/code/check_pre_genesis.py` and `education/code/tests/` (`pytest -q`).

## 2026-12-08 — Restructure `ANA-000-PREGEN` with Top-Level `levels/`, `docs/`, `grammar/`, and `rewriting/`

- **Composed primary sources and listed-history note:** Created [`docs/pre_genesis_sources_and_listed_history.md`](docs/pre_genesis_sources_and_listed_history.md) from [`education/sources/`](education/sources/README.md) and the prior `education/docs/listed_history_summary_note.md`, replacing the prior `docs/u0_eschaton_archive/` placeholder and removing `education/docs/`.
- **Built and reviewed the original-system encyclopedia:** Created [`levels/`](levels/README.md) (`README.md` plus `01`–`05`) integrating the twelve exercises, the four discussions under [`education/audio_transcripts/`](education/audio_transcripts/README.md), and [`grammar/pre_genesis.ebnf`](grammar/pre_genesis.ebnf), reviewed and approved through Team 1 and independent Team 2 opposition and sign-off before removing `education/levels/`.
- **Relocated grammar and rewriting directories directly under `ANA-000-PREGEN/`:** Moved `education/grammar/` to [`grammar/`](grammar/README.md) and `education/rewriting/` to [`rewriting/rewriting_strategies_pregen_wire.md`](rewriting/rewriting_strategies_pregen_wire.md), removed `education/curriculum/`, retained [`education/sources/`](education/sources/README.md), [`education/audio_transcripts/`](education/audio_transcripts/README.md), [`education/code/`](education/code/check_pre_genesis.py), [`education/lean4/`](education/lean4/ListedHistorySummary.lean), and chapters `01`–`05`, and updated [`education/code/check_pre_genesis.py`](education/code/check_pre_genesis.py) (`PREGEN_ROOT / "grammar"`).
- **Updated referencing links:** Updated [`paper.md`](paper.md), [`../README.md`](../README.md), [`../ESTATE_INVENTORY.md`](../ESTATE_INVENTORY.md), [`../ANA-003-GEN/docs/u0_decision_memory/README.md`](../ANA-003-GEN/docs/u0_decision_memory/README.md), [`../ANA-004-WDP/docs/authorization_incompleteness/README.md`](../ANA-004-WDP/docs/authorization_incompleteness/README.md), and [`../../../../experiments/0_u0_u1_genesis_results/reading_path/01_one_report_two_futures.md`](../../../../experiments/0_u0_u1_genesis_results/reading_path/01_one_report_two_futures.md).

