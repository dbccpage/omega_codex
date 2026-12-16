# ANA-000-PREGEN Change Log

**AuthorityEffect:** None.

---

## 2026-12-15 — Register reconciliation

- Kept `OWE-05` `OPEN`. The crosswalk remaining-obligation cell for `ANA000-OWE-05` now records five statuses: inscription recognition established; a two-endpoint host model established; conditional construction under `Licensed` established; inscription alone determining an occurrence structure not established; an explicit semantic interpretation that preserves the required distinctions open. No interpretation was added.
- Named [`fm/lean/Aleph/0.4.4.0.72.ListedHistorySummary.lean`](../../../../fm/lean/Aleph/0.4.4.0.72.ListedHistorySummary.lean) as the active owner of the `PreMssnListed` declarations. The `PreMssnListed` bodies of that file and [`lean4/ListedHistorySummary.lean`](lean4/ListedHistorySummary.lean) were compared and matched. The package file stays as history. `Aleph.LicensedFrames` still defines the same six names in its own section. [`fm/lean/Math/Tfqm/PregenConstructive.lean`](../../../../fm/lean/Math/Tfqm/PregenConstructive.lean) stays an independent structural-recursion algorithm; it was not ported.
- In `ANA-000-PREGEN/lean4`, `lake build ListedHistorySummary` on `leanprover/lean4:v4.33.0` exited 0. Each of `recon_of_fiberConstant`, `fiberConstant_of_recon`, `listed_history_report_criterion`, `recon_eq_none_iff`, `recon_eq_none_of_off_image`, `off_image_of_recon_eq_none`, `recon_unique`, and `listed_factor_exists` printed that it does not depend on any axioms. Lake printed `Build completed successfully (3 jobs)`. The `ListedHistorySummary` library root was then removed. The file was not built again after that removal.
- Cited the three decoder-domain theorems that are in `ImageFactorBridge`, and `realized_fiber_decode_iff` from `Obstruction`, where it is declared. `ANA000-DK` records the `ZeroEquivalence` coverage that was read and stays short of `PORTED`. `ANA000-G3` keeps `g3_not_transitive` and also cites `no_exact_labels_of_nontransitive`. `ANA000-U1` stays open unconditionally and records the sufficient `SnRenewal` package. A boundary with [`ANA-666-ONE`](../ANA-666-ONE/paper.md) was added. Dead `AnomalonCosmos` links named in the review were retargeted where a live declaration or the commit `4d1e6e58264779eabeadda9fa27fa1a9e8c8d2f4` was checked.

## 2026-12-15 — Education condensation and review repairs

- Condensed `education/README.md` and chapters `01`–`05` into [`docs/pre_genesis_teaching.md`](docs/pre_genesis_teaching.md). Copied `design_derivation_v0.md` and `analysis_derivation_v1.md` verbatim into [`docs/pre_genesis_primary_sources.md`](docs/pre_genesis_primary_sources.md), with a short index. Removed `education/` with `git rm -r`. Left [`docs/pre_genesis_sources_and_listed_history.md`](docs/pre_genesis_sources_and_listed_history.md) in place and retargeted live links.
- Corrected the `OWE-05` closure wording in [`paper.md`](paper.md), [`paper_claim_ledger.md`](paper_claim_ledger.md), and the levels that repeated the old criterion. `OWE-05` stays `OPEN`. Requirement B is stronger than Requirement A only through `inducedRel`, and Boolean completeness stays on the `oneOcc`/`d2` bridge.
- Set the rewriting status to "Host-side protocol specification over Pre-Genesis inscriptions." PG1 now distinguishes no successor from a self-transition. The eight strategies remain and are not stated as endogenous laws.
- Qualified the `(2, 1)` lex attainment and the chapter 04 pair-separation bound by the declared repair language, a fixed finite population, and preservation of earlier separations.
- Aligned the four grammar states on absent input, `""`, `<>`, and `{}`, and replaced the obsolete Genesis grammar path in [`grammar/pre_genesis.ebnf`](../ANA-051-PFP-SYMGAME/grammar/ANA-000-PREGEN/pre_genesis.ebnf).
- Added `PG_031`–`PG_040` and extended [`code/test/test_pre_genesis_grammar.py`](code/test/test_pre_genesis_grammar.py). `py -3.12` on [`code/check_pre_genesis.py`](code/check_pre_genesis.py) reported `PASS: 40 cases`. `pytest` on the grammar test reported `60 passed`. Lean was not compiled. `ListedHistorySummary.recon` was not changed.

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

- **Moved educational Pre-Genesis strand (`22` files) via `git mv`:** `education/001_pregenesis/` -> [`education/`](docs/pre_genesis_teaching.md).
- **Updated depth-sensitive Python repo-root lookup after moving from depth 2 to depth 5:**
  - `education/code/check_pre_genesis.py` — replaced fixed `HERE.parents[2]` with `_find_repo_root` scanning ancestor directories for `atlas/papers/000_genesis/code/grammar`.
- **Updated active navigation links:** [`../README.md`](../README.md), [`paper.md`](paper.md), and former top-level `education/README.md` (since retired), leaving historical provenance manifests, `dag/`, `000_genesis/`, and experimental logs untouched.
- **Local verification after move:** Checked `education/code/check_pre_genesis.py` and `education/code/tests/` (`pytest -q`).

## 2026-12-08 — Restructure `ANA-000-PREGEN` with Top-Level `levels/`, `docs/`, `grammar/`, and `rewriting/`

- **Composed primary sources and listed-history note:** Created [`docs/pre_genesis_sources_and_listed_history.md`](docs/pre_genesis_sources_and_listed_history.md) from [`education/sources/`](docs/pre_genesis_primary_sources.md) and the prior `education/docs/listed_history_summary_note.md`, replacing the prior `docs/u0_eschaton_archive/` placeholder and removing `education/docs/`.
- **Built and reviewed the original-system encyclopedia:** Created [`levels/`](levels/README.md) (`README.md` plus `01`–`05`) integrating the twelve exercises, the four discussions under `education/audio_transcripts/`, and [`grammar/pre_genesis.ebnf`](../ANA-051-PFP-SYMGAME/grammar/ANA-000-PREGEN/pre_genesis.ebnf), reviewed and approved through Team 1 and independent Team 2 opposition and sign-off before removing `education/levels/`.
- **Relocated grammar and rewriting directories directly under `ANA-000-PREGEN/`:** Moved `education/grammar/` to [`grammar/`](../ANA-051-PFP-SYMGAME/grammar/ANA-000-PREGEN/README.md) and `education/rewriting/` to [`rewriting/rewriting_strategies_pregen_wire.md`](../ANA-051-PFP-SYMGAME/rewriting/ANA-000-PREGEN/rewriting_strategies_pregen_wire.md), removed `education/curriculum/`, retained [`education/sources/`](docs/pre_genesis_primary_sources.md), `education/audio_transcripts/`, `education/code/`, `education/lean4/`, and chapters `01`–`05`, and updated `education/code/check_pre_genesis.py` (`PREGEN_ROOT / "grammar"`).
- **Updated referencing links:** Updated [`paper.md`](paper.md), [`../README.md`](../README.md), [`../ESTATE_INVENTORY.md`](../ESTATE_INVENTORY.md), [`../ANA-003-GEN/docs/u0_decision_memory/README.md`](../ANA-003-GEN/docs/u0_decision_memory/README.md), [`../ANA-004-WDP/docs/authorization_incompleteness/README.md`](../ANA-004-WDP/docs/authorization_incompleteness/README.md), and [`../../../../experiments/0_u0_u1_genesis_results/reading_path/01_one_report_two_futures.md`](../../../../experiments/0_u0_u1_genesis_results/reading_path/01_one_report_two_futures.md).

