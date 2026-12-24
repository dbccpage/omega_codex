# ANA-998-WOLAND-RETINUE Change Log

**AuthorityEffect:** None.

| Date | Change | Author / Source |
| --- | --- | --- |
| `2026-12-13` | Initialized `ANA-998-WOLAND-RETINUE` layout (`code/`, `code/tests/`, `docs/`, `lean4/`, `paper.md`, `paper_claim_ledger.md`, `paper_change_log.md`). | Antigravity |

## 2026-12-13

Recorded the `W-RUN` gates in `fm/lean/Aleph/Woland/RetinueRun.lean` and in `code/check_retinue_run.py`. The runner now names `archive_gate_admitted` and `wave0_feeds_extraction`. The live suite names `live_mode_authorized`. The four repair kernels stay on disk and are not `W-RUN` results. Later waves stay closed.

The clean-checkout receipt keeps `w_run_certificate` false. That record is not a committed-source W-RUN certificate. Offline completion does not require live or archive authorization. A non-empty fallback, including `" "`, is compared with Lean `fallback != ""` and is not marked EXACT.

The ledger records `required_tests_complete = true` and `offline_scope_complete = true` for the registered offline commands. `live_scope_authorized`, `live_scope_complete`, and `archive_authorized` stay false. `w_run_allowed_archive` stays empty. That record is not a committed-source W-RUN certificate.
