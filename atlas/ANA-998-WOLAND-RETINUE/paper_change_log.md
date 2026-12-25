# ANA-998-WOLAND-RETINUE Change Log

**AuthorityEffect:** None.

| Date | Change | Author / Source |
| --- | --- | --- |
| `2026-12-13` | Initialized `ANA-998-WOLAND-RETINUE` layout (`code/`, `code/tests/`, `docs/`, `lean4/`, `paper.md`, `paper_claim_ledger.md`, `paper_change_log.md`). | Antigravity |

## 2026-12-13

Recorded the `W-RUN` gates in `fm/lean/Aleph/Woland/RetinueRun.lean` and in `code/check_retinue_run.py`. The runner now names `archive_gate_admitted` and `wave0_feeds_extraction`. The live suite names `live_mode_authorized`. The four repair kernels stay on disk and are not `W-RUN` results. Later waves stay closed.

The clean-checkout receipt keeps `w_run_certificate` false. That record is not a committed-source W-RUN certificate. Offline completion does not require live or archive authorization. A non-empty fallback, including `" "`, is compared with Lean `fallback != ""` and is not marked EXACT.

The ledger records `required_tests_complete = true` and `offline_scope_complete = true` for the registered offline commands. `live_scope_authorized`, `live_scope_complete`, and `archive_authorized` stay false. `w_run_allowed_archive` stays empty. That record is not a committed-source W-RUN certificate.

## 2026-12-25

Integrated RN-011..RN-022 (research nuggets) at their earned
classes. Finite witness mathematics for RN-011, RN-012, RN-013,
RN-016, RN-017 (definition plus finite join laws), RN-018 and
the finite atoms of RN-019 lives in
`src/omega_engine_v0/src/domain/witness.rs` with exhaustive unit
tests. RN-014 is `ResultExposure` in `domain::verification`;
RN-015 is the gate's `open_obligation` input and
`Terminal::ObligationOpen` in `domain::gate` (the Python gate
copies named in that module do not have the input yet); RN-020
is `TemplateAudit` in `domain::template` plus
`src/omega_engine_v0_runtime/templates/TEMPLATE_AUDIT.md`
enforced by the runtime `template_audit` test; RN-021/RN-022
are `domain::evaluation` and this folder's
`evaluation_ledger.md`. No Lean was added and no earlier wave
was opened. The RN-011..RN-022 rows were removed from
`experiments/research_nuggets.md`; the RN-018 witness section
in that file remains until the file's final deletion pass.
