# ANA-998-WOLAND-RETINUE Claim Ledger

- **Level ID:** `ANA-998`
- **Status:** The rows below explain checks. They are not a committed-source `W-RUN` certificate. Later waves stay closed.
- **AuthorityEffect:** None.
- **Owner:** [`fm/lean/Aleph/Woland/RetinueRun.lean`](../../../../fm/lean/Aleph/Woland/RetinueRun.lean)
- **Python control:** [`code/check_retinue_run.py`](code/check_retinue_run.py)

The active crosswalk rows are in [`../canonical_aleph_claim_crosswalk.tsv`](../canonical_aleph_claim_crosswalk.tsv). The unified spine ledger stops at `ANA-004`. These claims are not rows in that spine.

| Claim ID | Claim | Lean declaration | Shipped function | Status |
| --- | --- | --- | --- | --- |
| `ANA998-ARCHIVE` | Archive admission is exact equality with `FULL` and `l4`. `FULL ` and `l4 ` are refused. | `Aleph.Woland.exact_full_l4`, `trailing_completeness_refused`, `trailing_stop_refused` | `archive_gate_admitted` | `CHECKED` |
| `ANA998-FAMILY` | The recorded free-model list has a family other than `meta`. A pool of `meta/` ids has none. | `recorded_models_differ_in_family`, `same_family_pool_refuses` | `pick_different_family` | `CHECKED` |
| `ANA998-LIVE` | Mode `live` is not authorized. Mode `offline` is. | `live_mode_refused`, `offline_mode_authorized` | `live_mode_authorized` | `CHECKED` |
| `ANA998-FUGU` | A missing base yields `fugu-ultra-v2.0: FUGU_BASE_URL is not set in .env`. A non-empty fallback is a failure and is not requested. | `missing_fugu_base_names_the_variable`, `nonempty_fallback_rejected` | `run_offline` | `CHECKED` |
| `ANA998-HELD` | The two held-out Woland notes are not members of `wave0Paths`. | `held_002_not_in_wave0`, `held_003_not_in_wave0` | `wave0_feeds_extraction` | `CHECKED` |
| `ANA998-EMPTY` | `W-RUN` allows no archive path. | `wRun_allows_no_archive` | ledger cell `none` | `CHECKED` |
| `ANA998-KERNELS` | The four repair kernels are imported and were not run by `W-RUN`. | `AdditiveRepair`, `ProjectionCertificate`, `DirectedSystem`, `GradedFactorization` | none in this wave | `ON_DISK` |
| `ANA998-LATER` | Waves after `W-RUN` are not marked passed by this paper. | none | none | `CLOSED` |
| `ANA998-LOCAL` | The Rust receipt with `dirty_worktree` true is a reported local execution, not a committed-source W-RUN certificate. | none | `w-run-closure.json` | `NOT_A_CERTIFICATE` |

`CHECKED` means the Lean declaration reduces and `check_retinue_run.py` calls the shipped function. It does not mean a later wave ran.
