# ANA-998: Woland Retinue — The Finished W-RUN Record

- **Level ID:** `ANA-998`
- **Status:** `W-RUN` is not a committed-source certificate. The next `wave_id` stays closed.
- **Reading order:** This paper follows the Moscow distillation runner. Reading order is not a proof dependency.
- **Canonical owner:** [`fm/lean/Aleph/Woland`](../../../../fm/lean/Aleph/Woland/README.md). This paper explains. It does not own a second engine.
- **Shipped runner:** [`matryoshka_distill.py`](../../../../experiments/anomalon/omega_engine_moscow/analyze_routine/matryoshka_distill.py) at `RUNNER_VERSION = "v1.3"`, and [`woland_live_suite.py`](../../../../experiments/anomalon/omega_engine_moscow/analyze_routine/woland_live_suite.py).
- **Schedule:** [`WOLAND_RETINUE_DONE.md`](../../../../experiments/anomalon/omega_engine_moscow/analyze_routine/WOLAND_RETINUE_DONE.md). Invariants stay in [`MATRYOSHKA_PLAN.md`](../../../../experiments/anomalon/omega_engine_moscow/analyze_routine/MATRYOSHKA_PLAN.md).
- **AuthorityEffect:** None.

The executable check is [`code/check_retinue_run.py`](code/check_retinue_run.py). It calls the shipped functions. The Lean file [`RetinueRun.lean`](../../../../fm/lean/Aleph/Woland/RetinueRun.lean) records the same decisions on strings.

---

## 1. What W-RUN built

`W-RUN` exercises the distillation runner offline. The ledger records `required_tests_complete = true` and `offline_scope_complete = true` because the registered offline commands passed. That record is not a committed-source W-RUN certificate. The allowed-archive cell for `W-RUN` is `none`. Live mode and archive moves stay unauthorized. Those permissions are not part of offline completion.

The Rust receipt at `src/omega_engine/woland/receipts/w-run-closure.json` records the clean checkout and keeps `w_run_certificate` false. That record is not a committed-source W-RUN certificate. `T-W-RUN-023` stays `blocked` because live mode is not run. `--mode live` returns 2 and does not call a provider. Held-out `woland/002_first_consolidation.md` and `woland/003_kwik_kwio_and_matryoshka_design.md` are not Wave 0 extraction inputs when they are presented. A path that is not presented stays not encountered.

```text
archiveAdmitted completeness stopAfter :=
  completeness = "FULL" ∧ stopAfter = "l4"

liveModeAuthorized mode :=
  mode = "offline"
```

A trailing space on either archive field is a refusal before the authorization message. Exact `FULL` and `l4` still does not authorize a move: the refusal contains `Complete is not Authorized`. A non-empty fallback, including a single space, is a refusal under the same rule as Lean `fallback != ""`. The comparison does not strip the string. An empty `FUGU_BASE_URL` raises `fugu-ultra-v2.0: FUGU_BASE_URL is not set in .env` before a socket. An offline mock bout records HTTP calls as 0.

## 2. Family split

Python `model_family` is the stripped, lowercased prefix before the first `/`. On the recorded free-model list, `meta/muse-ember-1.1:free` and `nvidia/nemotron-3.5-super-vl:free` differ. A pool whose ids are `meta/muse-ember-1.1:free` and `meta/other` has no other family.

Lean `modelFamily` classifies those recorded ids, and `meta/other`, by whole-string equality. It returns `""` for every other id. It does not decode a general UTF-8 prefix. The general split stays in the shipped Python function.

## 3. Kernels on disk that W-RUN does not run

These modules are imported by the Aleph aggregate. Their theorems are not `W-RUN` results.

| Module | What it states | What it does not state |
| --- | --- | --- |
| `AdditiveRepair.lean` | Integer replacement changes the aggregate by `fresh - old` when `old` occurs. | A rounded floating-point repair. |
| `ProjectionCertificate.lean` | A supplied certificate implies the idempotent, image, and class laws it already stores. | Existence of a projection, a basis, a norm, or a canonical map. `certificateCorrect_is_not_existence_claim` restates its hypothesis. |
| `DirectedSystem.lean` | A finite directed index with compatible report and demand maps can carry an obstruction section. | That such a section exists for a Moscow archive. |
| `GradedFactorization.lean` | One depth-indexed obstruction blocks a factor through that report. | An iterated `Joint` across changing codomains. |

## 4. What this paper does not claim

- It does not claim that `W-000` or any later wave passed.
- It does not claim that `_archive/live_remainder_20261213` is a distillation. That custody record says `NOT_A_DISTILLATION`.
- It does not claim that `woland_v013` implements every historical behavior.
- It does not authorize an archive move. `wRunAllowedArchive` is the empty list.
- It does not assign a version after v013.

The near miss is the string `FULL ` beside the string `FULL`, with stop `l4` in both cases. The first is refused. The second is admitted. That comparison is equality of strings. It is not a theorem about the files inside an archive.
