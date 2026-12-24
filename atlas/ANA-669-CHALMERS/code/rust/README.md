# Rust Regression and Preserved Control Suites

**AuthorityEffect:** None.

Indexes the mainline and byte-preserved Rust suites referenced by [`../../paper.md`](../../paper.md) and [`../../paper_claim_ledger.md`](../../paper_claim_ledger.md) (`GR-01`, `GR-05`, `GR-06`). Executable crates live under root `code/rust/` (no duplicate crate in `experiments/ana_000_to_chalmers/`); Reunion test sources stay byte-preserved under [`../../sources/gerunds_reunion_astra/code/rust/tests/`](../../sources/gerunds_reunion_astra/code/rust/tests/README.md).

---

## 1. Mainline Report-Closure Regression (`checks_g03`)

- **Test target:** [`../../../../code/rust/checks/checks_g03/tests/test_report_closure.rs`](../../../../code/rust/checks/checks_g03/tests/test_report_closure.rs)
- **Spine:** [`../../../../code/rust/math/information_theory/information/report_closure.rs`](../../../../code/rust/math/information_theory/information/report_closure.rs)
- **Scope (`GR-01`):** `4` finite report-closure and fiber-collision contract checks on agreed `Terms`.

Check active builds (`Get-Process cargo, rustc, lake -ErrorAction SilentlyContinue`), reuse matching receipts, or run from repository root when explicit availability is confirmed:

```powershell
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g03 --test test_report_closure
```

### Promoted Mainline Chalmers Rust Regression Suites (`code/rust/checks/`)

Note: PR #599 flattened the checks layout to `code/rust/checks/` (removing the extra `src/` nesting). The mainline Chalmers suites currently live at:

| Suite (`Crate`) | Path | Scope on Declared `Terms` |
| --- | --- | --- |
| **`test_chalmers_s2_dag_provenance` (`checks_g03`)** | [`../../../../code/rust/checks/checks_g03/tests/test_chalmers_s2_dag_provenance.rs`](../../../../code/rust/checks/checks_g03/tests/test_chalmers_s2_dag_provenance.rs) | Slice 2 DAG declaration-use provenance & ready obligations (`OWE-10710`..`10712`, `OWE-11005`). |
| **`test_chalmers_path1_path2_mainline` (`checks_g07`)** | [`../../../../code/rust/checks/checks_g07/tests/test_chalmers_path1_path2_mainline.rs`](../../../../code/rust/checks/checks_g07/tests/test_chalmers_path1_path2_mainline.rs) | Exact rational `SO(4, Q)` Regge holonomy (`DER-16574`) and junction (`DER-16573`). |
| **`test_chalmers_paths3_to_5_mainline` (`checks_g07`)** | [`../../../../code/rust/checks/checks_g07/tests/test_chalmers_paths3_to_5_mainline.rs`](../../../../code/rust/checks/checks_g07/tests/test_chalmers_paths3_to_5_mainline.rs) | Paths 3–5 mainline integration replay (`DER-16575`–`DER-16578`). |
| **`test_chalmers_s3_joint_lorentzian_spinor` (`checks_g07`)** | [`../../../../code/rust/checks/checks_g07/tests/test_chalmers_s3_joint_lorentzian_spinor.rs`](../../../../code/rust/checks/checks_g07/tests/test_chalmers_s3_joint_lorentzian_spinor.rs) | Exact zero-float replay for Slice 3 `DER-16579` (24-cell `(3,1)` inertia, `Spin(2)` lift, `proper_image`). |
| **`test_chalmers_mainline_mutations` (`checks_g09`)** | [`../../../../code/rust/checks/checks_g09/tests/test_chalmers_mainline_mutations.rs`](../../../../code/rust/checks/checks_g09/tests/test_chalmers_mainline_mutations.rs) | Hostile mutation and boundary controls for mainline Chalmers modules. |

---

## 2. Byte-Preserved Reunion Rust Suites

Verified against committed SHA-256 digests by [`check_paper.py`](../../sources/gerunds_reunion_astra/tools/check_paper.py) and [`check_unified_package.py`](../python/check_unified_package.py) (standalone `rustc` invocations in [`tests/README.md`](../../sources/gerunds_reunion_astra/code/rust/tests/README.md) and [`scripts/README.md`](../../sources/gerunds_reunion_astra/scripts/README.md)):

| Preserved Suite | Path | Scope on Declared Terms | Bound Receipt |
| --- | --- | --- | --- |
| **Encounter controls** | [`encounter_controls.rs`](../../sources/gerunds_reunion_astra/code/rust/tests/encounter_controls.rs) | Binary-box contracts, Case M timing, non-postselected scoring (`GR-05`). | [`lamp_module_replay.json`](../../sources/gerunds_reunion_astra/docs/evidence/lamp_module_replay.json) |
| **Living Decision (`15`)** | [`living_decision.rs`](../../sources/gerunds_reunion_astra/code/rust/tests/living_decision.rs) | `T06` Born weights, cue-indexed policies, inclusive vs final deadlines, interlocks (`GR-06`). | [`decision_review_replay.json`](../../sources/gerunds_reunion_astra/docs/evidence/decision_review_replay.json) |
| **Lamp & reserve (`8`)** | [`lamp_and_reserve.rs`](../../sources/gerunds_reunion_astra/code/rust/tests/lamp_and_reserve.rs) | Notice-transit (`3` vs `8` ticks) vs latch (`9`), reserves (`6` vs `3`), refusal consent (`GR-06`). | [`decision_review_replay.json`](../../sources/gerunds_reunion_astra/docs/evidence/decision_review_replay.json) |

---

## Four-Point Claim Hygiene Summary

1. **Supports:** Exact paths, offline commands, and SHA-256 custody for `test_report_closure.rs` and the three Reunion suites (`encounter_controls.rs`, `living_decision.rs`, `lamp_and_reserve.rs`).
2. **Does not support:** Operational Rust contract checks do not verify relativistic hardware accuracy or human lived experience.
3. **Narrowest claim:** Preserved Rust sources match their committed SHA-256 hashes in the replay receipts, and `checks_g03::test_report_closure` exercises mainline report-descent contracts offline.
4. **Next test needed:** Port any Living Decision or Stage II/III interlock gate selected for promotion into `code/rust/checks/` with a fresh offline Cargo receipt.
