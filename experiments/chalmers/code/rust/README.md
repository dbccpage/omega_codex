# Rust Regression and Preserved Control Suites

**AuthorityEffect:** None.

This directory indexes the mainline and byte-preserved Rust regression suites referenced by [`../../paper.md`](../../paper.md) and [`../../paper_claim_ledger.md`](../../paper_claim_ledger.md) (`GR-01`, `GR-05`, `GR-06`). No duplicate Cargo crate is created inside `experiments/chalmers/`; executable workspace crates reside under `code/rust/` at the repository root, while historical Reunion test sources remain preserved byte-for-byte under [`../../sources/gerunds_reunion_astra/code/rust/tests/`](../../sources/gerunds_reunion_astra/code/rust/tests/README.md).

---

## 1. Mainline Report-Closure Regression (`checks_g03`)

- **Test target:** [`../../../../code/rust/src/checks/checks_g03/tests/test_report_closure.rs`](../../../../code/rust/src/checks/checks_g03/tests/test_report_closure.rs)
- **Spine implementation:** [`../../../../code/rust/src/spine/information/report_closure.rs`](../../../../code/rust/src/spine/information/report_closure.rs)
- **Checked scope (`GR-01`):** Exercises `4` finite report-closure and fiber-collision contract checks on agreed `Terms`.

Before starting any `cargo` command, check for active builds across worktrees (`Get-Process cargo, rustc, lake -ErrorAction SilentlyContinue`) and reuse a passing receipt when inputs and flags match. When clear, run from the repository root:

```powershell
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g03 --test test_report_closure
```

---

## 2. Byte-Preserved Reunion Rust Suites

Preserved at their pre-consolidation SHA-256 digests (verified offline by [`../../sources/gerunds_reunion_astra/tools/check_paper.py`](../../sources/gerunds_reunion_astra/tools/check_paper.py) and [`../python/check_unified_package.py`](../python/check_unified_package.py)):

| Preserved Suite | Path | Scope Checked on Declared Terms | Bound Receipt |
| --- | --- | --- | --- |
| **Encounter controls** | [`../../sources/gerunds_reunion_astra/code/rust/tests/encounter_controls.rs`](../../sources/gerunds_reunion_astra/code/rust/tests/encounter_controls.rs) | Binary-box API contracts, Case M spacelike timing bounds, and non-postselected policy scoring (`GR-05`). | [`lamp_module_replay.json`](../../sources/gerunds_reunion_astra/docs/evidence/lamp_module_replay.json) |
| **Living Decision (`15` tests)** | [`../../sources/gerunds_reunion_astra/code/rust/tests/living_decision.rs`](../../sources/gerunds_reunion_astra/code/rust/tests/living_decision.rs) | `T06` Born weights, cue-indexed crew policies, inclusive local choice deadlines vs final gate delivery deadlines, and scheduled-trial interlock scoring (`GR-06`). | [`decision_review_replay.json`](../../sources/gerunds_reunion_astra/docs/evidence/decision_review_replay.json) |
| **Lamp & reserve (`8` tests)** | [`../../sources/gerunds_reunion_astra/code/rust/tests/lamp_and_reserve.rs`](../../sources/gerunds_reunion_astra/code/rust/tests/lamp_and_reserve.rs) | Notice-transit (`3` vs `8` ticks) vs fixed latch (`9`), reserve balances (`6` vs `3`), and refusal-permitting consent vs stated premise truth (`GR-06`). | [`decision_review_replay.json`](../../sources/gerunds_reunion_astra/docs/evidence/decision_review_replay.json) |

See [`../../sources/gerunds_reunion_astra/code/rust/tests/README.md`](../../sources/gerunds_reunion_astra/code/rust/tests/README.md) and [`../../sources/gerunds_reunion_astra/scripts/README.md`](../../sources/gerunds_reunion_astra/scripts/README.md) for the historical standalone `rustc` replay invocations recorded in those receipts.

---

## Four-Point Claim Hygiene Summary

1. **What this index supports:** Exact source paths, offline reproduction commands, and SHA-256 receipt custody for `test_report_closure.rs` and the three preserved Reunion Rust control suites (`encounter_controls.rs`, `living_decision.rs`, `lamp_and_reserve.rs`).
2. **What this index does not support:** Passing finite Rust state-machine and interlock tests checks operational specification conformance rather than relativistic hardware accuracy or human lived experience.
3. **The narrowest defensible claim:** All preserved Rust test sources match their SHA-256 commitments in `decision_review_replay.json` and `lamp_module_replay.json`, and `checks_g03::test_report_closure` exercises mainline report-descent contracts offline.
4. **The next test needed:** If any Living Decision or Stage II/III interlock gate is selected for mainline promotion, port it into a dedicated crate test under `code/rust/src/checks/` with a fresh offline Cargo receipt.
