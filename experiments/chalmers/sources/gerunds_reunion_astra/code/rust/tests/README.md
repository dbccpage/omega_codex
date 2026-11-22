# Rust regression used by the paper

The report-closure check runs the four existing repository tests in [the pinned test source](https://github.com/dbccpage/omega_codex/blob/c9665e6c62639af8194830772e49c2aa2526c7df/code/rust/checks/checks_g03/tests/test_report_closure.rs). Run it from the repository root.

```powershell
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g03 --test test_report_closure
```

The report-closure target exercises finite report contracts. The [encounter controls](encounter_controls.rs) separately exercise the existing Rust binary-box API and the case M timing and policy controls. The [independent report](../../../docs/derivations.md#independent-encounter-checks) records the standalone replay command, expected outcomes and limits.

The [Living Decision tests](living_decision.rs) reconstruct the Born weights, compare the cue-dependent policies and score the original inputs and sealed commands at Bob’s interlock. The [lamp and reserve tests](lamp_and_reserve.rs) exercise the [finite correction and energy case](../../../paper.md#the-lamp-and-the-ships-reserve). The [decision-review command](../../../scripts/README.md#decision-review-controls) replays the two changed suites and the exact Python controls. The [Living Decision gate](../../../scripts/README.md#lean-replay) also covers the unchanged encounter suite and the formal declarations.
