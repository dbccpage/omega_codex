# Rust regression used by the paper

The report-closure check runs the four existing repository tests in [test_report_closure.rs](../../../../../code/rust/checks/checks_g03/tests/test_report_closure.rs). Run it from the repository root.

```powershell
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g03 --test test_report_closure
```

The report-closure target exercises finite report contracts. The [encounter controls](encounter_controls.rs) separately exercise the existing Rust binary-box API and the case M timing and policy controls. The [independent report](../../../derivations/encounter_falsification.md) records the standalone replay command, expected outcomes and limits.

The [Living Decision tests](living_decision.rs) reconstruct the Born weights, compare the cue-dependent policies and score the original inputs and sealed commands at Bob’s interlock. The [lamp and reserve tests](lamp_and_reserve.rs) exercise the [finite correction and energy case](../../../living_decisions/README.md). Run all three suites with the [Living Decision replay](../../../powershell/README.md#lean-replay).
