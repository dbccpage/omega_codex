# Rust regression used by the paper

The report-closure check runs the four existing repository tests in [test_report_closure.rs](../../../../../code/rust/checks/checks_g03/tests/test_report_closure.rs). Run it from the repository root.

```powershell
cargo test --offline --locked --manifest-path code/rust/Cargo.toml -p checks_g03 --test test_report_closure
```

This target exercises finite report-closure contracts. The proposed causal schedule and action policy are specified in the [revised encounter handoff](../../../codex_handoff_revised_encounter.md).
