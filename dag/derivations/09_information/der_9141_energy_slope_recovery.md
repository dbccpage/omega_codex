# DER-9141 · Energy compression and momentum-slope recovery

[Atlas claim ledger](../../../atlas/atlas_claim_ledger.md#der-9141) · [Derivation DAG](../../derivation_dag.json) · [Presentation and compression, DER-600](../../../atlas/atlas_claim_ledger.md#der-600).

The experiment supplies the rational Hamiltonian `H(q,p) = p²/(2m) + kq²/2`, a finite grid, and an identity or clamped momentum update. In the five-state fixture, `p = -1` and `p = 1` share energy `1/2` and have slopes `-1` and `1`. Identity updates preserve the observational equivalence. One clamped shift separates the pair, and the empty word leaves their readouts equal. The generic compression theorem uses a supplied `Compression` map that preserves updates and readouts.

[Lean source](../../../lean4/WitnessedDifference/EnergySlopeExperiment.lean) imports the canonical modules and the scoped Horner derivative proof. [Recorded axiom output](der_9141/evidence/lean_axioms.txt) covers the eight named results under Lean 4.33.0. [Historical Linux receipt](der_9141/evidence/linux_scaling_receipt.json) records the original bounded scaling experiment against baseline `4f1dcb2473269e29b13a7fb70654f09c721e003d`. Its axiom-output field is empty. Use the separate Lean command below to check the proof. The Hamiltonian and updates are supplied inputs.

## Replay from the repository root

```powershell
lake build PrimitiveDifference ZeroEquivalence WitnessedDifference.BehavioralQuotient OmegaCodex.Presentation WitnessedDifference.ActivationScore
$modules = @(
    'dag/derivations/09_information/f2_interval_domain/IntervalDomain'
    'dag/derivations/09_information/f2_minimum_polynomial/MinimumPolynomial'
)
foreach ($module in $modules) {
    $object = ".lake/build/lib/lean/$module.olean"
    New-Item -ItemType Directory -Force (Split-Path $object -Parent) | Out-Null
    lake env lean -o $object "$module.lean"
    if ($LASTEXITCODE) { throw "Lean dependency failed: $module" }
}
lake env lean lean4/WitnessedDifference/EnergySlopeExperiment.lean
cargo run --offline --locked --manifest-path code/rust/energy_slope_harness/Cargo.toml
```

The default Rust run checks the five-state fixture and four small grids, with 14,040 exhaustive pair comparisons. It computes one product table per small grid and checks the compressed image of every state in that table. It prints a JSON report to standard output. Pass a path after `--` to save the report, or pass `-- --scaling OUTPUT` for the original scaling ladder. The scaling guards check between grid runs. Linux process measurements use `/proc`. When those readings are unavailable, the report uses JSON `null`.

The finite comparison checks the supplied compression against full Moore recomputation and binds its conclusions to the tested grids and updates. [Rust harness](../../../code/rust/energy_slope_harness/src/main.rs) · [Fresh finite replay](der_9141/evidence/finite_replay.json) · [Lean receipt](lean_receipts/energy_slope_recovery_verification.json).
