$ErrorActionPreference = "Stop"

# Strip API keys so offline verification requires zero credentials.
Remove-Item Env:OPENAI_API_KEY -ErrorAction SilentlyContinue
$env:CARGO_INCREMENTAL = "0"
$env:CARGO_PROFILE_DEV_DEBUG = "0"

$RepoRoot = (Resolve-Path (Join-Path $PSScriptRoot "..\..\..\..")).Path
Push-Location $RepoRoot
try {
    Write-Output "=== [1/5] Lean 4.33.0 Core Check & Axiom Audit ==="
    $leanOut = & lake env lean "experiments/swarm3/tfq2520_vector_pilot/lean4/ObserverPresheafPilot.lean" 2>&1
    if ($LASTEXITCODE -ne 0) {
        $leanOut | ForEach-Object { Write-Output $_ }
        throw "Lean verification failed with exit $LASTEXITCODE"
    }
    $leanText = ($leanOut | Out-String)
    if ($leanText -match "sorryAx|Classical\.choice|Lean\.ofReduceBool") {
        Write-Output $leanText
        throw "Forbidden Lean axiom detected (sorryAx / Classical.choice / ofReduceBool)"
    }
    $axiomLines = ($leanOut | Where-Object { $_ -match "depends on axioms:|does not depend on any axioms" })
    Write-Output "Verified theorems with clean axioms: $($axiomLines.Count)"

    Write-Output "`n=== [2/5] Zero-Float Exact Rational Rust Tests ==="
    & cargo test --offline --manifest-path "experiments/swarm3/tfq2520_vector_pilot/rust/Cargo.toml"
    if ($LASTEXITCODE -ne 0) {
        throw "Cargo test failed with exit $LASTEXITCODE"
    }

    Write-Output "`n=== [3/5] Rust Host Counterexample Probe Negative Control ==="
    $probe1 = & cargo run --offline --quiet --manifest-path "experiments/swarm3/tfq2520_vector_pilot/rust/Cargo.toml" --bin pilot_probe -- round1-naive 2>&1
    if ($LASTEXITCODE -eq 0) {
        throw "Expected pilot_probe round1-naive to exit non-zero"
    }
    Write-Output "Round 1 host failure reproduced (exit=$LASTEXITCODE): $probe1"
    $probe2 = & cargo run --offline --quiet --manifest-path "experiments/swarm3/tfq2520_vector_pilot/rust/Cargo.toml" --bin pilot_probe -- round2-verified 2>&1
    if ($LASTEXITCODE -ne 0) {
        throw "pilot_probe round2-verified failed with exit $LASTEXITCODE"
    }
    Write-Output "Round 2 host check passed (exit=0): $probe2"

    Write-Output "`n=== [4/5] Woland Trial, Self-Digestion, Operad Contract, Secrets & Claim Hygiene ==="
    $anomalonPy = "C:\Users\a343o\source\repos\anomalon\.venv\Scripts\python.exe"
    & $anomalonPy "experiments/swarm3/tfq2520_vector_pilot/harness/verify_operad_contracts.py"
    if ($LASTEXITCODE -ne 0) {
        throw "Operad/Claim-Hygiene verification failed with exit $LASTEXITCODE"
    }

    Write-Output "`n=== [5/5] Summary ==="
    Write-Output "ALL PILOT CHECKS PASSED"
}
finally {
    Pop-Location
}
