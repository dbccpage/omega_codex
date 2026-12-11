#!/usr/bin/env pwsh
# omega.contract.v1 pre-push gate.
#
# Runs the REAL v1 contract corpus gate (omega_contracts/tests/v1_corpus_gate.rs)
# and exits with its status. This script is what `.git/hooks/pre-push` invokes;
# it was missing on disk, which made the hook fail (exit 64) on EVERY push
# regardless of contract state. Restoring it makes the gate actually gate.
#
# Emergency skip: set $env:OMEGA_SKIP_V1_GATE = '1' (prints a residual line so a
# caller can tell a skip from a pass).
#
# Exit codes: 0 pass or operator skip; 1 not a git repository; 3 cargo not on
# PATH; any other nonzero is the corpus gate's own failure.

$ErrorActionPreference = 'Continue'

if ($env:OMEGA_SKIP_V1_GATE -eq '1') {
    Write-Host 'v1 gate: SKIPPED (OMEGA_SKIP_V1_GATE=1).'
    Write-Output 'OMEGA_V1_GATE_RESIDUAL=SKIPPED_BY_OPERATOR'
    exit 0
}

$repoRoot = (git rev-parse --show-toplevel 2>$null)
if (-not $repoRoot) {
    [Console]::Error.WriteLine('v1 gate: REFUSED NOT_A_REPOSITORY: not inside a git work tree.')
    exit 1
}

if (-not (Get-Command cargo -ErrorAction SilentlyContinue)) {
    [Console]::Error.WriteLine('v1 gate: REFUSED CARGO_UNAVAILABLE: cargo not found on PATH; contracts not validated.')
    exit 3
}

Push-Location (Join-Path $repoRoot 'omega_engine/crates_rs')
try {
    # Single test binary: validates the active omega.contract.v1 corpus.
    cargo test -j 1 -p omega_contracts --test v1_corpus_gate --quiet
    $code = $LASTEXITCODE
}
finally {
    Pop-Location
}

if ($code -ne 0) {
    Write-Host "v1 gate: FAILED (exit $code) — a v1 contract did not validate." -ForegroundColor Red
}
exit $code
