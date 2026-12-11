#!/usr/bin/env pwsh
# C2-S2 pilot uncontracted-module refuse (opt-in / explicit invoke).
# Default: not wired into pre-push. Enable later via local_ci when ready.
#
# Human-only skip: $env:OMEGA_SKIP_C2S2_PILOT_GATE = '1'
# AuthorityEffect: None

$ErrorActionPreference = 'Continue'

if ($env:OMEGA_SKIP_C2S2_PILOT_GATE -eq '1') {
    Write-Host 'c2s2 pilot gate: SKIPPED (OMEGA_SKIP_C2S2_PILOT_GATE=1).'
    exit 0
}

$repoRoot = (git rev-parse --show-toplevel 2>$null)
if (-not $repoRoot) {
    Write-Warning 'c2s2 pilot gate: not a git repo; skipping.'
    exit 0
}

$py = $null
foreach ($cand in @('py -3.12', 'py -3', 'python')) {
    try {
        $null = Invoke-Expression "$cand -c `"import sys`"" 2>$null
        if ($LASTEXITCODE -eq 0) { $py = $cand; break }
    } catch {}
}
if (-not $py) {
    Write-Warning 'c2s2 pilot gate: Python not found; skipping.'
    exit 0
}

$env:PYTHONPATH = Join-Path $repoRoot 'omega_engine_py'
$report = Join-Path $repoRoot 'omega_engine/research/product_planning_office/sprints/sprint-oe-contract-002-s2/evidence/c2s2_pilot_gate_report.txt'

Push-Location $repoRoot
try {
    Invoke-Expression "$py -m omega_contracts.c2s2_uncontracted_refuse --report `"$report`""
    $code = $LASTEXITCODE
}
finally {
    Pop-Location
}

if ($code -ne 0) {
    Write-Host "c2s2 pilot gate: FAILED (exit $code) — pilot rust_binding missing." -ForegroundColor Red
    exit $code
}

Write-Host 'c2s2 pilot gate: PASS'
exit 0
