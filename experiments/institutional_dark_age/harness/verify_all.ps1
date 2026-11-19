param(
    [string]$ExperimentRoot = (Split-Path -Parent $PSScriptRoot),
    [string]$OmegaRepoRoot = (Split-Path -Parent (Split-Path -Parent (Split-Path -Parent $PSScriptRoot)))
)

$ErrorActionPreference = "Stop"

# Read raw secret from .env purely in memory for negative leak scanning, then strip env var
$envFile = Join-Path $OmegaRepoRoot ".env"
$apiSecret = $null
if (Test-Path $envFile) {
    foreach ($line in Get-Content $envFile) {
        if ($line -match '^\s*OPENAI_API_KEY\s*=\s*(.+?)\s*$') {
            $apiSecret = $Matches[1].Trim('"', "'")
            break
        }
    }
}
Remove-Item Env:\OPENAI_API_KEY -ErrorAction SilentlyContinue

$receiptDir = Join-Path $ExperimentRoot "receipts"
$checks = [ordered]@{}

# 1. code/cognitive_warfare offline Rust tests (new institutional_dark_age + papers_009_011 suite)
$env:CARGO_INCREMENTAL = "0"
$env:CARGO_PROFILE_DEV_DEBUG = "0"
$cwDir = Join-Path $OmegaRepoRoot "code\cognitive_warfare"
Push-Location $cwDir
$cwTestOut = (cargo test --offline --test institutional_dark_age --test papers_009_011 2>&1 | Out-String)
$cwTestExit = $LASTEXITCODE
$cwBinOut = (cargo check --offline --bins 2>&1 | Out-String)
$cwBinExit = $LASTEXITCODE
Pop-Location

$checks["cognitive_warfare_rust"] = [ordered]@{
    test_exit_code = $cwTestExit
    bin_check_exit_code = $cwBinExit
    institutional_dark_age_passed = ($cwTestOut -match "8 passed; 0 failed")
    papers_009_011_passed = ($cwTestOut -match "23 passed; 0 failed")
    passed = ($cwTestExit -eq 0 -and $cwBinExit -eq 0 -and ($cwTestOut -match "8 passed; 0 failed") -and ($cwTestOut -match "23 passed; 0 failed"))
}

# 2. Lean 4.33.0 core check via `lake env lean` against repo root
Push-Location $OmegaRepoRoot
$lean1Out = (lake env lean (Join-Path $ExperimentRoot "lean4\InstitutionalCorrectionModel.lean") 2>&1 | Out-String)
$lean1Exit = $LASTEXITCODE
$lean2Out = (lake env lean (Join-Path $ExperimentRoot "lean4\ObserverCompletionModel.lean") 2>&1 | Out-String)
$lean2Exit = $LASTEXITCODE
Pop-Location
$leanCombined = $lean1Out + "`n" + $lean2Out
$hasChoice = ($leanCombined -match "Classical\.choice")
$hasSorry = ($leanCombined -match "sorryAx")
$hasNative = ($leanCombined -match "Lean\.ofReduceBool")
$axiomLines = ($leanCombined -split "`r?`n") | Where-Object { $_ -match "depends on axioms:|does not depend on any axioms" }
$checks["lean4_experiment_modules"] = [ordered]@{
    inst_exit_code = $lean1Exit
    obs_exit_code = $lean2Exit
    classical_choice = $hasChoice
    sorry_ax = $hasSorry
    of_reduce_bool = $hasNative
    theorem_axiom_lines = @($axiomLines)
    passed = ($lean1Exit -eq 0 -and $lean2Exit -eq 0 -and (-not $hasChoice) -and (-not $hasSorry) -and (-not $hasNative))
}

# 3. Optional local Python replay verification if raw scripts exist under git-ignored runs/python_replays/
$pyReplayDir = Join-Path $ExperimentRoot "runs\python_replays"
$pyRunOk = $true
$pyDetails = [ordered]@{}
if (Test-Path (Join-Path $pyReplayDir "finite_checks.py")) {
    Push-Location $pyReplayDir
    $fcOut = (python finite_checks.py 2>&1 | Out-String)
    $fcExit = $LASTEXITCODE
    Pop-Location
    $pyDetails["finite_checks_exit"] = $fcExit
    if ($fcExit -ne 0) { $pyRunOk = $false }
}
foreach ($ps in @("ast01.py", "run_ast08_falsifiers.py", "repair01_retry.py", "repair01_plans.py")) {
    $pp = Join-Path $pyReplayDir $ps
    if (Test-Path $pp) {
        $o = (python $pp 2>&1 | Out-String)
        $e = $LASTEXITCODE
        $pyDetails[$ps] = $e
        if ($e -ne 0) { $pyRunOk = $false }
    }
}
$checks["optional_runs_python_replays"] = [ordered]@{
    present = ($pyDetails.Count -gt 0)
    details = $pyDetails
    passed = $pyRunOk
}

# 4. Zero-Python tracking discipline check inside experiments/institutional_dark_age/ (excluding git-ignored runs/)
$trackedPy = Get-ChildItem -Path $ExperimentRoot -Recurse -File -Filter "*.py" | Where-Object { $_.FullName -notmatch "\\(runs|cache)\\" }
$checks["zero_tracked_python_in_experiment"] = [ordered]@{
    unexpected_py_files = @($trackedPy | Select-Object -ExpandProperty FullName)
    passed = ($trackedPy.Count -eq 0)
}

# 5. Secret / credential leak scan across tracked files in experiments/institutional_dark_age/
$secretHits = @()
$allFiles = Get-ChildItem -Path $ExperimentRoot -Recurse -File | Where-Object { $_.FullName -notmatch "\\(runs|cache|target|\.lake|__pycache__)\\" }
foreach ($f in $allFiles) {
    $raw = Get-Content -Raw -Path $f.FullName -ErrorAction SilentlyContinue
    if ($null -eq $raw) { continue }
    if ($apiSecret -and $raw.Contains($apiSecret)) {
        $secretHits += "EXACT_KEY:$($f.FullName)"
    }
    if ($raw -cmatch '(?<![A-Za-z0-9_-])sk-[A-Za-z0-9_-]{20,}' -or $raw -cmatch 'Bearer\s+[A-Za-z0-9_.-]{15,}') {
        $secretHits += "PATTERN:$($f.FullName)"
    }
}
$checks["secret_scan"] = [ordered]@{
    scanned_files = $allFiles.Count
    hits = $secretHits
    passed = ($secretHits.Count -eq 0)
}

# 6. Authored prose vocabulary check
$vocabTargets = @(
    (Join-Path $ExperimentRoot "README.md"),
    (Join-Path $ExperimentRoot "ROUND1_REPORT.md"),
    (Join-Path $ExperimentRoot "RETURN_REPORT.md"),
    (Join-Path $ExperimentRoot "INTEGRATION_CANDIDATES.md"),
    (Join-Path $ExperimentRoot "adjudication\ASSUMPTION_LEDGER.md"),
    (Join-Path $ExperimentRoot "adjudication\CLAIM_LEDGER.md"),
    (Join-Path $ExperimentRoot "derivations\WORKFLOW_VS_MATH_DEPENDENCIES.md"),
    (Join-Path $ExperimentRoot "derivations\CAND-01_institutional_issuance_and_carried_retry.md"),
    (Join-Path $ExperimentRoot "derivations\CAND-02_archive_custody_correspondence_and_access.md"),
    (Join-Path $ExperimentRoot "derivations\CAND-03_constrained_observer_completion_hierarchy.md"),
    (Join-Path $ExperimentRoot "derivations\CAND-04_capability_diagnosis_vs_repair_limits.md")
)
$vocabWarnings = @()
$banRegex = '\b(presupposition|known condition|first principles|transcendental|foundational|fundamental|fundamentally|GTOC|flawless|weaponized)\b'
foreach ($vf in $vocabTargets) {
    if (-not (Test-Path $vf)) { continue }
    $linenum = 0
    foreach ($ln in (Get-Content -Path $vf)) {
        $linenum++
        if ($ln -match 'never "admission"|not "admission"|terms_not_admission') { continue }
        if ($ln -match $banRegex) {
            $vocabWarnings += "$($vf):L$($linenum):$($Matches[0])"
        }
        if ($ln -match '\bproves\b' -and $ln -notmatch '`') {
            $vocabWarnings += "$($vf):L$($linenum):bare_proves"
        }
    }
}

$allPassed = $true
foreach ($k in $checks.Keys) {
    if (-not $checks[$k].passed) { $allPassed = $false }
}

$summary = [ordered]@{
    schema = "final-verification-summary/2"
    timestamp_utc = (Get-Date).ToUniversalTime().ToString("o")
    all_passed = $allPassed
    checks = $checks
    vocab_warnings = $vocabWarnings
}
$summaryPath = Join-Path $receiptDir "final_verification_summary.json"
$summary | ConvertTo-Json -Depth 8 | Set-Content -Encoding UTF8 $summaryPath

Write-Output "ALL_PASSED=$allPassed"
foreach ($k in $checks.Keys) {
    Write-Output "$k => $($checks[$k].passed)"
}
Write-Output "VOCAB_WARNINGS=$($vocabWarnings.Count)"
if ($vocabWarnings.Count -gt 0) {
    $vocabWarnings -join "`n"
}
if (-not $allPassed) { exit 1 }
