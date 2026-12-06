param(
    [string]$ExperimentRoot = (Split-Path -Parent $PSScriptRoot),
    [string]$OmegaRepoRoot = (git -C $PSScriptRoot rev-parse --show-toplevel),
    [switch]$RecordReceipt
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

function Test-LeanAxiomOutput {
    param(
        [string]$RawOutput,
        [int]$ExitCode,
        [string[]]$ExpectedDecls,
        [string[]]$AllowedAxioms = @("propext", "Quot.sound")
    )

    $hasError = ($ExitCode -ne 0) -or ($RawOutput -match '(?m): error:')
    # Join multi-line bracketed lists like `[propext,\r\n Quot.sound]` onto a single line
    $normalized = [regex]::Replace(($RawOutput -replace "`r`n", "`n"), '(?s)\[([^\]]*)\]', {
        param($m)
        $tokens = ($m.Groups[1].Value -split '[\s,]+') | Where-Object { $_ -ne "" }
        "[" + ($tokens -join ", ") + "]"
    })

    $reported = [ordered]@{}
    $duplicates = @()
    $normalizedLines = @()

    foreach ($line in ($normalized -split "`n")) {
        if ($line -match "'([^']+)' depends on axioms: \[([^\]]*)\]") {
            $decl = $Matches[1]
            $axTokens = @(($Matches[2] -split '[\s,]+') | Where-Object { $_ -ne "" })
            if ($reported.Contains($decl)) {
                $duplicates += $decl
            } else {
                $reported[$decl] = $axTokens
            }
            $normalizedLines += "'$decl' depends on axioms: [$($axTokens -join ', ')]"
        } elseif ($line -match "'([^']+)' does not depend on any axioms") {
            $decl = $Matches[1]
            if ($reported.Contains($decl)) {
                $duplicates += $decl
            } else {
                $reported[$decl] = @()
            }
            $normalizedLines += "'$decl' does not depend on any axioms"
        }
    }

    $missing = @($ExpectedDecls | Where-Object { -not $reported.Contains($_) })
    $unexpected = @($reported.Keys | Where-Object { $ExpectedDecls -notcontains $_ })
    $disallowed = @()
    foreach ($decl in $reported.Keys) {
        foreach ($ax in $reported[$decl]) {
            if ($AllowedAxioms -notcontains $ax) {
                $disallowed += "${decl}:${ax}"
            }
        }
    }

    $passed = (-not $hasError) -and
        ($duplicates.Count -eq 0) -and
        ($missing.Count -eq 0) -and
        ($unexpected.Count -eq 0) -and
        ($disallowed.Count -eq 0) -and
        ($reported.Count -eq $ExpectedDecls.Count)

    return [ordered]@{
        passed = $passed
        has_error = $hasError
        reported_count = $reported.Count
        expected_count = $ExpectedDecls.Count
        missing = $missing
        unexpected = $unexpected
        duplicates = $duplicates
        disallowed = $disallowed
        normalized_lines = $normalizedLines
    }
}

$receiptDir = Join-Path $ExperimentRoot "receipts"
$runsDir = Join-Path $ExperimentRoot "runs"
if (-not (Test-Path $runsDir)) { New-Item -ItemType Directory -Force -Path $runsDir | Out-Null }
$checks = [ordered]@{}

# 1. code/rust/src/cognitive_warfare offline Rust tests (institutional_dark_age + papers_009_011)
$env:CARGO_INCREMENTAL = "0"
$env:CARGO_PROFILE_DEV_DEBUG = "0"
$cwDir = Join-Path $OmegaRepoRoot "code\rust\src\cognitive_warfare"
Push-Location $cwDir
$cwTestOut = (cargo test --offline --test institutional_dark_age --test papers_009_011 2>&1 | Out-String)
$cwTestExit = $LASTEXITCODE
$cwBinOut = (cargo check --offline --bins 2>&1 | Out-String)
$cwBinExit = $LASTEXITCODE
Pop-Location

$instPassedCount = $null
$instFailedCount = $null
if ($cwTestOut -match '(?s)Running tests[\\/]institutional_dark_age\.rs.*?test result: ok\. (\d+) passed; (\d+) failed;') {
    $instPassedCount = [int]$Matches[1]
    $instFailedCount = [int]$Matches[2]
}
$papersPassedCount = $null
$papersFailedCount = $null
if ($cwTestOut -match '(?s)Running tests[\\/]papers_009_011\.rs.*?test result: ok\. (\d+) passed; (\d+) failed;') {
    $papersPassedCount = [int]$Matches[1]
    $papersFailedCount = [int]$Matches[2]
}

$checks["cognitive_warfare_rust"] = [ordered]@{
    test_exit_code = $cwTestExit
    bin_check_exit_code = $cwBinExit
    institutional_dark_age_passed_count = $instPassedCount
    institutional_dark_age_failed_count = $instFailedCount
    papers_009_011_passed_count = $papersPassedCount
    papers_009_011_failed_count = $papersFailedCount
    passed = ($cwTestExit -eq 0 -and $cwBinExit -eq 0 -and
        $null -ne $instPassedCount -and $instPassedCount -ge 12 -and $instFailedCount -eq 0 -and
        $null -ne $papersPassedCount -and $papersPassedCount -ge 23 -and $papersFailedCount -eq 0)
}

# 2. Lean 4.33.0 core check via `lake env lean` with strict axiom & declaration gate + negative controls
$expectedInstDecls = @(
    "Experiment.InstitutionalCorrectionModel.witness_band_M_falsifies_unticked_B",
    "Experiment.InstitutionalCorrectionModel.desk_coarsening_factors_cut1_to_cut2",
    "Experiment.InstitutionalCorrectionModel.cut1_recovers_both",
    "Experiment.InstitutionalCorrectionModel.cut2_recovers_A_splits_B",
    "Experiment.InstitutionalCorrectionModel.cut3_splits_both",
    "Experiment.InstitutionalCorrectionModel.cut2_plus_tab_recovers_B",
    "Experiment.InstitutionalCorrectionModel.cut3_plus_tab_still_obstructs_both",
    "Experiment.InstitutionalCorrectionModel.hStar_M_cut2_separation_of_statuses",
    "Experiment.InstitutionalCorrectionModel.capability_diagnosis_indistinguishable_from_public_sort",
    "Experiment.InstitutionalCorrectionModel.credit_zero_defeats_grant_only_diagnosis",
    "Experiment.InstitutionalCorrectionModel.stale_keep_refutes_schema_diagnosis",
    "Experiment.InstitutionalCorrectionModel.retry_carries_tab_across_denial_and_erased_fails",
    "Experiment.InstitutionalCorrectionModel.archive_three_way_separation",
    "Experiment.InstitutionalCorrectionModel.pre_retry_handoff_branch_and_leaked_note_separation",
    "Experiment.InstitutionalCorrectionModel.protected_root_catches_coherent_store_forgery"
)

$expectedObsDecls = @(
    "CognitiveWarfare.ObserverCompletion.panel_decodes_iff_covers_unresolved",
    "CognitiveWarfare.ObserverCompletion.two_case_strict_vs_signedOff",
    "CognitiveWarfare.ObserverCompletion.pair_covered_locally_yet_jointly_banned",
    "CognitiveWarfare.ObserverCompletion.pair_covered_mutation_probe2_eq_target_solvable",
    "CognitiveWarfare.ObserverCompletion.adaptive_tree_factors_through_union_panel",
    "CognitiveWarfare.ObserverCompletion.four_world_tree_cost_two",
    "CognitiveWarfare.ObserverCompletion.four_world_panel_requires_all_three",
    "CognitiveWarfare.ObserverCompletion.non_cartesian_joint_disjoint_same_marginals",
    "CognitiveWarfare.ObserverCompletion.per_fiber_panel_strictly_beats_global",
    "CognitiveWarfare.ObserverCompletion.four_world_union_vs_path_billing",
    "Experiment.ObserverCompletionModel.usesProbe_mono",
    "Experiment.ObserverCompletionModel.precommitment_blocks_cherry_picking",
    "Experiment.ObserverCompletionModel.precommitted_benchmark_inadequate_for_external_capability",
    "Experiment.ObserverCompletionModel.rsi_unanchored_self_score_improves_while_adequacy_degrades",
    "Experiment.ObserverCompletionModel.rsi_self_trace_indistinguishable_from_adequate_update"
)

Push-Location $OmegaRepoRoot
$lakeBuildOut = (lake build CognitiveWarfare CognitiveWarfareSource CognitiveWarfare.ObserverCompletion CognitiveWarfare.BenchmarkWarrant 2>&1 | Out-String)
if ($LASTEXITCODE -ne 0) {
    Pop-Location
    throw "Building institutional experiment dependencies failed: $lakeBuildOut"
}
$lean1Out = (lake env lean (Join-Path $ExperimentRoot "lean4\InstitutionalCorrectionModel.lean") 2>&1 | Out-String)
$lean1Exit = $LASTEXITCODE
$lean2Out = (lake env lean (Join-Path $ExperimentRoot "lean4\ObserverCompletionModel.lean") 2>&1 | Out-String)
$lean2Exit = $LASTEXITCODE
Pop-Location

$instEval = Test-LeanAxiomOutput -RawOutput $lean1Out -ExitCode $lean1Exit -ExpectedDecls $expectedInstDecls
$obsEval = Test-LeanAxiomOutput -RawOutput $lean2Out -ExitCode $lean2Exit -ExpectedDecls $expectedObsDecls

# Negative control self-tests on the Lean gate parser itself:
# NC-1: Dropping a theorem report must be rejected.
$ncMissingText = ($instEval.normalized_lines[0..($instEval.normalized_lines.Count - 2)] -join "`n")
$ncMissingRes = Test-LeanAxiomOutput -RawOutput $ncMissingText -ExitCode 0 -ExpectedDecls $expectedInstDecls
# NC-2: Injecting a custom/disallowed axiom (e.g. Classical.choice or customAx) must be rejected.
$ncBadAxText = ($obsEval.normalized_lines -join "`n") -replace "depends on axioms: \[propext, Quot\.sound\]", "depends on axioms: [propext, customAx]"
$ncBadChoiceText = ($obsEval.normalized_lines -join "`n") -replace "does not depend on any axioms", "depends on axioms: [Classical.choice]"
$ncBadAxRes = Test-LeanAxiomOutput -RawOutput $ncBadAxText -ExitCode 0 -ExpectedDecls $expectedObsDecls
$ncBadChoiceRes = Test-LeanAxiomOutput -RawOutput $ncBadChoiceText -ExitCode 0 -ExpectedDecls $expectedObsDecls
$negativeControlsPassed = (-not $ncMissingRes.passed) -and (-not $ncBadAxRes.passed) -and (-not $ncBadChoiceRes.passed)

$allAxiomLines = @($instEval.normalized_lines) + @($obsEval.normalized_lines)
$checks["lean4_experiment_modules"] = [ordered]@{
    inst_exit_code = $lean1Exit
    obs_exit_code = $lean2Exit
    inst_reported_count = $instEval.reported_count
    inst_expected_count = $instEval.expected_count
    obs_reported_count = $obsEval.reported_count
    obs_expected_count = $obsEval.expected_count
    missing_declarations = @($instEval.missing) + @($obsEval.missing)
    unexpected_declarations = @($instEval.unexpected) + @($obsEval.unexpected)
    disallowed_axioms = @($instEval.disallowed) + @($obsEval.disallowed)
    negative_controls_passed = $negativeControlsPassed
    theorem_axiom_lines = $allAxiomLines
    passed = ($instEval.passed -and $obsEval.passed -and $negativeControlsPassed)
}

# 3. Cross-artifact conformance check (CAND-01 <-> Lean tabOfBand <-> Rust Band::tab)
$cand01Text = Get-Content -Raw -Path (Join-Path $ExperimentRoot "..\what_one_ticketed_review_reaches\CAND-01_institutional_issuance_and_carried_retry.md")
$leanInstText = Get-Content -Raw -Path (Join-Path $ExperimentRoot "lean4\InstitutionalCorrectionModel.lean")
$rustLibText = Get-Content -Raw -Path (Join-Path $OmegaRepoRoot "code\rust\src\cognitive_warfare\src\institutional_dark_age.rs")

$cand01MatchesTab = ($cand01Text -match 'tabOfBand L = true.*tabOfBand M = true.*tabOfBand R = false') -and
    ($cand01Text -notmatch 'tabOf M = tab0')
$leanMatchesTab = ($leanInstText -match '(?s)def tabOfBand : Band → Bool.*?\| \.L => true.*?\| \.M => true.*?\| \.R => false')
$rustMatchesTab = ($rustLibText -match '(?s)pub fn tab\(self\) -> TabVal.*?Band::L \| Band::M => TabVal::Main.*?Band::R => TabVal::Annex')

$checks["cross_artifact_table_conformance"] = [ordered]@{
    cand01_matches = $cand01MatchesTab
    lean_matches = $leanMatchesTab
    rust_matches = $rustMatchesTab
    passed = ($cand01MatchesTab -and $leanMatchesTab -and $rustMatchesTab)
}

# 4. Clean-checkout packet builder check (extracts finite_checks.py from finite_checks_py_verbatim.md)
$packetOut = Join-Path $runsDir "verify_regen_check"
if (Test-Path $packetOut) { Remove-Item -Recurse -Force $packetOut }
$builderScript = Join-Path $ExperimentRoot "harness\build_round1_substantive.ps1"
$builderErr = $null
try {
    $null = & pwsh -NoProfile -File $builderScript -OutDir $packetOut 2>&1
    $builderExit = $LASTEXITCODE
} catch {
    $builderExit = 1
    $builderErr = $_.ToString()
}
$regenManifestPath = Join-Path $packetOut "AST-01_manifest.json"
$refManifestPath = Join-Path $ExperimentRoot "prompts_and_outputs\AST-01_manifest.json"
$bundleMatch = $false
$fcShaOk = $false
if ($builderExit -eq 0 -and (Test-Path $regenManifestPath) -and (Test-Path $refManifestPath)) {
    $regenMan = Get-Content -Raw $regenManifestPath | ConvertFrom-Json
    $refMan = Get-Content -Raw $refManifestPath | ConvertFrom-Json
    $fcEntry = $regenMan.included_files | Where-Object { $_.path -eq "finite_checks.py" } | Select-Object -First 1
    $fcShaOk = ($null -ne $fcEntry) -and ($fcEntry.sha256 -eq "abe9391c01bc3d2557185354bbeb5cae6c2aa655f1087943ae7939f6c815544c")
    $regenBundle = @($regenMan.included_files | Where-Object { $_.source -eq "bundle" } | ForEach-Object { "$($_.path)=$($_.sha256)" })
    $refBundle = @($refMan.included_files | Where-Object { $_.source -eq "bundle" } | ForEach-Object { "$($_.path)=$($_.sha256)" })
    $bundleMatch = (($regenBundle -join "`n") -eq ($refBundle -join "`n"))
}
$checks["packet_builder_clean_checkout"] = [ordered]@{
    builder_exit_code = $builderExit
    finite_checks_sha_match = $fcShaOk
    bundle_manifest_match = $bundleMatch
    error = $builderErr
    passed = ($builderExit -eq 0 -and $fcShaOk -and $bundleMatch)
}

# 5. Optional local Python replay verification if raw scripts exist under git-ignored runs/python_replays/
$pyReplayDir = Join-Path $runsDir "python_replays"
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

# 6. Zero-Python tracking discipline check inside experiments/institutional_dark_age/ (excluding git-ignored runs/)
$trackedPy = Get-ChildItem -Path $ExperimentRoot -Recurse -File -Filter "*.py" | Where-Object { $_.FullName -notmatch "\\(runs|cache)\\" }
$checks["zero_tracked_python_in_experiment"] = [ordered]@{
    unexpected_py_files = @($trackedPy | Select-Object -ExpandProperty FullName)
    passed = ($trackedPy.Count -eq 0)
}

# 7. Secret / credential leak scan across tracked files in experiments/institutional_dark_age/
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

# 8. Authored prose vocabulary check
$vocabTargets = @(
    (Join-Path $ExperimentRoot "README.md"),
    (Join-Path $ExperimentRoot "ROUND1_REPORT.md"),
    (Join-Path $ExperimentRoot "RETURN_REPORT.md"),
    (Join-Path $ExperimentRoot "INTEGRATION_CANDIDATES.md"),
    (Join-Path $ExperimentRoot "adjudication\ASSUMPTION_LEDGER.md"),
    (Join-Path $ExperimentRoot "adjudication\CLAIM_LEDGER.md"),
    (Join-Path $ExperimentRoot "derivations\WORKFLOW_VS_MATH_DEPENDENCIES.md"),
    (Join-Path $ExperimentRoot "..\what_one_ticketed_review_reaches\CAND-01_institutional_issuance_and_carried_retry.md"),
    (Join-Path $ExperimentRoot "..\keyed_intake_and_a_protected_root\CAND-02_archive_custody_correspondence_and_access.md"),
    (Join-Path $ExperimentRoot "..\when_a_joint_ban_leaves_every_panel_split\CAND-03_constrained_observer_completion_hierarchy.md"),
    (Join-Path $ExperimentRoot "..\when_a_public_report_diagnoses_capability\CAND-04_capability_diagnosis_vs_repair_limits.md")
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
    schema = "final-verification-summary/3"
    timestamp_utc = (Get-Date).ToUniversalTime().ToString("o")
    all_passed = $allPassed
    checks = $checks
    vocab_warnings = $vocabWarnings
}

$runtimeSummaryPath = Join-Path $runsDir "latest_verification_summary.json"
$summary | ConvertTo-Json -Depth 8 | Set-Content -Encoding UTF8 $runtimeSummaryPath

if ($RecordReceipt) {
    $trackedSummaryPath = Join-Path $receiptDir "final_verification_summary.json"
    $summary | ConvertTo-Json -Depth 8 | Set-Content -Encoding UTF8 $trackedSummaryPath

    Push-Location $OmegaRepoRoot
    $leanVer = (lake env lean --version 2>&1 | Out-String).Trim()
    Pop-Location
    $leanReceipt = [ordered]@{
        schema = "lean-build-receipt/3"
        timestamp_utc = (Get-Date).ToUniversalTime().ToString("o")
        toolchain = "leanprover/lean4:v4.33.0"
        lean_version = $leanVer
        commands = @(
            "lake env lean experiments/institutional_dark_age/lean4/InstitutionalCorrectionModel.lean",
            "lake env lean experiments/institutional_dark_age/lean4/ObserverCompletionModel.lean"
        )
        exit_codes = [ordered]@{
            institutional_correction_model = $lean1Exit
            observer_completion_model = $lean2Exit
        }
        forbidden_axioms_present = [ordered]@{
            classical_choice = (($instEval.disallowed + $obsEval.disallowed) -match 'Classical\.choice').Count -gt 0
            sorry_ax = (($instEval.disallowed + $obsEval.disallowed) -match 'sorryAx').Count -gt 0
            of_reduce_bool = (($instEval.disallowed + $obsEval.disallowed) -match 'Lean\.ofReduceBool').Count -gt 0
        }
        expected_declaration_counts = [ordered]@{
            institutional_correction_model = $expectedInstDecls.Count
            observer_completion_model = $expectedObsDecls.Count
        }
        negative_controls_passed = $negativeControlsPassed
        theorem_axiom_lines = $allAxiomLines
        raw_output = ($lean1Out + "`n---`n" + $lean2Out)
    }
    $leanReceiptPath = Join-Path $receiptDir "lean_build_and_axioms_receipt.json"
    $leanReceipt | ConvertTo-Json -Depth 8 | Set-Content -Encoding UTF8 $leanReceiptPath
    Write-Output "RECORDED_RECEIPTS=$trackedSummaryPath;$leanReceiptPath"
}

Write-Output "ALL_PASSED=$allPassed"
Write-Output "RUNTIME_SUMMARY=$runtimeSummaryPath"
foreach ($k in $checks.Keys) {
    Write-Output "$k => $($checks[$k].passed)"
}
Write-Output "VOCAB_WARNINGS=$($vocabWarnings.Count)"
if ($vocabWarnings.Count -gt 0) {
    $vocabWarnings -join "`n"
}
if (-not $allPassed) { exit 1 }
