<#
.SYNOPSIS
Isolated Lean 4.33.0 verification gate for priority targets T01, T03, and T06.

.DESCRIPTION
Exports Lean sources at the pinned commit via read-only `git archive` into a fresh temporary
directory under $env:TEMP, builds the prerequisite core modules via `lake build`,
executes `lake env lean` on both *_verbatim.lean and *Verified.lean files, parses
`#print axioms` outputs, optionally writes a new receipt, and cleans up
the temporary directory in a `finally` block. Leaves all tracked repo files,
branches, worktrees, and .git/index untouched.
#>
[CmdletBinding()]
param(
    [string]$PinnedCommit = '3133ab2abc94473f341c7bdaed04e60379fb6135',
    [string]$ReceiptPath,
    [switch]$IncludeEncounter
)

$ErrorActionPreference = 'Stop'

$GateDir = (Resolve-Path (Join-Path $PSScriptRoot '../lean4')).Path
$RepoRoot = (Resolve-Path (Join-Path $PSScriptRoot '../../..')).Path
if ($ReceiptPath) {
    $ReceiptPath = $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($ReceiptPath)
    if (Test-Path -LiteralPath $ReceiptPath) { throw "Receipt already exists: $ReceiptPath" }
}

function Invoke-NativeCapture {
    param(
        [Parameter(Mandatory = $true)][string]$FileName,
        [Parameter(Mandatory = $true)][string[]]$Arguments,
        [Parameter(Mandatory = $true)][string]$WorkingDirectory
    )
    $psi = [System.Diagnostics.ProcessStartInfo]::new()
    $psi.FileName = $FileName
    foreach ($arg in $Arguments) {
        [void]$psi.ArgumentList.Add($arg)
    }
    $psi.WorkingDirectory = $WorkingDirectory
    $psi.UseShellExecute = $false
    $psi.RedirectStandardOutput = $true
    $psi.RedirectStandardError = $true
    $psi.StandardOutputEncoding = [System.Text.UTF8Encoding]::new($false)
    $psi.StandardErrorEncoding = [System.Text.UTF8Encoding]::new($false)

    $proc = [System.Diagnostics.Process]::new()
    $proc.StartInfo = $psi

    $sw = [System.Diagnostics.Stopwatch]::StartNew()
    [void]$proc.Start()
    $stdoutTask = $proc.StandardOutput.ReadToEndAsync()
    $stderrTask = $proc.StandardError.ReadToEndAsync()
    $proc.WaitForExit()
    $stdoutText = $stdoutTask.GetAwaiter().GetResult()
    $stderrText = $stderrTask.GetAwaiter().GetResult()
    $sw.Stop()

    $exitCode = $proc.ExitCode
    $proc.Dispose()

    return [pscustomobject]@{
        exit_code  = $exitCode
        elapsed_ms = [math]::Round($sw.Elapsed.TotalMilliseconds, 2)
        stdout     = $stdoutText.TrimEnd("`r", "`n")
        stderr     = $stderrText.TrimEnd("`r", "`n")
    }
}

function Parse-PrintAxioms {
    param([string]$CombinedText)
    $records = New-Object System.Collections.Generic.List[object]
    $disallowed = New-Object System.Collections.Generic.List[string]
    $allowedSet = @('propext', 'Quot.sound')

    foreach ($line in ($CombinedText -split "`r?`n")) {
        if ($line -match "^'([^']+)' does not depend on any axioms\s*$") {
            $thm = $Matches[1]
            $records.Add([ordered]@{
                theorem = $thm
                axioms  = @()
                status  = 'axiom_free'
            })
        } elseif ($line -match "^'([^']+)' depends on axioms:\s*\[([^\]]*)\]\s*$") {
            $thm = $Matches[1]
            $raw = $Matches[2].Trim()
            $axList = @()
            if ($raw.Length -gt 0) {
                $axList = @($raw -split ',\s*' | ForEach-Object { $_.Trim() } | Where-Object { $_.Length -gt 0 })
            }
            $bad = @($axList | Where-Object { $_ -notin $allowedSet })
            if ($bad.Count -gt 0) {
                $disallowed.Add("${thm}: $($bad -join ', ')")
            }
            $status = if ($bad.Count -eq 0) { 'core_only' } else { 'disallowed_axioms' }
            $records.Add([ordered]@{
                theorem = $thm
                axioms  = $axList
                status  = $status
            })
        }
    }

    return [ordered]@{
        count              = $records.Count
        entries            = $records
        disallowed_axioms  = $disallowed
        all_core_only      = ($disallowed.Count -eq 0)
    }
}

function Get-FileSha256 {
    param([string]$Path)
    return (Get-FileHash -LiteralPath $Path -Algorithm SHA256).Hash.ToLowerInvariant()
}

function Scan-ForbiddenTokens {
    param([string]$Path)
    $text = Get-Content -LiteralPath $Path -Raw -Encoding UTF8
    $found = @()
    if ($text -match '\bsorry\b') { $found += 'sorry' }
    if ($text -match '\badmit\b') { $found += 'admit' }
    if ($text -match '\bsorryAx\b') { $found += 'sorryAx' }
    if ($text -match '(?m)^\s*axiom\b') { $found += 'axiom_decl' }
    return $found
}

# Resolve the requested revision once. The archive and receipt use the same SHA.
$resolvedShaRes = Invoke-NativeCapture -FileName 'git' -Arguments @('rev-parse', '--verify', '--end-of-options', "$PinnedCommit^{commit}") -WorkingDirectory $RepoRoot
if ($resolvedShaRes.exit_code -ne 0) {
    throw "Failed to resolve pinned commit $PinnedCommit : $($resolvedShaRes.stderr)"
}
$resolvedCommit = $resolvedShaRes.stdout.Trim()
$originMainRes = Invoke-NativeCapture -FileName 'git' -Arguments @('rev-parse', '--verify', 'origin/main') -WorkingDirectory $RepoRoot

$TempGateDir = Join-Path ([System.IO.Path]::GetTempPath()) ("omega_lean_gate_" + [Guid]::NewGuid().ToString('N'))
$TarPath = Join-Path $TempGateDir 'export.tar'

$prereqModules = @(
    '+WitnessedDifference.SequentialRetention',
    '+Reasoning.WalkHolonomy',
    '+WitnessedDifference.TsirelsonOperatorSOS',
    '+WitnessedDifference.ChshRepairFloor',
    '+WitnessedDifference.SignedBellReconstruction',
    '+WitnessedDifference.NoSignallingCore'
)

$targetSpecs = @(
    [ordered]@{ target = 'T01'; kind = 'verbatim'; file = 't01_verbatim.lean'; expected_theorems = @() },
    [ordered]@{ target = 'T01'; kind = 'verified'; file = 'T01Verified.lean'; expected_theorems = @(
        'T01.up_entry','T01.old_ne_here','T01.two_readings','T01.ship_at','T01.source_reference',
        'T01.substitution','T01.card_link','T01.card_preserves','T01.card_fails'
    ) },
    [ordered]@{ target = 'T03'; kind = 'verbatim'; file = 't03_verbatim.lean'; expected_theorems = @() },
    [ordered]@{ target = 'T03'; kind = 'verified'; file = 'T03Verified.lean'; expected_theorems = @(
        'T03.subdivide','T03.fwd_nonneg','T03.fwd_append','T03.elapsed_join',
        'T03.comparison_ticks','T03.demo_values'
    ) },
    [ordered]@{ target = 'T06'; kind = 'verbatim'; file = 't06_verbatim.lean'; expected_theorems = @(
        'T06Review.bornCells','T06Review.cells','T06Review.probFacts','T06Review.ns',
        'T06Review.operatorScore','T06Review.upperL','T06Review.upperZ','T06Review.lowerL',
        'T06Review.exclusion','T06Review.lowerZ'
    ) },
    [ordered]@{ target = 'T06'; kind = 'verified'; file = 'T06Verified.lean'; expected_theorems = @(
        'T06Review.bornCells','T06Review.cells','T06Review.probFacts','T06Review.ns',
        'T06Review.tabScore','T06Review.operatorScore','T06Review.upperL','T06Review.upperZ',
        'T06Review.scaledAbs','T06Review.lowerL','T06Review.exclusion','T06Review.lowerZ',
        'T06Review.cross_lowerL','T06Review.cross_exclusion'
    ) }
)

$archiveRes = $null
if ($IncludeEncounter) {
    $targetSpecs += @(
        [ordered]@{ target = 'A'; kind = 'verified'; file = 'EncounterSchedule.lean'; expected_theorems = @(
            'Reunion.EncounterSchedule.opticalBounds','Reunion.EncounterSchedule.bilateralMargins',
            'Reunion.EncounterSchedule.earlyExposureControl','Reunion.EncounterSchedule.commonFuture',
            'Reunion.EncounterSchedule.cameraGate'
        ) },
        [ordered]@{ target = 'B'; kind = 'verified'; file = 'EncounterPayoff.lean'; expected_theorems = @(
            'EncounterPayoff.win_count_identity','EncounterPayoff.uniform_payoff','EncounterPayoff.local_payoff_bound',
            'EncounterPayoff.resource_payoff','EncounterPayoff.realized_resource','EncounterPayoff.control_payoff','EncounterPayoff.matched_marginals',
            'EncounterPayoff.no_signalling','EncounterPayoff.uniform_control','EncounterPayoff.reversed_crew_payoff'
        ) }
    )
}
$tarRes = $null
$lakeBuildRes = $null
$runs = New-Object System.Collections.Generic.List[object]

try {
    New-Item -ItemType Directory -Force -Path $TempGateDir | Out-Null

    $archiveRes = Invoke-NativeCapture -FileName 'git' -Arguments @('archive', '--format=tar', "--output=$TarPath", $resolvedCommit, '--', 'lean4', 'lean-toolchain', 'lakefile.toml', 'lake-manifest.json') -WorkingDirectory $RepoRoot
    if ($archiveRes.exit_code -ne 0) {
        throw "git archive failed: $($archiveRes.stderr)"
    }

    $tarRes = Invoke-NativeCapture -FileName 'tar' -Arguments @('-xf', $TarPath, '-C', $TempGateDir) -WorkingDirectory $TempGateDir
    if ($tarRes.exit_code -ne 0) {
        throw "tar extract failed: $($tarRes.stderr)"
    }
    Remove-Item -LiteralPath $TarPath -Force

    $lakeVerRes = Invoke-NativeCapture -FileName 'lake' -Arguments @('--version') -WorkingDirectory $TempGateDir
    $leanVerRes = Invoke-NativeCapture -FileName 'lake' -Arguments @('env', 'lean', '--version') -WorkingDirectory $TempGateDir
    if ($lakeVerRes.exit_code -ne 0 -or $leanVerRes.exit_code -ne 0) {
        throw "Could not identify the exported project's toolchain: $($lakeVerRes.stderr) $($leanVerRes.stderr)"
    }

    $lakeArgs = @('build') + $prereqModules
    $lakeBuildRes = Invoke-NativeCapture -FileName 'lake' -Arguments $lakeArgs -WorkingDirectory $TempGateDir
    if ($lakeBuildRes.exit_code -ne 0) {
        throw "lake build failed (exit $($lakeBuildRes.exit_code)):`n$($lakeBuildRes.stdout)`n$($lakeBuildRes.stderr)"
    }

    foreach ($spec in $targetSpecs) {
        $filePath = Join-Path $GateDir $spec.file
        $leanArgs = @('env', 'lean')
        if ($IncludeEncounter -and $spec.file -eq 'T06Verified.lean') {
            # The payoff imports this exact source as a module of the temporary project.
            $copy = Join-Path $TempGateDir 'lean4/T06Verified.lean'
            Copy-Item -LiteralPath $filePath -Destination $copy
            $filePath = $copy
            $leanArgs += @('-o', (Join-Path $TempGateDir '.lake/build/lib/lean/T06Verified.olean'))
        }
        $sha = Get-FileSha256 -Path $filePath
        $forbidden = @(Scan-ForbiddenTokens -Path $filePath)
        $leanRes = Invoke-NativeCapture -FileName 'lake' -Arguments ($leanArgs + $filePath) -WorkingDirectory $TempGateDir

        $combined = ($leanRes.stdout + "`n" + $leanRes.stderr).Trim()
        $axInfo = Parse-PrintAxioms -CombinedText $combined
        $printedThms = @($axInfo.entries | ForEach-Object { $_.theorem })
        $missingExpected = @($spec.expected_theorems | Where-Object { $_ -notin $printedThms })

        $runs.Add([ordered]@{
            target                   = $spec.target
            kind                     = $spec.kind
            file                     = $spec.file
            source_path              = [IO.Path]::GetRelativePath($RepoRoot, (Join-Path $GateDir $spec.file)).Replace('\', '/')
            sha256                   = $sha
            exit_code                = $leanRes.exit_code
            elapsed_ms               = $leanRes.elapsed_ms
            forbidden_source_tokens  = $forbidden
            missing_axiom_prints     = $missingExpected
            axiom_summary            = $axInfo
            stdout                   = $leanRes.stdout
            stderr                   = $leanRes.stderr
        })
    }
} finally {
    if (Test-Path -LiteralPath $TempGateDir) {
        $resolved = (Resolve-Path -LiteralPath $TempGateDir).Path
        $tempRoot = [IO.Path]::TrimEndingDirectorySeparator(
            (Resolve-Path -LiteralPath ([IO.Path]::GetTempPath())).Path
        )
        if ($resolved -ne $TempGateDir -or (Split-Path -Parent $resolved) -ne $tempRoot -or
            ((Get-Item -LiteralPath $resolved).Attributes -band [IO.FileAttributes]::ReparsePoint)) {
            throw "Unexpected temporary directory: $resolved"
        }
        Remove-Item -LiteralPath $resolved -Recurse -Force
    }
}

$tempExistsAfter = Test-Path -LiteralPath $TempGateDir
$verifiedRuns = @($runs | Where-Object { $_.kind -eq 'verified' })
$verbatimRuns = @($runs | Where-Object { $_.kind -eq 'verbatim' })

$allVerifiedPassed = (
    ($lakeBuildRes.exit_code -eq 0) -and
    ($verifiedRuns.Count -eq @($targetSpecs | Where-Object { $_.kind -eq 'verified' }).Count) -and
    (($verifiedRuns | Where-Object {
        $_.exit_code -ne 0 -or
        $_.forbidden_source_tokens.Count -gt 0 -or
        $_.missing_axiom_prints.Count -gt 0 -or
        -not $_.axiom_summary.all_core_only
    }).Count -eq 0) -and
    (-not $tempExistsAfter)
)

$allVerbatimPassed = (
    ($verbatimRuns.Count -eq 3) -and
    (($verbatimRuns | Where-Object { $_.exit_code -ne 0 }).Count -eq 0)
)

$gatePath = [IO.Path]::GetRelativePath($RepoRoot, $PSCommandPath).Replace('\', '/')
$invocation = @('pwsh','-NoProfile','-File',$gatePath,'-PinnedCommit',$resolvedCommit)
if ($IncludeEncounter) { $invocation += '-IncludeEncounter' }
if ($ReceiptPath) {
    $invocation += @('-ReceiptPath', [IO.Path]::GetRelativePath($RepoRoot, $ReceiptPath).Replace('\', '/'))
}
$receipt = [ordered]@{
    generated_at_utc            = [DateTime]::UtcNow.ToString('o')
    gate_path                   = $gatePath
    gate_sha256                 = Get-FileSha256 -Path $PSCommandPath
    invocation_from_repo_root   = $invocation
    powershell_version          = $PSVersionTable.PSVersion.ToString()
    repo_root                   = $RepoRoot
    pinned_commit               = $resolvedCommit
    origin_main_at_run          = $originMainRes.stdout.Trim()
    toolchain_lake              = $lakeVerRes.stdout.Trim()
    toolchain_lean              = $leanVerRes.stdout.Trim()
    temp_gate_dir_used          = $TempGateDir
    temp_dir_exists_after       = $tempExistsAfter
    prereq_modules              = $prereqModules
    lake_build                  = [ordered]@{
        exit_code  = $lakeBuildRes.exit_code
        elapsed_ms = $lakeBuildRes.elapsed_ms
        stdout     = $lakeBuildRes.stdout
        stderr     = $lakeBuildRes.stderr
    }
    runs                        = $runs
    all_verbatim_passed         = $allVerbatimPassed
    all_verified_passed         = $allVerifiedPassed
}

$utf8NoBom = [System.Text.UTF8Encoding]::new($false)
$jsonText = $receipt | ConvertTo-Json -Depth 12
if ($ReceiptPath) {
    $stream = [IO.File]::Open($ReceiptPath, [IO.FileMode]::CreateNew)
    try {
        $bytes = $utf8NoBom.GetBytes($jsonText + "`n")
        $stream.Write($bytes, 0, $bytes.Length)
    } finally {
        $stream.Dispose()
    }
}

Write-Host "Lake build exit: $($lakeBuildRes.exit_code) ($($lakeBuildRes.elapsed_ms) ms)"
foreach ($r in $runs) {
    Write-Host ("{0} [{1}] exit={2} axioms={3} missing={4} forbidden={5}" -f $r.target, $r.kind, $r.exit_code, $r.axiom_summary.count, $r.missing_axiom_prints.Count, $r.forbidden_source_tokens.Count)
}
Write-Host "temp_dir_exists_after=$tempExistsAfter"
Write-Host "all_verbatim_passed=$allVerbatimPassed all_verified_passed=$allVerifiedPassed"
if ($ReceiptPath) { Write-Host "Receipt -> $ReceiptPath" }
$negativeControl = @($runs | Where-Object { $_.file -eq 't03_verbatim.lean' })
$expectedFailure = $negativeControl.Count -eq 1 -and $negativeControl[0].exit_code -eq 1 -and
    ($negativeControl[0].stdout + $negativeControl[0].stderr) -match 't03_verbatim\.lean:59:6'
Write-Host "t03_verbatim_expected_failure=$expectedFailure"
if (-not $allVerifiedPassed -or -not $expectedFailure -or
    @($verbatimRuns | Where-Object { $_.target -ne 'T03' -and $_.exit_code -ne 0 }).Count -gt 0) {
    throw 'The verified variants or verbatim controls did not produce their expected outcomes.'
}
