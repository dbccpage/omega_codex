#requires -Version 7.0
<#
.SYNOPSIS
Replay the Living Decision against the checked encounter baseline in a temporary project.
.PARAMETER ReceiptPath
Optional new JSON file for the source hashes, Lean dependencies and Rust test results.
#>
[CmdletBinding()]
param([string]$ReceiptPath)
$ErrorActionPreference = 'Stop'
$base = 'f54877aa4fcb20ccd1fb6ac4318546e6b67f9221'
$experiment = (Resolve-Path (Join-Path $PSScriptRoot '..')).Path
$repo = (Resolve-Path (Join-Path $experiment '../..')).Path
$relative = 'experiments/gerunds_reunion_astra'
$box = 'code/rust/src/spine/information/no_signalling_core.rs'
$modules = @('t06_verified', 'encounter_payoff', 'living_decision')
$tests = @('encounter_controls', 'living_decision')
$expected = @('branch_table','interpretation_maps','after_cue','ties','before_cue',
    'measurement_bound','error_budget','discarded_input_bound','constant_report_loses_cue',
    'schedule_certificates','curved_encounter','flat_encounter')
$inputs = @($modules | ForEach-Object { "lean4/$_.lean" }) +
          @($tests | ForEach-Object { "code/rust/tests/$_.rs" })
$tempRoot = (Get-Item -LiteralPath ([IO.Path]::GetTempPath())).FullName.TrimEnd(
    [IO.Path]::DirectorySeparatorChar, [IO.Path]::AltDirectorySeparatorChar)
$temp = Join-Path $tempRoot ('living_decision_' + [guid]::NewGuid().ToString('N'))
if ($ReceiptPath) {
    $ReceiptPath = $ExecutionContext.SessionState.Path.GetUnresolvedProviderPathFromPSPath($ReceiptPath)
    if (Test-Path -LiteralPath $ReceiptPath) { throw "Receipt exists: $ReceiptPath" }
}

function Invoke-Checked([string]$tool, [string[]]$arguments) {
    $lines = @(& $tool @arguments 2>&1 | ForEach-Object { $_.ToString() })
    if ($LASTEXITCODE -ne 0) { throw "$tool $($arguments -join ' ') failed ($LASTEXITCODE):`n$($lines -join "`n")" }
    return $lines
}
function Get-Digest([string]$file) {
    (Get-FileHash -Algorithm SHA256 -LiteralPath $file).Hash.ToLowerInvariant()
}

$receipt = [ordered]@{
    scope = 'Finite timing bounds, imported resource, policy proofs and independent Rust controls'
    core_revision = $base
    gate_sha256 = Get-Digest $PSCommandPath
    inputs = [ordered]@{}
    lean = [ordered]@{}
    rust = [ordered]@{}
}
$null = New-Item -ItemType Directory -Path $temp
Push-Location -LiteralPath $temp
try {
    $null = Invoke-Checked 'git' @('-C',$repo,'archive','--format=tar',"--output=$temp/core.tar",
        $base,'--','lean4','lean-toolchain','lakefile.toml','lake-manifest.json',$box)
    $null = Invoke-Checked 'tar' @('-xf','core.tar')
    Remove-Item -LiteralPath (Join-Path $temp 'core.tar')
    $receipt.core_box_sha256 = Get-Digest $box
    foreach ($inputPath in $inputs) {
        $dest = Join-Path $temp $relative $inputPath
        $null = New-Item -ItemType Directory -Force -Path (Split-Path $dest -Parent)
        Copy-Item -LiteralPath (Join-Path $experiment $inputPath) -Destination $dest
        $receipt.inputs[$inputPath] = Get-Digest $dest
    }
    $receipt.lean_version = (Invoke-Checked 'lake' @('env','lean','--version')) -join "`n"
    $prereqs = @('+WitnessedDifference.TsirelsonOperatorSOS','+WitnessedDifference.ChshRepairFloor',
        '+WitnessedDifference.SignedBellReconstruction','+WitnessedDifference.NoSignallingCore',
        '+Reasoning.ReportDescent')
    $null = Invoke-Checked 'lake' (@('build') + $prereqs)
    $receipt.prerequisites = $prereqs
    foreach ($name in $modules) {
        $source = "$relative/lean4/$name.lean"
        $output = Invoke-Checked 'lake' @('env','lean','-o',".lake/build/lib/lean/$name.olean",$source)
        $prints = [ordered]@{}
        foreach ($line in $output) {
            if ($line -match "^'([^']+)' does not depend on any axioms$") {
                $prints[$Matches[1]] = @()
            } elseif ($line -match "^'([^']+)' depends on axioms: \[([^\]]+)\]$") {
                $declaration = $Matches[1]
                $deps = @($Matches[2] -split ',\s*')
                if (@($deps | Where-Object { $_ -notin @('propext','Quot.sound') }).Count) {
                    throw "Unexpected dependencies for $declaration ($deps)"
                }
                $prints[$declaration] = $deps
            } elseif ($line -match '\bwarning:') {
                throw "Lean reported a warning in ${name}: $line"
            }
        }
        if ($prints.Count -ne @{t06_verified=14;encounter_payoff=10;living_decision=$expected.Count}[$name]) {
            throw "Missing or unexpected declaration prints for $name"
        }
        if ($name -eq 'living_decision') {
            foreach ($theorem in $expected) {
                if (!$prints.Contains("LivingDecision.$theorem")) { throw "Missing theorem $theorem" }
            }
        }
        $receipt.lean[$name] = $prints
        Write-Host "$name passed ($($prints.Count) declarations)"
    }
    $receipt.rust_version = (Invoke-Checked 'rustc' @('--version') | Select-Object -Last 1)
    foreach ($test in $tests) {
        $exe = Join-Path $temp ($test + $(if ($IsWindows) { '.exe' } else { '' }))
        $null = Invoke-Checked 'rustc' @('--edition=2021','--test',"$relative/code/rust/tests/$test.rs",'-o',$exe)
        $output = @(Invoke-Checked $exe @('--test-threads=1'))
        $count = @{encounter_controls=5;living_decision=6}[$test]
        if (!($output -match "^test result: ok\. $count passed; 0 failed; 0 ignored; 0 measured; 0 filtered out;")) {
            throw "Unexpected Rust test result for $test"
        }
        $receipt.rust[$test] = @($output | Where-Object { $_ -match '^test .+ \.\.\. ok$' })
        Write-Host "$test passed ($count Rust tests)"
    }
} finally {
    Pop-Location
    $item = Get-Item -LiteralPath $temp
    if ($item.FullName -ne $temp -or $item.Parent.FullName -ne $tempRoot -or
        ($item.Attributes -band [IO.FileAttributes]::ReparsePoint)) {
        throw "Unexpected scratch directory $temp"
    }
    Remove-Item -LiteralPath $item.FullName -Recurse -Force
}
if ($ReceiptPath) {
    $receipt.checked_at_utc = [DateTime]::UtcNow.ToString('o')
    $bytes = [Text.Encoding]::UTF8.GetBytes(($receipt | ConvertTo-Json -Depth 8) + "`n")
    $stream = [IO.File]::Open($ReceiptPath, [IO.FileMode]::CreateNew)
    try { $stream.Write($bytes, 0, $bytes.Length) } finally { $stream.Dispose() }
}
