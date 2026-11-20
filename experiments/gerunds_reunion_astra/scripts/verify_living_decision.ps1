#requires -Version 7.0
<#
.SYNOPSIS
Replay the Living Decision against the checked encounter baseline in a temporary project.
.PARAMETER PinnedCommit
Repository revision supplying the core Lean modules and Rust binary-box API.
.PARAMETER ReceiptPath
Optional new JSON file for the source hashes, Lean dependencies and Rust test results.
#>
[CmdletBinding()]
param(
    [string]$ReceiptPath,
    [string]$PinnedCommit = 'daa9cec2eb58801d859bf38ee8b737960dd1c066'
)
$ErrorActionPreference = 'Stop'
$experiment = (Resolve-Path (Join-Path $PSScriptRoot '..')).Path
$repo = (Resolve-Path (Join-Path $experiment '../..')).Path
$relative = 'experiments/gerunds_reunion_astra'
$box = 'code/rust/src/spine/information/no_signalling_core.rs'
$modules = [ordered]@{
    T06Verified = @('bornCells','cells','probFacts','ns','tabScore','operatorScore','upperL',
        'upperZ','scaledAbs','lowerL','exclusion','lowerZ','cross_lowerL','cross_exclusion') |
        ForEach-Object { "T06Review.$_" }
    EncounterPayoff = @('win_count_identity','uniform_payoff','local_payoff_bound','resource_payoff',
        'realized_resource','control_payoff','matched_marginals','no_signalling','uniform_control',
        'reversed_crew_payoff') | ForEach-Object { "EncounterPayoff.$_" }
    LivingDecision = @('branch_table','interpretation_maps','after_cue','ties','before_cue',
        'measurement_bound','error_budget','discarded_input_bound','constant_report_loses_cue',
        'schedule_certificates','curved_encounter','flat_encounter') | ForEach-Object { "LivingDecision.$_" }
}
$tests = [ordered]@{
    encounter_controls = @('distinguish_remote_setting_signal_from_joint_advantage',
        'full_human_windows_relay_precursor_and_common_future',
        'missetting_reversal_refusal_and_selection_change_the_score',
        'proper_clock_and_wavelength_calibration_change_the_record_gate',
        'resource_and_attaining_repair_match_on_both_marginals')
    living_decision = @('all_issued_trials_require_both_inputs_and_latched_commands',
        'binary_measurements_attain_the_support_bound_on_a_rational_grid',
        'born_cells_branch_policies_and_optimal_local_comparison',
        'conditional_thresholds_ties_and_choice_before_the_cue',
        'interpretation_maps_error_budget_and_consistent_relabelling',
        'source_creation_full_windows_flat_deadlines_and_future_gate',
        'station_support_optical_codes_recording_and_extreme_case',
        'exact_clock_offsets_calibration_and_packet_retractions',
        'cue_conditional_minimax_and_rejection_risks',
        'independent_arrival_visibility_grid_uses_the_same_classical_information',
        'input_dependent_arrival_and_amended_same_basis_control',
        'transverse_common_boost_fits_all_directed_clock_transfers_numerically',
        'local_acceleration_margin_has_an_exact_conservative_readout_certificate',
        'local_input_availability_and_gate_delivery_are_separate',
        'pre_cue_minimax_changes_with_the_branch_map')
    lamp_and_reserve = @('agreement_and_individual_accuracy_use_different_comparisons',
        'fixed_spectrum_control_pairs_only_matched_targets_and_changed_surrounds',
        'twenty_fair_independent_guesses_have_one_perfect_sequence',
        'ordinary_and_inverted_wiring_preserve_the_same_reserve_predicate',
        'disconnected_balanced_lamp_leaves_both_energy_states_at_each_color',
        'only_a_current_authenticated_correction_ready_by_the_latch_changes_the_action',
        'aggregate_usable_energy_decides_even_at_the_reserve_boundary',
        'a_correct_forecast_can_be_refused_and_a_success_can_have_a_false_premise')
}
$inputs = @($modules.Keys | ForEach-Object { "lean4/$_.lean" }) +
          @($tests.Keys | ForEach-Object { "code/rust/tests/$_.rs" })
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
function Assert-CheckNames([string]$suite, [string[]]$required, [string[]]$actual) {
    $missing = @($required | Where-Object { $_ -cnotin $actual })
    $unexpected = @($actual | Where-Object { $_ -cnotin $required })
    if ($actual.Count -ne $required.Count -or $missing.Count -or $unexpected.Count) {
        throw "Wrong checks in ${suite}: expected $($required.Count), found $($actual.Count); missing [$missing]; unexpected [$unexpected]"
    }
}

$base = Invoke-Checked 'git' @('-C',$repo,'rev-parse','--verify','--end-of-options',"$PinnedCommit^{commit}")
$gatePath = [IO.Path]::GetRelativePath($repo, $PSCommandPath).Replace('\', '/')
$invocation = @('pwsh','-NoProfile','-File',$gatePath,'-PinnedCommit',$base)
if ($ReceiptPath) {
    $invocation += @('-ReceiptPath', [IO.Path]::GetRelativePath($repo, $ReceiptPath).Replace('\', '/'))
}
$receipt = [ordered]@{
    scope = 'Existing Lean declarations, all-issued-trial controls, audit arithmetic, numerical spacetime checks and finite lamp and reserve controls'
    core_revision = $base
    gate_path = $gatePath
    invocation_from_repo_root = $invocation
    powershell_version = $PSVersionTable.PSVersion.ToString()
    core_box_path = $box
    inputs_relative_to = $relative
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
    $receipt.lake_version = (Invoke-Checked 'lake' @('--version')) -join "`n"
    $receipt.lean_version = (Invoke-Checked 'lake' @('env','lean','--version')) -join "`n"
    $prereqs = @('+WitnessedDifference.TsirelsonOperatorSOS','+WitnessedDifference.ChshRepairFloor',
        '+WitnessedDifference.SignedBellReconstruction','+WitnessedDifference.NoSignallingCore',
        '+Reasoning.ReportDescent')
    $null = Invoke-Checked 'lake' (@('build') + $prereqs)
    $receipt.prerequisites = $prereqs
    foreach ($name in $modules.Keys) {
        $source = "$relative/lean4/$name.lean"
        $output = Invoke-Checked 'lake' @('env','lean','-o',".lake/build/lib/lean/$name.olean",$source)
        $prints = [ordered]@{}
        foreach ($line in $output) {
            if ($line -cmatch "^'([^']+)' does not depend on any axioms$") {
                $declaration = $Matches[1]
                $deps = @()
            } elseif ($line -cmatch "^'([^']+)' depends on axioms: \[([^\]]+)\]$") {
                $declaration = $Matches[1]
                $deps = @($Matches[2] -split ',\s*')
                if (@($deps | Where-Object { $_ -cnotin @('propext','Quot.sound') }).Count) {
                    throw "Unexpected dependencies for $declaration ($deps)"
                }
            } elseif ($line -match '\bwarning:') {
                throw "Lean reported a warning in ${name}: $line"
            } else {
                continue
            }
            if ($prints.Contains($declaration)) { throw "Duplicate axiom print: $declaration" }
            $prints[$declaration] = $deps
        }
        Assert-CheckNames $name $modules[$name] @($prints.Keys)
        $receipt.lean[$name] = $prints
        Write-Host "$name passed ($($prints.Count) declarations)"
    }
    # Bind the two displays read by the historical Rust control to the compiled Lean terms.
    $tableCheck = @'
import T06Verified
open WitnessedDifference.ChshRepairFloor
example : (List.range 16).map T06Review.p =
    [8,2,2,8, 8,2,2,8, 9,1,1,9, 1,9,9,1] := T06Review.cells
example : (List.range 16).map (marg T06Review.loc) =
    [8,2,2,8, 8,2,2,8, 7,3,3,7, 3,7,7,3] := T06Review.upperL.2.2
'@
    [IO.File]::WriteAllText((Join-Path $temp 'table_check.lean'), $tableCheck)
    $null = Invoke-Checked 'lake' @('env','lean','table_check.lean')
    $receipt.compiled_table_checks = @('T06Review.cells','T06Review.upperL')
    $receipt.rust_version = (Invoke-Checked 'rustc' @('--version') | Select-Object -Last 1)
    foreach ($test in $tests.Keys) {
        $exe = Join-Path $temp ($test + $(if ($IsWindows) { '.exe' } else { '' }))
        $null = Invoke-Checked 'rustc' @('--edition=2021','--test',"$relative/code/rust/tests/$test.rs",'-o',$exe)
        $output = @(Invoke-Checked $exe @('--test-threads=1'))
        $passed = @($output | Where-Object { $_ -cmatch '^test .+ \.\.\. ok$' })
        $names = @($passed -creplace '^test (.+) \.\.\. ok$', '$1')
        Assert-CheckNames $test $tests[$test] $names
        $count = $tests[$test].Count
        if (!($output -match "^test result: ok\. $count passed; 0 failed; 0 ignored; 0 measured; 0 filtered out;")) {
            throw "Unexpected Rust test result for $test"
        }
        $receipt.rust[$test] = $passed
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
