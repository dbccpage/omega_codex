param([switch] $ChoiceComparison)

$ErrorActionPreference = 'Stop'
$PSNativeCommandUseErrorActionPreference = $false
$repo = (Resolve-Path -LiteralPath (Join-Path $PSScriptRoot '../../..')).Path
$leanRoot = Join-Path $repo 'lean4'
$sourceTree = Join-Path $leanRoot 'research/unnamed_structure'
$records = Join-Path $repo 'dag/derivations/08_spine/unnamed_structure/record'
$lock = Join-Path (Split-Path $repo -Parent) '.lean_build.lock'
if ($env:OS -eq 'Windows_NT') {
    $canonicalLock = 'C:/Users/a343o/source/repos/.lean_build.lock'
    if (Test-Path -LiteralPath (Split-Path $canonicalLock -Parent)) {
        $lock = $canonicalLock
    }
}
$previousLeanPath = $env:LEAN_PATH
$lockHandle = $null
$declarations = 0
$mutants = 0
$known = [System.Collections.Generic.HashSet[string]]::new()
$built = [System.Collections.Generic.HashSet[string]]::new()
$mutationGroups = @(
    @{
        Module = 'research.unnamed_structure.C2.Mutants'
        Cases = @(
            'Unnamed.C2Mutants.M01 Unnamed.occurrence_forgets_labels'
            'Unnamed.C2Mutants.M02 Unnamed.occurrence_iff_ends'
            'Unnamed.C2Mutants.M03 Unnamed.relation_iff_ends'
            'Unnamed.C2Mutants.M04 Unnamed.unique_occurrence'
            'Unnamed.C2Mutants.M05 Unnamed.raw_maps_not_unique'
            'Unnamed.C2Mutants.M06 Unnamed.unique_map_class'
            'Unnamed.C2Mutants.M07 Unnamed.no_invariant_selection'
            'Unnamed.C2Mutants.M08 Unnamed.orient_initial'
            'Unnamed.C2Mutants.M09 Unnamed.oriented_iso_oneOcc'
            'Unnamed.C2Mutants.M10 Unnamed.extraction_iff_binary_selection'
            'Unnamed.C2Mutants.M11 Unnamed.binary_selection_implies_unique_choice'
            'Unnamed.C2Mutants.M12 Unnamed.partner_supported'
            'Unnamed.C2Mutants.M13 Unnamed.rehouse_partner'
            'Unnamed.C2Mutants.M14 Unnamed.iso_bool'
            'Unnamed.C2Mutants.M15 Unnamed.selection_orients'
        )
    }
    @{
        Module = 'research.unnamed_structure.C3.Mutants'
        Cases = @(
            'Unnamed.ApartFirst.C3Mutants.M01 Unnamed.ApartFirst.same_equivalence'
            'Unnamed.ApartFirst.C3Mutants.M02 Unnamed.ApartFirst.same_can_fail_transitivity'
            'Unnamed.ApartFirst.C3Mutants.M03 Unnamed.ApartFirst.tight_pair_gives_ends'
            'Unnamed.ApartFirst.C3Mutants.M04 Unnamed.ApartFirst.single_orbit_apart'
            'Unnamed.ApartFirst.C3Mutants.M05 Unnamed.ApartFirst.observer_cotransitivity_price'
            'Unnamed.ApartFirst.C3Mutants.M06 Unnamed.ApartFirst.restricted_forcing_can_be_stronger'
            'Unnamed.ApartFirst.C3Mutants.M07 Unnamed.ApartFirst.relative_unique_map_class'
            'Unnamed.ApartFirst.C3Mutants.M08 Unnamed.ApartFirst.distinction_at_type_level'
        )
    }
    @{
        Module = 'research.unnamed_structure.C4.Mutants'
        Cases = @(
            'Unnamed.QuantumFork.C4Mutants.M01 Unnamed.QuantumFork.no_internal_half_exchange'
            'Unnamed.QuantumFork.C4Mutants.M02 Unnamed.QuantumFork.four_point_half_exchange'
            'Unnamed.QuantumFork.C4Mutants.M03 Unnamed.QuantumFork.half_exchange_needs_four'
            'Unnamed.QuantumFork.C4Mutants.M04 Unnamed.QuantumFork.antisymmetric_square'
            'Unnamed.QuantumFork.C4Mutants.M05 Unnamed.QuantumFork.scalar_half_exchange_requires_root'
            'Unnamed.QuantumFork.C4Mutants.M06 Unnamed.QuantumFork.scalar_half_exchange_of_root'
            'Unnamed.QuantumFork.C4Mutants.M07 Unnamed.QuantumFork.field_half_exchange_iff'
            'Unnamed.QuantumFork.C4Mutants.M08 Unnamed.QuantumFork.gaussian_half_exchange'
            'Unnamed.QuantumFork.C4Mutants.M09 Unnamed.QuantumFork.diagonal_retract'
            'Unnamed.QuantumFork.C4Mutants.M10 Unnamed.QuantumFork.sign_average_gives_retraction'
            'Unnamed.QuantumFork.C4Mutants.M11 Unnamed.QuantumFork.phase_lost'
            'Unnamed.QuantumFork.C4Mutants.M12 Unnamed.QuantumFork.no_full_recovery_from_retraction'
            'Unnamed.QuantumFork.C4Mutants.M13 Unnamed.LocalDifference.classical_iff_glues'
            'Unnamed.QuantumFork.C4Mutants.M14 Unnamed.LocalDifference.one_context_recovers'
            'Unnamed.QuantumFork.C4Mutants.M15 Unnamed.LocalDifference.two_contexts_glue'
            'Unnamed.QuantumFork.C4Mutants.M16 Unnamed.LocalDifference.two_pair_presheaf_glues'
            'Unnamed.QuantumFork.C4Mutants.M17 Unnamed.LocalDifference.specker_no_section'
            'Unnamed.QuantumFork.C4Mutants.M18 Unnamed.LocalDifference.specker_no_nonnegative_extension'
            'Unnamed.QuantumFork.C4Mutants.M19 Unnamed.LocalDifference.two_binary_tables_glue'
        )
    }
    @{
        Module = 'research.unnamed_structure.C5.Mutants'
        Cases = @(
            'Unnamed.Reflective.C5Mutants.M01 Unnamed.Reflective.sum_models_pair'
            'Unnamed.Reflective.C5Mutants.M02 Unnamed.Reflective.inductive_models_pair'
            'Unnamed.Reflective.C5Mutants.M03 Unnamed.Reflective.prop_iso_iff_readout'
            'Unnamed.Reflective.C5Mutants.M04 Unnamed.Reflective.prop_readout_of_unique_choice'
            'Unnamed.Reflective.C5Mutants.M05 Unnamed.Reflective.checker_realizes_pair'
            'Unnamed.Reflective.C5Mutants.M06 Unnamed.Reflective.checker_distinguishes_inputs'
        )
    }
    @{
        Module = 'research.unnamed_structure.C6.Mutants'
        Cases = @(
            'Unnamed.Rebuild.C6Mutants.M01 Unnamed.Rebuild.bool_orientation_is_d2'
            'Unnamed.Rebuild.C6Mutants.M02 Unnamed.Rebuild.d2_initial_rebuilt'
            'Unnamed.Rebuild.C6Mutants.M03 Unnamed.Rebuild.oriented_local_iff_decidable_eq'
            'Unnamed.Rebuild.C6Mutants.M04 Unnamed.Rebuild.selection_rebuilds_local'
            'Unnamed.Rebuild.C6Mutants.M05 Unnamed.Rebuild.ne_forced_rebuilt'
            'Unnamed.Rebuild.C6Mutants.M06 Unnamed.Rebuild.bill_leaves_open_from_pair'
            'Unnamed.Rebuild.C6Mutants.M07 Unnamed.Rebuild.floor_supply_iff_pair_embeds'
            'Unnamed.Rebuild.C6Mutants.M08 Unnamed.Rebuild.floor_supply_iff_bool_embeds_rebuilt'
        )
    }
    @{
        Module = 'research.unnamed_structure.C6.ReviewMutants'
        Cases = @(
            'Unnamed.ReviewMutants.M01 Unnamed.Presentations.bool_graph_iff_s2'
            'Unnamed.ReviewMutants.M02 Unnamed.Presentations.free_single_orbit_is_involutive'
            'Unnamed.ReviewMutants.M03 Unnamed.Presentations.occurrence_independent'
            'Unnamed.ReviewMutants.M04 Unnamed.Presentations.occurrence_roundtrips'
            'Unnamed.ReviewMutants.M05 Unnamed.Presentations.maps_to_bool_iff_decidable'
            'Unnamed.ReviewMutants.M06 Unnamed.ApartFirst.cotransitive_pair_can_fail_tightness'
            'Unnamed.ReviewMutants.M07 Unnamed.LocalDifference.pr_table_support'
            'Unnamed.ReviewMutants.M08 Unnamed.LocalDifference.pr_table_matching_overlap'
            'Unnamed.ReviewMutants.M09 Unnamed.LocalDifference.pr_no_section'
            'Unnamed.ReviewMutants.M10 Unnamed.LocalDifference.triangle_can_glue'
            'Unnamed.ReviewMutants.M11 Unnamed.QuantumFork.half_exchange_on_four'
            'Unnamed.ReviewMutants.M12 Unnamed.Reflective.prop_readout_iff_unique_choice'
            'Unnamed.ReviewMutants.M13 Unnamed.Reflective.checker_image_iso'
            'Unnamed.ReviewMutants.M14 Unnamed.Reflective.checker_image_receives'
            'Unnamed.ReviewMutants.M15 Unnamed.Reflective.checker_encoded_verdicts'
            'Unnamed.ReviewMutants.M16 Unnamed.Rebuild.per_object_orientation_iff_unique_choice_bool'
            'Unnamed.ReviewMutants.M17 Unnamed.QuantumFork.retraction_loses_imaginary_coherence'
            'Unnamed.ReviewMutants.M18 Unnamed.LocalDifference.pr_overlap_is_shared'
        )
    }
)

function Invoke-Lean([string[]] $Arguments) {
    # Elan selects the repository's pinned toolchain. Calling Lean directly keeps
    # LEAN_PATH on the fresh scratch cache; `lake env` prepends the normal cache
    # and can resolve a research namespace there before its new imports exist.
    $lines = @(& lean @Arguments 2>&1 | ForEach-Object { [string]$_ })
    [pscustomobject]@{ Exit = $LASTEXITCODE; Lines = $lines }
}

function Build-Module([string] $Module) {
    if ($built.Contains($Module)) { return }
    $path = $Module.Replace('.', '/')
    $series = $Module.StartsWith('research.unnamed_structure.')
    $sourceRoot = $leanRoot
    $source = Join-Path $sourceRoot "$path.lean"
    if (!(Test-Path -LiteralPath $source)) {
        throw "Project module does not exist: $Module"
    }
    $content = Get-Content -LiteralPath $source -Raw -Encoding UTF8
    foreach ($header in [regex]::Matches($content, '(?m)^(?:public )?import (\S+)')) {
        $dependency = $header.Groups[1].Value
        $candidate = Join-Path $repo ('lean4/' + $dependency.Replace('.', '/') + '.lean')
        if ($dependency.StartsWith('research.unnamed_structure.') -or (Test-Path -LiteralPath $candidate)) {
            Build-Module $dependency
        }
    }
    $artifact = Join-Path $env:LEAN_PATH "$path.olean"
    New-Item -ItemType Directory -Path (Split-Path $artifact) -Force | Out-Null
    $result = Invoke-Lean @("--root=$sourceRoot", '-o', $artifact, $source)
    $log = $result.Lines -join "`n"
    if ($result.Exit -ne 0 -or $log -match 'warning:|error:') {
        throw "Lean rejected ${Module}:`n$log"
    }
    if ($series) {
        $receipt = Join-Path $records ([IO.Path]::ChangeExtension([IO.Path]::GetRelativePath($sourceTree, $source), '.axioms.txt'))
        $named = [regex]::Matches($content, '(?m)^(?:private )?theorem (\S+)')
        if ($named.Count -ne 0 -and !(Test-Path -LiteralPath $receipt)) {
            throw "Missing axiom census for $Module"
        }
        if (Test-Path -LiteralPath $receipt) {
            $names = [regex]::Matches($log, "(?m)^'([^']+)' (?:does not depend|depends on axioms)")
            if ($names.Count -ne $named.Count -or
                $log -cne ((Get-Content -LiteralPath $receipt -Encoding UTF8) -join "`n")) {
                throw "Axiom census differs for ${Module}:`n$log"
            }
            foreach ($entry in [regex]::Matches($log, 'depends on axioms: \[([^\]]*)\]')) {
                foreach ($axiom in $entry.Groups[1].Value.Split(',').Trim()) {
                    if ($axiom -notin @('propext', 'Quot.sound')) {
                        throw "Unexpected axiom in ${Module}: $axiom"
                    }
                }
            }
            foreach ($name in $names) {
                if (!$known.Add($name.Groups[1].Value)) { throw "Duplicate census entry: $name" }
            }
            $script:declarations += $named.Count
        }
        Write-Output "PASS $Module"
    }
    $built.Add($Module) | Out-Null
}

function Check-MutationGroup($Group) {
    Build-Module $Group.Module
    $definitions = Get-Content -LiteralPath (Join-Path $leanRoot ($Group.Module.Replace('.', '/') + '.lean')) -Raw -Encoding UTF8
    if ([regex]::Matches($definitions, '(?m)^def M\d\d\s*:').Count -ne $Group.Cases.Count) {
        throw "Unmapped mutant in $($Group.Module)"
    }
    $scratchFile = Join-Path $scratch 'Reject.lean'
    $source = @("import $($Group.Module)", '')
    foreach ($case in $Group.Cases) {
        $pair = $case.Split(' ')
        if (!$known.Remove($pair[1])) { throw "Missing or duplicate mutation target: $($pair[1])" }
        $source += "example : $($pair[0]) := @$($pair[1])"
    }
    [IO.File]::WriteAllLines($scratchFile, [string[]]$source)
    $result = Invoke-Lean @($scratchFile)
    $errors = @($result.Lines | Where-Object { $_ -match ': error' })
    if ($result.Exit -ne 1 -or $errors.Count -ne $Group.Cases.Count) {
        throw "Unexpected rejection count for $($Group.Module):`n$($result.Lines -join "`n")"
    }
    for ($i = 0; $i -lt $errors.Count; $i++) {
        $line = $i + 3
        if ($errors[$i] -notmatch "Reject\.lean:${line}:\d+: error(?:\(lean\.typeMismatch\))?: (?:Type mismatch|Application type mismatch)") {
            throw "Unexpected mutation diagnostic: $($errors[$i])"
        }
    }
    $script:mutants += $errors.Count
    Write-Output "REJECTED $($errors.Count) statements from $($Group.Module)"
}

Push-Location $repo
try {
    $lockHandle = [IO.File]::Open($lock, [IO.FileMode]::CreateNew, [IO.FileAccess]::ReadWrite, [IO.FileShare]::Read)
    $bytes = [Text.Encoding]::UTF8.GetBytes("Unnamed structure review, PID=$PID")
    $lockHandle.Write($bytes, 0, $bytes.Length)
    $lockHandle.Flush()
    $scratch = Join-Path $repo ('.lake/unnamed-structure-check/' + [Guid]::NewGuid().ToString('N'))
    $env:LEAN_PATH = Join-Path $scratch 'lib'
    New-Item -ItemType Directory -Path $env:LEAN_PATH -Force | Out-Null
    $version = Invoke-Lean @('--version')
    if ($version.Exit -ne 0 -or ($version.Lines -join '') -notmatch 'version 4\.33\.0') {
        throw "Expected pinned Lean 4.33.0: $($version.Lines -join ' ')"
    }
    Write-Output $version.Lines
    foreach ($group in $mutationGroups) { Check-MutationGroup $group }

    Build-Module 'research.unnamed_structure.C1.Mutants'
    $c1 = @(Get-ChildItem -LiteralPath (Join-Path $sourceTree 'C1/mutants') -Filter 'M*.lean' | Sort-Object Name)
    if ($c1.Count -ne 15) { throw 'Expected 15 preserved C1 mutants' }
    $c1Declarations = @($known | Where-Object { $_.StartsWith('UnnamedStructure.C1.') })
    $c1Report = Get-Content -LiteralPath (Join-Path $records 'C1/MUTANTS.md') -Raw -Encoding UTF8
    foreach ($name in $c1Declarations) {
        if (!$c1Report.Contains(($name.Split('.')[-1]))) { throw "Unmapped C1 declaration: $name" }
        $known.Remove($name) | Out-Null
    }
    foreach ($case in $c1) {
        $result = Invoke-Lean @($case.FullName)
        $errors = @($result.Lines | Where-Object { $_ -match ': error' })
        if ($result.Exit -ne 1 -or $errors.Count -ne 1 -or $errors[0] -notmatch 'error: Type mismatch') {
            throw "Unexpected C1 mutation result for $($case.Name):`n$($result.Lines -join "`n")"
        }
        $mutants++
    }
    if ($c1Declarations.Count -ne 2 * $c1.Count -or $known.Count -ne 0 -or
        $declarations -ne $mutants + $c1.Count) {
        throw "Unmapped declarations: $($known -join ', ')"
    }

    $remaining = @(Get-ChildItem -LiteralPath $sourceTree -Filter '*.lean' -Recurse | Where-Object {
        $_.Directory.Name -ne 'mutants' -and
        !$built.Contains(([IO.Path]::GetRelativePath($leanRoot, $_.FullName) -replace '\.lean$', '').Replace('\', '.').Replace('/', '.'))
    })
    if ($remaining.Count -ne 0) { throw "Unreplayed Lean source: $($remaining.Name -join ', ')" }
    Write-Output "PASS $mutants research theorems and false-statement controls, plus $($c1.Count) named C1 falsity certificates"

    if ($ChoiceComparison) {
        $source = Join-Path $repo 'fm/lean/Math/Owe200/ChoiceComparison.lean'
        $result = Invoke-Lean @("--root=$repo", $source)
        $expected = Get-Content -LiteralPath (Join-Path $repo 'dag/derivations/01_pregenesis/owe_200/evidence/ChoiceComparison.axioms.txt') -Encoding UTF8
        if ($result.Exit -ne 0 -or ($result.Lines -join "`n") -cne ($expected -join "`n")) {
            throw "OWE-200 Lean check or axiom census failed:`n$($result.Lines -join "`n")"
        }
        Write-Output $result.Lines
        Write-Output 'PASS OWE-200 fibre equivalence and classical control'
    }
} finally {
    $env:LEAN_PATH = $previousLeanPath
    if ($null -ne $lockHandle) {
        $lockHandle.Dispose()
        Remove-Item -LiteralPath $lock
    }
    Pop-Location
}

# Expected failing Lean controls leave LASTEXITCODE=1. Report successful replay
# explicitly so callers checking the script exit status do not see that value.
exit 0
