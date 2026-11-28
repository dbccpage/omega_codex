# TPP PowerShell Launcher Script for Paper Package 002
# Runs `py -3.12 -m gr_l1.entrypoints.run_notebook` (targets default_notebook_path(), accepts no CLI arguments)
if ($args.Count -gt 0) {
    Write-Error "code/run_notebook.ps1 accepts no CLI arguments (gr_l1.entrypoints.run_notebook targets default_notebook_path() only). Unexpected arguments: $($args -join ' ')"
    exit 2
}

$ScriptDir = if ($PSScriptRoot) { $PSScriptRoot } else { Split-Path -Parent $MyInvocation.MyCommand.Definition }
$PackageRoot = Split-Path -Parent $ScriptDir
$SrcDir = Join-Path $PackageRoot "src"
if (-not (Test-Path -LiteralPath $SrcDir -PathType Container)) {
    Write-Error "Source directory not found: $SrcDir"
    exit 1
}

Write-Host "Running TPP Reviewer Notebook launcher (py -3.12 -m gr_l1.entrypoints.run_notebook)..." -ForegroundColor Cyan

$prevPyPath = $env:PYTHONPATH
$exitCode = 1
try {
    if ([string]::IsNullOrEmpty($prevPyPath)) {
        $env:PYTHONPATH = $SrcDir
    } else {
        $env:PYTHONPATH = "$SrcDir$([IO.Path]::PathSeparator)$prevPyPath"
    }
    py -3.12 -m gr_l1.entrypoints.run_notebook
    $exitCode = $LASTEXITCODE
} finally {
    if ($null -eq $prevPyPath) {
        Remove-Item Env:PYTHONPATH -ErrorAction SilentlyContinue
    } else {
        $env:PYTHONPATH = $prevPyPath
    }
}
exit $exitCode
