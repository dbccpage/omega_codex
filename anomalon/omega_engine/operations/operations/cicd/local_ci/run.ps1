<#
.SYNOPSIS
  Local CI for omega_codex: run only the checks a commit's changes reach, in Linux containers.
  Never talks to GitHub Actions; nothing here can bill.

.DESCRIPTION
  RESULT is one of:
    PASS        every planned check ran and passed, nothing was skipped, and no changed
                code/data file is unwatched (exit 0)
    FAIL        a check failed, timed out, or could not run (exit 1)
    INCOMPLETE  everything that ran passed, but a changed file is unwatched, a test was
                skipped, or a planned check produced no result (exit 2)
  Only one run at a time: a second concurrent invocation is refused, not interleaved.

.EXAMPLE
  anomalon/omega_engine/operations/operations/cicd/local_ci/run.ps1                          # HEAD vs origin/main, affected checks only
  anomalon/omega_engine/operations/operations/cicd/local_ci/run.ps1 -PlanOnly                # what would run and why; runs nothing
  anomalon/omega_engine/operations/operations/cicd/local_ci/run.ps1 -Ref my-branch           # another branch, without checking it out
  anomalon/omega_engine/operations/operations/cicd/local_ci/run.ps1 -Waive "research/*.json" # accept named unwatched paths (recorded)
  anomalon/omega_engine/operations/operations/cicd/local_ci/run.ps1 -All                     # full sweep (explicit only)
  anomalon/omega_engine/operations/operations/cicd/local_ci/run.ps1 -DiskReport              # sizes of the omega-ci images and volume
#>
param(
  [string]$Ref = "HEAD",
  [string]$Base = "origin/main",
  [switch]$All,
  [switch]$PlanOnly,
  [switch]$DiskReport,
  [string[]]$Waive = @(),
  [string[]]$AllowSkip = @(),
  [int]$TimeoutSeconds = 3600,
  # Resource caps per container, so a run cannot take the laptop down. --cpuset-cpus (not --cpus)
  # so that lake and lean see only these cores and start that many jobs. Docker's VM has 8 CPUs
  # and about 4 GB; the defaults leave half the CPUs and about 1 GB of the VM for everything else.
  [int]$Cpus = 4,
  [string]$Memory = "3g",
  # Refuse to start if C: has less free space than this; Docker's disk file grows and does not
  # shrink on its own.
  [double]$MinFreeGB = 3
)
$ErrorActionPreference = "Stop"

if ($DiskReport) {
  docker image ls "omega-ci" --format "{{.Repository}}:{{.Tag}}  {{.Size}}"
  docker system df -v | Select-String "omega-ci"
  docker run --rm --mount "type=volume,src=omega-ci-work,dst=/work" --entrypoint sh omega-ci:py -c `
    'du -sh /work/repo /work/repo/.lake /work/cargo-target 2>/dev/null'
  exit 0
}

$freeGB = [math]::Round((Get-PSDrive -Name ($env:SystemDrive.TrimEnd(':'))).Free / 1GB, 1)
if ($freeGB -lt $MinFreeGB) {
  Write-Host "Only $freeGB GB free on $env:SystemDrive (minimum $MinFreeGB GB). Not starting; see -DiskReport." -ForegroundColor Red
  exit 4
}

$repo = (git rev-parse --show-toplevel).Trim()
# The common git dir holds the objects and refs for the main checkout and every linked worktree.
$gitCommon = (git rev-parse --path-format=absolute --git-common-dir).Trim()
$ctx = Join-Path $repo "anomalon/omega_engine/operations/operations/cicd/local_ci"

# One run at a time on this machine: the OS drops this lock if the process dies.
$lockPath = Join-Path ([IO.Path]::GetTempPath()) "omega-ci.lock"
try {
  $lock = [IO.File]::Open($lockPath, 'OpenOrCreate', 'ReadWrite', 'None')
} catch {
  Write-Host "Another local CI run is in progress ($lockPath). Refusing to interleave." -ForegroundColor Red
  exit 3
}

$runId = "{0:yyyyMMdd-HHmmss}-{1}" -f (Get-Date), $PID
$out = Join-Path ([IO.Path]::GetTempPath()) "omega-ci-out/$runId"
New-Item -ItemType Directory -Force $out | Out-Null

$dockerfileHash = (Get-FileHash (Join-Path $ctx "Dockerfile") -Algorithm SHA256).Hash
function Ensure-Image([string]$target) {
  $builtHash = docker image inspect --format '{{index .Config.Labels "omega-ci.dockerfile"}}' "omega-ci:$target" 2>$null
  if ($LASTEXITCODE -ne 0 -or $builtHash -ne $dockerfileHash) {
    Write-Host "Building omega-ci:$target..."
    docker build --target $target --label "omega-ci.dockerfile=$dockerfileHash" -t "omega-ci:$target" $ctx
    if ($LASTEXITCODE -ne 0) { throw "image build failed: $target" }
  }
}

function Invoke-Ci([string]$image, [string[]]$ciArgs) {
  # The runner scripts come from this checkout (read-only), so editing them never needs an image rebuild.
  docker run --rm --cpuset-cpus "0-$($Cpus - 1)" --memory $Memory --memory-swap $Memory --pids-limit 4096 `
    --mount "type=bind,src=$gitCommon,dst=/src,readonly" `
    --mount "type=bind,src=$ctx,dst=/opt/omega-ci,readonly" `
    --mount "type=volume,src=omega-ci-work,dst=/work" `
    --mount "type=bind,src=$out,dst=/out" `
    "omega-ci:$image" @ciArgs | Out-Host
  return [int]$LASTEXITCODE
}

try {
  $sha = git rev-parse --verify --end-of-options "${Ref}^{commit}"
  if ($LASTEXITCODE -ne 0) { throw "Cannot resolve ref: $Ref" }
  $sha = $sha.Trim()
  if (-not $All) {
    $baseSha = git rev-parse --verify --end-of-options "${Base}^{commit}"
    if ($LASTEXITCODE -ne 0) { throw "Cannot resolve base: $Base" }
    $baseSha = $baseSha.Trim()
  } else {
    $baseSha = $sha
  }
  Write-Host "omega_codex local CI run $runId : $Ref = $($sha.Substring(0,10)) vs $Base"

  Ensure-Image "py"
  $planArgs = @("plan", "--sha", $sha, "--base", $baseSha)
  if ($All) { $planArgs += "--all" }
  if ($Waive.Count) { $planArgs += @("--waive") + $Waive }
  if ((Invoke-Ci "py" $planArgs) -ne 0) { throw "planning failed" }
  $plan = Get-Content (Join-Path $out "plan.json") -Raw | ConvertFrom-Json
  if ($plan.sha -ne $sha -or $plan.base -ne $baseSha) { throw "Plan SHA or base differs from the requested comparison." }

  Write-Host ""
  Write-Host ("{0} changed files -> {1} checks" -f @($plan.changed).Count, @($plan.plan).Count)
  foreach ($p in $plan.plan) {
    Write-Host ("  [{0,-6}] {1}" -f $p.toolchain, $p.check)
    foreach ($w in ($p.why | Select-Object -First 2)) { Write-Host "            because $w" -ForegroundColor DarkGray }
  }
  foreach ($f in $plan.unwatched_code_or_data) { Write-Host "  UNWATCHED $f" -ForegroundColor Yellow }
  foreach ($f in $plan.waived) { Write-Host "  WAIVED    $f" -ForegroundColor DarkYellow }
  if ($PlanOnly) { exit $(if ($plan.complete) { 0 } else { 2 }) }

  $need = @($plan.plan | ForEach-Object { $_.toolchain } | Sort-Object -Unique)
  $runArgs = @("--sha", $sha, "--timeout", $TimeoutSeconds)
  if ($AllowSkip.Count) { $runArgs += @("--allow-skip") + $AllowSkip }
  # Python items run in the Lean image when Lean is needed anyway (it is a superset), else in py.
  if ($need -contains "lean") {
    Ensure-Image "lean"
    [void](Invoke-Ci "lean" (@("run", "--toolchains", "lean,python") + $runArgs))
  } elseif ($need -contains "python") {
    [void](Invoke-Ci "py" (@("run", "--toolchains", "python") + $runArgs))
  }
  if ($need -contains "rust") {
    Ensure-Image "rust"
    [void](Invoke-Ci "rust" (@("run", "--toolchains", "rust") + $runArgs))
  }

  $results = @(Get-ChildItem $out -Filter "results-*.json" | ForEach-Object {
      $r = Get-Content $_ -Raw | ConvertFrom-Json
      if ($r.sha -ne $sha) { throw "results in $($_.Name) are for $($r.sha), expected $sha" }
      $r.results })
  $byStatus = $results | Group-Object status -AsHashTable -AsString
  $count = { param($s) if ($byStatus -and $byStatus.ContainsKey($s)) { $byStatus[$s].Count } else { 0 } }
  $planned = @($plan.plan | ForEach-Object { $_.check })
  $missing = @($planned | Where-Object { $_ -notin @($results | ForEach-Object { $_.check }) })
  $bad = (& $count "FAIL") + (& $count "TIMEOUT") + (& $count "NOT_RUN")
  $verdict = if ($bad) { "FAIL" }
             elseif ((& $count "SKIPPED") -or $missing.Count -or -not $plan.complete) { "INCOMPLETE" }
             else { "PASS" }

  Write-Host ""
  Write-Host ("RESULT {0}: {1} pass, {2} fail, {3} timeout, {4} not run, {5} skipped-tests, {6} unwatched, {7} missing  (sha {8}, run {9})" -f `
    $verdict, (& $count "PASS"), (& $count "FAIL"), (& $count "TIMEOUT"), (& $count "NOT_RUN"), (& $count "SKIPPED"),
    @($plan.unwatched_code_or_data).Count, $missing.Count, $sha.Substring(0,10), $runId)
  $results | Where-Object { $_.status -ne "PASS" } | ForEach-Object { Write-Host "  $($_.status) $($_.check) rc=$($_.rc)" -ForegroundColor Red }
  $missing | ForEach-Object { Write-Host "  MISSING $_" -ForegroundColor Red }
  Write-Host "Plan and results kept in $out"
  exit $(switch ($verdict) { "PASS" { 0 } "FAIL" { 1 } default { 2 } })
} finally {
  $lock.Dispose()
}
