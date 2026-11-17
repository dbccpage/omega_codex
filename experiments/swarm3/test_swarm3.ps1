# Offline, Pester-free regression tests. No real API calls or key reads, Rust, or Lean required.
# Run: powershell -NoProfile -File .\test_swarm3.ps1
# Add -IncludeProcessTests to exercise bounded harmless PowerShell child processes.
param([switch]$IncludeProcessTests)
$ErrorActionPreference = "Stop"
. (Join-Path $PSScriptRoot "swarm3.ps1") -LibraryOnly
$script:assertions = 0
function Assert($condition, [string]$message) {
  if (-not $condition) { throw "FAILED: $message" }
  $script:assertions++
}
function Assert-Throws([scriptblock]$action, [string]$message) {
  $threw = $false
  try { & $action } catch { $threw = $true }
  Assert $threw $message
}
function Process-Result([string]$stdout, [int]$exitCode = 0, [string]$status = "completed") {
  return @{ stdout = $stdout; stderr = ""; exit_code = $exitCode; status = $status }
}
Assert ((Get-TextSha256 "abc") -eq "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad") "full SHA-256 known vector"
Assert ((Get-Alias -Name h).Definition -eq "Get-History") "hash helper works without changing the built-in history alias"
Assert ((Get-TextSha256 "abc").Length -eq 64) "digests are not truncated"
Assert ((Quote-NativeArgument "hello world") -eq '"hello world"') "native argument with spaces"
Assert ((Quote-NativeArgument 'a"b') -eq '"a\"b"') "native embedded quote"
Assert ((Quote-NativeArgument 'C:\work\') -eq '"C:\work\\"') "native trailing slash"

# Backticks are literal in single-quoted here-strings, including Markdown fences.
$oneRust = @'
```rust
#[test] fn one() { assert_eq!(1, 1); }
```
'@
Assert (@(Blocks $oneRust "rust").Count -eq 1) "single Rust block"
Assert ($null -eq (Block ($oneRust + "`n" + $oneRust) "rust")) "two Rust blocks are ambiguous"
Assert ($null -eq (Block "no source" "rust")) "missing block"
$recordText = @'
```json
{"verdict":"ESTABLISHED","claim_version":"v1","scope":"all inputs","counterexample":null,"lean_theorems":["Demo.main"]}
```
'@
$record = Record $recordText
Assert ($null -ne $record) "valid single record"
Assert ($null -eq (Record ($recordText + "`n" + $recordText))) "duplicate record rejected"
Assert ($null -eq (Record ($recordText.Replace('"v1"', '"v2"')))) "narrowing must be declared"
Assert ($null -eq (Record ($recordText.Replace('"ESTABLISHED"', '"MADE_UP"')))) "unknown model verdict rejected"
Assert ($null -eq (Record ($recordText.Replace('"ESTABLISHED"', '"established"')))) "record vocabulary is exact"
Assert ($null -eq (Record ($recordText.Replace('{"verdict"', '[{"verdict"').Replace(']}', ']}]')))) "single-object JSON array is not a record"
Assert ($null -eq (Record ($recordText.Replace('"all inputs"', '42')))) "numeric scope is not coerced to a claim"
Assert ($null -eq (Record ($recordText.Replace('"all inputs"', '{"all":true}')))) "object scope is not coerced to a claim"
Assert ($null -eq (Record ($recordText.Replace('"all inputs"', '["all inputs"]')))) "array scope is not coerced to a claim"
Assert ($null -eq (Record ($recordText.Replace('"v1"', '"v2","narrowing":42')))) "numeric narrowing is not an explanation"
Assert ($null -eq (Record ($recordText.Replace('["Demo.main"]', '"Demo.main"')))) "theorem names must be a JSON array"
Assert ($null -eq (Record ($recordText.Replace('["Demo.main"]', '[42]')))) "theorem names must be strings"
Assert ($null -ne (Record ($recordText.Replace('["Demo.main"]', '[]')))) "a record can explicitly select no Lean declarations"
Assert ($null -ne (Record ($recordText.Replace('"v1"', '"v2","narrowing":"finite subcase"')))) "typed v2 narrowing remains valid"

$compile = Process-Result ""
$listing = Process-Result "one: test`ntwo: test`n"
$pass = Process-Result "running 2 tests`ntest one ... ok`ntest two ... ok`n`ntest result: ok. 2 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s`n"
Assert ((Test-RustExecution $compile $listing $pass).pass) "complete positive execution control"
$failedCompile = Process-Result "test result: ok. 2 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s" 1
Assert (-not (Test-RustExecution $failedCompile $listing $pass).pass) "compile failure cannot use a binary or stdout"
$fake = Process-Result $pass.stdout 7
Assert (-not (Test-RustExecution $compile $listing $fake).pass) "fake success stdout with nonzero exit rejected"
Assert (-not (Test-RustExecution $compile (Process-Result "") $pass).pass) "no independently listed tests"
Assert (-not (Test-RustExecution $compile (Process-Result "one: test`n") $pass).pass) "summary must match test inventory"
Assert (-not (Test-RustExecution $compile $listing (Process-Result ($pass.stdout + $pass.stdout))).pass) "duplicate summary rejected"
Assert (-not (Test-RustExecution $compile $listing (Process-Result ($pass.stdout.Replace('2 passed; 0 failed; 0 ignored', '1 passed; 0 failed; 1 ignored')))).pass) "ignored tests are not a complete pass"
Assert (-not (Test-RustExecution $compile $listing (Process-Result $pass.stdout 0 "timeout")).pass) "timeout is not passing evidence"
Assert (-not (Test-RustExecution $compile $listing (Process-Result $pass.stdout 0 "output_limit")).pass) "truncated output is not passing evidence"

$lean = Process-Result "Demo.main : True`n'Demo.main' depends on axioms: [propext, Quot.sound]`n"
Assert (Test-LeanAudit $lean @("Demo.main")) "selected declaration positive control"
Assert (-not (Test-LeanAudit (Process-Result $lean.stdout 1) @("Demo.main"))) "Lean nonzero exit rejected"
Assert (-not (Test-LeanAudit (Process-Result "'Demo.other' does not depend on any axioms`n") @("Demo.main"))) "unrelated declaration does not satisfy requested census"
Assert (-not (Test-LeanAudit (Process-Result "") @("Demo.main"))) "missing census rejected"
Assert (-not (Test-LeanAudit (Process-Result "'Demo.main' depends on axioms: [Classical.choice]`n") @("Demo.main"))) "forbidden dependency rejected"
Assert (-not (Test-LeanAudit (Process-Result ("'Demo.main' does not depend on any axioms`n" + $lean.stdout)) @("Demo.main"))) "duplicate spoofed census rejected"
Assert (-not (Test-LeanAudit $lean @())) "empty declaration census rejected"
$source = "theorem good : True := by trivial`n#print axioms good`n"
$audit = Get-LeanAuditSource $source @("good")
Assert (@([regex]::Matches($audit, '#print axioms good')).Count -eq 1) "harness owns one print per selected declaration"
Assert ($audit.Contains("#check good")) "selected type is printed"
Assert-Throws { Get-LeanAuditSource "#eval IO.println `"fake`"" @("good") } "candidate print code rejected"
Assert-Throws { Get-LeanAuditSource "import Unknown`ntheorem good : True := by trivial" @("good") } "unbound imports rejected"
Assert-Throws { Get-LeanAuditSource "public import Unknown`ntheorem good : True := by trivial" @("good") } "modified imports rejected"
Assert-Throws { Get-LeanAuditSource "initialize : IO Unit := IO.println `"fake`"" @("good") } "initialization IO rejected"
Assert-Throws { Get-LeanAuditSource "builtin_initialize : IO Unit := IO.println `"fake`"" @("good") } "builtin initialization IO rejected"
Assert-Throws { Get-LeanAuditSource "theorem bad : False := by sorry" @("bad") } "proof placeholder rejected"
Assert-Throws { Get-LeanAuditSource $source @("good", "good") } "duplicate requested names rejected"
Assert-Throws { Get-LeanAuditSource $source @("good`n#eval IO.println 1") } "declaration-name command injection rejected"

$evidence = @{ rust = "pass"; lean = "pass"; lean_axioms_ok = $true }
$verdict = Admit $record $evidence
Assert ($verdict.StartsWith("PROOF_CANDIDATE")) "unrelated successful programs cannot establish claim"
Assert (-not $verdict.StartsWith("ESTABLISHED")) "no automatic established status"
$record.verdict = "REFUTED"; $record | Add-Member -NotePropertyName counterexample -NotePropertyValue @{ n = 41 } -Force
$verdict = Admit $record $evidence
Assert ($verdict.StartsWith("COUNTEREXAMPLE_CANDIDATE")) "model witness remains candidate"
Assert (-not $verdict.StartsWith("COUNTEREXAMPLE (")) "no automatic verified refutation"
$record.counterexample = $null
Assert ((Admit $record $evidence).StartsWith("PROOF_GAP")) "no witness means gap"
Assert ((Admit $null $evidence).StartsWith("UNKNOWN")) "no model record is unknown"

$complete = @{ status = "completed"; output = @(@{ type = "message"; status = "completed"; content = @(@{ type = "output_text"; text = "candidate" }) }) } | ConvertTo-Json -Depth 8 -Compress
Assert ((Read-CompletedResponse $complete).text -eq "candidate") "completed response positive control"
Assert-Throws { Read-CompletedResponse ($complete.Replace('"completed"', '"incomplete"')) } "partial text is not completed output"
Assert-Throws { Read-CompletedResponse ($complete.Replace('"candidate"', '""')) } "empty completed output rejected"
Assert-Throws { Read-CompletedResponse ($complete.Replace('"output_text"', '"refusal"')) } "API refusal rejected"
Assert-Throws { Read-CompletedResponse '{"status":"completed","output":[],"error":{"message":"failed"}}' } "API error rejected"
$cache = @{ schema = "omega.swarm3.cache.v2"; request_sha = (Get-TextSha256 "request"); response_sha = (Get-TextSha256 $complete); response_json = $complete }
Assert ((Read-CacheEnvelope $cache (Get-TextSha256 "request")).text -eq "candidate") "cache positive control"
Assert-Throws { Read-CacheEnvelope $cache (Get-TextSha256 "different request") } "cache request binding"
$cache.response_json = $complete.Replace('candidate', 'changed')
Assert-Throws { Read-CacheEnvelope $cache (Get-TextSha256 "request") } "cache raw response binding"
$cache.schema = "legacy"
Assert-Throws { Read-CacheEnvelope $cache (Get-TextSha256 "request") } "legacy text cache cannot bypass completed status"

$reviewed = @{ candidate_sha = "old"; evidence = @{ candidate_sha = "old" }; falsifier_status = "completed_advisory"; falsifier_candidate_sha = "old" }
$pending = @{ candidate_sha = "new"; evidence = @{ candidate_sha = "new" }; falsifier_status = "not_run"; falsifier_candidate_sha = $null }
Assert ((Select-ReviewedFinal @($reviewed, $pending)).final.candidate_sha -eq "old") "pending integrated output cannot replace reviewed final"
Assert ($null -eq (Select-ReviewedFinal @($pending)).final) "no final without falsifier"
$reviewed.falsifier_candidate_sha = "different"
Assert ($null -eq (Select-ReviewedFinal @($reviewed)).final) "falsifier must bind to exact candidate"

# Default extraction is offline and does not launch even an available compiler.
$run = Join-Path ([IO.Path]::GetTempPath()) ("swarm3-offline-test-" + [guid]::NewGuid().ToString("N"))
$null = New-Item -ItemType Directory $run
$task = "frozen test claim"; $deadline = [DateTime]::UtcNow.AddMinutes(1)
$expectedLeanVersion = "4.33.0"; $ExecuteCandidates = $false
try {
  $e = Evidence ($oneRust + "`n" + $recordText) "offline"
  Assert ($e.rust -eq "not_run_execution_disabled") "generated code execution requires explicit opt-in"
  Assert ($e.processes.Count -eq 0) "default evidence extraction launches no process"
  Assert (Test-Path (Join-Path $run "evidenceoffline.json")) "offline evidence artifact persisted"
} finally { Remove-Item $run -Recurse -Force }

$future = [DateTime]::UtcNow.AddMinutes(1)
Assert-DispatchBudget 3 2 5 0 $future
$script:assertions++
Assert-Throws { Assert-DispatchBudget 3 2 4 0 $future } "complete parallel batch preflight"
Assert-Throws { Assert-DispatchBudget 5 1 6 1 $future } "reserve final falsifier before integrating"
Assert-Throws { Assert-DispatchBudget 0 0 5 0 ([DateTime]::UtcNow.AddSeconds(-1)) } "deadline applies to cache-only batches too"
Assert ((Get-RunExitCode "ROUND_LIMIT") -eq 0) "completed candidate workflow exit"
Assert ((Get-RunExitCode "STALLED") -eq 0) "reviewed unchanged candidate exit"
Assert ((Get-RunExitCode "BUDGET_EXHAUSTED") -eq 2) "incomplete budget has nonzero exit"
Assert ((Get-RunExitCode "INFRASTRUCTURE_ERROR") -eq 1) "infrastructure failure has nonzero exit"
Assert ((Get-RunExitCode $null) -eq 1) "unclassified stop cannot report successful completion"

# run.json is swapped in whole: the old or the new text, never a torn file.
$atomicDirectory = Join-Path ([IO.Path]::GetTempPath()) ("swarm3-atomic-test-" + [guid]::NewGuid().ToString("N"))
$null = New-Item -ItemType Directory -Path $atomicDirectory
try {
  $atomicPath = Join-Path $atomicDirectory "run.json"
  Write-TextAtomic $atomicPath '{"n":1}'
  Assert ([IO.File]::ReadAllText($atomicPath, $utf8) -eq '{"n":1}') "atomic write creates the file"
  Write-TextAtomic $atomicPath '{"n":2}'
  Assert ([IO.File]::ReadAllText($atomicPath, $utf8) -eq '{"n":2}') "atomic write replaces the file"
  Assert (@(Get-ChildItem -LiteralPath $atomicDirectory -Filter "*.tmp").Count -eq 0) "atomic write leaves no temporary file"
  Assert (@(Get-ChildItem -LiteralPath $atomicDirectory).Count -eq 1) "atomic write leaves no backup file"
} finally { Remove-Item $atomicDirectory -Recurse -Force }

# One general contract plus one family file per problem family.
Assert ((Get-ProblemFamily "FAMILY: phase_kernels`nCLAIM ...") -eq "phase_kernels") "family line parsed"
Assert ((Get-ProblemFamily "FAMILY: none`r`nCLAIM ...") -eq "none") "family line parsed with CRLF"
Assert ((Get-ProblemFamily "# Title`nFAMILY:none`n") -eq "none") "family line need not be first"
Assert-Throws { Get-ProblemFamily "CLAIM without a family" } "missing family line is refused"
Assert-Throws { Get-ProblemFamily "FAMILY: none`nFAMILY: phase_kernels`n" } "two family lines are refused"
Assert-Throws { Get-ProblemFamily "FAMILY: ../contract`n" } "family name cannot leave families"
Assert-Throws { Get-ProblemFamily "FAMILY: Phase_Kernels`n" } "family names are lower case"
Assert ((Join-SystemPrompt "C`n`n" "F`n") -eq "C`n`nF`n") "contract then family, one blank line"
$contractText = [IO.File]::ReadAllText((Join-Path $PSScriptRoot "contract.md"), $utf8)
foreach ($word in @("phase", "kernel", "cyclotomic", "Z/N", "zeta", "quantum")) {
  Assert (-not $contractText.ToLowerInvariant().Contains($word.ToLowerInvariant())) "contract carries no family text ($word)"
}
Assert (-not (Test-Path (Join-Path $PSScriptRoot "system.md"))) "no family-wired system.md left"
$problemFiles = @(Get-ChildItem -LiteralPath (Join-Path $PSScriptRoot "problems") -Filter "*.md")
Assert ($problemFiles.Count -ge 2) "problem files found"
foreach ($file in $problemFiles) {
  $name = Get-ProblemFamily ([IO.File]::ReadAllText($file.FullName, $utf8))
  Assert (Test-Path -LiteralPath (Join-Path (Join-Path $PSScriptRoot "families") "$name.md") -PathType Leaf) "family file exists for $($file.Name)"
}

if ($IncludeProcessTests) {
  $shell = (Get-Process -Id $PID).Path
  $working = (Get-Location).Path
  $result = Invoke-BoundedProcess $shell @("-NoLogo", "-NoProfile", "-NonInteractive", "-Command", "Write-Output 'fake success'; exit 7") $working ([DateTime]::UtcNow.AddSeconds(10)) 5
  Assert ($result.status -eq "completed" -and $result.exit_code -eq 7) "actual nonzero child exit retained"
  $result = Invoke-BoundedProcess $shell @("-NoLogo", "-NoProfile", "-NonInteractive", "-Command", "Start-Sleep -Seconds 20") $working ([DateTime]::UtcNow.AddSeconds(5)) 1
  Assert ($result.status -eq "timeout") "actual child is bounded"

  # Exercise the actual orchestration with deterministic API jobs in a temporary
  # copy. Only the child receives a fixture key; the HTTP script block never runs.
  $fixture = Join-Path ([IO.Path]::GetTempPath()) ("swarm3-controller-test-" + [guid]::NewGuid().ToString("N"))
  $null = New-Item -ItemType Directory -Path $fixture
  $driver = @'
param([string]$Runner, [string]$Problem, [string]$Output, [string]$Mode)
$ErrorActionPreference = "Stop"
$env:OPENAI_API_KEY = "offline-fixture-not-a-real-key"
$script:dispatches = 0
function Invoke-WebRequest { throw "Unexpected HTTP in offline fixture" }
function Start-Job {
  param([object[]]$ArgumentList, [scriptblock]$ScriptBlock)
  $script:dispatches++
  if ($Mode -eq "dispatch_failure") { throw "fixture dispatch failure" }
  $request = [Text.Encoding]::UTF8.GetString([byte[]]$ArgumentList[0]) | ConvertFrom-Json
  if ($request.input.StartsWith("ROLE: falsifier.")) {
    $text = "1. FIXABLE: fixture review only; no mathematical result."
  } else {
    $text = "Fixture candidate $script:dispatches`n" + '```json' + "`n" +
      '{"verdict":"UNKNOWN","claim_version":"v1","scope":"offline fixture","lean_theorems":[]}' + "`n" + '```'
  }
  $status = if ($Mode -eq "final_incomplete" -and $script:dispatches -eq 8) { "incomplete" } else { "completed" }
  $raw = @{ status = $status; model = "offline-fixture"; output = @(@{
      type = "message"; status = "completed"; content = @(@{ type = "output_text"; text = $text })
    }); usage = @{ input_tokens = 3; output_tokens = 4; input_tokens_details = @{ cached_tokens = 1 } }
  } | ConvertTo-Json -Depth 8 -Compress
  return [pscustomobject]@{ State = "Completed"; fixture = @{ ok = $true; json = $raw } }
}
function Receive-Job { param($Job, $ErrorAction); return $Job.fixture }
function Remove-Job { param($Job, [switch]$Force, $ErrorAction) }
function Stop-Job { param($Job, $ErrorAction); throw "Unexpected pending fixture job" }
$limit = if ($Mode -eq "budget") { 1 } else { 8 }
& $Runner -Problem $Problem -Out $Output -Rounds 2 -MaxLaunches $limit -Minutes 1
exit $LASTEXITCODE
'@
  try {
    $driverPath = Join-Path $fixture "driver.ps1"; W $driverPath $driver
    foreach ($mode in @("complete", "budget", "dispatch_failure", "final_incomplete")) {
      $case = Join-Path $fixture $mode
      $null = New-Item -ItemType Directory -Path $case, (Join-Path $case "families")
      $runnerPath = Join-Path $case "swarm3.ps1"
      Copy-Item -LiteralPath (Join-Path $PSScriptRoot "swarm3.ps1") -Destination $runnerPath
      Copy-Item -LiteralPath (Join-Path $PSScriptRoot "contract.md") -Destination (Join-Path $case "contract.md")
      Copy-Item -LiteralPath (Join-Path $PSScriptRoot "families/none.md") -Destination (Join-Path $case "families/none.md")
      $problemPath = Join-Path $case "fixture.md"; W $problemPath "FAMILY: none`nOffline controller fixture $mode."
      $output = Join-Path $case "runs"
      $result = Invoke-BoundedProcess $shell @("-NoLogo", "-NoProfile", "-NonInteractive", "-File", $driverPath,
        "-Runner", $runnerPath, "-Problem", $problemPath, "-Output", $output, "-Mode", $mode) $case ([DateTime]::UtcNow.AddSeconds(30)) 25
      Assert ($result.status -eq "completed") "controller fixture $mode completes within its bound"
      $receipts = @(Get-ChildItem -LiteralPath $output -Filter "run.json" -Recurse)
      Assert ($receipts.Count -eq 1) "controller fixture $mode persists exactly one run receipt"
      $receipt = [IO.File]::ReadAllText($receipts[0].FullName, $utf8) | ConvertFrom-Json
      Assert (@($receipt.calls | Where-Object { $_.status -eq "dispatched" }).Count -eq 0) "controller fixture $mode leaves no unresolved dispatch"
      if ($mode -eq "complete") {
        Assert ($result.exit_code -eq 0 -and $receipt.stop -eq "ROUND_LIMIT") "complete two-round workflow exits successfully"
        Assert ($receipt.launches -eq 8 -and $receipt.calls.Count -eq 8) "actual two-round orchestration uses eight calls"
        Assert ($receipt.tokens_in -eq 24 -and $receipt.tokens_out -eq 32 -and $receipt.tokens_cached -eq 8) "all completed-call usage is accounted"
        Assert ($receipt.pending.Count -eq 0 -and $null -ne $receipt.final) "only reviewed final candidate is selected"
        Assert ($receipt.final.candidate_sha -eq $receipt.final.evidence.candidate_sha -and
          $receipt.final.candidate_sha -eq $receipt.final.falsifier_candidate_sha) "final receipt binds candidate, evidence and review"
      } elseif ($mode -eq "budget") {
        Assert ($result.exit_code -eq 2 -and $receipt.stop -eq "BUDGET_EXHAUSTED") "incomplete first batch is budget exhaustion"
        Assert ($receipt.launches -eq 0 -and $receipt.calls.Count -eq 0) "budget preflight dispatches no part of first batch"
      } elseif ($mode -eq "dispatch_failure") {
        Assert ($result.exit_code -eq 1 -and $receipt.stop -eq "INFRASTRUCTURE_ERROR") "job startup failure is infrastructure failure"
        Assert ($receipt.launches -eq 1 -and $receipt.calls.Count -eq 1) "failed dispatch remains charged"
        Assert ($receipt.calls[0].status -eq "dispatch_failed" -and $receipt.calls[0].usage_status -eq "unknown") "failed startup has terminal status without invented usage"
      } else {
        Assert ($result.exit_code -eq 1 -and $receipt.stop -eq "INFRASTRUCTURE_ERROR") "incomplete final reviewer cannot complete workflow"
        Assert ($receipt.launches -eq 8 -and $receipt.calls[7].status -eq "response_rejected") "incomplete final response is charged and rejected"
        Assert ($receipt.pending.Count -eq 1 -and $null -ne $receipt.final) "unreviewed integration remains pending beside prior reviewed candidate"
        Assert ($receipt.final.candidate_sha -ne $receipt.pending[0].candidate_sha -and
          $receipt.final.candidate_sha -eq $receipt.rounds[1].candidates[0].candidate_sha) "fallback is the prior reviewed bytes"
        Assert (@(Get-ChildItem -LiteralPath (Join-Path $case "cache") -Filter "*.json").Count -eq 7) "incomplete final response is never cached"
      }
    }
  } finally { Remove-Item -LiteralPath $fixture -Recurse -Force }
}
[ordered]@{ assertions = $script:assertions; passed = $true; api_calls = 0; real_key_reads = 0
  fixture_key_reads = $(if ($IncludeProcessTests) { 4 } else { 0 })
  native_process_tests = $(if ($IncludeProcessTests) { "executed" } else { "not_requested" })
  rust_and_lean_executed = $false } | ConvertTo-Json
