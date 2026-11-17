# Offline, Pester-free regression tests. No API calls, key reads, Rust, or Lean required.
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
Assert ((H "abc") -eq "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad") "full SHA-256 known vector"
Assert ((H "abc").Length -eq 64) "digests are not truncated"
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
$cache = @{ schema = "omega.swarm3.cache.v2"; request_sha = (H "request"); response_sha = (H $complete); response_json = $complete }
Assert ((Read-CacheEnvelope $cache (H "request")).text -eq "candidate") "cache positive control"
Assert-Throws { Read-CacheEnvelope $cache (H "different request") } "cache request binding"
$cache.response_json = $complete.Replace('candidate', 'changed')
Assert-Throws { Read-CacheEnvelope $cache (H "request") } "cache raw response binding"
$cache.schema = "legacy"
Assert-Throws { Read-CacheEnvelope $cache (H "request") } "legacy text cache cannot bypass completed status"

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
}
[ordered]@{ assertions = $script:assertions; passed = $true; api_calls = 0; key_reads = 0
  native_process_tests = $(if ($IncludeProcessTests) { "executed" } else { "not_requested" })
  rust_and_lean_executed = $false } | ConvertTo-Json
