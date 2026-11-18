# Five seats: two proposers, local execution, a falsifier, and one integrator.
# Model text is a proposal. Passing generated programs does not certify correspondence
# to the frozen claim. No automatic ESTABLISHED/REFUTED status or DAG mutation.
# PowerShell 5.1 compatible. -LibraryOnly loads offline helpers without reading a key.
param(
  [string]$Problem,
  [string]$Sol = "gpt-6.2-sol",
  [string]$Astra = "gpt-6.2-astra",
  [string]$Effort = "high",
  [string]$FalsifierEffort = "medium",
  [ValidateRange(1,20)][int]$Rounds = 2,
  [ValidateRange(0,500)][int]$MaxLaunches = 8,
  [ValidateRange(1,1440)][int]$Minutes = 120,
  [ValidateRange(1,600)][int]$ProcessSeconds = 120,
  [ValidateRange(256,64000)][int]$MaxOutputTokens = 32000,
  [string]$Out = "$PSScriptRoot\runs",
  [string]$EnvFile = "$PSScriptRoot\..\..\.env",
  [switch]$LibraryOnly,
  [switch]$ExecuteCandidates # Opt in only inside a disposable restricted execution account.
)
$ErrorActionPreference = "Stop"
$utf8 = New-Object Text.UTF8Encoding $false
function Get-TextSha256($s) {
  $sha = [Security.Cryptography.SHA256]::Create()
  try { return [BitConverter]::ToString($sha.ComputeHash($utf8.GetBytes([string]$s))).Replace("-", "").ToLowerInvariant() }
  finally { $sha.Dispose() }
}
function W($p, $s) { [IO.File]::WriteAllText($p, [string]$s, $utf8) }
function Write-TextAtomic($path, $text) {
  # Write beside the target, then swap it in, so a crash leaves the old or the new
  # file whole, never a torn one. [NullString] keeps PowerShell from passing "".
  $temporary = "$path." + [guid]::NewGuid().ToString("N") + ".tmp"
  W $temporary $text
  try {
    if ([IO.File]::Exists($path)) { [IO.File]::Replace($temporary, $path, [NullString]::Value) }
    else { [IO.File]::Move($temporary, $path) }
  } catch {
    Remove-Item -LiteralPath $temporary -Force -ErrorAction SilentlyContinue
    throw
  }
}
function Save-Run { Write-TextAtomic (Join-Path $run "run.json") ($R | ConvertTo-Json -Depth 20) }
function Get-SecondsLeft($until) {
  $left = [int][Math]::Floor(($until - [DateTime]::UtcNow).TotalSeconds)
  if ($left -le 0) { throw "BUDGET_EXHAUSTED (deadline)" }
  return $left
}
function Assert-DispatchBudget($used, $uncached, $limit, $reserve, $until) {
  $null = Get-SecondsLeft $until
  if ($used + $uncached + $reserve -gt $limit) { throw "BUDGET_EXHAUSTED (complete batch and reserved final review)" }
}
function Blocks($txt, $lang) {
  return @([regex]::Matches([string]$txt, '(?m)^```' + [regex]::Escape($lang) + '\s*\r?\n([\s\S]*?)^```\s*$') |
    ForEach-Object { $_.Groups[1].Value })
}
function Block($txt, $lang) {
  $blocks = @(Blocks $txt $lang)
  if ($blocks.Count -eq 1) { return $blocks[0] }
  return $null
}
function Record($txt) {
  $block = Block $txt "json"
  if (-not $block) { return $null }
  try {
    # ConvertFrom-Json unwraps a one-element root array in Windows PowerShell.
    # The record must be one object with typed fields, not a coerced container.
    if (-not $block.TrimStart().StartsWith("{")) { return $null }
    $record = $block | ConvertFrom-Json
    if ($record -isnot [pscustomobject]) { return $null }
    if ($record.verdict -isnot [string] -or $record.verdict -cnotin @("ESTABLISHED", "REFUTED", "UNKNOWN")) { return $null }
    if ($record.claim_version -isnot [string] -or $record.claim_version -cnotin @("v1", "v2")) { return $null }
    if ($record.scope -isnot [string] -or -not $record.scope.Trim()) { return $null }
    if ($null -ne $record.narrowing -and $record.narrowing -isnot [string]) { return $null }
    if ($record.claim_version -eq "v2" -and -not ([string]$record.narrowing).Trim()) { return $null }
    if ($record.lean_theorems -isnot [System.Array]) { return $null }
    foreach ($name in $record.lean_theorems) {
      if ($name -isnot [string] -or -not $name.Trim()) { return $null }
    }
    return $record
  } catch { return $null }
}

# A completed API response is required even when some text was returned.
function Read-CompletedResponse($json) {
  $response = $json | ConvertFrom-Json
  if ($response.status -ne "completed" -or $response.error -or $response.incomplete_details) {
    throw "INFRASTRUCTURE_ERROR (response is not completed)"
  }
  $parts = @()
  foreach ($item in @($response.output)) {
    if ($item.type -ne "message") { continue }
    if ($item.status -and $item.status -ne "completed") { throw "INFRASTRUCTURE_ERROR (incomplete message)" }
    foreach ($content in @($item.content)) {
      if ($content.type -eq "refusal") { throw "INFRASTRUCTURE_ERROR (response refusal)" }
      if ($content.type -eq "output_text" -and $content.text) { $parts += [string]$content.text }
    }
  }
  $text = $parts -join "`n"
  if (-not $text.Trim()) { throw "INFRASTRUCTURE_ERROR (empty response text)" }
  return @{ text = $text; response = $response }
}
function Read-CacheEnvelope($envelope, $requestSha) {
  if ($envelope.schema -ne "omega.swarm3.cache.v2" -or $envelope.request_sha -ne $requestSha) {
    throw "INVALID_CACHE (request binding)"
  }
  if ($envelope.response_sha -ne (Get-TextSha256 $envelope.response_json)) { throw "INVALID_CACHE (response digest)" }
  return Read-CompletedResponse $envelope.response_json
}

# A timeout is a process bound, not a sandbox. Run generated code in a disposable
# machine/account with no credentials or private files available to the child process.
function Quote-NativeArgument([string]$value) {
  # Windows command-line quoting, also accepted by ProcessStartInfo on Unix.
  $quoted = [regex]::Replace($value, '(\\*)"', '$1$1\"')
  $quoted = [regex]::Replace($quoted, '(\\+)$', '$1$1')
  return '"' + $quoted + '"'
}
function Invoke-BoundedProcess($file, $arguments, $workingDirectory, $until, $seconds) {
  $left = Get-SecondsLeft $until
  $timeout = [Math]::Min($left, $seconds)
  $result = [ordered]@{ status = "not_run"; exit_code = $null; stdout = ""; stderr = ""; command = $file; arguments = @($arguments) }
  $process = New-Object Diagnostics.Process
  $process.StartInfo.FileName = $file
  $process.StartInfo.Arguments = (@($arguments | ForEach-Object { Quote-NativeArgument ([string]$_) }) -join " ")
  $process.StartInfo.WorkingDirectory = $workingDirectory
  $process.StartInfo.UseShellExecute = $false
  $process.StartInfo.CreateNoWindow = $true
  $process.StartInfo.RedirectStandardOutput = $true
  $process.StartInfo.RedirectStandardError = $true
  # Do not inherit the API key through the environment. This is not filesystem isolation.
  $process.StartInfo.EnvironmentVariables.Remove("OPENAI_API_KEY")
  $watch = [Diagnostics.Stopwatch]::StartNew()
  $started = $false
  try {
    $started = $process.Start()
    if (-not $started) { throw "process did not start" }
    $stdout = $process.StandardOutput.ReadToEndAsync()
    $stderr = $process.StandardError.ReadToEndAsync()
    if (-not $process.WaitForExit($timeout * 1000)) {
      $result.status = "timeout"
      # PS5.1 lacks Kill(entireProcessTree). taskkill handles the Windows tree.
      if ([Environment]::OSVersion.Platform -eq [PlatformID]::Win32NT) {
        $killer = New-Object Diagnostics.Process
        $killer.StartInfo.FileName = "$env:SystemRoot\System32\taskkill.exe"
        $killer.StartInfo.Arguments = "/PID $($process.Id) /T /F"
        $killer.StartInfo.UseShellExecute = $false
        $killer.StartInfo.CreateNoWindow = $true
        try { $null = $killer.Start(); $null = $killer.WaitForExit(1000) } catch {} finally { $killer.Dispose() }
      }
      try { if (-not $process.HasExited) { $process.Kill() } } catch {}
    } else {
      $result.exit_code = $process.ExitCode
      $result.status = "completed"
    }
    # A descendant can keep a pipe open after its parent exits. Never wait without a bound.
    $drainMs = [Math]::Max(0, [Math]::Min(1000, [int](($until - [DateTime]::UtcNow).TotalMilliseconds)))
    if ($stdout.Wait($drainMs) -and $stderr.Wait($drainMs)) {
      $result.stdout = $stdout.Result
      $result.stderr = $stderr.Result
      # This bounds retained log size only. ReadToEndAsync can allocate more before
      # exit; memory and filesystem isolation require an external restricted worker.
      if ($result.stdout.Length + $result.stderr.Length -gt 1048576) {
        $result.status = "output_limit"
        $result.stdout = $result.stdout.Substring(0, [Math]::Min(524288, $result.stdout.Length))
        $result.stderr = $result.stderr.Substring(0, [Math]::Min(524288, $result.stderr.Length))
      }
    } elseif ($result.status -eq "completed") { $result.status = "output_timeout" }
  } catch { $result.status = "infrastructure_error"; $result.stderr = [string]$_.Exception.Message }
  finally {
    if ($started) { try { if (-not $process.HasExited) { $process.Kill() } } catch {} }
    $watch.Stop(); $result.elapsed_ms = $watch.ElapsedMilliseconds; $process.Dispose()
  }
  return $result
}
function Process-Succeeded($result) { return ($result.status -eq "completed" -and $result.exit_code -eq 0) }
function Test-RustExecution($compile, $listing, $execution) {
  $answer = @{ pass = $false; tests = 0 }
  if (-not (Process-Succeeded $compile) -or -not (Process-Succeeded $listing) -or -not (Process-Succeeded $execution)) { return $answer }
  $inventory = @([regex]::Matches($listing.stdout, '(?m)^.+: test\r?$'))
  $summaries = @([regex]::Matches($execution.stdout, '(?m)^test result: (ok|FAILED)\. (\d+) passed; (\d+) failed; (\d+) ignored; (\d+) measured; (\d+) filtered out;[^\r\n]*\r?$'))
  if ($inventory.Count -eq 0 -or $summaries.Count -ne 1) { return $answer }
  $m = $summaries[0]
  if ($m.Groups[1].Value -ne "ok" -or [int]$m.Groups[2].Value -ne $inventory.Count) { return $answer }
  foreach ($k in 3..6) { if ([int]$m.Groups[$k].Value -ne 0) { return $answer } }
  $answer.pass = $true; $answer.tests = $inventory.Count
  return $answer
}
function Get-LeanAuditSource($source, $names) {
  $names = @($names)
  if ($names.Count -eq 0 -or @($names | Select-Object -Unique).Count -ne $names.Count) { throw "UNBOUND_LEAN (name the selected declarations)" }
  foreach ($name in $names) {
    if ([string]$name -notmatch "^[A-Za-z_][A-Za-z0-9_'.]*$") { throw "UNBOUND_LEAN (invalid declaration name)" }
  }
  # Deliberately narrow standalone proof profile; a refusal is not a mathematical refutation.
  if ($source -match '\b(import|initialize|builtin_initialize|sorry|admit|native_decide|axiom|opaque|unsafe|implemented_by|extern|macro|syntax|elab|run_elab|run_meta)\b') {
    throw "UNSUPPORTED_LEAN_SOURCE"
  }
  # Candidate-authored print commands are discarded; the harness owns the census.
  $clean = [regex]::Replace($source, "(?m)^\s*#print\s+axioms\s+[A-Za-z_][A-Za-z0-9_'.]*\s*`r?$", "")
  if ($clean.Contains("#")) { throw "UNSUPPORTED_LEAN_COMMAND" }
  $audit = $clean + "`n"
  foreach ($name in $names) { $audit += "#check $name`n#print axioms $name`n" }
  return $audit
}
function Test-LeanAudit($result, $names) {
  if (-not (Process-Succeeded $result) -or @($names).Count -eq 0) { return $false }
  foreach ($name in @($names)) {
    $pattern = "(?m)^'" + [regex]::Escape([string]$name) + "' (does not depend on any axioms|depends on axioms: \[([^\]]*)\])\s*`r?$"
    $matches = @([regex]::Matches($result.stdout, $pattern))
    if ($matches.Count -ne 1) { return $false }
    if ($matches[0].Groups[2].Success) {
      $axioms = @($matches[0].Groups[2].Value -split ',' | ForEach-Object { $_.Trim() } | Where-Object { $_ })
      if (@($axioms | Where-Object { $_ -notin @("propext", "Quot.sound") }).Count -gt 0) { return $false }
    }
  }
  return $true
}

function Evidence($txt, $name) {
  $null = Get-SecondsLeft $deadline
  $e = [ordered]@{ candidate_sha = (Get-TextSha256 $txt); claim_sha = (Get-TextSha256 $task); claim_correspondence = "UNVERIFIED"
    rust = "absent"; rust_tests = 0; lean = "absent"; lean_axioms_ok = $false; selected_lean_declarations = @(); processes = @(); log = "" }
  try {
  $rustBlocks = @(Blocks $txt "rust")
  if ($rustBlocks.Count -gt 1) { $e.rust = "ambiguous_blocks" }
  if ($rustBlocks.Count -eq 1) {
    $rs = $rustBlocks[0]; $sourcePath = Join-Path $run "r$name.rs"; $binaryPath = Join-Path $run "r$name.exe"
    W $sourcePath $rs; $e.rust_sha = Get-TextSha256 $rs
    if (Test-Path $binaryPath) { Remove-Item $binaryPath -Force } # Never run a stale binary.
    $rustc = Get-Command rustc -CommandType Application -ErrorAction SilentlyContinue
    if (-not $ExecuteCandidates) { $e.rust = "not_run_execution_disabled" }
    elseif (-not $rustc) { $e.rust = "not_run" }
    else {
      $compile = Invoke-BoundedProcess $rustc.Source @("--edition", "2021", "--test", $sourcePath, "-o", $binaryPath) $run $deadline $ProcessSeconds
      $e.processes += $compile
      if ((Process-Succeeded $compile) -and (Test-Path $binaryPath)) {
        $listing = Invoke-BoundedProcess $binaryPath @("--list", "--format", "terse") $run $deadline $ProcessSeconds
        $e.processes += $listing
        if (Process-Succeeded $listing) {
          $execution = Invoke-BoundedProcess $binaryPath @("--test-threads=1") $run $deadline $ProcessSeconds
          $e.processes += $execution
          $checked = Test-RustExecution $compile $listing $execution
          $e.rust = if ($checked.pass) { "pass" } else { "fail" }; $e.rust_tests = $checked.tests
        } else { $e.rust = "list_failed" }
      } else { $e.rust = "compile_failed" }
    }
  }
  $leanBlocks = @(Blocks $txt "lean")
  if ($leanBlocks.Count -gt 1) { $e.lean = "ambiguous_blocks" }
  if ($leanBlocks.Count -eq 1) {
    $ln = $leanBlocks[0]; W (Join-Path $run "L$name.lean") $ln; $e.lean_sha = Get-TextSha256 $ln
    $record = Record $txt
    try {
      $names = @($record.lean_theorems | Where-Object { $_ })
      $audit = Get-LeanAuditSource $ln $names
      $e.selected_lean_declarations = $names
      $auditPath = Join-Path $run "L$name.audit.lean"; W $auditPath $audit; $e.lean_audit_sha = Get-TextSha256 $audit
      $lean = Get-Command lean -CommandType Application -ErrorAction SilentlyContinue
      if (-not $ExecuteCandidates) { $e.lean = "not_run_execution_disabled" }
      elseif (-not $lean) { $e.lean = "not_run" }
      elseif (-not $expectedLeanVersion) { $e.lean = "toolchain_unconfigured" }
      else {
        $version = Invoke-BoundedProcess $lean.Source @("--version") $run $deadline $ProcessSeconds
        $e.processes += $version; $e.lean_version = $version.stdout.Trim()
        if (-not (Process-Succeeded $version) -or $version.stdout -notmatch ([regex]::Escape("version $expectedLeanVersion,"))) {
          $e.lean = "wrong_toolchain"
        } else {
          $result = Invoke-BoundedProcess $lean.Source @($auditPath) $run $deadline $ProcessSeconds
          $e.processes += $result; $e.lean_axioms_ok = Test-LeanAudit $result $names
          $e.lean = if ($e.lean_axioms_ok) { "pass" } else { "fail" }
        }
      }
    } catch {
      if ($_.Exception.Message -like "BUDGET_EXHAUSTED*") { throw }
      $e.lean = "unbound_or_unsupported"; $e.log += $_.Exception.Message + "`n"
    }
  }
  } catch { $e.interrupted = [string]$_.Exception.Message; throw }
  finally {
    foreach ($p in $e.processes) { $e.log += "== $($p.command) [$($p.status), exit=$($p.exit_code)]`n$($p.stdout)`n$($p.stderr)`n" }
    W (Join-Path $run "evidence$name.txt") $e.log
    W (Join-Path $run "evidence$name.json") ($e | ConvertTo-Json -Depth 12)
  }
  return $e
}
# Passing model-authored programs cannot establish what their assertions mean.
function Admit($record, $e) {
  if (-not $record) { return "UNKNOWN (missing or invalid single record block)" }
  if ($record.verdict -eq "REFUTED") {
    if ($null -ne $record.counterexample -and $e.rust -eq "pass") { return "COUNTEREXAMPLE_CANDIDATE (program ran; witness-to-claim correspondence unverified)" }
    return "PROOF_GAP (claimed refutation lacks executed candidate evidence)"
  }
  if ($record.verdict -eq "ESTABLISHED") {
    if ($e.rust -eq "pass" -and $e.lean -eq "pass" -and $e.lean_axioms_ok) { return "PROOF_CANDIDATE (selected Lean declarations and Rust execution; claim correspondence unverified)" }
    if ($e.rust -eq "pass") { return "CHECKED_ONLY (candidate program execution; model-reported scope requires review)" }
    return "PROOF_GAP (claimed proof lacks passing candidate evidence)"
  }
  return "UNKNOWN (model record)"
}
function Short($e) { return "rust=$($e.rust) ($($e.rust_tests) tests), lean=$($e.lean), selected_axioms_ok=$($e.lean_axioms_ok), claim_correspondence=UNVERIFIED" }
function Select-ReviewedFinal($rows) {
  $eligible = @($rows | Where-Object {
    $_.falsifier_status -eq "completed_advisory" -and $_.candidate_sha -and
    $_.candidate_sha -eq $_.evidence.candidate_sha -and $_.candidate_sha -eq $_.falsifier_candidate_sha
  })
  if ($eligible.Count -eq 1) { return @{ final = $eligible[0]; alternatives = @() } }
  return @{ final = $null; alternatives = $eligible }
}
function Get-ProblemFamily([string]$text) {
  # A problem names its family on one line: "FAMILY: <name>" (families\<name>.md) or "FAMILY: none".
  $all = [regex]::Matches($text, '(?m)^FAMILY:')
  if ($all.Count -gt 1) { throw "Problem declares more than one FAMILY line." }
  $m = [regex]::Match($text, '(?m)^FAMILY:[ \t]*([a-z0-9_]+)[ \t]*\r?$')
  if (-not $m.Success) { throw "Problem must declare one line 'FAMILY: <name>' (families\<name>.md), or 'FAMILY: none'." }
  return $m.Groups[1].Value
}
function Join-SystemPrompt([string]$contract, [string]$familyText) {
  return $contract.TrimEnd() + "`n`n" + $familyText.TrimEnd() + "`n"
}
function Get-RunExitCode($stop) {
  if ($stop -in @("ROUND_LIMIT", "STALLED")) { return 0 }
  if ($stop -eq "BUDGET_EXHAUSTED") { return 2 }
  return 1
}

# No key, problem, network, filesystem writes, or subprocesses above this boundary.
if ($LibraryOnly) { return }
if (-not $Problem) { throw "Supply -Problem, or use -LibraryOnly for offline helper tests." }
$task = [IO.File]::ReadAllText((Resolve-Path $Problem).Path, $utf8)
$contract = [IO.File]::ReadAllText((Join-Path $PSScriptRoot "contract.md"), $utf8)
$family = Get-ProblemFamily $task
$familyPath = Join-Path (Join-Path $PSScriptRoot "families") "$family.md"
if (-not (Test-Path -LiteralPath $familyPath -PathType Leaf)) { throw "Unknown family '$family': add families\$family.md first." }
$familyText = [IO.File]::ReadAllText($familyPath, $utf8)
$system = Join-SystemPrompt $contract $familyText
$toolchainPath = Join-Path $PSScriptRoot "..\..\lean-toolchain"
$expectedLeanVersion = $null
if (Test-Path $toolchainPath) {
  $pin = [IO.File]::ReadAllText($toolchainPath).Trim()
  if ($pin -match '^leanprover/lean4:v(\d+\.\d+\.\d+)$') { $expectedLeanVersion = $Matches[1] }
}
$started = [DateTime]::UtcNow
$deadline = $started.AddMinutes($Minutes)
$runId = (Get-Date -Format "yyyyMMdd-HHmmss") + "-" + [IO.Path]::GetFileNameWithoutExtension($Problem) + "-" + ([guid]::NewGuid().ToString("N").Substring(0,8))
$run = [IO.Path]::GetFullPath((Join-Path $Out $runId))
$cacheDirectory = Join-Path $PSScriptRoot "cache"
$null = New-Item -ItemType Directory -Force -Path $run, $cacheDirectory
$R = [ordered]@{ run_id = $runId; schema = "omega.swarm3.run.v2"; claim_v1_sha = (Get-TextSha256 $task); system_sha = (Get-TextSha256 $system)
  contract_sha = (Get-TextSha256 $contract); family = $family; family_sha = (Get-TextSha256 $familyText)
  harness_sha = (Get-TextSha256 ([IO.File]::ReadAllText($PSCommandPath, $utf8))); expected_lean_version = $expectedLeanVersion
  models = @{ sol = $Sol; astra = $Astra; effort = $Effort; falsifier_effort = $FalsifierEffort }
  execute_candidates = [bool]$ExecuteCandidates; isolation = "NOT_PROVIDED_BY_THIS_HARNESS"
  started_utc = $started.ToString("o"); max_launches = $MaxLaunches; requested_rounds = $Rounds; minutes = $Minutes
  deadline_utc = $deadline.ToString("o"); process_seconds = $ProcessSeconds; max_output_tokens = $MaxOutputTokens
  launches = 0; tokens_in = 0; tokens_cached = 0; tokens_out = 0; calls = @(); rounds = @(); pending = @(); final = $null; stop = $null }
W (Join-Path $run "claim_v1.md") $task
W (Join-Path $run "system.md") $system
Save-Run
$key = $null

function AskMany($items, [int]$ReserveLaunches = 0) {
  $items = @($items); $texts = @{}; $pending = @(); $jobs = @()
  if (@($items.tag | Select-Object -Unique).Count -ne $items.Count) { throw "INFRASTRUCTURE_ERROR (duplicate request tags)" }
  foreach ($item in $items) {
    $body = [ordered]@{ model = $item.model; instructions = $system; input = $item.text; reasoning = [ordered]@{ effort = $item.effort }
      max_output_tokens = $MaxOutputTokens; prompt_cache_key = "omega-swarm3-$family" } | ConvertTo-Json -Depth 8 -Compress
    $requestSha = Get-TextSha256 $body; $cachePath = Join-Path $cacheDirectory "$requestSha.json"
    W (Join-Path $run "$($item.tag).request.json") $body
    $cached = $null
    if (Test-Path $cachePath) {
      try { $envelope = [IO.File]::ReadAllText($cachePath, $utf8) | ConvertFrom-Json; $cached = Read-CacheEnvelope $envelope $requestSha }
      catch { Write-Host "$($item.tag): ignored invalid cache entry" }
    }
    if ($cached) {
      $texts[$item.tag] = $cached.text
      W (Join-Path $run "$($item.tag).response.json") $envelope.response_json
      $R.calls += [ordered]@{ tag = $item.tag; request_sha = $requestSha; response_sha = $envelope.response_sha; cache_hit = $true; status = "completed" }
    } else { $pending += @{ item = $item; body = $body; request_sha = $requestSha; cache = $cachePath } }
  }
  Assert-DispatchBudget $R.launches $pending.Count $MaxLaunches $ReserveLaunches $deadline
  Save-Run
  try {
    foreach ($request in $pending) {
      $left = Get-SecondsLeft $deadline
      $R.launches++ # Charge and persist before dispatch, including failed calls.
      $call = [ordered]@{ tag = $request.item.tag; request_sha = $request.request_sha; cache_hit = $false; status = "dispatched"; usage_status = "unknown" }
      $R.calls += $call
      Save-Run
      try {
      $job = Start-Job -ArgumentList @($utf8.GetBytes($request.body), $key, $left) -ScriptBlock {
        param($bytes, $apiKey, $timeout)
        [Net.ServicePointManager]::SecurityProtocol = [Net.SecurityProtocolType]::Tls12
        try {
          $response = Invoke-WebRequest -UseBasicParsing -Uri "https://api.openai.com/v1/responses" -Method Post `
            -Headers @{ Authorization = "Bearer $apiKey" } -ContentType "application/json; charset=utf-8" -Body $bytes -TimeoutSec $timeout
          $json = (New-Object Text.UTF8Encoding $false).GetString($response.RawContentStream.ToArray())
          return @{ ok = $true; json = $json }
        } catch {
          # Do not save response bodies or error strings that could echo authorization data.
          return @{ ok = $false; error_type = $_.Exception.GetType().FullName }
        }
      }
      } catch {
        # No job exists for the cleanup loop when Start-Job itself fails.
        $call.status = "dispatch_failed"
        Save-Run
        throw "INFRASTRUCTURE_ERROR ($($request.item.tag) job dispatch failed)"
      }
      $jobs += @{ job = $job; request = $request }
    }
    while (@($jobs | Where-Object { $_.job.State -in @("NotStarted", "Running") }).Count) {
      $left = Get-SecondsLeft $deadline
      $null = @($jobs | Where-Object { $_.job.State -in @("NotStarted", "Running") } | ForEach-Object { $_.job }) | Wait-Job -Any -Timeout ([Math]::Min(2, $left))
    }
    $batchFailures = @()
    foreach ($entry in $jobs) {
      $request = $entry.request; $tag = $request.item.tag
      $call = @($R.calls | Where-Object { $_.tag -eq $tag })[-1]
      try {
      if ($entry.job.State -ne "Completed") { $call.status = "job_failed"; throw "INFRASTRUCTURE_ERROR ($tag job failed)" }
      $received = @(Receive-Job $entry.job -ErrorAction Stop)
      if ($received.Count -ne 1 -or -not $received[0].ok) { $call.status = "request_failed"; throw "INFRASTRUCTURE_ERROR ($tag request failed)" }
      $raw = [string]$received[0].json
      W (Join-Path $run "$tag.response.json") $raw
      $call.response_sha = Get-TextSha256 $raw
      # Usage can be reported for an incomplete/failed paid response too.
      try {
        $payload = $raw | ConvertFrom-Json
        $call.response_status = $payload.status
        $usage = $payload.usage
        if ($null -ne $usage.input_tokens -and $null -ne $usage.output_tokens) {
          $R.tokens_in += [long]$usage.input_tokens; $R.tokens_out += [long]$usage.output_tokens
          $R.tokens_cached += [long]$usage.input_tokens_details.cached_tokens
          $call.tokens_in = [long]$usage.input_tokens; $call.tokens_out = [long]$usage.output_tokens
          $call.tokens_cached = [long]$usage.input_tokens_details.cached_tokens; $call.usage_status = "reported"
        }
      } catch { $call.usage_status = "unknown" }
      try { $parsed = Read-CompletedResponse $raw } catch { $call.status = "response_rejected"; throw }
      $call.status = "completed"; $call.model = $parsed.response.model
      $envelope = [ordered]@{ schema = "omega.swarm3.cache.v2"; request_sha = $request.request_sha; response_sha = (Get-TextSha256 $raw); response_json = $raw }
      $temporary = $request.cache + "." + [guid]::NewGuid().ToString("N") + ".tmp"
      W $temporary ($envelope | ConvertTo-Json -Depth 6)
      Move-Item $temporary $request.cache -Force
      $texts[$tag] = $parsed.text
      Save-Run
      } catch {
        if ($call.status -eq "dispatched") { $call.status = "response_processing_failed" }
        $batchFailures += "$($tag): $($_.Exception.Message)"
      }
    }
    if ($batchFailures.Count) { throw ("INFRASTRUCTURE_ERROR (batch): " + ($batchFailures -join "; ")) }
  } finally {
    foreach ($entry in $jobs) {
      $tag = $entry.request.item.tag
      $call = @($R.calls | Where-Object { $_.tag -eq $tag })[-1]
      # A sibling or deadline may stop processing. Preserve already completed raw
      # output without treating it as a validated answer or putting it in cache.
      if ($call.status -eq "dispatched" -and $entry.job.State -eq "Completed") {
        try {
          $unprocessed = @(Receive-Job $entry.job -ErrorAction Stop)
          if ($unprocessed.Count -eq 1 -and $unprocessed[0].ok) {
            $raw = [string]$unprocessed[0].json
            W (Join-Path $run "$tag.response.json") $raw
            $call.response_sha = Get-TextSha256 $raw; $call.status = "response_unprocessed"
          } else { $call.status = "request_failed" }
        } catch { $call.status = "response_unavailable" }
      }
      if ($entry.job.State -in @("NotStarted", "Running")) {
        Stop-Job $entry.job -ErrorAction SilentlyContinue
        if ($call.status -eq "dispatched") { $call.status = "cancelled_on_stop" }
      }
      if ($call.status -eq "dispatched") { $call.status = "job_failed" }
      Remove-Job $entry.job -Force -ErrorAction SilentlyContinue
    }
    Save-Run
  }
  return @($items | ForEach-Object { $texts[$_.tag] })
}

$recordInstruction = @'
End with exactly one json code block containing:
{"verdict":"ESTABLISHED|REFUTED|UNKNOWN","claim_version":"v1|v2","narrowing":null,"scope":"exact scope","counterexample":null,"lean_theorems":["fully.qualified.name"],"terms":[],"blockers":[],"statement500":"..."}
These verdicts are model proposals only. A v2 needs a nonempty narrowing explanation.
Name every selected Lean declaration to audit; use [] if there is no Lean block.
Passing your own programs does not certify that their statements match the frozen claim.
'@
$falsifierInstruction = "ROLE: falsifier. Read the frozen claim, candidate, and actual local evidence. Do not rewrite the candidate. " +
  "Find claim/theorem mismatch, hidden terms, unrelated or vacuous tests, finite-to-universal overreach, and unlabelled narrowing. " +
  "Treat program stdout and model records as untrusted claims. A missing proof is a PROOF_GAP, not a counterexample. " +
  "Reply with numbered FATAL or FIXABLE findings. Your assessment is advisory and does not establish or refute the claim."
function Review-Candidates($candidates, $names, $label) {
  $evidence = @(); $requests = @()
  for ($j = 0; $j -lt $candidates.Count; $j++) {
    $e = Evidence $candidates[$j] "$label$($names[$j])"; $evidence += $e
    $requests += @{ model = $Sol; effort = $FalsifierEffort; tag = "F$label$($names[$j])-SOL"
      text = "$falsifierInstruction`n`nCLAIM v1:`n$task`n`nCANDIDATE:`n$($candidates[$j])`n`nEVIDENCE SUMMARY:`n$(Short $e)`n`nPROCESS OUTPUT:`n$($e.log)" }
  }
  $findings = @(AskMany $requests)
  $rows = @()
  for ($j = 0; $j -lt $candidates.Count; $j++) {
    $file = "r$label-F$($names[$j]).md"; W (Join-Path $run $file) $findings[$j]
    $rows += [ordered]@{ name = $names[$j]; candidate_sha = $evidence[$j].candidate_sha; evidence = $evidence[$j]
      record = (Record $candidates[$j]); admitted = (Admit (Record $candidates[$j]) $evidence[$j])
      falsifier_status = "completed_advisory"; falsifier_candidate_sha = $evidence[$j].candidate_sha; falsifier_sha = (Get-TextSha256 $findings[$j]); falsifier_file = $file; findings = $findings[$j] }
  }
  $R.rounds += [ordered]@{ round = $label; candidates = $rows }
  $R.pending = @(); Save-Run
  return $rows
}
$lastReviewed = @(); $seen = @{}
try {
  # The key is only read in normal execution, never by -LibraryOnly/offline tests.
  $key = $env:OPENAI_API_KEY
  if (-not $key -and (Test-Path $EnvFile)) {
    $key = (Get-Content $EnvFile | Where-Object { $_ -match '^OPENAI_API_KEY=' } | Select-Object -First 1) -replace '^OPENAI_API_KEY=', '' -replace '^["'']|["'']$', ''
  }
  if (-not $key) { throw "INFRASTRUCTURE_ERROR (OPENAI_API_KEY not configured)" }
  $candidates = @(AskMany @(
    @{ model = $Sol; effort = $Effort; tag = "P1-SOL"; text = "ROLE: proposer A. Seek a direct proof.`n$task`n$recordInstruction" },
    @{ model = $Astra; effort = $Effort; tag = "P2-ASTRA"; text = "ROLE: proposer B. Seek small counterexamples first.`n$task`n$recordInstruction" }))
  $names = @("A", "B")
  W (Join-Path $run "r1_P1_sol.md") $candidates[0]; W (Join-Path $run "r1_P2_astra.md") $candidates[1]
  for ($round = 1; $round -le $Rounds; $round++) {
    $R.pending = @($candidates | ForEach-Object { @{ candidate_sha = (Get-TextSha256 $_); status = "awaiting_execution_and_falsifier" } }); Save-Run
    $lastReviewed = @(Review-Candidates $candidates $names ([string]$round))
    foreach ($row in $lastReviewed) { $seen[$row.candidate_sha] = $row }
    $packet = ""
    for ($j = 0; $j -lt $candidates.Count; $j++) {
      $packet += "`n`nCANDIDATE $($names[$j]):`n$($candidates[$j])`nLOCAL EVIDENCE:`n$(Short $lastReviewed[$j].evidence)`n$($lastReviewed[$j].evidence.log)`nFALSIFIER:`n$($lastReviewed[$j].findings)"
    }
    # Reserve a paid final review before producing another candidate. A cache hit
    # can reduce calls; it can never erase the need to review the actual final bytes.
    $integrated = @(AskMany @(@{ model = $Astra; effort = $Effort; tag = "X$round-ASTRA"
      text = "ROLE: integrator, the only revising writer. Produce one full candidate, addressing all findings. " +
        "Preserve claim v1; label any narrowing v2. Include one Rust block and at most one standalone Lean block. " +
        "Do not claim prior checks cover your revised code.`n$recordInstruction`n`nCLAIM v1:`n$task$packet" }) -ReserveLaunches 1)
    $candidates = @($integrated[0]); $names = @("X$round")
    W (Join-Path $run "r$round-X_astra.md") $candidates[0]
    $digest = Get-TextSha256 $candidates[0]
    $R.pending = @(@{ candidate_sha = $digest; status = "awaiting_execution_and_falsifier" }); Save-Run
    if ($seen.ContainsKey($digest)) { $lastReviewed = @($seen[$digest]); $R.pending = @(); $R.stop = "STALLED"; break }
  }
  if (-not $R.stop) {
    $lastReviewed = @(Review-Candidates $candidates $names "final")
    $R.stop = "ROUND_LIMIT"
  }
} catch {
  $message = [string]$_.Exception.Message
  $R.stop = if ($message -like "BUDGET_EXHAUSTED*") { "BUDGET_EXHAUSTED" } else { "INFRASTRUCTURE_ERROR" }
  $R.stop_detail = if ($key) { $message.Replace($key, "<key>") } else { $message }
} finally {
  # There is no post-deadline execution and no promotion of an unfalsified output.
  $selection = Select-ReviewedFinal $lastReviewed
  $R.final = $selection.final
  if ($selection.alternatives.Count) { $R.final_candidates = $selection.alternatives }
  $key = $null
  Save-Run
}
Write-Host "RUN $runId stop=$($R.stop) launches=$($R.launches)/$MaxLaunches"
if ($R.final) { Write-Host "REVIEWED CANDIDATE: $($R.final.admitted) [$(Short $R.final.evidence)]" }
if ($R.pending.Count) { Write-Host "Pending candidate has not completed local execution and falsifier review." }
Write-Host "Files: $run"
exit (Get-RunExitCode $R.stop)
