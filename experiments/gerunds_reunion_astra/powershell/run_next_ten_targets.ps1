$ErrorActionPreference = "Stop"
$utf8 = [System.Text.UTF8Encoding]::new($false)

$RepoRoot  = "c:\Users\a343o\source\repos\omega_codex"
$ExpDir    = Join-Path $RepoRoot "experiments\gerunds_reunion_astra"
$TargetDir = Split-Path -Parent $MyInvocation.MyCommand.Path
$EnvFile   = Join-Path $RepoRoot ".env"

$keyLine = Get-Content -LiteralPath $EnvFile | Where-Object { $_ -match '^OPENAI_API_KEY=' } | Select-Object -First 1
if (-not $keyLine) { throw "OPENAI_API_KEY not found in $EnvFile" }
$apiKey = ($keyLine -split '=', 2)[1].Trim().Trim('"').Trim("'")
if (-not $apiKey) { throw "OPENAI_API_KEY is empty in $EnvFile" }

function Read-Utf8([string]$p) { [IO.File]::ReadAllText($p, $utf8) }
function Write-Utf8([string]$p, [string]$s) { [IO.File]::WriteAllText($p, $s, $utf8) }
function Get-FileSha256([string]$p) {
  return (Get-FileHash -LiteralPath $p -Algorithm SHA256).Hash.ToLowerInvariant()
}
function Get-GitBlob([string]$rev, [string]$relPath) {
  $raw = git -C $RepoRoot show "${rev}:${relPath}"
  if ($LASTEXITCODE -ne 0) { throw "Failed git show ${rev}:${relPath}" }
  return ($raw -join "`n")
}
function Get-GitLines([string]$rev, [string]$relPath, [int]$startLine, [int]$endLine) {
  $lines = git -C $RepoRoot show "${rev}:${relPath}"
  if ($LASTEXITCODE -ne 0) { throw "Failed git show ${rev}:${relPath}" }
  $s = [Math]::Max(0, $startLine - 1)
  $e = [Math]::Min($lines.Count - 1, $endLine - 1)
  return ($lines[$s..$e] -join "`n")
}
function Extract-FencedAfterHeading([string]$doc, [string]$headingRegex) {
  $pattern = "(?ms)^" + $headingRegex + "\s*\r?\n.*?^~~~text\r?\n(.*?)^~~~\s*$"
  $m = [regex]::Match($doc, $pattern)
  if (-not $m.Success) { throw "Could not find fenced ~~~text block after heading: $headingRegex" }
  return $m.Groups[1].Value.Trim()
}

$originMainSha = (git -C $RepoRoot rev-parse origin/main).Trim()
$n3Sha         = "c3704b8b25726fa76f0a38dc76125383991a94d9"

$masterDoc     = Read-Utf8 (Join-Path $ExpDir "gerunds_reunion_master_notes_and_astra_prompts.md")
$sharedCharter = Extract-FencedAfterHeading $masterDoc "## Shared Charter — prepend to each selected Astra prompt"
$agentsMd      = Get-GitBlob $originMainSha "AGENTS.md"

$assessLines = [IO.File]::ReadAllLines((Join-Path $TargetDir "NEXT_TEN_TARGETS_ASSESSMENT.md"), $utf8)
# Section boundaries (1-based line numbers from archived NEXT_TEN_TARGETS_ASSESSMENT.md):
# Framing learned: 5..58, Targets: 61..73, 74..84, 85..99, 100..108, 109..118, 119..141, 142..151, 152..171, 172..181, 182..193, How I would run: 194..215
function Slice-Lines([string[]]$arr, [int]$start1, [int]$end1) {
  return ($arr[($start1 - 1)..($end1 - 1)] -join "`n").Trim()
}
$learnedFraming = Slice-Lines $assessLines 5 58
$runProtocol    = Slice-Lines $assessLines 194 215
$targetSpecs = @{
  1  = Slice-Lines $assessLines 61 73
  2  = Slice-Lines $assessLines 74 84
  3  = Slice-Lines $assessLines 85 99
  4  = Slice-Lines $assessLines 100 108
  5  = Slice-Lines $assessLines 109 118
  6  = Slice-Lines $assessLines 119 141
  7  = Slice-Lines $assessLines 142 151
  8  = Slice-Lines $assessLines 152 171
  9  = Slice-Lines $assessLines 172 181
  10 = Slice-Lines $assessLines 182 193
}

# Preload local documents
$localDocs = @{
  "G01_output.md"                         = Read-Utf8 (Join-Path $ExpDir "G01_output.md")
  "G02_output.md"                         = Read-Utf8 (Join-Path $ExpDir "G02_output.md")
  "G03_addendum_output.md"                = Read-Utf8 (Join-Path $ExpDir "G03_addendum_output.md")
  "G04_output.md"                         = Read-Utf8 (Join-Path $ExpDir "G04_output.md")
  "G05_output.md"                         = Read-Utf8 (Join-Path $ExpDir "G05_output.md")
  "G06_output.md"                         = Read-Utf8 (Join-Path $ExpDir "G06_output.md")
  "G06_followup_output.md"                = Read-Utf8 (Join-Path $ExpDir "G06_followup_output.md")
  "G07_pinned_neon_output.md"             = Read-Utf8 (Join-Path $ExpDir "G07_pinned_neon_output.md")
  "G09_bell_marginal_integration_output.md" = Read-Utf8 (Join-Path $ExpDir "G09_bell_marginal_integration_output.md")
  "FINAL_TEAM_REPORT.md"                  = Read-Utf8 (Join-Path $ExpDir "FINAL_TEAM_REPORT.md")
  "reunion_problem_working_note_v01.md"   = Read-Utf8 (Join-Path $ExpDir "reunion_problem_working_note_v01.md")
  "independent_verification_receipt.json" = Read-Utf8 (Join-Path $ExpDir "independent_verification_receipt.json")
}

# Preload read-only git sources at origin/main and N3
$gitCache = @{}
function Get-CachedGit([string]$rev, [string]$path, [int]$s = 0, [int]$e = 0) {
  $k = "${rev}|${path}|${s}|${e}"
  if (-not $gitCache.ContainsKey($k)) {
    if ($s -gt 0 -and $e -gt 0) {
      $gitCache[$k] = Get-GitLines $rev $path $s $e
    } else {
      $gitCache[$k] = Get-GitBlob $rev $path
    }
  }
  return $gitCache[$k]
}

$jobDefs = @(
  @{
    id = "T01_occurrence_substitution"; num = 1; effort = "max"
    local = @("G02_output.md", "G03_addendum_output.md", "G04_output.md")
    git   = @(
      @{ rev = $originMainSha; path = "lean4/OccurrenceLadder.lean"; lang = "lean" },
      @{ rev = $originMainSha; path = "lean4/Reasoning/ReportDescent.lean"; lang = "lean" },
      @{ rev = $originMainSha; path = "lean4/Reasoning/ReportClosure.lean"; lang = "lean" },
      @{ rev = $originMainSha; path = "lean4/WitnessedDifference/SequentialRetention.lean"; lang = "lean" }
    )
  },
  @{
    id = "T02_continuation_preservation"; num = 2; effort = "xhigh"
    local = @("G04_output.md", "G07_pinned_neon_output.md")
    git   = @(
      @{ rev = $originMainSha; path = "lean4/WitnessedDifference/SequentialRetention.lean"; lang = "lean" },
      @{ rev = $originMainSha; path = "lean4/SideRecordMinimum.lean"; lang = "lean" },
      @{ rev = $originMainSha; path = "lean4/Reasoning/ReportDescent.lean"; lang = "lean" },
      @{ rev = $originMainSha; path = "lean4/Reasoning/ReportClosure.lean"; lang = "lean" },
      @{ rev = $n3Sha; path = "dag/derivations/08_spine/der_15022_continuation_recovery.md"; lang = "markdown" },
      @{ rev = $n3Sha; path = "lean4/WitnessedDifference/ResidueRefinement.lean"; lang = "lean"; s = 3145; e = 3372 }
    )
  },
  @{
    id = "T03_duration_calibration"; num = 3; effort = "xhigh"
    local = @("G01_output.md", "G07_pinned_neon_output.md")
    git   = @(
      @{ rev = $originMainSha; path = "lean4/Reasoning/WalkHolonomy.lean"; lang = "lean" },
      @{ rev = $originMainSha; path = "lean4/WitnessedDifference/ClockComparison.lean"; lang = "lean" },
      @{ rev = $originMainSha; path = "lean4/WitnessedDifference/PathAction.lean"; lang = "lean" }
    )
  },
  @{
    id = "T04_quantum_clock_readout"; num = 4; effort = "xhigh"
    local = @("G01_output.md", "G07_pinned_neon_output.md", "reunion_problem_working_note_v01.md")
    git   = @(
      @{ rev = $originMainSha; path = "lean4/WitnessedDifference/PathAction.lean"; lang = "lean" },
      @{ rev = $originMainSha; path = "lean4/WitnessedDifference/QuadraticPathSum.lean"; lang = "lean" },
      @{ rev = $originMainSha; path = "lean4/WitnessedDifference/QuadraticPathHolonomy.lean"; lang = "lean" },
      @{ rev = $originMainSha; path = "lean4/SideRecordMinimum.lean"; lang = "lean" },
      @{ rev = $originMainSha; path = "lean4/BornObserver/DiagonalRetraction.lean"; lang = "lean" }
    )
  },
  @{
    id = "T05_bell_scalar_extension"; num = 5; effort = "xhigh"
    local = @("G05_output.md", "G09_bell_marginal_integration_output.md")
    git   = @(
      @{ rev = $originMainSha; path = "lean4/WitnessedDifference/EmpiricalModel.lean"; lang = "lean" },
      @{ rev = $originMainSha; path = "lean4/WitnessedDifference/ChshRepairFloor.lean"; lang = "lean" },
      @{ rev = $originMainSha; path = "lean4/WitnessedDifference/SignedBellReconstruction.lean"; lang = "lean" },
      @{ rev = $originMainSha; path = "lean4/WitnessedDifference/RationalFormTransport.lean"; lang = "lean" }
    )
  },
  @{
    id = "T06_tsirelson_quantum_repair_costs"; num = 6; effort = "xhigh"
    local = @("G09_bell_marginal_integration_output.md", "independent_verification_receipt.json")
    git   = @(
      @{ rev = $originMainSha; path = "lean4/WitnessedDifference/TsirelsonOperatorSOS.lean"; lang = "lean" },
      @{ rev = $originMainSha; path = "lean4/WitnessedDifference/ChshRepairFloor.lean"; lang = "lean" },
      @{ rev = $originMainSha; path = "lean4/WitnessedDifference/SignedBellReconstruction.lean"; lang = "lean" },
      @{ rev = $originMainSha; path = "lean4/WitnessedDifference/NoSignallingCore.lean"; lang = "lean" },
      @{ rev = $originMainSha; path = "lean4/WitnessedDifference/EmpiricalModel.lean"; lang = "lean" },
      @{ rev = $originMainSha; path = "lean4/WitnessedDifference/EmpiricalRepair.lean"; lang = "lean" }
    )
  },
  @{
    id = "T07_complete_bell_coupling_fine"; num = 7; effort = "max"
    local = @("G05_output.md", "G09_bell_marginal_integration_output.md", "FINAL_TEAM_REPORT.md")
    git   = @(
      @{ rev = $originMainSha; path = "lean4/WitnessedDifference/ChshRepairFloor.lean"; lang = "lean" },
      @{ rev = $originMainSha; path = "lean4/WitnessedDifference/NoSignallingCore.lean"; lang = "lean" },
      @{ rev = $originMainSha; path = "lean4/WitnessedDifference/SignedBellReconstruction.lean"; lang = "lean" },
      @{ rev = $originMainSha; path = "lean4/WitnessedDifference/NoisyTriangleMarginals.lean"; lang = "lean" },
      @{ rev = $originMainSha; path = "lean4/WitnessedDifference/BellFragmentBoundary.lean"; lang = "lean" },
      @{ rev = $originMainSha; path = "lean4/WitnessedDifference/BellFragmentGluing.lean"; lang = "lean" },
      @{ rev = $originMainSha; path = "lean4/WitnessedDifference/LocalGlobalObstructionSchema.lean"; lang = "lean" }
    )
  },
  @{
    id = "T08_loss_channel_efficiency"; num = 8; effort = "xhigh"
    local = @("G05_output.md", "G09_bell_marginal_integration_output.md", "FINAL_TEAM_REPORT.md")
    git   = @(
      @{ rev = $originMainSha; path = "lean4/WitnessedDifference/NoSignallingCore.lean"; lang = "lean" },
      @{ rev = $originMainSha; path = "lean4/WitnessedDifference/ChshRepairFloor.lean"; lang = "lean" },
      @{ rev = $originMainSha; path = "lean4/WitnessedDifference/EmpiricalModel.lean"; lang = "lean" }
    )
  },
  @{
    id = "T09_curved_spacetime_causal_envelope"; num = 9; effort = "xhigh"
    local = @("G01_output.md", "G05_output.md", "FINAL_TEAM_REPORT.md")
    git   = @(
      @{ rev = $originMainSha; path = "lean4/WitnessedDifference/ClockComparison.lean"; lang = "lean" },
      @{ rev = $originMainSha; path = "lean4/Reasoning/WalkHolonomy.lean"; lang = "lean" }
    )
  },
  @{
    id = "T10_experiential_manner_bridge"; num = 10; effort = "max"
    local = @("G02_output.md", "G03_addendum_output.md", "G06_output.md", "G06_followup_output.md", "FINAL_TEAM_REPORT.md")
    git   = @(
      @{ rev = $originMainSha; path = "lean4/OccurrenceLadder.lean"; lang = "lean" },
      @{ rev = $originMainSha; path = "lean4/Reasoning/ReportDescent.lean"; lang = "lean" },
      @{ rev = $originMainSha; path = "lean4/MirrorNonIdentification.lean"; lang = "lean" },
      @{ rev = $originMainSha; path = "lean4/IncidenceLabelExchange.lean"; lang = "lean" }
    )
  }
)

$promptTemplate = @'
__SHARED_CHARTER__

---
# TASK CONTEXT & MANDATORY RETURN CONTRACT (__TARGET_ID__)

## Assessment Framing
__LEARNED_FRAMING__

## Execution & Return Protocol
__RUN_PROTOCOL__

**Additional Strict Requirements for This Tools-Disabled Astra Call:**
1. Follow `AGENTS.md` Terms & Proof Policy strictly: use "terms" and "receipt"; never use forbidden Terms words (`presupposition`, `known condition`, `first principles`, `transcendental`) or inflated hype claims (`proves`, `guarantees`, `mathematically verifies`, `fundamentally`, `true intelligence`, `impossible`, `universal`, `flawless`, `perfectly`, `clearly`, `obviously`, `simply`, `merely`, `weaponized`).
2. Because tools and shell execution are disabled in this API call, report any Lean/Rust build or command execution status honestly as `NOT RUN`. Supply Lean 4.33 core-only code (no Mathlib, no `sorry`, no `admit`, no new axioms asserting results) and exact integer/rational arithmetic where applicable.
3. Structure your response clearly around the six required return items:
   - **1. Existing result reused**
   - **2. Precise missing connection**
   - **3. Exact statement and inputs (with explicit `Terms`)**
   - **4. Proof or counterexample (meeting the Completion criterion and respecting the Stop condition)**
   - **5. Actual verification evidence (what is checked on supplied sources / exact arithmetic on paper vs `NOT RUN` for kernel/Rust builds)**
   - **6. Remaining interpretive obligation**

---
# ASSIGNED TARGET (__TARGET_ID__)

__TARGET_SPEC__

---
# SUPPLIED SOURCES & PINNED REPOSITORY EXCERPTS

Pinned `origin/main` SHA: `__ORIGIN_MAIN_SHA__`
Pinned local N3 SHA (read-only local branch `w2/t1c-reasoning-refinement`): `__N3_SHA__`

## Repository Governance (`AGENTS.md` at `__ORIGIN_MAIN_SHA__`)
```markdown
__AGENTS_MD__
```

## Supplied Local Experiment Documents
__LOCAL_DOCS_BLOCK__

## Supplied Repository Modules (Read-Only via `git show`)
__GIT_DOCS_BLOCK__
'@

$pendingJobs = @()
$allJobIds = @()

foreach ($jd in $jobDefs) {
  $id = $jd.id
  $allJobIds += $id
  $reqFile  = Join-Path $TargetDir "${id}_request.json"
  $respFile = Join-Path $TargetDir "${id}_response.json"
  $outMd    = Join-Path $TargetDir "${id}_output.md"

  if ((Test-Path -LiteralPath $outMd) -and (Test-Path -LiteralPath $respFile)) {
    try {
      $existingResp = (Read-Utf8 $respFile) | ConvertFrom-Json
      if ($existingResp.status -eq "completed" -and (Get-Item -LiteralPath $outMd).Length -gt 0) {
        Write-Host "[$id] Already completed; skipping API call."
        continue
      }
    } catch { }
  }

  $localSb = [System.Text.StringBuilder]::new()
  foreach ($lf in $jd.local) {
    $ext = if ($lf.EndsWith(".json")) { "json" } else { "markdown" }
    [void]$localSb.AppendLine("### ``experiments/gerunds_reunion_astra/$lf``")
    [void]$localSb.AppendLine(('````' + $ext))
    [void]$localSb.AppendLine($localDocs[$lf])
    [void]$localSb.AppendLine('````')
    [void]$localSb.AppendLine("")
  }

  $gitSb = [System.Text.StringBuilder]::new()
  foreach ($gf in $jd.git) {
    $s = if ($gf.ContainsKey("s")) { [int]$gf.s } else { 0 }
    $e = if ($gf.ContainsKey("e")) { [int]$gf.e } else { 0 }
    $txt = Get-CachedGit $gf.rev $gf.path $s $e
    $hdr = if ($s -gt 0) { "$($gf.rev):$($gf.path) (lines ${s}-${e})" } else { "$($gf.rev):$($gf.path)" }
    [void]$gitSb.AppendLine("### ``$hdr``")
    [void]$gitSb.AppendLine(('````' + $gf.lang))
    [void]$gitSb.AppendLine($txt)
    [void]$gitSb.AppendLine('````')
    [void]$gitSb.AppendLine("")
  }

  $fullInput = $promptTemplate.
    Replace("__SHARED_CHARTER__", $sharedCharter).
    Replace("__TARGET_ID__", $id).
    Replace("__LEARNED_FRAMING__", $learnedFraming).
    Replace("__RUN_PROTOCOL__", $runProtocol).
    Replace("__TARGET_SPEC__", $targetSpecs[$jd.num]).
    Replace("__ORIGIN_MAIN_SHA__", $originMainSha).
    Replace("__N3_SHA__", $n3Sha).
    Replace("__AGENTS_MD__", $agentsMd).
    Replace("__LOCAL_DOCS_BLOCK__", $localSb.ToString().Trim()).
    Replace("__GIT_DOCS_BLOCK__", $gitSb.ToString().Trim())

  $tokensToCheck = @("__SHARED_CHARTER__","__TARGET_ID__","__LEARNED_FRAMING__","__RUN_PROTOCOL__","__TARGET_SPEC__","__ORIGIN_MAIN_SHA__","__N3_SHA__","__AGENTS_MD__","__LOCAL_DOCS_BLOCK__","__GIT_DOCS_BLOCK__")
  foreach ($ph in $tokensToCheck) {
    if ($fullInput.Contains($ph)) { throw "[$id] Unexpanded placeholder: $ph" }
  }

  $payloadObj = [ordered]@{
    model = "gpt-6.2-astra"
    input = $fullInput
    reasoning = [ordered]@{ effort = $jd.effort }
    max_output_tokens = 64000
    store = $false
  }
  $payloadJson = $payloadObj | ConvertTo-Json -Depth 8
  Write-Utf8 $reqFile $payloadJson

  Write-Host "[$id] Prepared request (effort=$($jd.effort), input_chars=$($fullInput.Length))"
  $pendingJobs += @{
    id = $id
    num = $jd.num
    effort = $jd.effort
    inputChars = $fullInput.Length
    reqFile = $reqFile
    respFile = $respFile
    outMd = $outMd
    payloadJson = $payloadJson
  }
}

if ($pendingJobs.Count -gt 0) {
  Write-Host "Launching $($pendingJobs.Count) Astra requests in parallel (ThrottleLimit=5)..."
  $results = $pendingJobs | ForEach-Object -ThrottleLimit 5 -Parallel {
    $job = $_
    $utf8Local = [System.Text.UTF8Encoding]::new($false)
    $keyLocal  = $using:apiKey
    $id        = $job.id

    $handler = [System.Net.Http.HttpClientHandler]::new()
    $client  = [System.Net.Http.HttpClient]::new($handler)
    $client.Timeout = [TimeSpan]::FromMinutes(35)
    $client.DefaultRequestHeaders.Authorization = [System.Net.Http.Headers.AuthenticationHeaderValue]::new("Bearer", $keyLocal)

    $maxAttempts = 3
    $attempt = 0
    $done = $false
    $lastErr = $null

    while ($attempt -lt $maxAttempts -and -not $done) {
      $attempt++
      try {
        $sw = [Diagnostics.Stopwatch]::StartNew()
        $content = [System.Net.Http.StringContent]::new($job.payloadJson, $utf8Local, "application/json")
        $respMsg = $client.PostAsync("https://api.openai.com/v1/responses", $content).GetAwaiter().GetResult()
        $respBody = $respMsg.Content.ReadAsStringAsync().GetAwaiter().GetResult()
        $sw.Stop()
        $statusCode = [int]$respMsg.StatusCode

        if ($statusCode -eq 429 -or $statusCode -ge 500) {
          throw "Transient HTTP ${statusCode}: $($respBody.Substring(0, [Math]::Min(400, $respBody.Length)))"
        }
        if ($statusCode -lt 200 -or $statusCode -ge 300) {
          throw "Non-retryable HTTP ${statusCode}: $($respBody.Substring(0, [Math]::Min(600, $respBody.Length)))"
        }

        $respObj = $respBody | ConvertFrom-Json
        if ($respObj.status -ne "completed" -or $respObj.error) {
          throw "Response status=$($respObj.status) error=$($respObj.error | ConvertTo-Json -Compress)"
        }

        $parts = @()
        foreach ($item in @($respObj.output)) {
          if ($item.type -ne "message") { continue }
          foreach ($c in @($item.content)) {
            if ($c.type -eq "output_text" -and $c.text) { $parts += [string]$c.text }
          }
        }
        $outText = ($parts -join "`n").Trim()
        if (-not $outText) { throw "Empty output_text in response" }

        [IO.File]::WriteAllText($job.respFile, $respBody, $utf8Local)
        [IO.File]::WriteAllText($job.outMd, $outText, $utf8Local)

        $elapsed = [Math]::Round($sw.Elapsed.TotalSeconds, 2)
        $words = ([regex]::Matches($outText, '\S+')).Count
        Write-Host "[$id] COMPLETED in ${elapsed}s (attempt=$attempt, words=$words, tokens_in=$($respObj.usage.input_tokens), tokens_out=$($respObj.usage.output_tokens), reasoning=$($respObj.usage.output_tokens_details.reasoning_tokens))"
        $done = $true
        [pscustomobject]@{ id = $id; ok = $true; elapsed = $elapsed; words = $words }
      } catch {
        $lastErr = $_.Exception.Message
        Write-Warning "[$id] Attempt $attempt/$maxAttempts failed: $lastErr"
        if ($lastErr -match '^Non-retryable') { break }
        if ($attempt -lt $maxAttempts) { Start-Sleep -Seconds (15 * $attempt) }
      }
    }

    $client.Dispose()
    $handler.Dispose()
    if (-not $done) {
      [pscustomobject]@{ id = $id; ok = $false; error = $lastErr }
    }
  }

  $failed = @($results | Where-Object { -not $_.ok })
  if ($failed.Count -gt 0) {
    $msg = ($failed | ForEach-Object { "$($_.id): $($_.error)" }) -join "; "
    throw "One or more Astra calls failed: $msg"
  }
}

# Build manifest across all 10 targets
$manifestRuns = @()
foreach ($jd in $jobDefs) {
  $id       = $jd.id
  $reqFile  = Join-Path $TargetDir "${id}_request.json"
  $respFile = Join-Path $TargetDir "${id}_response.json"
  $outMd    = Join-Path $TargetDir "${id}_output.md"
  $respObj  = (Read-Utf8 $respFile) | ConvertFrom-Json
  $outText  = Read-Utf8 $outMd
  $manifestRuns += [ordered]@{
    id = $id
    target_number = $jd.num
    model = $respObj.model
    effort = $respObj.reasoning.effort
    status = $respObj.status
    response_id = $respObj.id
    usage = $respObj.usage
    output_words = ([regex]::Matches($outText, '\S+')).Count
    output_chars = $outText.Length
    request_sha256 = (Get-FileSha256 $reqFile)
    response_sha256 = (Get-FileSha256 $respFile)
    output_sha256 = (Get-FileSha256 $outMd)
  }
}

$manifest = [ordered]@{
  experiment = "gerunds_reunion_astra_next_ten_targets"
  generated_utc = ([DateTime]::UtcNow.ToString("o"))
  origin_main_sha = $originMainSha
  n3_local_sha = $n3Sha
  assessment_file = "NEXT_TEN_TARGETS_ASSESSMENT.md"
  assessment_sha256 = (Get-FileSha256 (Join-Path $TargetDir "NEXT_TEN_TARGETS_ASSESSMENT.md"))
  runs = $manifestRuns
}
Write-Utf8 (Join-Path $TargetDir "next_ten_targets_manifest.json") ($manifest | ConvertTo-Json -Depth 10)
Write-Host "ALL 10 TARGETS COMPLETED AND MANIFEST WRITTEN."
