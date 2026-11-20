$ErrorActionPreference = "Stop"
$utf8 = [System.Text.UTF8Encoding]::new($false)

$RepoRoot = "c:\Users\a343o\source\repos\omega_codex"
$SourceMd = "C:\Users\a343o\Downloads\gerunds_reunion_master_notes_and_astra_prompts.md"
$OutDir   = Join-Path $RepoRoot "experiments\gerunds_reunion_astra"
$EnvFile  = Join-Path $RepoRoot ".env"

New-Item -ItemType Directory -Force -Path $OutDir | Out-Null

# Load OPENAI_API_KEY without ever printing or saving it
$keyLine = Get-Content -LiteralPath $EnvFile | Where-Object { $_ -match '^OPENAI_API_KEY=' } | Select-Object -First 1
if (-not $keyLine) { throw "OPENAI_API_KEY not found in $EnvFile" }
$apiKey = ($keyLine -split '=', 2)[1].Trim().Trim('"').Trim("'")
if (-not $apiKey) { throw "OPENAI_API_KEY is empty in $EnvFile" }

function Get-TextSha256([string]$s) {
  $sha = [System.Security.Cryptography.SHA256]::Create()
  try { return [BitConverter]::ToString($sha.ComputeHash($utf8.GetBytes($s))).Replace("-", "").ToLowerInvariant() }
  finally { $sha.Dispose() }
}

function Write-Utf8([string]$path, [string]$text) {
  [IO.File]::WriteAllText($path, $text, $utf8)
}

function Read-Utf8([string]$path) {
  return [IO.File]::ReadAllText($path, $utf8)
}

function Extract-FencedAfterHeading([string]$doc, [string]$headingRegex) {
  $pattern = "(?ms)^" + $headingRegex + "\s*\r?\n.*?^~~~text\r?\n(.*?)^~~~\s*$"
  $m = [regex]::Match($doc, $pattern)
  if (-not $m.Success) { throw "Could not find fenced ~~~text block after heading: $headingRegex" }
  return $m.Groups[1].Value.Trim()
}

function Extract-SectionRange([string[]]$lines, [string]$startPattern, [string]$endPattern) {
  $startIdx = -1
  for ($i = 0; $i -lt $lines.Count; $i++) {
    if ($lines[$i] -match $startPattern) { $startIdx = $i; break }
  }
  if ($startIdx -lt 0) { throw "Start pattern not found: $startPattern" }
  $endIdx = $lines.Count
  for ($i = $startIdx + 1; $i -lt $lines.Count; $i++) {
    if ($lines[$i] -match $endPattern) { $endIdx = $i; break }
  }
  return ($lines[$startIdx..($endIdx - 1)] -join "`n").Trim()
}

$docText = Read-Utf8 $SourceMd
$docLines = $docText -split "\r?\n"

$sections1to10 = Extract-SectionRange $docLines "^# 1\. The question we are trying to make precise" "^# 11\. Proposed workflow and stopping rules"
$sections7to10 = Extract-SectionRange $docLines "^# 7\. Counts, records, channels, and participation" "^# 11\. Proposed workflow and stopping rules"
$sections9to10 = Extract-SectionRange $docLines "^# 9\. What the earlier notes require us to retain" "^# 11\. Proposed workflow and stopping rules"
$section13     = Extract-SectionRange $docLines "^# 13\. Sources and evidence status" "^# 14\. Source archive"

$sharedCharter = Extract-FencedAfterHeading $docText "## Shared Charter — prepend to each selected Astra prompt"
$promptG01 = Extract-FencedAfterHeading $docText "## G01 — Source, meaning, and physical contract"
$promptG02 = Extract-FencedAfterHeading $docText "## G02 — One constructive candidate for occurring and participating"
$promptG03 = Extract-FencedAfterHeading $docText "## G03 — Independent challenge and first decision"
$promptG04 = Extract-FencedAfterHeading $docText "## G04 — One exact pilot, only after selection"
$promptG05 = Extract-FencedAfterHeading $docText "## G05 — Bell–CHSH as the next controlled extension"
$promptG06 = Extract-FencedAfterHeading $docText "## G06 — A focused review of presence, manner, and unity"
$promptG07 = Extract-FencedAfterHeading $docText "## G07 — Compare with Neon and draft one implementation ticket"

# Inspect pinned repo files on origin/main (read-only) so Astra has exact declarations
$originSha = (git -C $RepoRoot rev-parse origin/main).Trim()
function Get-GitExcerpt([string]$rev, [string]$relPath, [int]$maxLines = 120) {
  $out = git -C $RepoRoot show "${rev}:${relPath}" 2>$null
  if ($LASTEXITCODE -ne 0 -or -not $out) { return "[NOT_INSPECTED / unavailable at $rev]" }
  return (($out | Select-Object -First $maxLines) -join "`n")
}

$repoBaselineBlock = @'
### Inspected Repository Baseline (`omega_codex`)
- **Current `origin/main` SHA:** `__ORIGIN_SHA__`
- **Historical pinned SHA in Section 13.2:** `40baab7b09c37182eba90b447afddadae48c2daa` (note: both `40baab7b` and `origin/main` `__ORIGIN_SHA__` are in git history; below are direct excerpts from `origin/main` `__ORIGIN_SHA__`).
- **External repositories (`anomalon`, `theory_of_finite_quantum_mechanics`):** NOT_INSPECTED in this local `omega_codex` experiment run.

#### `lean4/Reasoning/WalkHolonomy.lean` (excerpt)
````lean
__EXCERPT_WALK__
````

#### `lean4/Reasoning/ReportDescent.lean` (excerpt)
````lean
__EXCERPT_DESCENT__
````

#### `lean4/Reasoning/ReportClosure.lean` (excerpt)
````lean
__EXCERPT_CLOSURE__
````

#### `lean4/SideRecordMinimum.lean` (excerpt)
````lean
__EXCERPT_SIDE__
````

#### `lean4/WitnessedDifference/SequentialRetention.lean` (excerpt)
````lean
__EXCERPT_RET__
````

#### `lean4/OccurrenceLadder.lean` (excerpt)
````lean
__EXCERPT_OCC__
````

#### `lean4/WitnessedDifference/LocalGlobalObstructionSchema.lean` (excerpt)
````lean
__EXCERPT_LGOS__
````

#### `lean4/WitnessedDifference/MixingClassification.lean` (excerpt)
````lean
__EXCERPT_MIX__
````

#### `dag/next_owed.md` & `dag/terms_ledger.md` relevant entries
- `OWE-11003`: Reading a passage tally as elapsed time: the calibration, the twin sign and the rate law as stated terms
- `OWE-11004`: Any phenomenal reading of a tally or predicate: what would have to hold between the parties for it to count
- `S4_retention_state_bit` | `OWE-03` | `SUPPLIED_HOST_TERMS` | 18 | `R1, R2, R3, R4, R5, R6` | `B-AUDIT` | `OPEN`
'@
$repoBaselineBlock = $repoBaselineBlock.Replace("__ORIGIN_SHA__", $originSha)
$repoBaselineBlock = $repoBaselineBlock.Replace("__EXCERPT_WALK__", (Get-GitExcerpt $originSha "lean4/Reasoning/WalkHolonomy.lean" 70))
$repoBaselineBlock = $repoBaselineBlock.Replace("__EXCERPT_DESCENT__", (Get-GitExcerpt $originSha "lean4/Reasoning/ReportDescent.lean" 60))
$repoBaselineBlock = $repoBaselineBlock.Replace("__EXCERPT_CLOSURE__", (Get-GitExcerpt $originSha "lean4/Reasoning/ReportClosure.lean" 70))
$repoBaselineBlock = $repoBaselineBlock.Replace("__EXCERPT_SIDE__", (Get-GitExcerpt $originSha "lean4/SideRecordMinimum.lean" 65))
$repoBaselineBlock = $repoBaselineBlock.Replace("__EXCERPT_RET__", (Get-GitExcerpt $originSha "lean4/WitnessedDifference/SequentialRetention.lean" 65))
$repoBaselineBlock = $repoBaselineBlock.Replace("__EXCERPT_OCC__", (Get-GitExcerpt $originSha "lean4/OccurrenceLadder.lean" 65))
$repoBaselineBlock = $repoBaselineBlock.Replace("__EXCERPT_LGOS__", (Get-GitExcerpt $originSha "lean4/WitnessedDifference/LocalGlobalObstructionSchema.lean" 60))
$repoBaselineBlock = $repoBaselineBlock.Replace("__EXCERPT_MIX__", (Get-GitExcerpt $originSha "lean4/WitnessedDifference/MixingClassification.lean" 50))

function Invoke-AstraPrompt([string]$id, [string]$effort, [string]$promptBody, [string]$inputsText) {
  $outMd = Join-Path $OutDir "${id}_output.md"
  $reqFile = Join-Path $OutDir "${id}_request.json"
  $respFile = Join-Path $OutDir "${id}_response.json"
  if ((Test-Path $outMd) -and (Test-Path $respFile)) {
    Write-Host "[$id] Already completed; loading cached output from $outMd"
    $respObj = (Read-Utf8 $respFile) | ConvertFrom-Json
    return @{
      id = $id
      text = (Read-Utf8 $outMd)
      model = $respObj.model
      effort = $effort
      status = $respObj.status
      usage = $respObj.usage
      elapsed_seconds = 0
      cached = $true
    }
  }

  $fullInput = @"
$sharedCharter

---
# TASK PROMPT ($id)

$promptBody

---
# SUPPLIED INPUTS

$inputsText
"@

  $payloadObj = [ordered]@{
    model = "gpt-6.2-astra"
    input = $fullInput
    reasoning = [ordered]@{ effort = $effort }
    max_output_tokens = 64000
  }
  $payloadJson = $payloadObj | ConvertTo-Json -Depth 8
  Write-Utf8 $reqFile $payloadJson

  $headers = @{
    Authorization = "Bearer $apiKey"
    "Content-Type" = "application/json; charset=utf-8"
  }
  $bodyBytes = $utf8.GetBytes($payloadJson)
  Write-Host "[$id] Calling gpt-6.2-astra (effort=$effort, input_chars=$($fullInput.Length))..."
  $sw = [Diagnostics.Stopwatch]::StartNew()
  $respRaw = Invoke-WebRequest -Uri "https://api.openai.com/v1/responses" -Method Post -Headers $headers -Body $bodyBytes -TimeoutSec 1800 -UseBasicParsing
  $sw.Stop()
  $respText = $respRaw.Content
  Write-Utf8 $respFile $respText

  $respObj = $respText | ConvertFrom-Json
  if ($respObj.status -ne "completed" -or $respObj.error) {
    throw "[$id] Response not completed: status=$($respObj.status) error=$($respObj.error | ConvertTo-Json -Compress)"
  }
  $parts = @()
  foreach ($item in @($respObj.output)) {
    if ($item.type -ne "message") { continue }
    foreach ($c in @($item.content)) {
      if ($c.type -eq "output_text" -and $c.text) { $parts += [string]$c.text }
    }
  }
  $outputText = ($parts -join "`n").Trim()
  if (-not $outputText) { throw "[$id] Empty output_text in response" }
  Write-Utf8 $outMd $outputText
  Write-Host "[$id] Completed in $([Math]::Round($sw.Elapsed.TotalSeconds, 1))s (output_chars=$($outputText.Length), tokens_in=$($respObj.usage.input_tokens), tokens_out=$($respObj.usage.output_tokens))"

  return @{
    id = $id
    text = $outputText
    model = $respObj.model
    effort = $effort
    status = $respObj.status
    usage = $respObj.usage
    elapsed_seconds = [Math]::Round($sw.Elapsed.TotalSeconds, 2)
    cached = $false
    request_sha256 = (Get-TextSha256 $payloadJson)
    output_sha256 = (Get-TextSha256 $outputText)
  }
}

$manifest = [ordered]@{
  experiment = "gerunds_reunion_astra"
  source_file = $SourceMd
  source_sha256 = (Get-TextSha256 $docText)
  repo_origin_main_sha = $originSha
  started_utc = ([DateTime]::UtcNow.ToString("o"))
  runs = @()
}

# G01
$inG01 = @"
## Sections 1-10
$sections1to10

## Section 13
$section13

$repoBaselineBlock
"@
$rG01 = Invoke-AstraPrompt "G01" "xhigh" $promptG01 $inG01
$manifest.runs += $rG01 | Select-Object id, model, effort, status, usage, elapsed_seconds, cached, request_sha256, output_sha256

# G02
$inG02 = @"
## Complete G01 Packet
$($rG01.text)

## Sections 7-10
$sections7to10
"@
$rG02 = Invoke-AstraPrompt "G02" "max" $promptG02 $inG02
$manifest.runs += $rG02 | Select-Object id, model, effort, status, usage, elapsed_seconds, cached, request_sha256, output_sha256

# G03
$inG03 = @"
## Complete G01 Packet
$($rG01.text)

## Complete G02 Packet
$($rG02.text)

## Section 13
$section13

$repoBaselineBlock
"@
$rG03 = Invoke-AstraPrompt "G03" "max" $promptG03 $inG03
$manifest.runs += $rG03 | Select-Object id, model, effort, status, usage, elapsed_seconds, cached, request_sha256, output_sha256

# G04
$inG04 = @"
## Pilot Selection Note (Autonomous Experiment Execution)
All active prompts (G01-G07) in the master pack are being executed sequentially in this experiment under `experiments/gerunds_reunion_astra/`. Select and execute the smallest decisive pilot proposed in G02 and challenged in G03 (without modifying any tracked repository files, `dag/`, or `lean4/`).

## Complete G01 Packet
$($rG01.text)

## Complete G02 Packet
$($rG02.text)

## Complete G03 Packet
$($rG03.text)

$repoBaselineBlock
"@
$rG04 = Invoke-AstraPrompt "G04" "xhigh" $promptG04 $inG04
$manifest.runs += $rG04 | Select-Object id, model, effort, status, usage, elapsed_seconds, cached, request_sha256, output_sha256

# G05
$inG05 = @"
## Complete G01 Physical and Record Contract
$($rG01.text)

## Section 13 (Sources including S8 Bell 1964, S9 CHSH 1969, and R1-R9)
$section13

$repoBaselineBlock
"@
$rG05 = Invoke-AstraPrompt "G05" "xhigh" $promptG05 $inG05
$manifest.runs += $rG05 | Select-Object id, model, effort, status, usage, elapsed_seconds, cached, request_sha256, output_sha256

# G06
$inG06 = @"
## Complete G02 Candidate Packet
$($rG02.text)

## Complete G03 Challenge Packet
$($rG03.text)

## Sections 9-10 and Section 13
$sections9to10

$section13
"@
$rG06 = Invoke-AstraPrompt "G06" "max" $promptG06 $inG06
$manifest.runs += $rG06 | Select-Object id, model, effort, status, usage, elapsed_seconds, cached, request_sha256, output_sha256

# G07
$inG07 = @"
## Actual `omega_codex` `origin/main` Artifacts Inspected (`$originSha`)
$repoBaselineBlock

## Reviewed Outputs G01-G06
### G01
$($rG01.text)

### G02
$($rG02.text)

### G03
$($rG03.text)

### G04
$($rG04.text)

### G05
$($rG05.text)

### G06
$($rG06.text)
"@
$rG07 = Invoke-AstraPrompt "G07" "xhigh" $promptG07 $inG07
$manifest.runs += $rG07 | Select-Object id, model, effort, status, usage, elapsed_seconds, cached, request_sha256, output_sha256

$manifest.completed_utc = ([DateTime]::UtcNow.ToString("o"))
Write-Utf8 (Join-Path $OutDir "run_manifest.json") ($manifest | ConvertTo-Json -Depth 12)
Write-Host "ALL G01-G07 PROMPTS COMPLETED. Manifest written to $OutDir\run_manifest.json"
