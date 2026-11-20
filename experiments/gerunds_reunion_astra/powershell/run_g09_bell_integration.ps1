$ErrorActionPreference = "Stop"
$utf8 = [System.Text.UTF8Encoding]::new($false)

$RepoRoot = "c:\Users\a343o\source\repos\omega_codex"
$ExpDir   = Split-Path -Parent $MyInvocation.MyCommand.Path
$EnvFile  = Join-Path $RepoRoot ".env"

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
function Extract-FencedAfterHeading([string]$doc, [string]$headingRegex) {
  $pattern = "(?ms)^" + $headingRegex + "\s*\r?\n.*?^~~~text\r?\n(.*?)^~~~\s*$"
  $m = [regex]::Match($doc, $pattern)
  if (-not $m.Success) { throw "Could not find fenced ~~~text block after heading: $headingRegex" }
  return $m.Groups[1].Value.Trim()
}

$originMainSha = (git -C $RepoRoot rev-parse origin/main).Trim()
$masterDoc = Read-Utf8 (Join-Path $ExpDir "gerunds_reunion_master_notes_and_astra_prompts.md")
$sharedCharter = Extract-FencedAfterHeading $masterDoc "## Shared Charter — prepend to each selected Astra prompt"

$reviewDoc = Read-Utf8 (Join-Path $ExpDir "REVIEW_SYNTHESIS_AND_RECEIPTS.md")
$s9Start = $reviewDoc.IndexOf("9. Conditional Astra prompt: one finite Bell integration")
$s10Start = $reviewDoc.IndexOf("10. Source references and disposition")
if ($s9Start -lt 0 -or $s10Start -le $s9Start) { throw "Could not locate Section 9 in REVIEW_SYNTHESIS_AND_RECEIPTS.md" }
$promptG09 = $reviewDoc.Substring($s9Start, $s10Start - $s9Start).Trim()

$g05Output = Read-Utf8 (Join-Path $ExpDir "G05_output.md")
$indReceipt = Read-Utf8 (Join-Path $ExpDir "independent_verification_receipt.json")
$agentsMd = Get-GitBlob $originMainSha "AGENTS.md"

$srcEmpiricalModel      = Get-GitBlob $originMainSha "lean4/WitnessedDifference/EmpiricalModel.lean"
$srcEmpiricalRepair     = Get-GitBlob $originMainSha "lean4/WitnessedDifference/EmpiricalRepair.lean"
$srcChshRepairFloor     = Get-GitBlob $originMainSha "lean4/WitnessedDifference/ChshRepairFloor.lean"
$srcSignedBellRecon     = Get-GitBlob $originMainSha "lean4/WitnessedDifference/SignedBellReconstruction.lean"
$srcNoSignallingCore    = Get-GitBlob $originMainSha "lean4/WitnessedDifference/NoSignallingCore.lean"
$srcNoisyTriangle       = Get-GitBlob $originMainSha "lean4/WitnessedDifference/NoisyTriangleMarginals.lean"
$srcBellFragBoundary    = Get-GitBlob $originMainSha "lean4/WitnessedDifference/BellFragmentBoundary.lean"
$srcBellFragGluing      = Get-GitBlob $originMainSha "lean4/WitnessedDifference/BellFragmentGluing.lean"
$srcLocalGlobalSchema   = Get-GitBlob $originMainSha "lean4/WitnessedDifference/LocalGlobalObstructionSchema.lean"
$srcReportDescent       = Get-GitBlob $originMainSha "lean4/Reasoning/ReportDescent.lean"
$srcPaper003Bell        = Get-GitBlob $originMainSha "lean4/CognitiveWarfare/Paper003Bell.lean"
$srcProbGluing          = Get-GitBlob $originMainSha "lean4/CognitiveWarfare/ProbabilisticGluing.lean"
$srcFiniteSupportGluing = Get-GitBlob $originMainSha "lean4/CognitiveWarfare/Source/FiniteSupportGluing.lean"

$template = @'
__SHARED_CHARTER__

---
# TASK PROMPT (G09 — Conditional Astra Prompt: One Finite Bell Integration)

__PROMPT_G09__

---
# SUPPLIED INPUTS (Pinned Baseline `origin/main` @ `__ORIGIN_MAIN_SHA__`)

## 1. Repository Governance (`AGENTS.md` at `__ORIGIN_MAIN_SHA__`)
```markdown
__AGENTS_MD__
```

## 2. Prior `G05` Public Output (`G05_output.md`)
__G05_OUTPUT__

## 3. Exact Rational Fixtures & Verification Receipt (`independent_verification_receipt.json`)
```json
__IND_RECEIPT__
```

## 4. Existing Lean Modules Inspected Read-Only at `origin/main` (`__ORIGIN_MAIN_SHA__`)

### 4.1 `lean4/WitnessedDifference/EmpiricalModel.lean`
```lean
__SRC_EMPIRICAL_MODEL__
```

### 4.2 `lean4/WitnessedDifference/EmpiricalRepair.lean`
```lean
__SRC_EMPIRICAL_REPAIR__
```

### 4.3 `lean4/WitnessedDifference/ChshRepairFloor.lean`
```lean
__SRC_CHSH_REPAIR_FLOOR__
```

### 4.4 `lean4/WitnessedDifference/SignedBellReconstruction.lean`
```lean
__SRC_SIGNED_BELL_RECON__
```

### 4.5 `lean4/WitnessedDifference/NoSignallingCore.lean`
```lean
__SRC_NO_SIGNALLING_CORE__
```

### 4.6 `lean4/WitnessedDifference/NoisyTriangleMarginals.lean`
```lean
__SRC_NOISY_TRIANGLE__
```

### 4.7 `lean4/WitnessedDifference/BellFragmentBoundary.lean`
```lean
__SRC_BELL_FRAG_BOUNDARY__
```

### 4.8 `lean4/WitnessedDifference/BellFragmentGluing.lean`
```lean
__SRC_BELL_FRAG_GLUING__
```

### 4.9 `lean4/WitnessedDifference/LocalGlobalObstructionSchema.lean`
```lean
__SRC_LOCAL_GLOBAL_SCHEMA__
```

### 4.10 `lean4/Reasoning/ReportDescent.lean`
```lean
__SRC_REPORT_DESCENT__
```

### 4.11 `lean4/CognitiveWarfare/Paper003Bell.lean`
```lean
__SRC_PAPER003_BELL__
```

### 4.12 `lean4/CognitiveWarfare/ProbabilisticGluing.lean`
```lean
__SRC_PROB_GLUING__
```

### 4.13 `lean4/CognitiveWarfare/Source/FiniteSupportGluing.lean`
```lean
__SRC_FINITE_SUPPORT_GLUING__
```
'@

$fullInput = $template.
  Replace("__SHARED_CHARTER__", $sharedCharter).
  Replace("__PROMPT_G09__", $promptG09).
  Replace("__ORIGIN_MAIN_SHA__", $originMainSha).
  Replace("__AGENTS_MD__", $agentsMd).
  Replace("__G05_OUTPUT__", $g05Output).
  Replace("__IND_RECEIPT__", $indReceipt).
  Replace("__SRC_EMPIRICAL_MODEL__", $srcEmpiricalModel).
  Replace("__SRC_EMPIRICAL_REPAIR__", $srcEmpiricalRepair).
  Replace("__SRC_CHSH_REPAIR_FLOOR__", $srcChshRepairFloor).
  Replace("__SRC_SIGNED_BELL_RECON__", $srcSignedBellRecon).
  Replace("__SRC_NO_SIGNALLING_CORE__", $srcNoSignallingCore).
  Replace("__SRC_NOISY_TRIANGLE__", $srcNoisyTriangle).
  Replace("__SRC_BELL_FRAG_BOUNDARY__", $srcBellFragBoundary).
  Replace("__SRC_BELL_FRAG_GLUING__", $srcBellFragGluing).
  Replace("__SRC_LOCAL_GLOBAL_SCHEMA__", $srcLocalGlobalSchema).
  Replace("__SRC_REPORT_DESCENT__", $srcReportDescent).
  Replace("__SRC_PAPER003_BELL__", $srcPaper003Bell).
  Replace("__SRC_PROB_GLUING__", $srcProbGluing).
  Replace("__SRC_FINITE_SUPPORT_GLUING__", $srcFiniteSupportGluing)

$placeholders = @(
  "__SHARED_CHARTER__","__PROMPT_G09__","__ORIGIN_MAIN_SHA__","__AGENTS_MD__",
  "__G05_OUTPUT__","__IND_RECEIPT__","__SRC_EMPIRICAL_MODEL__","__SRC_EMPIRICAL_REPAIR__",
  "__SRC_CHSH_REPAIR_FLOOR__","__SRC_SIGNED_BELL_RECON__","__SRC_NO_SIGNALLING_CORE__",
  "__SRC_NOISY_TRIANGLE__","__SRC_BELL_FRAG_BOUNDARY__","__SRC_BELL_FRAG_GLUING__",
  "__SRC_LOCAL_GLOBAL_SCHEMA__","__SRC_REPORT_DESCENT__","__SRC_PAPER003_BELL__",
  "__SRC_PROB_GLUING__","__SRC_FINITE_SUPPORT_GLUING__"
)
foreach ($ph in $placeholders) {
  if ($fullInput.Contains($ph)) { throw "Unexpanded placeholder found: $ph" }
}

$id       = "G09_bell_marginal_integration"
$effort   = "xhigh"
$reqFile  = Join-Path $ExpDir "${id}_request.json"
$respFile = Join-Path $ExpDir "${id}_response.json"
$outMd    = Join-Path $ExpDir "${id}_output.md"

$payloadObj = [ordered]@{
  model = "gpt-6.2-astra"
  input = $fullInput
  reasoning = [ordered]@{ effort = $effort }
  max_output_tokens = 64000
  store = $false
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
$elapsedSec = [Math]::Round($sw.Elapsed.TotalSeconds, 2)
$respText = $respRaw.Content
Write-Utf8 $respFile $respText

$respObj = $respText | ConvertFrom-Json
if ($respObj.status -ne "completed" -or $respObj.error) {
  throw "[$id] Response not completed: status=$($respObj.status)"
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

$wordCount = ([regex]::Matches($outputText, '\S+')).Count
Write-Host "[$id] Completed in ${elapsedSec}s (output_chars=$($outputText.Length), words=$wordCount, tokens_in=$($respObj.usage.input_tokens), tokens_out=$($respObj.usage.output_tokens), reasoning_tokens=$($respObj.usage.output_tokens_details.reasoning_tokens))"

# Update run_manifest.json (replace existing G09 entry if rerun, else append)
$manifestPath = Join-Path $ExpDir "run_manifest.json"
$manifest = (Read-Utf8 $manifestPath) | ConvertFrom-Json
$existingRuns = @($manifest.runs | Where-Object { $_.id -ne $id })
$g09Entry = [ordered]@{
  id = $id
  model = $respObj.model
  effort = $respObj.reasoning.effort
  status = $respObj.status
  response_id = $respObj.id
  usage = $respObj.usage
  elapsed_seconds = $elapsedSec
  cached = $false
  origin_main_baseline_sha = $originMainSha
  request_sha256 = (Get-FileSha256 $reqFile)
  response_sha256 = (Get-FileSha256 $respFile)
  output_sha256 = (Get-FileSha256 $outMd)
}
$manifest.runs = @($existingRuns + $g09Entry)
$manifest | Add-Member -NotePropertyName "independent_verification_receipt" -NotePropertyValue "independent_verification_receipt.json" -Force
$manifest | Add-Member -NotePropertyName "updated_utc" -NotePropertyValue ([DateTime]::UtcNow.ToString("o")) -Force
Write-Utf8 $manifestPath ($manifest | ConvertTo-Json -Depth 10)
Write-Host "[$id] Updated run_manifest.json."
