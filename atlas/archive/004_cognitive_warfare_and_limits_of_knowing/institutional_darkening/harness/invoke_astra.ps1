# Reusable Astra 6.2 Responses API caller for the institutional_dark_age_experiment
# Model & endpoint verified against c:\Users\a343o\source\repos\omega_codex\experiments\gerunds_reunion_astra\run_gerunds_prompts.ps1
# Never prints, logs, or persists OPENAI_API_KEY.

param(
  [Parameter(Mandatory=$true)][string]$CallId,
  [Parameter(Mandatory=$true)][string]$PromptFile,
  [Parameter(Mandatory=$true)][string]$OutDir,
  [string]$EnvFile = "c:\Users\a343o\source\repos\omega_codex\.env",
  [string]$Model = "gpt-6.2-astra",
  [ValidateSet("low","medium","high","xhigh","max")][string]$Effort = "max",
  [int]$MaxOutputTokens = 64000,
  [int]$TimeoutSec = 1800
)

$ErrorActionPreference = "Stop"
$utf8 = [System.Text.UTF8Encoding]::new($false)

function Read-Utf8([string]$path) {
  return [IO.File]::ReadAllText($path, $utf8)
}

function Write-Utf8([string]$path, [string]$text) {
  [IO.File]::WriteAllText($path, $text, $utf8)
}

function Get-TextSha256([string]$s) {
  $sha = [System.Security.Cryptography.SHA256]::Create()
  try { return [BitConverter]::ToString($sha.ComputeHash($utf8.GetBytes($s))).Replace("-", "").ToLowerInvariant() }
  finally { $sha.Dispose() }
}

if (-not (Test-Path -LiteralPath $PromptFile)) {
  throw "PromptFile not found: $PromptFile"
}
if (-not (Test-Path -LiteralPath $EnvFile)) {
  throw "EnvFile not found: $EnvFile"
}

$keyLine = Get-Content -LiteralPath $EnvFile | Where-Object { $_ -match '^\s*OPENAI_API_KEY\s*=' } | Select-Object -First 1
if (-not $keyLine) { throw "OPENAI_API_KEY not found in $EnvFile" }
$apiKey = ($keyLine -split '=', 2)[1].Trim().Trim('"').Trim("'")
if (-not $apiKey) { throw "OPENAI_API_KEY is empty in $EnvFile" }

$reqFile  = Join-Path $OutDir "${CallId}_request.json"
$respFile = Join-Path $OutDir "${CallId}_response.json"
$outMd    = Join-Path $OutDir "${CallId}_output.md"
$metaFile = Join-Path $OutDir "${CallId}_metadata.json"

$fullInput = Read-Utf8 $PromptFile

$payloadObj = [ordered]@{
  model = $Model
  input = $fullInput
  reasoning = [ordered]@{ effort = $Effort }
  max_output_tokens = $MaxOutputTokens
}
$payloadJson = $payloadObj | ConvertTo-Json -Depth 10
Write-Utf8 $reqFile $payloadJson
$reqSha = Get-TextSha256 $payloadJson

$headers = @{
  Authorization = "Bearer $apiKey"
  "Content-Type" = "application/json; charset=utf-8"
}
$bodyBytes = $utf8.GetBytes($payloadJson)
$startedUtc = [DateTime]::UtcNow.ToString("o")
$sw = [Diagnostics.Stopwatch]::StartNew()

$respRaw = $null
$httpStatus = $null
$apiError = $null
$respText = $null

try {
  $respRaw = Invoke-WebRequest -Uri "https://api.openai.com/v1/responses" -Method Post -Headers $headers -Body $bodyBytes -TimeoutSec $TimeoutSec -UseBasicParsing
  $httpStatus = [int]$respRaw.StatusCode
  $respText = [string]$respRaw.Content
} catch {
  $sw.Stop()
  $errMsg = $_.Exception.Message
  $errBody = $null
  if ($_.ErrorDetails -and $_.ErrorDetails.Message) {
    $errBody = $_.ErrorDetails.Message
  }
  $metaErr = [ordered]@{
    call_id = $CallId
    started_utc = $startedUtc
    completed_utc = [DateTime]::UtcNow.ToString("o")
    elapsed_seconds = [Math]::Round($sw.Elapsed.TotalSeconds, 2)
    endpoint = "https://api.openai.com/v1/responses"
    requested_model = $Model
    settings = [ordered]@{
      reasoning_effort = $Effort
      max_output_tokens = $MaxOutputTokens
      timeout_sec = $TimeoutSec
    }
    request_sha256 = $reqSha
    input_chars = $fullInput.Length
    status = "NOT_CALLED_OR_HTTP_ERROR"
    error_message = $errMsg
    error_body = $errBody
  }
  Write-Utf8 $metaFile ($metaErr | ConvertTo-Json -Depth 10)
  throw "[$CallId] API request failed: $errMsg $errBody"
}

$sw.Stop()
$completedUtc = [DateTime]::UtcNow.ToString("o")
Write-Utf8 $respFile $respText
$respSha = Get-TextSha256 $respText

$safeHeaders = [ordered]@{}
if ($respRaw.Headers) {
  foreach ($hk in @("x-request-id", "openai-processing-ms", "openai-version", "Date")) {
    if ($respRaw.Headers[$hk]) {
      $safeHeaders[$hk] = [string]($respRaw.Headers[$hk] -join ", ")
    }
  }
}

$respObj = $respText | ConvertFrom-Json
$parts = @()
foreach ($item in @($respObj.output)) {
  if ($item.type -ne "message") { continue }
  foreach ($c in @($item.content)) {
    if ($c.type -eq "output_text" -and $c.text) { $parts += [string]$c.text }
  }
}
$outputText = ($parts -join "`n").Trim()
if ($outputText) {
  Write-Utf8 $outMd $outputText
}
$outSha = if ($outputText) { Get-TextSha256 $outputText } else { $null }

$metaObj = [ordered]@{
  call_id = $CallId
  started_utc = $startedUtc
  completed_utc = $completedUtc
  elapsed_seconds = [Math]::Round($sw.Elapsed.TotalSeconds, 2)
  endpoint = "https://api.openai.com/v1/responses"
  http_status = $httpStatus
  response_id = $respObj.id
  requested_model = $Model
  returned_model = $respObj.model
  settings = [ordered]@{
    reasoning_effort = $Effort
    max_output_tokens = $MaxOutputTokens
    timeout_sec = $TimeoutSec
  }
  returned_reasoning = $respObj.reasoning
  status = $respObj.status
  incomplete_details = $respObj.incomplete_details
  error = $respObj.error
  usage = $respObj.usage
  safe_response_headers = $safeHeaders
  request_file = (Split-Path -Leaf $reqFile)
  request_sha256 = $reqSha
  response_file = (Split-Path -Leaf $respFile)
  response_sha256 = $respSha
  output_file = if ($outputText) { Split-Path -Leaf $outMd } else { $null }
  output_sha256 = $outSha
  input_chars = $fullInput.Length
  output_chars = if ($outputText) { $outputText.Length } else { 0 }
}
Write-Utf8 $metaFile ($metaObj | ConvertTo-Json -Depth 12)

if ($respObj.status -ne "completed" -or $respObj.error) {
  throw "[$CallId] Response status=$($respObj.status) incomplete=$($respObj.incomplete_details | ConvertTo-Json -Compress) error=$($respObj.error | ConvertTo-Json -Compress)"
}
if (-not $outputText) {
  throw "[$CallId] Empty output_text in response"
}

Write-Host ("[{0}] status={1} model={2} id={3} in={4} out={5} reasoning={6} elapsed={7}s" -f `
  $CallId, $respObj.status, $respObj.model, $respObj.id, `
  $respObj.usage.input_tokens, $respObj.usage.output_tokens, `
  $respObj.usage.output_tokens_details.reasoning_tokens, `
  ([Math]::Round($sw.Elapsed.TotalSeconds, 1)))
