$ErrorActionPreference = "Stop"
$utf8 = [System.Text.UTF8Encoding]::new($false)

$RepoRoot = "c:\Users\a343o\source\repos\omega_codex"
$OutDir   = Join-Path $RepoRoot "experiments\gerunds_reunion_astra"
$SourceMd = Join-Path $OutDir "gerunds_reunion_master_notes_and_astra_prompts.md"
$EnvFile  = Join-Path $RepoRoot ".env"

$keyLine = Get-Content -LiteralPath $EnvFile | Where-Object { $_ -match '^OPENAI_API_KEY=' } | Select-Object -First 1
if (-not $keyLine) { throw "OPENAI_API_KEY not found in $EnvFile" }
$apiKey = ($keyLine -split '=', 2)[1].Trim().Trim('"').Trim("'")

function Read-Utf8([string]$p) { [IO.File]::ReadAllText($p, $utf8) }
function Write-Utf8([string]$p, [string]$s) { [IO.File]::WriteAllText($p, $s, $utf8) }
function Get-TextSha256([string]$s) {
  $sha = [System.Security.Cryptography.SHA256]::Create()
  try { return [BitConverter]::ToString($sha.ComputeHash($utf8.GetBytes($s))).Replace("-", "").ToLowerInvariant() }
  finally { $sha.Dispose() }
}
function Extract-FencedAfterHeading([string]$doc, [string]$headingRegex) {
  $pattern = "(?ms)^" + $headingRegex + "\s*\r?\n.*?^~~~text\r?\n(.*?)^~~~\s*$"
  $m = [regex]::Match($doc, $pattern)
  if (-not $m.Success) { throw "Could not find fenced ~~~text block after heading: $headingRegex" }
  return $m.Groups[1].Value.Trim()
}

$docText = Read-Utf8 $SourceMd
$sharedCharter = Extract-FencedAfterHeading $docText "## Shared Charter — prepend to each selected Astra prompt"
$promptG03 = Extract-FencedAfterHeading $docText "## G03 — Independent challenge and first decision"

$addendum = @'
## Focused G03 Addendum (from First Review of Astra G01 and G02, 19 November 2026)

Review G02's figure/foil candidate as a restricted route-P proposal. G01's physical and record contract has survived this first review. Do not spend the task re-deriving that whole contract. Its repository evidence is supplied-excerpt inspection, not a fresh Lean build. The aim is to preserve any useful experiential articulation while determining exactly what it contributes and what remains supplied.

1. **Repair and test the formal comparison.** For each licensed selective exercise `u`, specify a genuinely two-element local aspect set `A_u`, figure `s_u`, and the starting meaning that the other aspect remains given as foil. Alignments must be bijections fixed independently of the figures. Define `chi(f; u, v)` as `0` for figure-preserving alignment and `1` for crossed alignment. Prove reindexing invariance and `chi(g o f; u, w) = chi(f; u, v) XOR chi(g; v, w)` using the identical intermediate exercise `v`. Give counterexamples when bijectivity is dropped and when the middle exercise is replaced by another reading of the same display. State whether "pointed sets" here permits non-point-preserving bijections; otherwise the crossed case disappears.
2. **Separate the experiential premises from the structural consequences.** List precisely which conditions use the proposed figure-with-still-given-foil meaning and which follow from two-element-set algebra alone. Do not reject route P merely because it admits experiential meaning. Do not count conditional parity as a derivation of that meaning. Correct "only the latter exercises the distinction" to the narrower statement that a keypress alone does not establish the figure/foil premise.
3. **Enrich the source report.** Replace `r_0`, which omits the accent, by a report `q'(u) = (q(u), accent(u))` that includes an accent field. With an explicit faithful-report term, determine what a decoder can recover and whether it can calculate the structural concordance. Distinguish recovering an assertion, establishing its accuracy, exercising a new distinction, participating in the source act, and matching fuller qualitative character. Identify precisely what remains owed after the accent information is supplied. Do not define untransportability by simply omitting every possible transport rule.
4. **Make comparing an explicit exercise.** Introduce a comparison exercise `c` with a local context `Gamma_c`. State what is available there: current distinguishing, recollection, retained report, testimony, display, or a specified access relation. Give an inference rule with exact premises and conclusion. Separate the abstract relation holding from a present judgement licensed by available inputs. Do not supply an omniscient view of both source exercises. Do not require `c` to certify that the earlier exercises existed, or generate a regress of certificates.
5. **State what an operation would add.** Choose at most one operation involving naming, retaining, rereading, shifting, or comparing. State whether the current candidate constrains its effect or merely labels a successful outcome after the fact. Propose one precise additional term or rule and one worked consequence if justified. If the present achievement remains a useful comparison signature, say so. Do not manufacture an empirical prediction or broad dynamics merely to claim progress. Treat the proposed two-look demonstration as a clarification of the selective starting term. Allow a nonselective or unlicensed judgement without inferring absent experience.
6. **Scope the alternative fairly.** Retain the no-equivariant-selector proof only for the otherwise unmarked two-element signature. Explain what changes if a mark or asymmetric operation is admitted. Do not treat this fragment as a refutation of the broader U route.
7. **Return a bounded decision.** Return at most five decisive findings, the repaired formal core, a terms table, and one next action. Give separate verdicts on mathematical correctness, usefulness of the experiential articulation, novelty, and readiness for implementation. A useful outcome may be a limited route-P articulation plus an exact missing operation or access term. Do not promote that into a completed account of being Jeremy. Do not discard it merely because it reuses familiar mathematics. No implementation, recursive workers, or automatic repair calls in this task. If exact repository signatures become necessary, inspect the pinned declarations or mark them NOT_INSPECTED when access is unavailable; a URL in the prompt is not itself inspection.
'@

$g01Out = Read-Utf8 (Join-Path $OutDir "G01_output.md")
$g02Out = Read-Utf8 (Join-Path $OutDir "G02_output.md")
$finiteReceipt = Read-Utf8 (Join-Path $OutDir "finite_verification_receipt.json")

$fullInput = @"
$sharedCharter

---
# TASK PROMPT (G03 + Focused G03 Addendum)

$promptG03

---
$addendum

---
# SUPPLIED INPUTS

## Complete G01 Packet (Retained Contract; SUPPLIED-EXCERPT AUDIT)
$g01Out

## Complete G02 Packet
$g02Out

## Independent Finite Verification Receipt (from Review Check)
````json
$finiteReceipt
````
"@

$payloadObj = [ordered]@{
  model = "gpt-6.2-astra"
  input = $fullInput
  reasoning = [ordered]@{ effort = "max" }
  max_output_tokens = 64000
}
$payloadJson = $payloadObj | ConvertTo-Json -Depth 8
Write-Utf8 (Join-Path $OutDir "G03_addendum_request.json") $payloadJson

$headers = @{
  Authorization = "Bearer $apiKey"
  "Content-Type" = "application/json; charset=utf-8"
}
$bodyBytes = $utf8.GetBytes($payloadJson)
Write-Host "[G03_addendum] Calling gpt-6.2-astra (effort=max, input_chars=$($fullInput.Length))..."
$sw = [Diagnostics.Stopwatch]::StartNew()
$respRaw = Invoke-WebRequest -Uri "https://api.openai.com/v1/responses" -Method Post -Headers $headers -Body $bodyBytes -TimeoutSec 1800 -UseBasicParsing
$sw.Stop()
$respText = $respRaw.Content
Write-Utf8 (Join-Path $OutDir "G03_addendum_response.json") $respText

$respObj = $respText | ConvertFrom-Json
if ($respObj.status -ne "completed" -or $respObj.error) {
  throw "[G03_addendum] Response not completed: status=$($respObj.status)"
}
$parts = @()
foreach ($item in @($respObj.output)) {
  if ($item.type -ne "message") { continue }
  foreach ($c in @($item.content)) {
    if ($c.type -eq "output_text" -and $c.text) { $parts += [string]$c.text }
  }
}
$outputText = ($parts -join "`n").Trim()
Write-Utf8 (Join-Path $OutDir "G03_addendum_output.md") $outputText
Write-Host "[G03_addendum] Completed in $([Math]::Round($sw.Elapsed.TotalSeconds, 1))s (output_chars=$($outputText.Length), tokens_in=$($respObj.usage.input_tokens), tokens_out=$($respObj.usage.output_tokens))"
