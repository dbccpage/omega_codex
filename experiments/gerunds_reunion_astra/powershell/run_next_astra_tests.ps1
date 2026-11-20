$ErrorActionPreference = "Stop"
$utf8 = [System.Text.UTF8Encoding]::new($false)

$RepoRoot = "c:\Users\a343o\source\repos\omega_codex"
$OutDir   = Join-Path $RepoRoot "experiments\gerunds_reunion_astra"
$SourceMd = Join-Path $OutDir "gerunds_reunion_master_notes_and_astra_prompts.md"
$EnvFile  = Join-Path $RepoRoot ".env"

$keyLine = Get-Content -LiteralPath $EnvFile | Where-Object { $_ -match '^OPENAI_API_KEY=' } | Select-Object -First 1
if (-not $keyLine) { throw "OPENAI_API_KEY not found in $EnvFile" }
$apiKey = ($keyLine -split '=', 2)[1].Trim().Trim('"').Trim("'")
if (-not $apiKey) { throw "OPENAI_API_KEY is empty in $EnvFile" }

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
function Get-GitExcerpt([string]$rev, [string]$relPath, [int]$startLine, [int]$endLine) {
  $lines = git -C $RepoRoot show "${rev}:${relPath}" 2>$null
  if ($LASTEXITCODE -ne 0 -or -not $lines) { throw "Failed git show ${rev}:${relPath}" }
  $s = [Math]::Max(0, $startLine - 1)
  $e = [Math]::Min($lines.Count - 1, $endLine - 1)
  return ($lines[$s..$e] -join "`n")
}
function Get-GitLinesMatching([string]$rev, [string]$relPath, [string]$pattern, [int]$before = 2, [int]$after = 6) {
  $lines = git -C $RepoRoot show "${rev}:${relPath}" 2>$null
  if ($LASTEXITCODE -ne 0 -or -not $lines) { throw "Failed git show ${rev}:${relPath}" }
  $out = @()
  for ($i = 0; $i -lt $lines.Count; $i++) {
    if ($lines[$i] -match $pattern) {
      $s = [Math]::Max(0, $i - $before)
      $e = [Math]::Min($lines.Count - 1, $i + $after)
      $out += "-- lines $($s+1)-$($e+1) --"
      $out += ($lines[$s..$e] -join "`n")
    }
  }
  return ($out -join "`n")
}

$docText = Read-Utf8 $SourceMd
$sharedCharter = Extract-FencedAfterHeading $docText "## Shared Charter — prepend to each selected Astra prompt"
$promptG07 = Extract-FencedAfterHeading $docText "## G07 — Compare with Neon and draft one implementation ticket"

$g03AddendumOut = Read-Utf8 (Join-Path $OutDir "G03_addendum_output.md")
$g06Out         = Read-Utf8 (Join-Path $OutDir "G06_output.md")
$g07Out         = Read-Utf8 (Join-Path $OutDir "G07_output.md")
$reviewG01G03   = Read-Utf8 (Join-Path $OutDir "REVIEW_G01_G03.md")
$reviewG04G07   = Read-Utf8 (Join-Path $OutDir "REVIEW_G04_G07.md")
$finiteReceipt  = Read-Utf8 (Join-Path $OutDir "g04_g07_and_neon_receipt.json")

function Invoke-BoundedAstraCall([string]$id, [string]$effort, [string]$fullInput) {
  $outMd    = Join-Path $OutDir "${id}_output.md"
  $reqFile  = Join-Path $OutDir "${id}_request.json"
  $respFile = Join-Path $OutDir "${id}_response.json"

  if ($fullInput -match '__[A-Z0-9_]+__') {
    throw "[$id] Unexpanded template placeholder found in input!"
  }
  if ($fullInput -match '(?m)^#.*\$[A-Za-z_]') {
    throw "[$id] Unexpanded shell variable found in markdown heading!"
  }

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
  Write-Host "[$id] Completed in $([Math]::Round($sw.Elapsed.TotalSeconds, 1))s (output_chars=$($outputText.Length), words=$wordCount, tokens_in=$($respObj.usage.input_tokens), tokens_out=$($respObj.usage.output_tokens))"
}

# --- CALL 1: G06_followup (max) ---
$g06FollowupTemplate = @'
__SHARED_CHARTER__

---
# TASK PROMPT (G06_followup — G06 Tonal Bridge & Two-Look Card Decision Note)

## Follow-up prompt: decide whether the G06 tonal bridge has independent content

**Purpose.** Assess one proposed constraint on experienced manner. Produce a short decision note, not a new foundational programme.

**Inputs.** `G06`; the `G01`–`G02` review and `G03` addendum; this `G04`–`G07` review; and the two-look figure/foil finite verification receipt. The addendum amends the earlier packet. Preserve its bijective alignment, same-intermediate-exercise, enriched-report, and explicit-comparing requirements where applicable.

**Starting point.** Naming is admitted as an occurring act of distinguishing. An experiential primitive is allowed. Do not assume that a saved display or a public selection establishes its manner.

**Already settled.** The report-fibre criterion, `G04`’s collision and truthful-tag repair, `G06`’s predicted-sign encoding, and `G05`’s sign certificate require no new proof call.

**Subtasks.**
1. State one exact candidate connecting operative foil, apparent lightness order, and experienced manner. Separate the definition of the predicted sign from the proposed connection to actual prominence.
2. State what “stands out by paleness” means beyond “looks lighter than the foil,” if anything. Identify whether the proposal is definitional, a phenomenological constraint, or an empirical bridge. Do not treat these statuses as interchangeable.
3. Preserve the outline-only countercase under the original entry premises. Do not exclude it merely because it defeats the predicted tonal prominence. A narrower proposal must have independently stated entry terms.
4. Keep “no warranted judgement” distinct from a counterexample and from absence of an experience.
5. Identify the original exercise, any retention, the later report, and the act of comparing (using `G03_addendum`'s explicit comparing exercise `c` in `Gamma_c`), incorporating the two-look figure/foil card question from `G03_addendum` line 150 (checking whether *the other mark remained given as foil* is distinguishable from merely choosing an answer word, and whether both tests probe the same manner/report gap). State what the comparison can access. If querying the earlier exercise changes what is occurring, record that limitation.
6. Use report enrichment as a control: a truthful record may settle the recorded comparison without reproducing the original act. Identify the precise remaining target.
7. Give one question Jeremy can answer from the intended meaning or a concrete exercise. Do not invent his testimony.

**Output.** At most 1,000 words: one rule, one admissible countercase, one small judgement table, and one decision. The decision may retain a noncircular candidate, reduce the addition to an ordinal description, or hold it pending the identified meaning question.

**Stop.** No new module, broad survey, complete `G01`–`G07` rerun, claimed empirical result, or autonomous dispatch. Do not reclassify a conjectural bridge as proved because its sign calculation is correct.

---
# SUPPLIED INPUTS

## G06 Output
__G06_OUTPUT__

## First Review of G01-G02 & Focused G03 Addendum (`REVIEW_G01_G03.md`)
__REVIEW_G01_G03__

## Focused G03 Addendum Output (`G03_addendum_output.md`)
__G03_ADDENDUM_OUTPUT__

## Astra G04-G07 Review (`REVIEW_G04_G07.md`)
__REVIEW_G04_G07__

## Exact Finite Verification Receipt (`g04_g07_and_neon_receipt.json`)
```json
__FINITE_RECEIPT__
```
'@

$g06FollowupInput = $g06FollowupTemplate.
  Replace("__SHARED_CHARTER__", $sharedCharter).
  Replace("__G06_OUTPUT__", $g06Out).
  Replace("__REVIEW_G01_G03__", $reviewG01G03).
  Replace("__G03_ADDENDUM_OUTPUT__", $g03AddendumOut).
  Replace("__REVIEW_G04_G07__", $reviewG04G07).
  Replace("__FINITE_RECEIPT__", $finiteReceipt)

Invoke-BoundedAstraCall "G06_followup" "max" $g06FollowupInput

# --- CALL 2: G07_pinned_neon (xhigh) ---
$shaN1 = "40baab7b09c37182eba90b447afddadae48c2daa"
$shaN2 = "57939fb502e184eef8c064774130b3e9aa3b4ac9"
$shaN3 = "c3704b8b25726fa76f0a38dc76125383991a94d9"
$shaN4 = "41ef3500ac107382b4c7d69f6a09a178f726033d"

$n1QuadHolonomy = Get-GitExcerpt $shaN1 "lean4/WitnessedDifference/QuadraticPathHolonomy.lean" 1 120
$n1QuadSum      = Get-GitExcerpt $shaN1 "lean4/WitnessedDifference/QuadraticPathSum.lean" 1 60
$n1WalkReunion  = Get-GitExcerpt $shaN1 "lean4/Reasoning/WalkHolonomy.lean" 160 225

$n2Doc  = Get-GitExcerpt $shaN2 "dag/derivations/08_spine/der_15009_finite_correspondence_gate.md" 1 120
$n2Lean = Get-GitExcerpt $shaN2 "lean4/WitnessedDifference/FiniteCorrespondenceGate.lean" 1 120

$n3Doc15020 = Get-GitExcerpt $shaN3 "dag/derivations/08_spine/der_15020_residue_refinement.md" 1 90
$n3Doc15022 = Get-GitExcerpt $shaN3 "dag/derivations/08_spine/der_15022_continuation_recovery.md" 1 160
$n3Lean     = Get-GitLinesMatching $shaN3 "lean4/WitnessedDifference/ResidueRefinement.lean" "ContinuationEquiv|ContinuationDescends|RecoversContinuation|continuation_descends_iff|recoversContinuation_iff|continuation_channel_lower_bound|twoState_continuation|threeState_continuation" 1 8

$n4Doc  = Get-GitExcerpt $shaN4 "dag/derivations/08_spine/der_15050_engine_obstruction_gate.md" 1 110
$n4Lean = Get-GitExcerpt $shaN4 "lean4/WitnessedDifference/EngineObstructionGate.lean" 1 120

$g07PinnedTemplate = @'
__SHARED_CHARTER__

---
# TASK PROMPT (G07_pinned_neon — Pinned Neon Artifact Comparison & Updated Ticket)

__PROMPT_G07__

## Mandatory Amendments from `REVIEW_G01_G03.md` and `REVIEW_G04_G07.md`
1. **Repaired Route P naming wording:** In route P, naming is admitted as an occurring act of distinguishing. Introducing a formal handle does not by itself establish that an alleged occurrence happened or explain its felt character.
2. **Strict 4-step comparison order:** (i) Pin each completed Neon/Codex artifact and its promised claim; (ii) identify its actual exported/retained observation; (iii) justify the comparison map and test whether integer-tally or continuation/manner recovery is an intended question for that artifact; (iv) apply `ReportDescent` / `ContinuationDescends` / `decideTable` only where justified, completing the comparison table left open in `G07_output.md`.
3. **Preserve prior amendments:** Keep `G03_addendum`'s bijective-alignment, shared-middle-exercise, enriched-report (`q'(i)` + `H_i`), and explicit-comparing (`c` in `Gamma_c`) requirements, plus `G05`'s completed `2 - S = 4 m_- >= 0` certificate, and distinguish **SUPPLIED-EXCERPT AUDIT** from a fresh Lean kernel build.

---
# SUPPLIED INPUTS

## Pinned Neon / Omega Codex Artifacts (Excerpts from Local Git Commits)

### Artifact N1 — `DER-14602` (`origin/main` @ `__SHA_N1__`, merged PR `#334` Stage 6)
Exact passage map supplied for the reunion fixture: `i(d) = WalkHolonomy.direct` (`tally = 40`), `i(c) = WalkHolonomy.twoStep` (`tally = 2`), `r_{N,m} = QuadraticPathHolonomy.walkPhase C z m reunion`.

#### `lean4/WitnessedDifference/QuadraticPathHolonomy.lean` (lines 1-120)
```lean
__N1_QUAD_HOLONOMY__
```

#### `lean4/WitnessedDifference/QuadraticPathSum.lean` (lines 1-60)
```lean
__N1_QUAD_SUM__
```

#### `lean4/Reasoning/WalkHolonomy.lean` (lines 160-225)
```lean
__N1_WALK_REUNION__
```

### Artifact N2 — `DER-15009` (Wave 1 Gate 0 `H_correspondence`, branch `w1/gate0-correspondence` @ `__SHA_N2__`)
#### `dag/derivations/08_spine/der_15009_finite_correspondence_gate.md`
__N2_DOC__

#### `lean4/WitnessedDifference/FiniteCorrespondenceGate.lean` (lines 1-120)
```lean
__N2_LEAN__
```

### Artifact N3 — `DER-15020..15022` (Wave 2 Test 1c `H_refinement` & exploratory `H_participation`, branch `w2/t1c-reasoning-refinement` @ `__SHA_N3__`)
#### `dag/derivations/08_spine/der_15020_residue_refinement.md` (lines 1-90)
__N3_DOC_15020__

#### `dag/derivations/08_spine/der_15022_continuation_recovery.md`
__N3_DOC_15022__

#### `lean4/WitnessedDifference/ResidueRefinement.lean` (`DER-15022` excerpt)
```lean
__N3_LEAN__
```

### Artifact N4 — `DER-15050` (Wave 2 Test 4 `H_transfer` / `anomalon#1715` adapter, branch `w2/t4-engine-adapter` @ `__SHA_N4__`)
#### `dag/derivations/08_spine/der_15050_engine_obstruction_gate.md` (lines 1-110)
__N4_DOC__

#### `lean4/WitnessedDifference/EngineObstructionGate.lean` (lines 1-120)
```lean
__N4_LEAN__
```

## Exact Finite Verification Receipt (`g04_g07_and_neon_receipt.json`)
```json
__FINITE_RECEIPT__
```

## Prior Reviewed Outputs
### Previous `G07_output.md` (Before Neon Pinning)
__G07_OUTPUT__

### `G03_addendum_output.md`
__G03_ADDENDUM_OUTPUT__

### `REVIEW_G04_G07.md`
__REVIEW_G04_G07__
'@

$g07PinnedInput = $g07PinnedTemplate.
  Replace("__SHARED_CHARTER__", $sharedCharter).
  Replace("__PROMPT_G07__", $promptG07).
  Replace("__SHA_N1__", $shaN1).
  Replace("__N1_QUAD_HOLONOMY__", $n1QuadHolonomy).
  Replace("__N1_QUAD_SUM__", $n1QuadSum).
  Replace("__N1_WALK_REUNION__", $n1WalkReunion).
  Replace("__SHA_N2__", $shaN2).
  Replace("__N2_DOC__", $n2Doc).
  Replace("__N2_LEAN__", $n2Lean).
  Replace("__SHA_N3__", $shaN3).
  Replace("__N3_DOC_15020__", $n3Doc15020).
  Replace("__N3_DOC_15022__", $n3Doc15022).
  Replace("__N3_LEAN__", $n3Lean).
  Replace("__SHA_N4__", $shaN4).
  Replace("__N4_DOC__", $n4Doc).
  Replace("__N4_LEAN__", $n4Lean).
  Replace("__FINITE_RECEIPT__", $finiteReceipt).
  Replace("__G07_OUTPUT__", $g07Out).
  Replace("__G03_ADDENDUM_OUTPUT__", $g03AddendumOut).
  Replace("__REVIEW_G04_G07__", $reviewG04G07)

Invoke-BoundedAstraCall "G07_pinned_neon" "xhigh" $g07PinnedInput
Write-Host "COMPLETED BOTH BOUNDED ASTRA TESTS (G06_followup and G07_pinned_neon)."
