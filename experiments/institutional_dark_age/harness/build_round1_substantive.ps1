# Builds AST-01 and AST-02 request prompts and input manifests deterministically from reorganized paths
param(
  [string]$OutDir = "",
  [switch]$OverwriteTracked
)

$ErrorActionPreference = "Stop"
$utf8 = [System.Text.UTF8Encoding]::new($false)

$repoRoot   = Split-Path -Parent (Split-Path -Parent (Split-Path -Parent $PSScriptRoot))
$expRoot    = Split-Path -Parent $PSScriptRoot
$bundleSnap = Join-Path $expRoot "review_bundle"
$repoSnap   = $repoRoot
$callsDir   = if ($OutDir) {
  $OutDir
} elseif ($OverwriteTracked) {
  Join-Path $expRoot "prompts_and_outputs"
} else {
  Join-Path $expRoot "runs\regenerated_packets"
}
if (-not (Test-Path $callsDir)) { New-Item -ItemType Directory -Force -Path $callsDir | Out-Null }

function Read-Utf8([string]$path) { return [IO.File]::ReadAllText($path, $utf8) }
function Write-Utf8([string]$path, [string]$text) { [IO.File]::WriteAllText($path, $text, $utf8) }
function Get-FileSha([string]$path) {
  return (Get-FileHash -Algorithm SHA256 -LiteralPath $path).Hash.ToLowerInvariant()
}
function Get-TextSha([string]$text) {
  $bytes = $utf8.GetBytes($text)
  return ([BitConverter]::ToString([Security.Cryptography.SHA256]::Create().ComputeHash($bytes)) -replace '-', '').ToLowerInvariant()
}
function Get-BundleDoc([string]$rel) {
  $p = Join-Path $bundleSnap ($rel -replace '/', '\')
  if (Test-Path $p) {
    $txt = Read-Utf8 $p
    return @{ text = $txt; sha256 = Get-FileSha $p }
  }
  if ($rel -eq "finite_checks.py") {
    $vp = Join-Path $bundleSnap "finite_checks_py_verbatim.md"
    if (-not (Test-Path $vp)) { throw "Neither finite_checks.py nor finite_checks_py_verbatim.md found under $bundleSnap" }
    $md = Read-Utf8 $vp
    if ($md -notmatch '(?s)```python\r?\n(.*?)\r?\n```') {
      throw "Could not extract fenced python block from $vp"
    }
    $txt = ($Matches[1] -replace "`r`n", "`n") + "`n"
    $sha = Get-TextSha $txt
    $expected = "abe9391c01bc3d2557185354bbeb5cae6c2aa655f1087943ae7939f6c815544c"
    if ($sha -ne $expected) {
      throw "Extracted finite_checks.py sha256 mismatch: $sha != $expected"
    }
    return @{ text = $txt; sha256 = $sha }
  }
  throw "Missing bundle source file: $p"
}

$astraQ = Read-Utf8 (Join-Path $bundleSnap "astra_questions.md")

function Extract-Section([string]$doc, [string]$startMarker, [string]$endMarker) {
  $s = $doc.IndexOf($startMarker)
  if ($s -lt 0) { throw "Start marker not found: $startMarker" }
  if ($endMarker) {
    $e = $doc.IndexOf($endMarker, $s + $startMarker.Length)
    if ($e -lt 0) { throw "End marker not found: $endMarker" }
    return $doc.Substring($s, $e - $s).Trim()
  }
  return $doc.Substring($s).Trim()
}

$sharedContract = Extract-Section $astraQ "## Shared contract for every prompt" "`n---`n"
$ast01Prompt    = Extract-Section $astraQ "## AST-01 " "`n---`n"
$ast02Prompt    = Extract-Section $astraQ "## AST-02 " "`n---`n"
$exchangeFormat = Extract-Section $astraQ "## Reviewer/Adversary exchange format to require on future responses" $null

$clarifications = @'
## Mandatory Experiment Clarifications & Omega Codex Constraints (Append to Request)

1. Finite carriers are declared test models. Do not promote them into a universal state space or assume an observer outside the system.
2. Distinguish identifying an institution's existing correction capability from supplying information that repairs its capability. These are different experiments.
3. Distinguish a published function table from an observed report value for an actual case. State exactly what was published, retained, accessible, and aligned across records.
4. Separate recoverability from retained records, recovery through feasible inquiry, executable correction procedures, and corrections actually performed.
5. State the quantifiers. "Some run succeeds" is different from "one admissible procedure succeeds on every case in the declared scope."
6. Keep budget exhaustion, missing evidence, blocked action, and proved impossibility distinct.
7. Reference answers used by a finite checker must not leak into the institution's observation interface.
8. The earlier claim `q_A AND q_B` is false on every history in the proposed three-history carrier. Correcting that conjunction does not require distinguishing those histories. Replace that example if it cannot support the claimed correction task.
9. Supply proofs, executable constructions, explicit failed cases, and assumptions. Do not merely restate definitions as necessary-and-sufficient theorems.

### Repository & Verification Engineering Constraints (`dbccpage/omega_codex` at `origin/main` `40baab7b09c37182eba90b447afddadae48c2daa`)
- **Vocabulary (`AGENTS.md`):** Use **terms** (never "admission", "presupposition", "known condition", "first principles", or "transcendental") for any newly introduced rule/contract predicates, while citing existing canonical symbol names (`ScopedWarrant`, `FiberConstant`, `HasReportDecoder`, `Image`, `Recoverable`, `TimedFeasible`, `appendChecked`, etc.) verbatim when mapping to upstream Lean/Rust modules.
- **Lean toolchain & axioms:** If supplying Lean code, target **`leanprover/lean4:v4.33.0`** core-only (no Mathlib, axioms strictly within `{propext, Quot.sound}`, zero `Classical.choice`, zero `sorry`, zero `native_decide`). Notice `omega_codex` uses Lean 4.33.0 (`archive` historical drafts mentioned 4.35.0 before porting to `lean4/CognitiveWarfare/`).
- **Exact discrete arithmetic:** No floating-point arithmetic anywhere; use exact integers, rationals, Booleans, and finite discrete enumerations.
- **No self-certified flags:** Any supplied Python check must reconstruct the claimed property directly from state/trace/record inputs and must not rely on a pre-populated `success=true` field.
'@

$bundleDocsToInclude = @(
  @{ rel = "README.md"; lang = "markdown" },
  @{ rel = "institutional_dark_age_review.md"; lang = "markdown" },
  @{ rel = "finite_checks.py"; lang = "python" },
  @{ rel = "finite_checks_receipt.json"; lang = "json" },
  @{ rel = "sources/dark_age(1).md"; lang = "markdown" },
  @{ rel = "sources/dark_age_discussion.md"; lang = "markdown" },
  @{ rel = "sources/dark_age_grok_answers_001(1).md"; lang = "markdown" }
)

$repoDocsToInclude = @(
  @{ rel = "AGENTS.md"; lang = "markdown" },
  @{ rel = "lean-toolchain"; lang = "text" },
  @{ rel = "atlas/archive/RENAME_MAP.md"; lang = "markdown" },
  @{ rel = "atlas/archive/004_cognitive_warfare_and_limits_of_knowing/papers_009_011.md"; lang = "markdown" },
  @{ rel = "atlas/archive/004_cognitive_warfare_and_limits_of_knowing/papers_013_014.md"; lang = "markdown" },
  @{ rel = "atlas/archive/004_cognitive_warfare_and_limits_of_knowing/120_institutions_shared_warrant_and_suppression_of_correction/README.md"; lang = "markdown" },
  @{ rel = "dag/derivations/cw_migration/der_10513_paper002_institutions.md"; lang = "markdown" },
  @{ rel = "dag/derivations/cw_migration/der_10525_papers009to014.md"; lang = "markdown" },
  @{ rel = "dag/derivations/cw_migration/der_10556_guarded_query.md"; lang = "markdown" },
  @{ rel = "dag/derivations/cw_migration/der_10559_report_fibers.md"; lang = "markdown" },
  @{ rel = "dag/derivations/12_reasoning/der_13000_claim_terms.md"; lang = "markdown" },
  @{ rel = "dag/derivations/12_reasoning/der_13001_observation_identity.md"; lang = "markdown" },
  @{ rel = "dag/derivations/12_reasoning/der_13002_report_descent.md"; lang = "markdown" },
  @{ rel = "dag/derivations/12_reasoning/der_13004_report_closure.md"; lang = "markdown" },
  @{ rel = "dag/derivations/12_reasoning/der_13010_nonlying_engine_and_m8_m9.md"; lang = "markdown" },
  @{ rel = "fm/lean/Math/CognitiveWarfare/Source/InstitutionsCore.lean"; lang = "lean" },
  @{ rel = "fm/lean/CognitiveWarfare/Source/Institution.lean"; lang = "lean" },
  @{ rel = "fm/lean/Math/CognitiveWarfare/Source/AdaptiveQueries.lean"; lang = "lean" },
  @{ rel = "fm/lean/CognitiveWarfare/Source/InquiryBoundary.lean"; lang = "lean" },
  @{ rel = "fm/lean/Math/CognitiveWarfare/Source/CheckedArchive.lean"; lang = "lean" },
  @{ rel = "fm/lean/CognitiveWarfare/Source/CertifiedGuardedTransitionPlanner.lean"; lang = "lean" },
  @{ rel = "fm/lean/CognitiveWarfare/Papers009to014.lean"; lang = "lean" },
  @{ rel = "fm/lean/Reasoning/ClaimTerms.lean"; lang = "lean" },
  @{ rel = "fm/lean/ObservationIdentity.lean"; lang = "lean" },
  @{ rel = "fm/lean/ReportDescent.lean"; lang = "lean" },
  @{ rel = "fm/lean/Math/Reasoning/ReportClosure.lean"; lang = "lean" },
  @{ rel = "fm/lean/SummarySufficiency.lean"; lang = "lean" },
  @{ rel = "atlas/archive/004_cognitive_warfare_and_limits_of_knowing/120_institutions_shared_warrant_and_suppression_of_correction/lean/InstitutionalCorrection.lean"; lang = "lean" },
  @{ rel = "atlas/archive/004_cognitive_warfare_and_limits_of_knowing/120_institutions_shared_warrant_and_suppression_of_correction/editions/0.2/lean4/SuppressionEdition.lean"; lang = "lean" }
)

$sbSources = New-Object System.Text.StringBuilder
$null = $sbSources.AppendLine('# SUPPLIED SOURCE PACKET (Verbatim Bundle & Canonical Omega Codex Origin/Main 40baab7b)')
$null = $sbSources.AppendLine('')
$null = $sbSources.AppendLine('## Bundle Replay Note')
$null = $sbSources.AppendLine('`finite_checks.py` was replayed in an isolated directory (`runs/python_replays/`) before sending this request; `json_structurally_equal=true` against `finite_checks_receipt.json` (only LF vs CRLF line endings differed).')
$null = $sbSources.AppendLine('')
$null = $sbSources.AppendLine('## Resolved Archive Path Aliases (from `atlas/archive/RENAME_MAP.md`)')
$null = $sbSources.AppendLine('- `atlas/archive/002_cognitive_warfare` -> `atlas/archive/004_cognitive_warfare_and_limits_of_knowing`')
$null = $sbSources.AppendLine('- Paper 002 -> `atlas/archive/004_cognitive_warfare_and_limits_of_knowing/030_institutions_that_can_know`')
$null = $sbSources.AppendLine('- Paper 009 -> `atlas/archive/004_cognitive_warfare_and_limits_of_knowing/100_compressed_assertions_and_epistemic_integrity`')
$null = $sbSources.AppendLine('- Paper 010 -> `atlas/archive/004_cognitive_warfare_and_limits_of_knowing/110_situated_inquiry_coupling_feedback_and_retained_distinctions`')
$null = $sbSources.AppendLine('- Paper 011 -> `atlas/archive/004_cognitive_warfare_and_limits_of_knowing/120_institutions_shared_warrant_and_suppression_of_correction`')
$null = $sbSources.AppendLine('')

$includedList = @()

$null = $sbSources.AppendLine('## Part A: Supplied Bundle Files (Verbatim)')
foreach ($item in $bundleDocsToInclude) {
  $doc = Get-BundleDoc $item.rel
  $txt = $doc.text
  $sha = $doc.sha256
  $includedList += [ordered]@{ source = "bundle"; path = $item.rel; sha256 = $sha; chars = $txt.Length }
  $null = $sbSources.AppendLine(('### Bundle File: `{0}` (SHA-256: `{1}`)' -f $item.rel, $sha))
  $null = $sbSources.AppendLine(('``````{0}' -f $item.lang))
  $null = $sbSources.AppendLine($txt)
  $null = $sbSources.AppendLine('``````')
  $null = $sbSources.AppendLine('')
}

$null = $sbSources.AppendLine('## Part B: Canonical `omega_codex` Files (`origin/main` `40baab7b09c37182eba90b447afddadae48c2daa`, Verbatim)')
foreach ($item in $repoDocsToInclude) {
  $p = Join-Path $repoSnap ($item.rel -replace '/', '\')
  $txt = Read-Utf8 $p
  $sha = Get-FileSha $p
  $includedList += [ordered]@{ source = "omega_codex@40baab7b"; path = $item.rel; sha256 = $sha; chars = $txt.Length }
  $null = $sbSources.AppendLine(('### Repo File: `{0}` (SHA-256: `{1}`)' -f $item.rel, $sha))
  $null = $sbSources.AppendLine(('``````{0}' -f $item.lang))
  $null = $sbSources.AppendLine($txt)
  $null = $sbSources.AppendLine('``````')
  $null = $sbSources.AppendLine('')
}

$sourcesText = $sbSources.ToString()

$omittedList = @(
  [ordered]@{
    source = "bundle"
    path = "source_record_verbatim.md"
    reason = "Reading companion concatenating sources/dark_age(1).md, sources/dark_age_discussion.md, and sources/dark_age_grok_answers_001(1).md, all three of which are supplied verbatim above."
  },
  [ordered]@{
    source = "bundle"
    path = "astra_questions.md"
    reason = "The Shared Contract, target prompt (AST-01 or AST-02), and Reviewer/Adversary format are embedded directly in the task section above; AST-03..AST-08 prompts are excluded from individual substantive calls."
  },
  [ordered]@{
    source = "omega_codex@40baab7b"
    path = "atlas/archive/004_cognitive_warfare_and_limits_of_knowing/100_.../lean/WarrantAndDeception.lean & 110_.../lean/SituatedInquiry.lean"
    reason = "Core definitions/theorems already delivered verbatim in fm/lean/CognitiveWarfare/Papers009to014.lean (and snapshots preserved in  for Round 2 audit)."
  },
  [ordered]@{
    source = "omega_codex@40baab7b"
    path = "code/rust/src/cognitive_warfare/src/*.rs"
    reason = "Rust ports summarized via canonical path & DAG derivations; full Rust snapshots preserved in  for Round 2 independent verification."
  }
)

foreach ($spec in @(
  @{ id = "AST-01"; promptBody = $ast01Prompt },
  @{ id = "AST-02"; promptBody = $ast02Prompt }
)) {
  $id = $spec.id
  $fullPrompt = @"
$sharedContract

---
# TASK PROMPT ($id)

$($spec.promptBody)

$exchangeFormat

---
$clarifications

---
$sourcesText
"@
  $promptPath = Join-Path $callsDir "${id}_prompt.md"
  Write-Utf8 $promptPath $fullPrompt
  $manifest = [ordered]@{
    call_id = $id
    prompt_file = "${id}_prompt.md"
    prompt_sha256 = Get-FileSha $promptPath
    prompt_chars = $fullPrompt.Length
    estimated_tokens_approx = [Math]::Ceiling($fullPrompt.Length / 3.8)
    included_files = $includedList
    omitted_files = $omittedList
  }
  $manifestPath = Join-Path $callsDir "${id}_manifest.json"
  Write-Utf8 $manifestPath ($manifest | ConvertTo-Json -Depth 10)
  Write-Host ("Built {0}: chars={1}, approx_tokens={2}, included={3}" -f $id, $fullPrompt.Length, $manifest.estimated_tokens_approx, $includedList.Count)
}
