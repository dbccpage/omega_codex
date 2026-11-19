# Builds AST-08 adversarial review request packet cleanly from reorganized Round 1 artifacts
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
$callsDir   = Join-Path $expRoot "prompts_and_outputs"
$writeDir   = if ($OutDir) {
  $OutDir
} elseif ($OverwriteTracked) {
  $callsDir
} else {
  Join-Path $expRoot "runs\regenerated_packets"
}
if (-not (Test-Path $writeDir)) { New-Item -ItemType Directory -Force -Path $writeDir | Out-Null }
$repReceipt = Join-Path $expRoot "receipts\model_replays_receipt.json"

function Read-Utf8([string]$path) { return [IO.File]::ReadAllText($path, $utf8) }
function Write-Utf8([string]$path, [string]$text) { [IO.File]::WriteAllText($path, $text, $utf8) }
function Get-FileSha([string]$path) {
  return (Get-FileHash -Algorithm SHA256 -LiteralPath $path).Hash.ToLowerInvariant()
}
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

$astraQ         = Read-Utf8 (Join-Path $bundleSnap "astra_questions.md")
$sharedContract = Extract-Section $astraQ "## Shared contract for every prompt" "`n---`n"
$ast08Prompt    = Extract-Section $astraQ "## AST-08 " "`n---`n"
$exchangeFormat = Extract-Section $astraQ "## Reviewer/Adversary exchange format to require on future responses" $null

$ast01PromptFull = Read-Utf8 (Join-Path $callsDir "AST-01_prompt.md")
$ast02PromptFull = Read-Utf8 (Join-Path $callsDir "AST-02_prompt.md")
$markerSources   = "# SUPPLIED SOURCE PACKET (Verbatim Bundle & Canonical Omega Codex Origin/Main 40baab7b)"

$idx1 = $ast01PromptFull.IndexOf($markerSources)
$idx2 = $ast02PromptFull.IndexOf($markerSources)
if ($idx1 -lt 0 -or $idx2 -lt 0) { throw "Could not find source packet marker in AST-01 or AST-02 prompt" }

$ast01Head   = $ast01PromptFull.Substring(0, $idx1).Trim()
$ast02Head   = $ast02PromptFull.Substring(0, $idx2).Trim()
$sources1    = $ast01PromptFull.Substring($idx1).Trim()
$sources2    = $ast02PromptFull.Substring($idx2).Trim()
if ($sources1 -cne $sources2) { throw "Expected identical SUPPLIED SOURCE PACKET in AST-01 and AST-02" }

$ast01Out    = Read-Utf8 (Join-Path $callsDir "AST-01_output.md")
$ast02Out    = Read-Utf8 (Join-Path $callsDir "AST-02_output.md")
$ast01Meta   = Read-Utf8 (Join-Path $callsDir "AST-01_metadata.json")
$ast02Meta   = Read-Utf8 (Join-Path $callsDir "AST-02_metadata.json")
$replayJson  = Read-Utf8 $repReceipt
$bundleRep   = Read-Utf8 (Join-Path $expRoot "receipts\bundle_finite_checks_replay.json")

$adversarialMandate = @'
## Mandatory Adversarial Review Mandate (Prompt 1 §4)

Attack **both** our consolidated dossier (`institutional_dark_age_review.md`, `sources/*`, `finite_checks.py`) **and** Astra's new `AST-01` and `AST-02` answers supplied below (alongside the extracted code execution results and the canonical `omega_codex` `40baab7b` Lean/DAG baseline).

Require every objection to identify the **exact claim ID, section, theorem/function name, or assertion** it attacks. Agreement between model calls does not count as independent verification.

Specifically search for and identify:
1. **False claims and explicit counterexamples** (including subtle edge cases in `AST-01`/`ast01.py`, `AST-02`/`ast02.rs`, or the original dossier claims `R1`–`R7` / `CL-01`–`CL-13` / Grok claims).
2. **Missing assumptions or noncomposing transformations** (e.g., whether `AST-01` actually composes across challenges or restricts to one-shot review; whether `AST-01`'s volume metric `1,2,3` is pure copy duplication; whether `ast02.rs` omits per-fiber non-adaptive panels, dynamic/unlocking probe permissions, non-deterministic probes, or target-per-coordinate partiality).
3. **Hidden access to old public records or reference answers** (inspect `ast01.py::review`, `port`, `emit` dest fields, `ast02.rs::load`/`node`/`panel_opt`, and public-vs-desk visibility).
4. **Confusion between a target's recoverability and knowledge of an institution's capabilities** (test whether `AST-01`'s grant-register diagnosis or `AST-02` §5 `Keep` vs `Drop` fixture earns institutional capability diagnosis without hidden fixture knowledge).
5. **Definitions that build the intended conclusion into the model** (check whether `AST-01`'s `1,2,3` copies, `tab` port projection, single-shot journal gate, or `AST-02`'s total `p`/target requirements smuggle conclusions into definitions).
6. **Existing results presented as new contributions** (compare symbol-by-symbol against `omega_codex@40baab7b`: `InstitutionsCore.lean`, `Papers009to014.lean`, `AdaptiveQueries.lean`, `CheckedArchive.lean`, `CertifiedGuardedTransitionPlanner.lean`, `InquiryBoundary.lean`, `ReportDescent.lean`, `ReportClosure.lean`, `InstitutionalCorrection.lean`, `SuppressionEdition.lean`).
7. **The smallest surviving result and its remaining proof or implementation obligations** (strip away restatements of `recoverable_iff_fiber_constant`, `shared_ancestry_same_kernel`, and `timed_feasible_split`; state bluntly what nontrivial content survives and what exact proofs, negative tests, or code repairs are still owed before candidate derivation or integration).

Remember: lean `4.33.0` (`UpstreamBaseline` modules in ``) WAS verified by local `lake env lean experiments/institutional_dark_age/lean4/*.lean` (`14` jobs passing, axioms within `{propext, Quot.sound}`); and preliminary execution of `ast01.py` (288 trials, exit 0) and `ast02.rs` (3 tests, exit 0) is attached below — remember passing self-tests only check what those assertions check, not completeness or correspondence!
'@

$template = @'
__SHARED_CONTRACT__

---
# TASK PROMPT (AST-08 — Adversarial Review)

__AST08_PROMPT__

__ADVERSARIAL_MANDATE__

__EXCHANGE_FORMAT__

---
# ROUND 1 SUBSTANTIVE REQUESTS AND RESPONSES UNDER REVIEW

> Note on exact request reconstruction: Both `AST-01_prompt.md` and `AST-02_prompt.md` end with the byte-for-byte identical `# SUPPLIED SOURCE PACKET` included in full in the final section below (SHA-256 verified identical across both requests). Thus every token of both submitted requests and both raw responses is supplied without truncation.

## Request 1 (`AST-01`) — Header, Task Prompt, and Clarifications
``````markdown
__AST01_HEAD__
``````

### Response 1 Metadata (`AST-01`)
``````json
__AST01_META__
``````

### Raw Response 1 (`AST-01_output.md`)
``````markdown
__AST01_OUT__
``````

---

## Request 2 (`AST-02`) — Header, Task Prompt, and Clarifications
``````markdown
__AST02_HEAD__
``````

### Response 2 Metadata (`AST-02`)
``````json
__AST02_META__
``````

### Raw Response 2 (`AST-02_output.md`)
``````markdown
__AST02_OUT__
``````

---
# ACTUAL EXECUTION RESULTS ALREADY AVAILABLE (Isolated Replays)

## 1. Bundle `finite_checks.py` Isolated Replay Receipt
``````json
__BUNDLE_REP__
``````

## 2. Isolated Replay of Model-Produced `ast01.py` and `ast02.rs`
``````json
__REPLAY_JSON__
``````

---
__SOURCES1__
'@

$fullPrompt = $template.
  Replace('__SHARED_CONTRACT__', $sharedContract).
  Replace('__AST08_PROMPT__', $ast08Prompt).
  Replace('__ADVERSARIAL_MANDATE__', $adversarialMandate).
  Replace('__EXCHANGE_FORMAT__', $exchangeFormat).
  Replace('__AST01_HEAD__', $ast01Head).
  Replace('__AST01_META__', $ast01Meta).
  Replace('__AST01_OUT__', $ast01Out).
  Replace('__AST02_HEAD__', $ast02Head).
  Replace('__AST02_META__', $ast02Meta).
  Replace('__AST02_OUT__', $ast02Out).
  Replace('__BUNDLE_REP__', $bundleRep).
  Replace('__REPLAY_JSON__', $replayJson).
  Replace('__SOURCES1__', $sources1)

$promptPath = Join-Path $writeDir "AST-08_prompt.md"
Write-Utf8 $promptPath $fullPrompt

$ast01Manifest = (Read-Utf8 (Join-Path $callsDir "AST-01_manifest.json")) | ConvertFrom-Json
$manifest = [ordered]@{
  call_id = "AST-08"
  prompt_file = "AST-08_prompt.md"
  prompt_sha256 = Get-FileSha $promptPath
  prompt_chars = $fullPrompt.Length
  estimated_tokens_approx = [Math]::Ceiling($fullPrompt.Length / 3.8)
  deduplication_note = "Both AST-01_prompt.md and AST-02_prompt.md appended identical SUPPLIED SOURCE PACKET text (exact byte equality verified before building AST-08_prompt.md). AST-08_prompt.md contains both exact request headers/task prompts/clarifications verbatim plus the shared SUPPLIED SOURCE PACKET once, plus full AST-01_output.md, AST-02_output.md, metadata, and actual replay receipts."
  round1_artifacts_included = @(
    [ordered]@{ path = "prompts_and_outputs/AST-01_prompt.md"; sha256 = Get-FileSha (Join-Path $callsDir "AST-01_prompt.md") },
    [ordered]@{ path = "prompts_and_outputs/AST-01_output.md"; sha256 = Get-FileSha (Join-Path $callsDir "AST-01_output.md") },
    [ordered]@{ path = "prompts_and_outputs/AST-01_metadata.json"; sha256 = Get-FileSha (Join-Path $callsDir "AST-01_metadata.json") },
    [ordered]@{ path = "prompts_and_outputs/AST-02_prompt.md"; sha256 = Get-FileSha (Join-Path $callsDir "AST-02_prompt.md") },
    [ordered]@{ path = "prompts_and_outputs/AST-02_output.md"; sha256 = Get-FileSha (Join-Path $callsDir "AST-02_output.md") },
    [ordered]@{ path = "prompts_and_outputs/AST-02_metadata.json"; sha256 = Get-FileSha (Join-Path $callsDir "AST-02_metadata.json") },
    [ordered]@{ path = "receipts/bundle_finite_checks_replay.json"; sha256 = Get-FileSha (Join-Path $expRoot "receipts\bundle_finite_checks_replay.json") },
    [ordered]@{ path = "receipts/model_replays_receipt.json"; sha256 = Get-FileSha $repReceipt }
  )
  included_base_files = $ast01Manifest.included_files
  omitted_base_files = $ast01Manifest.omitted_files
}
Write-Utf8 (Join-Path $writeDir "AST-08_manifest.json") ($manifest | ConvertTo-Json -Depth 12)
Write-Host ("Built AST-08: chars={0}, approx_tokens={1}" -f $fullPrompt.Length, $manifest.estimated_tokens_approx)
