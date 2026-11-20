# Builds and executes the SINGLE bounded Round 2 focused repair call (REPAIR-01)
param(
  [string]$OutDir = "",
  [switch]$OverwriteTracked
)

$ErrorActionPreference = "Stop"
$utf8 = [System.Text.UTF8Encoding]::new($false)

$repoRoot   = Split-Path -Parent (Split-Path -Parent (Split-Path -Parent $PSScriptRoot))
$expRoot    = Split-Path -Parent $PSScriptRoot
$bundleSnap = Join-Path $expRoot "review_bundle"
$callsDir   = Join-Path $expRoot "prompts_and_outputs"
$repDir     = if ($OutDir) {
  $OutDir
} elseif ($OverwriteTracked) {
  $callsDir
} else {
  Join-Path $expRoot "runs\regenerated_packets"
}
if (-not (Test-Path $repDir)) { New-Item -ItemType Directory -Force -Path $repDir | Out-Null }
$receiptDir = Join-Path $expRoot "receipts"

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
$ast01Prompt    = Extract-Section $astraQ "## AST-01 " "`n---`n"
$ast02Prompt    = Extract-Section $astraQ "## AST-02 " "`n---`n"
$ast04Prompt    = Extract-Section $astraQ "## AST-04 " "`n---`n"
$exchangeFormat = Extract-Section $astraQ "## Reviewer/Adversary exchange format to require on future responses" $null

$ast01Out       = Read-Utf8 (Join-Path $callsDir "AST-01_output.md")
$ast02Out       = Read-Utf8 (Join-Path $callsDir "AST-02_output.md")
$ast08Out       = Read-Utf8 (Join-Path $callsDir "AST-08_output.md")
$falsifiersJson = Read-Utf8 (Join-Path $receiptDir "ast08_falsifiers_receipt.json")
$rustRecJson    = Read-Utf8 (Join-Path $receiptDir "rust_checker_receipt.json")
$rustLib        = Read-Utf8 (Join-Path $repoRoot "code\rust\src\cognitive_warfare\src\institutional_dark_age.rs")
$rustTests      = Read-Utf8 (Join-Path $repoRoot "code\rust\src\cognitive_warfare\tests\institutional_dark_age.rs")
$leanInst       = Read-Utf8 (Join-Path $expRoot "lean4\InstitutionalCorrectionModel.lean")
$leanObs        = Read-Utf8 (Join-Path $expRoot "lean4\ObserverCompletionModel.lean")

$repairInstructions = @'
# TASK PROMPT (REPAIR-01 — Single Focused Repair Pass, Prompt 2 §3)

You are performing **one strictly bounded repair pass** following the adversarial audit (`AST-08`) and independent Python/Rust/Lean executions attached below. You must either supply a **narrow, exact replacement proposition + verifiable artifact** (Lean 4.33.0 core `{propext, Quot.sound}` only or self-contained exact Python/Rust) OR issue an **explicit CONCESSION** where the original claim cannot hold cleanly without overstating or smuggling. Do not pad with general essays.

Keep `AST-05` and `AST-07` out of scope (`NOT_RUN`). Use `AST-04` (included below) strictly insofar as it resolves archive alignment, missing data vs broken correspondence vs denied access in `AST-01`. Preserve `Agents.md` terminology discipline: use **terms** (not "admission", "presupposition", "known condition", "first principles", "transcendental") for new contracts while citing existing `omega_codex@40baab7b` symbol names verbatim.

## Exact Disputed Claims & Concrete Defects Requiring Repair or Concession

### Disputed Cluster 1 (`AST-01`: longitudinal retry, copy-cloning volume, `dest` leak, store trust, & `AST-04` 3-way archive access)
1. **Blocked retry & non-longitudinal transition (`ADV-06`, `ADV-11`):**
   - `ast01.py::advance(trial("M","B",2,1,"tab",False,True)[-1])` raised `ValueError: no handoff` and `review(...)` raised `ValueError: closed or unbound ticket` (see `ast08_falsifiers_receipt.json`). Thus Cuts `1, 2, 3` were three one-shot prefixes, NOT a longitudinal transition carrying paid evidence across a write-denied ticket to a granted retry.
   - Even subtler (`ADV-11` / Prompt 2 §2): when an initial Cut-2 ticket on `{M, R}` (`q_B`, incumbent `0`, credit `1`, writer off) runs and is denied/accepted, notice that `write-denied` (`M`) vs `agrees` (`R`) ITSELF encodes `M vs R` if exposed on the journal! Look carefully: under an **erased-evidence negative control**, what must NOT leak from attempt 1 to attempt 2 so that Cut 3 `credit = 0` genuinely fails on `{M, R}`?
2. **Batch volume `1, 2, 3` (`ADV-07`):**
   - In `ast01.py::emit`, `range(1, w.cut + 1)` only increments `copy` (`SharedAncestry` cloning). State bluntly: either **concede** that increasing volume in this 3-state carrier is case-independent token duplication (`repeatReport`), OR construct non-identical but target-orthogonal tokens without smuggling a band discriminator.
3. **Cut-3 closing `dest` leak & unauthenticated `port` lookup (`ADV-07`):**
   - `ast08_falsifiers_receipt.json` proves `cut3_dest_L == ['fast', ...]` and `cut3_dest_M == ['regular', ...]` (leaking Cut-2 lane into Cut-3 envelopes), AND feeding a corrupted intake row (`band='M'`, `key='S7/d'`) when true band is `R` caused `ast01.py::review` to append a **false `1`** (`appended_bit = 1` vs `true_qB_on_R = 0`).
   - Supply the clean repaired transition contract & Lean/Python repair separating:
     (a) **carried evidence retry** across Cut 2 (`credit=1, grant=False`) -> Cut 3 (`credit=0, grant=True`) on `{M, R}` with exact digest/lineage binding catching store tampering, AND
     (b) **`AST-04` 3-way archive separation**: **missing data** vs **broken correspondence** (including swapped key as well as unkeyed store) vs **denied access** (reader unauthorized while key-linked archive row intact).

### Disputed Cluster 2 (`AST-02` & Capability Diagnosis vs Repair: `ADV-09`, `ADV-10`)
1. **Comparator hierarchy in `ast02.rs` (`ADV-09`):**
   - Independent Rust replay confirmed on `p = (0,0,1), A = (0,1,0)`, strict probe `(0,1,Off)`: `solve_global_panel = Impossible`, while `solve_per_fiber_min_cost = Some(1)` and `solve_adaptive_with_budget(1) = Ready { min_cost: 1 }`! Similarly, partial target rejection (`q1=p`, `q2(1)=None`) forced whole-table refusal in `ast02.rs::load` despite `q1` having exact cost `0`.
   - Supply a concise **repaired proposition** relating:
     - global fixed panels (`J` uniform across all `K`),
     - per-initial-fiber fixed panels (`J_{p(x)}` chosen on each occupied `p`-fiber),
     - adaptive trees (with upfront-union vs per-branch billing, unlocking prerequisites, and explicit `Ready` / `BudgetExhausted` / `Impossible` budget outcomes), and
     - per-question partial evaluability (no silent shrinkage of `K`, no spurious rejection of already total questions).
2. **Institutional capability diagnosis vs repair (`ADV-10`):**
   - Both `ast08_falsifiers_receipt.json` (`credit=0` collapses `grant=true` vs `grant=false` at Cut 2 with identical public traces and `[0]` books) AND our Rust `StaleKeep` test (identical schema inventory to `Keep`, stale `'blue'` value on `M`) defeat naïve register-only / schema-only capability diagnosis.
   - Supply either the exact minimal stated **terms** under which an inspector test diagnoses an institutional capability difference (and check whether any two distinct configurations remain provably indistinguishable on public traces without inspecting/running on those terms), OR a crisp **concession** narrowing all diagnostic claims (`R5`, `T2`, `AST-01` §Diagnosis, `AST-02` §5).

## Required Output Format
1. Explicit **CONCESSION vs REPAIRED PROPOSITION** verdict for every numbered item (`1.1`, `1.2`, `1.3`, `2.1`, `2.2`) referencing exact artifact IDs.
2. Any repaired **Lean 4.33.0 core** lemmas/theorems (strictly `{propext, Quot.sound}` only, zero `sorry`, zero `Classical.choice`, zero `native_decide` — compatible with the attached `Experimental` Lean files) AND/OR self-contained Python/Rust patch, clearly separated from Round 1 code.
3. Exact quantifiers, assumptions (`CHOSEN` / `FORCED UNDER STATED TERMS` / `OWED`), failed controls, and Reviewer/Adversary exchange + Evidence Ledger (`PROVED`, `CHECKED (exact)`, `SOURCE-REPORTED`, `MODEL-ASSUMED`, `CONJECTURE`, `REFUTED`).
'@

$template = @'
__SHARED_CONTRACT__

---
__REPAIR_INSTRUCTIONS__

__EXCHANGE_FORMAT__

---
# RELEVANT SOURCE PROMPTS (`astra_questions.md` Excerpts)
## AST-01
__AST01_PROMPT__

## AST-02
__AST02_PROMPT__

## AST-04 (Reference for Archive Custody / Correspondence / Access Separation)
__AST04_PROMPT__

---
# ROUND 1 OUTPUTS UNDER REPAIR
## `AST-01_output.md` (Original — Preserve Separate)
``````markdown
__AST01_OUT__
``````

## `AST-02_output.md` (Original — Preserve Separate)
``````markdown
__AST02_OUT__
``````

## `AST-08_output.md` (Adversarial Audit)
``````markdown
__AST08_OUT__
``````

---
# ACTUAL INDEPENDENT EXECUTION & COUNTEREXAMPLE RECEIPTS

## 1. Python Falsifier Execution (`ast08_falsifiers_receipt.json`)
``````json
__FALSIFIERS_JSON__
``````

## 2. Independent Rust Checker Receipt (`rust_checker_receipt.json`)
``````json
__RUST_REC_JSON__
``````

## 3. Independent Rust Checker Implementation (`code/rust/src/cognitive_warfare/src/institutional_dark_age.rs` & `tests/decisive_cases.rs`)
``````rust
__RUST_LIB__

// --- tests/decisive_cases.rs ---
__RUST_TESTS__
``````

## 4. Independent Lean 4.33.0 Core Modules Built (`17/17` jobs passing, axioms within `{propext, Quot.sound}`)
``````lean
-- Experiment/InstitutionalCorrectionModel.lean
__LEAN_INST__

-- Experiment/ObserverCompletionModel.lean
__LEAN_OBS__
``````
'@

$fullPrompt = $template.
  Replace('__SHARED_CONTRACT__', $sharedContract).
  Replace('__REPAIR_INSTRUCTIONS__', $repairInstructions).
  Replace('__EXCHANGE_FORMAT__', $exchangeFormat).
  Replace('__AST01_PROMPT__', $ast01Prompt).
  Replace('__AST02_PROMPT__', $ast02Prompt).
  Replace('__AST04_PROMPT__', $ast04Prompt).
  Replace('__AST01_OUT__', $ast01Out).
  Replace('__AST02_OUT__', $ast02Out).
  Replace('__AST08_OUT__', $ast08Out).
  Replace('__FALSIFIERS_JSON__', $falsifiersJson).
  Replace('__RUST_REC_JSON__', $rustRecJson).
  Replace('__RUST_LIB__', $rustLib).
  Replace('__RUST_TESTS__', $rustTests).
  Replace('__LEAN_INST__', $leanInst).
  Replace('__LEAN_OBS__', $leanObs)

$promptPath = Join-Path $repDir "REPAIR-01_prompt.md"
Write-Utf8 $promptPath $fullPrompt

$manifest = [ordered]@{
  call_id = "REPAIR-01"
  scope = "Single bounded Prompt 2 §3 repair pass covering AST-01 retry/archive/trust and AST-02 comparator/staleness; AST-05 and AST-07 kept NOT_RUN."
  prompt_file = "REPAIR-01_prompt.md"
  prompt_sha256 = Get-FileSha $promptPath
  prompt_chars = $fullPrompt.Length
  estimated_tokens_approx = [Math]::Ceiling($fullPrompt.Length / 3.8)
  supplied_artifacts = @(
    "review_bundle/astra_questions.md (Shared Contract, AST-01, AST-02, AST-04, Exchange format)",
    "prompts_and_outputs/AST-01_output.md",
    "prompts_and_outputs/AST-02_output.md",
    "prompts_and_outputs/AST-08_output.md",
    "receipts/ast08_falsifiers_receipt.json",
    "receipts/rust_checker_receipt.json",
    "code/rust/src/cognitive_warfare/src/institutional_dark_age.rs",
    "code/rust/src/cognitive_warfare/tests/institutional_dark_age.rs",
    "experiments/institutional_dark_age/lean4/InstitutionalCorrectionModel.lean",
    "experiments/institutional_dark_age/lean4/ObserverCompletionModel.lean"
  )
}
Write-Utf8 (Join-Path $repDir "REPAIR-01_manifest.json") ($manifest | ConvertTo-Json -Depth 8)
Write-Host ("Built REPAIR-01: chars={0}, approx_tokens={1}" -f $fullPrompt.Length, $manifest.estimated_tokens_approx)
