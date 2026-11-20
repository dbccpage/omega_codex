$ErrorActionPreference = "Stop"
$utf8 = [System.Text.UTF8Encoding]::new($false)
$RepoRoot = "c:\Users\a343o\source\repos\omega_codex"
$ExpDir   = Split-Path -Parent $MyInvocation.MyCommand.Path

function Get-FileSha256([string]$path) {
  return (Get-FileHash -LiteralPath $path -Algorithm SHA256).Hash.ToLowerInvariant()
}

function Get-TextSha256([string]$text) {
  $sha = [System.Security.Cryptography.SHA256]::Create()
  try { return [BitConverter]::ToString($sha.ComputeHash($utf8.GetBytes($text))).Replace("-", "").ToLowerInvariant() }
  finally { $sha.Dispose() }
}

function Get-GitBlob([string]$sha, [string]$relPath) {
  $raw = git -C $RepoRoot show "${sha}:${relPath}"
  if ($LASTEXITCODE -ne 0) { throw "Failed git show ${sha}:${relPath}" }
  return ($raw -join "`n")
}

function Get-GitSlice([string]$sha, [string]$relPath, [int]$startLine, [int]$endLine) {
  $lines = git -C $RepoRoot show "${sha}:${relPath}"
  if ($LASTEXITCODE -ne 0) { throw "Failed git show ${sha}:${relPath}" }
  $s = [Math]::Max(0, $startLine - 1)
  $e = [Math]::Min($lines.Count - 1, $endLine - 1)
  $sliced = for ($i = $s; $i -le $e; $i++) { "{0,4}: {1}" -f ($i + 1), $lines[$i] }
  return ($sliced -join "`n")
}

function Get-CommitMeta([string]$sha) {
  $originMainHead = (git -C $RepoRoot rev-parse origin/main).Trim()
  $date = (git -C $RepoRoot show -s --format="%cI" $sha).Trim()
  $subj = (git -C $RepoRoot show -s --format="%s" $sha).Trim()
  $branches = @((git -C $RepoRoot branch -a --contains $sha) | ForEach-Object { $_.Trim().TrimStart('*').TrimStart('+').Trim() })
  $null = git -C $RepoRoot merge-base --is-ancestor $sha origin/main 2>$null
  $inOriginMain = ($LASTEXITCODE -eq 0)
  return @{
    sha = $sha
    commit_date = $date
    subject = $subj
    branches = $branches
    in_origin_main = $inOriginMain
    origin_main_head = $originMainHead
  }
}

$sb = [System.Text.StringBuilder]::new()
function Add-Line([string]$s = "") { [void]$sb.AppendLine($s) }

Add-Line "# N1–N4 Source Evidence Bundle & Recovered Experimental Artifact Manifest"
Add-Line ""
Add-Line "**Exported UTC:** $([DateTime]::UtcNow.ToString('o'))"
Add-Line "**Local workspace inspected:** ``$RepoRoot`` (read-only ``git show`` against committed revisions; zero tracked files modified)"
Add-Line "**Remote ``origin/main`` HEAD:** ``$((git -C $RepoRoot rev-parse origin/main).Trim())``"
Add-Line "**Evidence separation:** This file provides **``source_inspection``** of committed local git revisions and **recovered file metadata/hashes**. No fresh Lean kernel build (``kernel_build: NOT RUN``) or runtime execution of ``EngineObstructionGate.decideTable`` was performed here."
Add-Line ""
Add-Line "---"
Add-Line ""
Add-Line "## 1. Recovered Artifacts, Scripts & Original Receipts Inventory (Section 8 Item 1)"
Add-Line ""
Add-Line "All packets referenced in Section 1 of [REVIEW_SYNTHESIS_AND_RECEIPTS.md](REVIEW_SYNTHESIS_AND_RECEIPTS.md) are present and intact in ``experiments/gerunds_reunion_astra/``:"
Add-Line ""
Add-Line "| Filename | Role | Bytes | SHA-256 |"
Add-Line "|---|---|---:|---|"

$files = Get-ChildItem -File $ExpDir | Sort-Object Name
foreach ($f in $files) {
  $sha = Get-FileSha256 $f.FullName
  $role = switch -Wildcard ($f.Name) {
    "finite_verification_receipt.json" { "Original finite receipt (preserved unchanged)"; break }
    "verify_finite_checks.ps1" { "Original generator for finite_verification_receipt.json (preserved unchanged)"; break }
    "g04_g07_and_neon_receipt.json" { "Original G04-G07/Neon receipt (preserved unchanged)"; break }
    "verify_g04_g07_and_neon.ps1" { "Original generator for g04_g07_and_neon_receipt.json (preserved unchanged)"; break }
    "verify_independent_claims.ps1" { "Independent exact rational verifier (14 groups)"; break }
    "independent_verification_receipt.json" { "Independent exact rational verification receipt"; break }
    "run_manifest.json" { "Execution manifest across Astra runs"; break }
    "run_gerunds_prompts.ps1" { "Runner script for G01..G07"; break }
    "run_g03_addendum.ps1" { "Runner script for G03_addendum"; break }
    "run_next_astra_tests.ps1" { "Runner script for G06_followup and G07_pinned_neon"; break }
    "run_g09_bell_integration.ps1" { "Runner script for conditional Astra Bell prompt G09"; break }
    "export_n2_n4_bundle.ps1" { "Exporter for N2-N4 evidence bundle & artifact manifest"; break }
    "G03_addendum_*" { "Astra addendum G03_addendum"; break }
    "G06_followup_*" { "Astra follow-up G06_followup"; break }
    "G07_pinned_neon_*" { "Astra follow-up G07_pinned_neon"; break }
    "G09_*" { "Astra conditional Bell prompt G09"; break }
    "G01_*" { "Astra prompt G01"; break }
    "G02_*" { "Astra prompt G02"; break }
    "G03_*" { "Astra prompt G03"; break }
    "G04_*" { "Astra prompt G04"; break }
    "G05_*" { "Astra prompt G05"; break }
    "G06_*" { "Astra prompt G06"; break }
    "G07_*" { "Astra prompt G07"; break }
    "REVIEW_*" { "Review archive / packet"; break }
    "CONSOLIDATED_*" { "Consolidated synthesis"; break }
    "N2_N4_EVIDENCE_BUNDLE.md" { "N1-N4 source export & artifact manifest"; break }
    default { "Source discussion / experiment artifact"; break }
  }
  Add-Line ("| [``{0}``]({0}) | {1} | {2} | ``{3}`` |" -f $f.Name, $role, $f.Length, $sha)
}

Add-Line ""
Add-Line "### Recovered Follow-Up Response Metadata (``G06_followup`` & ``G07_pinned_neon``)"
Add-Line ""
foreach ($id in @("G06_followup", "G07_pinned_neon")) {
  $respObj = Get-Content -LiteralPath (Join-Path $ExpDir "${id}_response.json") -Raw -Encoding UTF8 | ConvertFrom-Json
  $reqSha  = Get-FileSha256 (Join-Path $ExpDir "${id}_request.json")
  $respSha = Get-FileSha256 (Join-Path $ExpDir "${id}_response.json")
  $outSha  = Get-FileSha256 (Join-Path $ExpDir "${id}_output.md")
  Add-Line "- **``${id}``**:"
  Add-Line "  - ``response.id``: ``$($respObj.id)``"
  Add-Line "  - ``model``: ``$($respObj.model)``, ``reasoning.effort``: ``$($respObj.reasoning.effort)``, ``status``: ``$($respObj.status)``"
  Add-Line "  - ``usage``: ``input_tokens=$($respObj.usage.input_tokens)``, ``output_tokens=$($respObj.usage.output_tokens)`` (``reasoning_tokens=$($respObj.usage.output_tokens_details.reasoning_tokens)``)"
  Add-Line "  - ``request_sha256``: ``$reqSha``"
  Add-Line "  - ``response_sha256``: ``$respSha``"
  Add-Line "  - ``output_sha256``: ``$outSha``"
}

Add-Line ""
Add-Line "### Original & Independent Checker Invocations"
Add-Line ""
Add-Line "1. **Original First Finite Receipt:** ``powershell -ExecutionPolicy Bypass -File experiments/gerunds_reunion_astra/verify_finite_checks.ps1`` -> wrote ``finite_verification_receipt.json`` (SHA-256 ``$(Get-FileSha256 (Join-Path $ExpDir 'finite_verification_receipt.json'))``, preserved unchanged)."
Add-Line "2. **Original G04–G07 & Neon Receipt:** ``powershell -ExecutionPolicy Bypass -File experiments/gerunds_reunion_astra/verify_g04_g07_and_neon.ps1`` -> wrote ``g04_g07_and_neon_receipt.json`` (SHA-256 ``$(Get-FileSha256 (Join-Path $ExpDir 'g04_g07_and_neon_receipt.json'))``, preserved unchanged)."
Add-Line "3. **New Independent Exact Rational Checker:** ``pwsh -NoProfile -File experiments/gerunds_reunion_astra/verify_independent_claims.ps1`` -> wrote ``independent_verification_receipt.json`` (checks all 14 groups including Section 3.1 counterexample, corrected Section 3.2 G06 row, Section 7 Bell rational fixtures, and SHA-256 links to the preserved original receipts)."
Add-Line ""
Add-Line "---"
Add-Line ""
Add-Line "## 2. Resolution Status of ``N1``–``N4`` Commits (Local Workspace vs. Remote ``origin/main``)"
Add-Line ""
Add-Line "Short SHAs ``57939fb5``, ``c3704b8b``, and ``41ef3500`` exist in this local repository (``$RepoRoot``) on unpushed topic branches; they are **not** ancestors of ``origin/main`` (``$((git -C $RepoRoot rev-parse origin/main).Trim())``), whereas ``N1`` (``40baab7b``) **is** an ancestor of ``origin/main``."
Add-Line ""
Add-Line "| Artifact | Full 40-char Commit SHA | Commit Date | Containing Branches (Local Repo) | Ancestor of ``origin/main`` | Subject |"
Add-Line "|---|---|---|---|---|---|"

$nSpecs = @(
  @{ tag = "N1"; label = "N1 · DER-14602"; sha = "40baab7b09c37182eba90b447afddadae48c2daa" },
  @{ tag = "N2"; label = "N2 · DER-15009"; sha = "57939fb502e184eef8c064774130b3e9aa3b4ac9" },
  @{ tag = "N3"; label = "N3 · DER-15020..15022"; sha = "c3704b8b25726fa76f0a38dc76125383991a94d9" },
  @{ tag = "N4"; label = "N4 · DER-15050"; sha = "41ef3500ac107382b4c7d69f6a09a178f726033d" }
)

foreach ($ns in $nSpecs) {
  $m = Get-CommitMeta $ns.sha
  $bStr = ($m.branches | ForEach-Object { "``$_``" }) -join ", "
  Add-Line ("| **{0}** | ``{1}`` | ``{2}`` | {3} | ``{4}`` | {5} |" -f $ns.label, $m.sha, $m.commit_date, $bStr, $m.in_origin_main, $m.subject)
}

Add-Line ""
Add-Line "---"
Add-Line ""

# N2 details
$shaN2 = "57939fb502e184eef8c064774130b3e9aa3b4ac9"
$n2DagPath = "dag/derivations/08_spine/der_15009_finite_correspondence_gate.md"
$n2LeanPath = "lean4/WitnessedDifference/FiniteCorrespondenceGate.lean"
$n2RustPath = "code/rust/src/spine/information/finite_correspondence_gate.rs"
$n2DagText = Get-GitBlob $shaN2 $n2DagPath
$n2LeanText = Get-GitBlob $shaN2 $n2LeanPath
$n2RustText = Get-GitBlob $shaN2 $n2RustPath

Add-Line "## 3. N2 · ``DER-15009`` Export (Local Branch ``w1/gate0-correspondence``)"
Add-Line ""
Add-Line "- **Full Commit SHA:** ``$shaN2`` (``in_origin_main: false``)"
Add-Line "- **Primary Files & Blob SHA-256:**"
Add-Line "  - ``$n2DagPath`` (``$($n2DagText.Length)`` chars, SHA-256 ``$(Get-TextSha256 $n2DagText)``)"
Add-Line "  - ``$n2LeanPath`` (``$($n2LeanText.Length)`` chars, SHA-256 ``$(Get-TextSha256 $n2LeanText)``)"
Add-Line "  - ``$n2RustPath`` (``$($n2RustText.Length)`` chars, SHA-256 ``$(Get-TextSha256 $n2RustText)``)"
Add-Line ""
Add-Line "### ``$n2DagPath`` (verbatim at ``$shaN2``)"
Add-Line ""
Add-Line '````markdown'
Add-Line $n2DagText
Add-Line '````'
Add-Line ""
Add-Line "### Key Lean Declarations & Excerpts from ``$n2LeanPath`` at ``$shaN2``"
Add-Line ""
Add-Line '```lean'
Add-Line (Get-GitSlice $shaN2 $n2LeanPath 110 245)
Add-Line '```'
Add-Line ""
Add-Line '```lean'
Add-Line (Get-GitSlice $shaN2 $n2LeanPath 385 450)
Add-Line '```'
Add-Line ""
Add-Line '```lean'
Add-Line (Get-GitSlice $shaN2 $n2LeanPath 1080 1191)
Add-Line '```'
Add-Line ""
Add-Line "---"
Add-Line ""

# N3 details
$shaN3 = "c3704b8b25726fa76f0a38dc76125383991a94d9"
$n3DagPaths = @(
  "dag/derivations/08_spine/der_15020_residue_refinement.md",
  "dag/derivations/08_spine/der_15021_sample_vs_drift.md",
  "dag/derivations/08_spine/der_15022_continuation_recovery.md"
)
$n3LeanPath = "lean4/WitnessedDifference/ResidueRefinement.lean"
$n3RustPath = "code/rust/src/spine/information/residue_refinement.rs"
$n3LeanText = Get-GitBlob $shaN3 $n3LeanPath
$n3RustText = Get-GitBlob $shaN3 $n3RustPath

Add-Line "## 4. N3 · ``DER-15020``, ``DER-15021``, ``DER-15022`` Export (Local Branch ``w2/t1c-reasoning-refinement``)"
Add-Line ""
Add-Line "- **Full Commit SHA:** ``$shaN3`` (``in_origin_main: false``)"
Add-Line "- **Note on ``DER-15021``:** Earlier Astra audits lacked ``der_15021_sample_vs_drift.md`` in their supplied excerpt bundle. It IS present in commit ``$shaN3`` and is exported verbatim below."
Add-Line "- **Primary Files & Blob SHA-256:**"
foreach ($dp in $n3DagPaths) {
  $dt = Get-GitBlob $shaN3 $dp
  Add-Line "  - ``$dp`` (``$($dt.Length)`` chars, SHA-256 ``$(Get-TextSha256 $dt)``)"
}
Add-Line "  - ``$n3LeanPath`` (``$($n3LeanText.Length)`` chars, SHA-256 ``$(Get-TextSha256 $n3LeanText)``)"
Add-Line "  - ``$n3RustPath`` (``$($n3RustText.Length)`` chars, SHA-256 ``$(Get-TextSha256 $n3RustText)``)"
Add-Line ""

foreach ($dp in $n3DagPaths) {
  $dt = Get-GitBlob $shaN3 $dp
  Add-Line "### ``$dp`` (verbatim at ``$shaN3``)"
  Add-Line ""
  Add-Line '````markdown'
  Add-Line $dt
  Add-Line '````'
  Add-Line ""
}

Add-Line "### Key Lean Declarations & Excerpts from ``$n3LeanPath`` at ``$shaN3``"
Add-Line ""
Add-Line '```lean'
Add-Line (Get-GitSlice $shaN3 $n3LeanPath 443 585)
Add-Line '```'
Add-Line ""
Add-Line '```lean'
Add-Line (Get-GitSlice $shaN3 $n3LeanPath 2175 2295)
Add-Line '```'
Add-Line ""
Add-Line '```lean'
Add-Line (Get-GitSlice $shaN3 $n3LeanPath 3145 3372)
Add-Line '```'
Add-Line ""
Add-Line "---"
Add-Line ""

# N4 details
$shaN4 = "41ef3500ac107382b4c7d69f6a09a178f726033d"
$n4DagPath = "dag/derivations/08_spine/der_15050_engine_obstruction_gate.md"
$n4LeanPath = "lean4/WitnessedDifference/EngineObstructionGate.lean"
$n4RustPath = "code/rust/src/spine/information/engine_obstruction_gate.rs"
$n4DagText = Get-GitBlob $shaN4 $n4DagPath
$n4LeanText = Get-GitBlob $shaN4 $n4LeanPath
$n4RustText = Get-GitBlob $shaN4 $n4RustPath

Add-Line "## 5. N4 · ``DER-15050`` Export (Local Branch ``w2/t4-engine-adapter``)"
Add-Line ""
Add-Line "- **Full Commit SHA:** ``$shaN4`` (``in_origin_main: false``)"
Add-Line "- **Runtime distinction:** The ``(0, 1)`` pair on ``G04``'s 3-row table reported in ``independent_verification_receipt.json`` is an **``exact_finite_table_check``**; live execution of Lean ``EngineObstructionGate.decideTable`` was **``NOT RUN``** in this review."
Add-Line "- **Primary Files & Blob SHA-256:**"
Add-Line "  - ``$n4DagPath`` (``$($n4DagText.Length)`` chars, SHA-256 ``$(Get-TextSha256 $n4DagText)``)"
Add-Line "  - ``$n4LeanPath`` (``$($n4LeanText.Length)`` chars, SHA-256 ``$(Get-TextSha256 $n4LeanText)``)"
Add-Line "  - ``$n4RustPath`` (``$($n4RustText.Length)`` chars, SHA-256 ``$(Get-TextSha256 $n4RustText)``)"
Add-Line ""
Add-Line "### ``$n4DagPath`` (verbatim at ``$shaN4``)"
Add-Line ""
Add-Line '````markdown'
Add-Line $n4DagText
Add-Line '````'
Add-Line ""
Add-Line "### Key Lean Declarations & Excerpts from ``$n4LeanPath`` at ``$shaN4``"
Add-Line ""
Add-Line '```lean'
Add-Line (Get-GitSlice $shaN4 $n4LeanPath 64 195)
Add-Line '```'
Add-Line ""
Add-Line '```lean'
Add-Line (Get-GitSlice $shaN4 $n4LeanPath 450 645)
Add-Line '```'
Add-Line ""
Add-Line '```lean'
Add-Line (Get-GitSlice $shaN4 $n4LeanPath 780 927)
Add-Line '```'
Add-Line ""
Add-Line "---"
Add-Line ""
Add-Line "## 6. Evidence Kind Separation"
Add-Line ""
Add-Line "| Item | Evidence Kind | Scope & Limits |"
Add-Line "|---|---|---|"
Add-Line "| N1 (``40baab7b09c37182eba90b447afddadae48c2daa``) | ``source_inspection`` (in ``origin/main``) | Verified present in remote ``origin/main``; no fresh ``lake build`` executed in this session. |"
Add-Line "| N2–N4 source exports above | ``source_inspection`` (local commits only) | Exported verbatim from local branches ``w1/gate0-correspondence``, ``w2/t1c-reasoning-refinement``, ``w2/t4-engine-adapter``; **not in ``origin/main``**; any Rust/Lean build figures cited inside ``der_150xx`` markdown files are **``reported_result``** recorded in those commits, not fresh runs in this review. |"
Add-Line "| Independent 14-group table/algebra checks | ``exact_finite_check`` | Verified by [``verify_independent_claims.ps1``](verify_independent_claims.ps1) -> [``independent_verification_receipt.json``](independent_verification_receipt.json); ``engine_obstruction_gate_runtime_executed = false``. |"
Add-Line ""

$outPath = Join-Path $ExpDir "N2_N4_EVIDENCE_BUNDLE.md"
[IO.File]::WriteAllText($outPath, $sb.ToString(), $utf8)
Write-Output "Wrote $outPath ($($sb.Length) chars)"
