<#
.SYNOPSIS
  Apply the FSP Phase 4 append blocks to atlas/ANA-320-FSP (PR #1687 follow-up).
  PowerShell port of apply_fsp_phase4_appends.sh — same guards, same exact
  replacements, same commit. It does NOT push or open the PR.

.USAGE
  Run inside your local omega_codex clone, on current main:
    .\apply_fsp_phase4_appends.ps1 [-BlockDir <path>]
  BlockDir defaults to the script's own directory; it must contain
  block_a_paper_addendum.md and block_b_ledger_rows.md.

.NOTES
  - File I/O uses raw .NET calls ([System.IO.File]) so appends are byte-level
    appends like `cat >>`, not PowerShell pipeline writes (which can change
    encoding/newlines). PowerShell 7 recommended.
  - The caveat replacements match the repo's LF text exactly. If your clone
    was checked out with core.autocrlf=true (CRLF in the working tree), the
    multi-line matches will fail and the script aborts safely instead of
    half-applying — re-checkout the five files with LF and re-run.
  - Any abort after the branch is created leaves the branch in place; delete
    it with `git checkout main; git branch -D arlo/fsp-phase4-appends` and
    re-run once the cause is fixed. Appends are guarded separately, so a
    re-run will refuse if they already went in.
#>
param(
    [string]$BlockDir = $PSScriptRoot
)

$ErrorActionPreference = 'Stop'

function Abort([string]$Message) {
    Write-Host "ABORT: $Message"
    exit 1
}

$Pkg       = 'atlas/ANA-320-FSP'
$Paper     = "$Pkg/paper.md"
$Ledger    = "$Pkg/paper_claim_ledger.md"
$Dossier   = "$Pkg/docs/fsp_centralization_dossier.md"
$ChangeLog = "$Pkg/paper_change_log.md"
$Readme    = "$Pkg/README.md"

foreach ($f in @($Paper, $Ledger, $Dossier, $ChangeLog, $Readme)) {
    if (-not (Test-Path -LiteralPath $f -PathType Leaf)) {
        Abort "$f not found - run this from the omega_codex clone root."
    }
}
foreach ($b in @('block_a_paper_addendum.md', 'block_b_ledger_rows.md')) {
    if (-not (Test-Path -LiteralPath (Join-Path $BlockDir $b) -PathType Leaf)) {
        Abort "$b not found in $BlockDir"
    }
}

# --- Guards -----------------------------------------------------------------
if (git status --porcelain -- $Pkg) {
    Abort "uncommitted changes under $Pkg - commit or stash them first."
}
if ((Select-String -LiteralPath $Ledger -SimpleMatch -Pattern 'FSP-MAGIC-GAP-422' -Quiet) -or
    (Select-String -LiteralPath $Paper  -SimpleMatch -Pattern 'Addendum (26 December 2026)' -Quiet)) {
    Abort 'appends already applied (FSP-MAGIC-GAP-422 / addendum heading present).'
}

git checkout -b arlo/fsp-phase4-appends
if ($LASTEXITCODE -ne 0) { Abort 'git checkout -b failed (branch may already exist).' }

# --- Pure appends -----------------------------------------------------------
# Ensure each target ends with a newline before appending, then append the
# block bytes verbatim.
foreach ($target in @($Paper, $Ledger)) {
    $bytes = [System.IO.File]::ReadAllBytes($target)
    if ($bytes.Length -gt 0 -and $bytes[$bytes.Length - 1] -ne 10) {
        [System.IO.File]::AppendAllText($target, "`n")
    }
}
[System.IO.File]::AppendAllText($Paper,
    [System.IO.File]::ReadAllText((Join-Path $BlockDir 'block_a_paper_addendum.md')))
[System.IO.File]::AppendAllText($Ledger,
    [System.IO.File]::ReadAllText((Join-Path $BlockDir 'block_b_ledger_rows.md')))

# --- Caveat removal (exact replacements, each must match exactly once) -----
function Replace-Once([string]$Path, [string]$Old, [string]$New) {
    $text  = [System.IO.File]::ReadAllText($Path)
    $count = $text.Split([string[]]@($Old), [System.StringSplitOptions]::None).Length - 1
    if ($count -ne 1) {
        Abort ("expected exactly 1 occurrence in {0}, found {1}: {2}" -f `
            $Path, $count, $Old.Substring(0, [Math]::Min(70, $Old.Length)))
    }
    [System.IO.File]::WriteAllText($Path, $text.Replace($Old, $New))
    Write-Host "ok: $Path"
}

Replace-Once $Dossier `
    '## 4. Phase 4 integration — applied and staged' `
    '## 4. Phase 4 integration — applied'

$oldStaged = @'
**Staged as exact append blocks (in the PR body), not yet applied to the
files:** the `paper.md` addendum (26 December 2026) — §A magic-gap ΔM (exact
[[4,2,2]] claim block with five-field header; JW table as supplied numerical
study; corrected fence P2-10; open targets), §B Kagome-centred frustration
scan (bounded numerical addendum, labels removed, P1-2 fence attached),
§C corrected code pointers and broken-reference register — and the
`paper_claim_ledger.md` rows `FSP-MAGIC-GAP-422`, `FSP-MAGIC-GAP-JW-STUDY`,
`FSP-FRUSTRATION-SCAN-STUDY`, `FSP-MAGIC-GAP-OPEN` (honest evidence classes,
explicit non-claims; numerical studies ledgered as numerical studies, never
as proof). Reason: `paper.md` (373 KB) and the ledger (52 KB) can only be
updated through the connector as full-content rewrites, which could not be
done at byte fidelity from this environment, and local processing of the
fresh clone was halted by an execution-risk flag. The append blocks are
purely additive (append at end of file) and are ready for one local
application pass.
'@

$newApplied = @'
**Applied in a follow-up local pass (26 December 2026):** the `paper.md`
addendum (26 December 2026) — §A magic-gap ΔM (exact [[4,2,2]] claim block
with five-field header; JW table as supplied numerical study; corrected
fence P2-10; open targets), §B Kagome-centred frustration scan (bounded
numerical addendum, labels removed, P1-2 fence attached), §C corrected code
pointers and broken-reference register — and the `paper_claim_ledger.md`
rows `FSP-MAGIC-GAP-422`, `FSP-MAGIC-GAP-JW-STUDY`,
`FSP-FRUSTRATION-SCAN-STUDY`, `FSP-MAGIC-GAP-OPEN` (honest evidence classes,
explicit non-claims; numerical studies ledgered as numerical studies, never
as proof) were appended at end of file, purely additively. They had been
staged as exact append blocks with the centralization PR because
`paper.md` (373 KB) and the ledger (52 KB) could only be updated through
the connector as full-content rewrites, which could not be done at byte
fidelity from that environment.
'@

Replace-Once $Dossier $oldStaged $newApplied

Replace-Once $ChangeLog `
    'delivered as exact append blocks with this pass''s pull request (application to those two files is staged, not yet applied — see `docs/fsp_centralization_dossier.md` §4)' `
    'delivered as exact append blocks with this pass''s pull request and applied to those two files in a follow-up local pass on 26 December 2026 (see `docs/fsp_centralization_dossier.md` §4)'

Replace-Once $Readme `
    'behind the 26 December 2026 addendum prepared for [paper.md](paper.md) (see the dossier, §4)' `
    'behind the 26 December 2026 addendum to [paper.md](paper.md) (see the dossier, §4)'

# --- Commit -----------------------------------------------------------------
git add $Paper $Ledger $Dossier $ChangeLog $Readme
git diff --cached --stat
$commitMessage = @'
ANA-320-FSP: apply Phase 4 append blocks (paper addendum + ledger rows)

Appends the 26 December 2026 addendum to paper.md (magic-gap ΔM, Kagome
frustration scan, corrected pointers) and the four ledger rows
(FSP-MAGIC-GAP-422, FSP-MAGIC-GAP-JW-STUDY, FSP-FRUSTRATION-SCAN-STUDY,
FSP-MAGIC-GAP-OPEN) staged with PR #1687, and removes the
'staged, not yet applied' caveats from the dossier, change log, and README.
Pure appends to paper.md and paper_claim_ledger.md; no deletions.
'@
git commit -m $commitMessage
if ($LASTEXITCODE -ne 0) { Abort 'git commit failed.' }

Write-Host ''
Write-Host 'Committed on branch arlo/fsp-phase4-appends. To publish:'
Write-Host '  git push -u origin arlo/fsp-phase4-appends'
Write-Host '  gh pr create --title "ANA-320-FSP: apply Phase 4 append blocks" --body "Applies the paper.md addendum and ledger rows staged in #1687. Pure appends; caveats updated."'
