#!/usr/bin/env bash
# Apply the FSP Phase 4 append blocks to atlas/ANA-320-FSP (PR #1687 follow-up).
#
# Usage (inside your local omega_codex clone, on current main):
#   bash apply_fsp_phase4_appends.sh [path-to-block-dir]
# Block dir defaults to the script's own directory; it must contain
# block_a_paper_addendum.md and block_b_ledger_rows.md.
#
# What it does:
#   1. Refuses to run on a dirty tree, a wrong repo, or if the appends
#      are already applied (idempotence guard).
#   2. Creates branch arlo/fsp-phase4-appends off current HEAD.
#   3. Appends Block A to atlas/ANA-320-FSP/paper.md and Block B to
#      atlas/ANA-320-FSP/paper_claim_ledger.md (pure appends, nothing else
#      in those two files changes).
#   4. Removes the "staged, not yet applied" caveats in
#      docs/fsp_centralization_dossier.md (section 4), paper_change_log.md
#      (26 Dec entry), and README.md (magic_gap pointer line), using exact
#      string replacements; aborts if any expected string is not found
#      exactly once.
#   5. Commits the five files. It does NOT push or open the PR; the
#      commands for that are printed at the end.
set -euo pipefail

BLOCK_DIR="${1:-$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)}"
PKG="atlas/ANA-320-FSP"
PAPER="$PKG/paper.md"
LEDGER="$PKG/paper_claim_ledger.md"
DOSSIER="$PKG/docs/fsp_centralization_dossier.md"
CHANGELOG="$PKG/paper_change_log.md"
README="$PKG/README.md"

for f in "$PAPER" "$LEDGER" "$DOSSIER" "$CHANGELOG" "$README"; do
  [ -f "$f" ] || { echo "ABORT: $f not found — run this from the omega_codex clone root."; exit 1; }
done
for b in block_a_paper_addendum.md block_b_ledger_rows.md; do
  [ -f "$BLOCK_DIR/$b" ] || { echo "ABORT: $b not found in $BLOCK_DIR"; exit 1; }
done

if [ -n "$(git status --porcelain -- "$PKG")" ]; then
  echo "ABORT: uncommitted changes under $PKG — commit or stash them first."
  exit 1
fi
if grep -q "FSP-MAGIC-GAP-422" "$LEDGER" || grep -q "Addendum (26 December 2026)" "$PAPER"; then
  echo "ABORT: appends already applied (FSP-MAGIC-GAP-422 / addendum heading present)."
  exit 1
fi

git checkout -b arlo/fsp-phase4-appends

# --- Pure appends -----------------------------------------------------------
# Ensure each target ends with a newline before appending.
[ -n "$(tail -c 1 "$PAPER")" ] && echo >> "$PAPER"
[ -n "$(tail -c 1 "$LEDGER")" ] && echo >> "$LEDGER"
cat "$BLOCK_DIR/block_a_paper_addendum.md" >> "$PAPER"
cat "$BLOCK_DIR/block_b_ledger_rows.md" >> "$LEDGER"

# --- Caveat removal (exact replacements, each must match exactly once) -----
python3 - "$DOSSIER" "$CHANGELOG" "$README" <<'PYEOF'
import sys

def replace_once(path, old, new):
    text = open(path).read()
    n = text.count(old)
    if n != 1:
        print(f"ABORT: expected exactly 1 occurrence in {path}, found {n}: {old[:70]!r}")
        sys.exit(1)
    open(path, "w").write(text.replace(old, new))
    print(f"ok: {path}")

dossier, changelog, readme = sys.argv[1], sys.argv[2], sys.argv[3]

replace_once(dossier,
    "## 4. Phase 4 integration — applied and staged",
    "## 4. Phase 4 integration — applied")

replace_once(dossier,
    """**Staged as exact append blocks (in the PR body), not yet applied to the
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
application pass.""",
    """**Applied in a follow-up local pass (26 December 2026):** the `paper.md`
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
fidelity from that environment.""")

replace_once(changelog,
    "delivered as exact append blocks with this pass's pull request (application to those two files is staged, not yet applied — see `docs/fsp_centralization_dossier.md` §4)",
    "delivered as exact append blocks with this pass's pull request and applied to those two files in a follow-up local pass on 26 December 2026 (see `docs/fsp_centralization_dossier.md` §4)")

replace_once(readme,
    "behind the 26 December 2026 addendum prepared for [paper.md](paper.md) (see the dossier, §4)",
    "behind the 26 December 2026 addendum to [paper.md](paper.md) (see the dossier, §4)")
PYEOF

# --- Commit -----------------------------------------------------------------
git add "$PAPER" "$LEDGER" "$DOSSIER" "$CHANGELOG" "$README"
git diff --cached --stat
git commit -m "ANA-320-FSP: apply Phase 4 append blocks (paper addendum + ledger rows)

Appends the 26 December 2026 addendum to paper.md (magic-gap ΔM, Kagome
frustration scan, corrected pointers) and the four ledger rows
(FSP-MAGIC-GAP-422, FSP-MAGIC-GAP-JW-STUDY, FSP-FRUSTRATION-SCAN-STUDY,
FSP-MAGIC-GAP-OPEN) staged with PR #1687, and removes the
'staged, not yet applied' caveats from the dossier, change log, and README.
Pure appends to paper.md and paper_claim_ledger.md; no deletions."

echo
echo "Committed on branch arlo/fsp-phase4-appends. To publish:"
echo "  git push -u origin arlo/fsp-phase4-appends"
echo "  gh pr create --title \"ANA-320-FSP: apply Phase 4 append blocks\" --body \"Applies the paper.md addendum and ledger rows staged in #1687. Pure appends; caveats updated.\""
