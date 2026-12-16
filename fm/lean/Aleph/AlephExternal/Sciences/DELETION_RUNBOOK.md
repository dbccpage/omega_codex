# Deletion runbook — `fm/lean/Sciences` (Jeremy / local checkout)

Connector cannot delete. After the staged AlephExternal files and lakefile
patch land and bare-name importer search is re-run clean (429 fence):

```bash
cd omega_codex && git fetch origin
git switch -c eliminate/sciences origin/main
test -z "$(git status --porcelain)" || { echo "STOP: dirty tree"; exit 1; }
git ls-files fm/lean/Sciences | wc -l   # expect 168 at pin abc966fa
grep -rn "fm/lean/Sciences" --include="*.lean" --include="*.toml" fm/lean/Aleph fm/lean/lakefile.toml | grep -v AlephExternal/Sciences || true
git rm -r fm/lean/Sciences
git ls-files fm/lean/Sciences | wc -l   # expect 0
git commit -m "Eliminate fm/lean/Sciences: 58 shims deleted, residue in AlephExternal (no shims)"
git push -u origin eliminate/sciences
```

This supersedes the separate shim-elimination work for the Sciences tree.
Merge is Jeremy's. AuthorityEffect: None.
