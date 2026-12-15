# RUNBOOK — 006_mub larger restructuring (Jeremy's checkout)

Status: approved for execution 2026-12-15. Duplicate removals approved by Jeremy
(27 removals approved in `approved_duplicates.txt`; the Cárdenes Wuttig–Tindall
LICENSE copy is KEPT by Jeremy's decision — Step 2).
Minor calls settled by recommendation, reversible: empty
`code/python/d10/cerebras_v001.py` retained/flagged, `notes/` naming kept,
`research/quantitative-gap/` kept. Merge remains Jeremy's.

Credit name gate (must be non-zero before and after): Noah Erlwein,
Jeremy H. Carroll, Mateo Cárdenes Wuttig, Joseph Tindall, Manvir Jaswal,
Markus Grassl, OpenAI — plus the trailing-year and classical literature
registers in `attribution_and_licenses.md`, preserved byte-identical.

Expected counts at the pinned base `bc514db1` — **regenerate at the new base
in Phase 0; do not force these numbers**: 1,936 files accounted exactly once;
1,868 change location (of which 27 are approved duplicate removals, so the
script reports 1,841 pure `git mv` moves), 68 retained in place.
1,841 + 27 + 68 = 1,936.

## Step 0 — clone / branch (skip clone if you have a checkout)

```bash
git clone https://github.com/dbccpage/omega_codex.git
cd omega_codex
git fetch origin
git checkout main && git pull --ff-only
git checkout -b arlo/006-mub-restructure
MUB=atlas/papers/006_quantum_mechanics_and_gravity/006_mub
```

Copy the package files (`migrate_006_mub.py`, `extract_provenance.py`,
`approved_duplicates.txt`, plan, this runbook) somewhere outside the repo,
e.g. `~/006_mub_pkg/`, and set `PKG=~/006_mub_pkg`.

## Step 1 — Phase 0 re-pin + re-inventory (main moved bc514db1 -> 513f4a2b)

```bash
BASE=$(git rev-parse HEAD); echo "base $BASE"
git ls-tree -r -l HEAD -- $MUB > /tmp/mub_lstree.txt; wc -l /tmp/mub_lstree.txt
python3 - "$BASE" <<'PY'
import json, subprocess, sys
mub="atlas/papers/006_quantum_mechanics_and_gravity/006_mub"
inv=[]
for l in subprocess.check_output(["git","ls-tree","-r","-l","HEAD","--",mub],text=True).splitlines():
    meta,path=l.split("\t"); mode,typ,sha,size=meta.split()
    if typ=="blob": inv.append({"type":"file","path":path,"sha":sha,"size":int(size)})
json.dump(inv,open("/tmp/inventory_new.json","w")); print(len(inv),"files at",sys.argv[1])
PY
# Did 006_mub change between the planning base and now?
git diff --stat bc514db18c3e89eb996f310830e5a048451e6eeb $BASE -- $MUB
```

If that diff is non-empty: re-verify before proceeding — (a) each of the 27
removal/retained pairs in `approved_duplicates.txt` still byte-identical
(`git rev-parse HEAD:<path>` for both, SHAs equal), (b) credit files
unchanged (`attribution_and_licenses.md`, `README.md`, kits CITATION/NOTICE/
LICENSE, manuscript author blocks), (c) any new file gets a target by the
script's rules or the script refuses — never hand-wave a collision.
Also recheck open PRs/branches touching `006_mub` (parallel 006-wide update)
before branching further and again before pushing.

## Step 2 — the kept LICENSE copy (no action)

Jeremy decided 2026-12-15 to KEEP
`documentation/mub6_classification/evidence/b2312/LICENSE` (Cárdenes Wuttig–
Tindall MIT notice) — 27 removals only. The script maps it to its own
distinct target `classification/evidence/b2312/LICENSE`, so it does not
collide with the retained `evidence/ct/b2312/LICENSE`; the third copy
travels with the forced-rays manuscript. Do not add it to
`approved_duplicates.txt` on rerun; the KEEP decision is recorded there as
a comment.

## Step 3 — provenance freeze (commit 1, additive only)

```bash
python3 $PKG/extract_provenance.py $MUB --out /tmp/provenance_before.tsv   # name gate must pass 7/7
# Write PROVENANCE_AND_CREDITS.md at $MUB/ from the plan's verbatim table,
# and generate PATH_MAP.tsv via the dry-run in Step 4, copy it to $MUB/PATH_MAP.tsv
git add $MUB/PROVENANCE_AND_CREDITS.md $MUB/PATH_MAP.tsv
git commit -m "006_mub: provenance freeze (credits + path map, no moves)"
```

Note: after this commit HEAD != $BASE. Run the migration against the freeze
commit as its base (re-inventory including the 2 added root files, which the
script retains in place), or run Step 4 dry-run before committing and
`--execute` on the freeze commit with a regenerated inventory. Either way
`--base-sha` must equal `git rev-parse HEAD` and the tree must be clean.

## Step 4 — dry-run, then execute moves (commit 2, git mv only)

```bash
python3 $PKG/migrate_006_mub.py --repo . --base-sha $(git rev-parse HEAD) \
  --inventory /tmp/inventory_new.json --out-dir /tmp/mub_out
# Expect: accounted == files; unresolved_collisions == [];
# name_gate_before non-zero for all seven names.
python3 $PKG/migrate_006_mub.py --repo . --base-sha $(git rev-parse HEAD) \
  --inventory /tmp/inventory_new.json --out-dir /tmp/mub_out --execute
git status --porcelain | head; git diff --cached --name-status -M | sort | uniq -c | head
git commit -m "006_mub: restructure by git mv (approved duplicate removals only)"
```

`--approved-duplicates` defaults to `approved_duplicates.txt` beside the
script. Post-verify inside the script: staged blob == inventory blob for every
kept file, count reconciliation, seven-name gate after.

## Step 5 — reference repair (commit 3, listed edits only)

Update link targets only — never credit/acknowledgement text:
`documentation/literature/` -> `literature/`, `kits/` -> `verification/kits/`,
`lean4/` -> `implementation/lean4/`, `code/` -> `implementation/code/`,
`manuscript/` -> `manuscripts/`; `sources.yaml` maps; regenerate
`source-catalog.md` / `monograph_disposition.jsonl` path columns (don't
hand-edit; bijection checker must still recover all PIN entries); checksum
manifests for moved covered files (kits' internal manifests must pass
unmodified); inbound references: `git grep -n "006_mub/" -- ':!'$MUB` —
update verified hits, ledger the rest in the PR body.

```bash
git commit -am "006_mub: reference repair after restructure (link targets only)"
```

## Step 6 — verification gates

```bash
python3 $PKG/extract_provenance.py $MUB --out /tmp/provenance_after.tsv  # 7/7 non-zero
git ls-tree -r HEAD -- $MUB | wc -l        # old count - 27 removals + 2 provenance files (at bc514db1 numbers: 1911)
git lfs ls-files | wc -l                   # same as before the move
# checksum manifests whose covered files moved, e.g.:
(cd $MUB/evidence && sha256sum -c SHA256SUMS)
# build/replay scope, stated exactly in the PR (whatever is not run, say so):
(cd $MUB/implementation/code && cargo test)          # standalone Rust workspace
grep -rn "sorry" $MUB/implementation/lean4 --include='*.lean' | grep -v "sorry-free" || true
```

## Step 7 — push + PR

```bash
git push -u origin arlo/006-mub-restructure
gh pr create --base main --title "006_mub: larger restructuring, provenance preserved" \
  --body "Path map: $MUB/PATH_MAP.tsv. Duplicate removals: 27 approved 2026-12-15 (LICENSE copy kept) (list in PR). Edit ledger, gate receipts, fences: see plan/runbook."
```

PR body must carry: path-map summary, the 27-removal list (plus the recorded LICENSE keep decision), Phase 3 edit
ledger, gate receipts with exact scope, and what was not run. Read back PR
number/head/base/file count/mergeable state. Merge is Jeremy's.

## Rollback

Not merged: delete the branch — nothing else happened. Merged: `git revert`
the move commit (renames revert cleanly); `PATH_MAP.tsv` is the inverse map.
No history rewrite, no force-push, no LFS object changes.
