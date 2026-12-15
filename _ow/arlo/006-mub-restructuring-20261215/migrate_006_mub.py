#!/usr/bin/env python3
"""006_mub larger restructuring migration. Dry-run by default.

Refuses: dirty tree, HEAD != --base-sha, missing source, target collision
with different blob, duplicate-target collisions (unless that exact old
path is listed in --approved-duplicates, one per line, Jeremy-approved).
Moves are `git mv` only; no content edits, no deletions except approved
duplicate paths (removed with `git rm`, listed in report).
"""
import argparse, json, os, subprocess, sys, collections

BASE = "atlas/papers/006_quantum_mechanics_and_gravity/006_mub/"

def target(rel):
    """Map path relative to 006_mub/ to new relative path. Pure function."""
    if rel in ("README.md", "attribution_and_licenses.md", ".gitattributes"):
        return rel
    root = {
        "paper.md": "paper/paper.md",
        "paper_claim_ledger.md": "paper/paper_claim_ledger.md",
        "paper_change_log.md": "paper/paper_change_log.md",
        "mub_derivations_dag.json": "paper/dag/mub_derivations_dag.json",
        "system_inventory.md": "provenance/system_inventory.md",
        "grok_research_prompt.md": "archive/prompts/grok_research_prompt.md",
    }
    if rel in root: return root[rel]
    # KEEP decision (Jeremy, 2026-12-15): the Cárdenes Wuttig–Tindall LICENSE
    # copy under classification evidence is kept (27 removals only), so it
    # gets its own classification-context home instead of colliding with
    # the retained evidence/ct/b2312/LICENSE.
    if rel == "documentation/mub6_classification/evidence/b2312/LICENSE":
        return "classification/evidence/b2312/LICENSE"
    rules = [
        ("_dag/", "paper/dag/"),
        ("code/", "implementation/code/"),
        ("lean4/", "implementation/lean4/"),
        ("kits/", "verification/kits/"),
        ("manuscript/", "manuscripts/"),
        ("documentation/literature/", "literature/"),
        ("documentation/mub6_classification/evidence/b2312/", "evidence/ct/b2312/"),
        ("documentation/mub6_classification/evidence/", "evidence/classification/"),
        ("documentation/mub6_classification/", "classification/"),
        ("documentation/research/", "notes/research/"),
        ("documentation/", "notes/"),
        ("inventory/", "provenance/inventory/"),
        ("quantitative-gap/", "research/quantitative-gap/"),
        ("mub6/artifacts/", "evidence/mub6/artifacts/"),
        ("mub6/scripts/", "implementation/mub6/scripts/"),
        ("mub6/tests/", "implementation/mub6/tests/"),
        ("mub6/code/", "implementation/mub6/code/"),
        ("mub6/zenodo/", "manuscripts/mub6/zenodo/"),
        ("mub6/", "manuscripts/mub6/"),
    ]
    for old, new in rules:
        if rel.startswith(old): return new + rel[len(old):]
    return rel  # archive/, evidence/, literature/ already canonical

def git(repo, *a, check=True):
    p = subprocess.run(["git", "-C", repo, *a], capture_output=True, text=True)
    if check and p.returncode: raise SystemExit(f"git {' '.join(a)} failed: {p.stderr.strip()}")
    return p.stdout.strip()

NAMES = ["Noah Erlwein","Jeremy H. Carroll","Mateo Cárdenes Wuttig","Joseph Tindall",
         "Manvir Jaswal","Markus Grassl","OpenAI"]
def name_gate(repo, prefix):
    hits = {n: 0 for n in NAMES}
    root = os.path.join(repo, prefix)
    for dp, dns, fns in os.walk(root):
        dns[:] = [d for d in dns if d != ".git"]
        for fn in fns:
            try: text = open(os.path.join(dp, fn), encoding="utf-8", errors="strict").read()
            except (UnicodeDecodeError, OSError): continue
            for n in NAMES: hits[n] += text.count(n)
    return hits

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", required=True)
    ap.add_argument("--base-sha", required=True)
    ap.add_argument("--inventory", required=True, help="inventory.json from pinned base")
    ap.add_argument("--execute", action="store_true", help="default is dry-run")
    ap.add_argument("--approved-duplicates", default=os.path.join(os.path.dirname(os.path.abspath(__file__)), "approved_duplicates.txt"),
                    help="approved duplicate removals (default: approved_duplicates.txt beside this script; first whitespace field per non-comment line)")
    ap.add_argument("--out-dir", default=".")
    ap.add_argument("--prefix", default=BASE, help="repo-relative prefix (override only for synthetic tests)")
    a = ap.parse_args()
    repo = os.path.abspath(a.repo)
    head = git(repo, "rev-parse", "HEAD")
    if head != a.base_sha:
        raise SystemExit(f"REFUSE wrong base: HEAD {head} != --base-sha {a.base_sha}; re-inventory at current main first")
    if git(repo, "status", "--porcelain"):
        raise SystemExit("REFUSE dirty tree")
    inv = [e for e in json.load(open(a.inventory)) if e["type"] == "file"]
    rows, seen_old = [], set()
    for e in inv:
        old = e["path"]
        if old in seen_old: raise SystemExit(f"REFUSE duplicate inventory row {old}")
        seen_old.add(old)
        rel = old[len(a.prefix):] if old.startswith(a.prefix) else old
        rows.append({"old": old, "new": a.prefix + target(rel), "sha": e["sha"], "size": e["size"]})
    by_new = collections.defaultdict(list)
    for r in rows: by_new[r["new"]].append(r)
    approved = set()
    if a.approved_duplicates and os.path.exists(a.approved_duplicates):
        approved = {l.split()[0] for l in open(a.approved_duplicates) if l.strip() and not l.lstrip().startswith("#")}
    collisions, removals = [], []
    for new, rs in by_new.items():
        if len(rs) > 1:
            keep = [r for r in rs if r["old"] not in approved]
            drop = [r for r in rs if r["old"] in approved]
            if len(keep) == 1 and len({r["sha"] for r in rs}) == 1:
                removals += drop
            else:
                collisions.append((new, [r["old"] for r in rs]))
    os.makedirs(a.out_dir, exist_ok=True)
    with open(os.path.join(a.out_dir, "PATH_MAP.tsv"), "w") as f:
        f.write("old_path\tnew_path\tblob_sha\tsize_bytes\tdisposition\n")
        for r in rows:
            d = "approved_duplicate_removal" if r in removals else ("retain" if r["old"] == r["new"] else "git_mv")
            f.write(f"{r['old']}\t{r['new']}\t{r['sha']}\t{r['size']}\t{d}\n")
    report = {"base_sha": a.base_sha, "files": len(rows),
              "moves": sum(r["old"] != r["new"] and r not in removals for r in rows),
              "retained": sum(r["old"] == r["new"] for r in rows),
              "approved_duplicate_removals": [r["old"] for r in removals],
              "unresolved_collisions": collisions, "executed": False,
              "accounted": sum(r["old"] != r["new"] and r not in removals for r in rows)
                           + sum(r["old"] == r["new"] for r in rows) + len(removals)}
    assert report["accounted"] == report["files"], "count gate: moves+retained+removals != inventory files"
    if collisions:
        json.dump(report, open(os.path.join(a.out_dir, "verification_report.json"), "w"), indent=1)
        raise SystemExit(f"REFUSE {len(collisions)} unresolved target collisions (see PATH_MAP.tsv); approve duplicates explicitly")
    # verify sources + blob identity before touching anything
    for r in rows:
        blob = git(repo, "rev-parse", f"HEAD:{r['old']}", check=False)
        if blob != r["sha"]:
            raise SystemExit(f"REFUSE blob mismatch {r['old']}: HEAD {blob} != inventory {r['sha']}")
    report["name_gate_before"] = name_gate(repo, a.prefix)
    if a.execute:
        for r in removals: git(repo, "rm", "-q", "--", r["old"])
        for r in rows:
            if r in removals or r["old"] == r["new"]: continue
            os.makedirs(os.path.dirname(os.path.join(repo, r["new"])), exist_ok=True)
            git(repo, "mv", "--", r["old"], r["new"])
        # post-verify staged blob identity
        for r in rows:
            if r in removals: continue
            blob = git(repo, "rev-parse", f":{r['new']}", check=False)
            if blob != r["sha"]: raise SystemExit(f"POST-VERIFY FAIL {r['new']}")
        report["name_gate_after"] = name_gate(repo, a.prefix)
        zero = [n for n, c in report["name_gate_after"].items() if c == 0]
        if zero: raise SystemExit(f"POST-VERIFY FAIL seven-name credit gate zero for {zero}")
        report["executed"] = True
    json.dump(report, open(os.path.join(a.out_dir, "verification_report.json"), "w"), indent=1)
    print(json.dumps(report, indent=1))

if __name__ == "__main__": main()
