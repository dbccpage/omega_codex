"""Replay the Phase 2 and 3 audit or emit a joined view of the immutable claim ledger."""

import argparse
import csv
import hashlib
import json
import re
import subprocess
import sys
from collections import Counter, defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
PIN = "e3109821f4c8677d70ab97c4e1fd2b0216e53591"
# The pinned commits predate the move to atlas/000-ANOMALON.
OLD = "experiments/.0_project_anomalon_codename_woland/foundations"
LEAN = HERE.parent.parent / "lean4"
# The modules that were Recovery/*.lean, counted by the phase 2 and 3 receipts.
PHASE_MODULES = """Bell Budgets Controls Descent Diagonal Distances Distinction Energy Implementation Interfaces Invention LinearContext Minimal Quadratization Repair Sparse Stabilization Support Width""".split()
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def table(name):
    with (HERE / name).open(encoding="utf8", newline="") as stream:
        for i, row in enumerate(csv.DictReader(stream, delimiter="\t"), 2):
            require(None not in row and all(row.values()), f"{name}:{i}: malformed row")
            yield row


def run(*args, stdin=None):
    p = subprocess.run(args, cwd=LEAN, input=stdin, stdout=subprocess.PIPE)
    if p.returncode:
        sys.stderr.buffer.write(p.stdout)
        p.check_returncode()
    return p.stdout


def sources(rows, claims):
    # The inventory used wc -l, which counts LF bytes. Include unterminated lines.
    lengths = {}
    for item in table("SOURCE_INVENTORY.tsv"):
        path = item["path"]
        require(path not in lengths, f"repeated inventory path {path}")
        raw = run("git", "show", f"{PIN}:{OLD}/{path}")
        require(hashlib.sha256(raw).hexdigest() == item["sha256"], f"changed source {path}")
        lf = raw.count(b"\n")
        require((len(raw), lf) == (int(item["bytes"]), int(item["lines"])), path)
        lengths[path] = lf + int(bool(raw) and not raw.endswith(b"\n"))
    require(len(lengths) == 25, "incomplete inventory")
    covered = defaultdict(set)
    linked = set()
    for row in rows:
        if row["type"] == "unkeyed-result":
            continue
        path = row["source"]
        if row["type"] == "claim":
            a, b = row["lines"]
        else:
            require(row["type"] == "section", row["type"])
            a, b = row["start"], row["end"]
            linked.update(row["keys"])
            covered[path].update(range(a, b + 1))
        require(1 <= a <= b <= lengths[path], f"bad span {path}:{a}-{b}")
    require(linked == claims.keys(), "unresolved section references")
    # The final sentence restates the open problem just above it.
    last = claims["C14-117"]
    require(last["source"] == "alephir_discussion.md" and last["lines"] == [14818, 14843],
            "review the end-of-file supplement")
    covered[last["source"]].add(14844)
    last["phase2_lines"] = [14818, 14844]
    for path, n in lengths.items():
        require(len(covered[path]) == n, f"incomplete coverage: {path}")
    print(f"{len(lengths)} pinned sources, {sum(lengths.values())} physical lines", file=sys.stderr)


def join_reviews(claims):
    reviews = {}
    for row in table("ADJUDICATION.tsv"):
        key = row["claim"]
        require(key not in reviews, f"duplicate review {key}")
        require(row["decision"] in {"keep", "qualify", "strengthen", "replace"}, key)
        targets = row["review"].split(",")
        require(targets == claims[key]["corrected_by"] and all(k in claims for k in targets),
                f"incorrect review links for {key}")
        reviews[key] = row
        claims[key]["phase2_review"] = row
    flags = {k for k, v in claims.items() if v.get("flag") == "has-later-correction"}
    require(len(flags) == 41 and flags == reviews.keys(), "review coverage mismatch")

    groups = set()
    for row in table("CONCORDANCE.tsv"):
        ids = [row["representative"], *row["also"].split(",")]
        require(len(ids) >= 2, f"empty concordance group {ids}")
        for key in ids:
            require(key not in groups, f"overlapping concordance groups at {key}")
            groups.add(key)
            claims[key]["shared_result"] = row
    # Equal extracted strings can occur in different namespaces. Do not merge proofs.
    same = defaultdict(list)
    for key, claim in claims.items():
        same[claim["statement"]].append(key)
    repeats = [keys for keys in same.values() if len(keys) > 1]
    for keys in repeats:
        for key in keys:
            claims[key]["same_text"] = keys
    print(f"{len(reviews)} reviews, {len(groups)} concordance members, "
          f"{len(repeats)} repeated text groups", file=sys.stderr)

    names = set()
    scopes = Counter()
    tables = [(n, r) for n in (2, 3) for r in table(f"PHASE{n}_EVIDENCE.tsv")]
    for phase, row in tables:
        key = row["claim"]
        require(not any(f"phase{n}_evidence" in claims[key] for n in (2, 3)), f"duplicate evidence {key}")
        require(row["scope"] in {"proof", "partial", "countermodel"}, key)
        scopes[phase, row["scope"]] += 1
        claims[key][f"phase{phase}_evidence"] = row
        names.update("Recovered." + n for n in row["declarations"].split())
    require(scopes == {(2, "proof"): 20, (2, "partial"): 5, (2, "countermodel"): 7,
                       (3, "proof"): 73, (3, "partial"): 25}, "evidence coverage mismatch")
    active = {"RETAIN", "RETAIN_HYP", "REPAIR", "GENERALIZE"}
    missing = [r for r in claims.values() if not r["checked"] and "phase2_evidence" not in r]
    backlog = sum(r["disposition"] in active for r in missing)
    linked = len(claims) - len(missing)
    require((linked, backlog) == (67, 1506), "reconcile claim counts with the Phase 2 receipt")
    triage(claims, {r["key"] for r in missing if r["disposition"] in active}, names)
    found = sum("phase3_evidence" in r for r in claims.values())
    print(f"{linked + found} claims with evidence, {backlog - found} active claims without links",
          file=sys.stderr)
    print(f"Evidence by scope {dict(scopes)}", file=sys.stderr)
    return names


def triage(claims, backlog, names):
    targets = set(re.findall(r"^\| \*\*(P\d\d) ", (HERE / "PHASE3.md").read_text(encoding="utf8"), re.M))
    used, seen, counts = set(), set(), Counter()
    for row in table("TRIAGE.tsv"):
        key = row["claim"]
        require(key in backlog and key not in seen, f"unexpected triage row {key}")
        seen.add(key)
        counts[row["decision"]] += 1
        require((row["decision"] == "covered") == ("phase3_evidence" in claims[key]), key)
        if row["decision"] == "prove":
            used.add(row["pointer"])
        elif "." in row["pointer"]:
            names.update("Recovered." + n for n in row["pointer"].split())
        claims[key]["triage"] = row
    require(seen == backlog and used == targets and len(targets) == 35, "triage coverage mismatch")
    print(f"Triage {dict(counts)}", file=sys.stderr)


def audit_lean(names, statements):
    version = (LEAN / "lean-toolchain").read_text().strip().split(":v")[-1]
    require(f"version {version}," in run("lean", "--version").decode(), "wrong Lean version")
    build = run("lake", "build", "Recovery").decode()
    require("warning:" not in build, "inspect warnings from lake build Recovery")
    new = set()
    for path in (LEAN / f"{module}.lean" for module in PHASE_MODULES):
        source = path.read_text(encoding="utf8")
        ns = re.search(r"^namespace (\S+)", source, re.M)[1]
        for name in re.findall(r"^theorem ([\w.]+)", source, re.M):
            new.add(ns + "." + name)
    require(len(new) == 133, "reconcile theorem count with the phase receipts")
    for name in ("CheckDuplicates.lean", "CheckClaims.lean"):
        out = run("lake", "env", "lean", name).decode()
        require("sorryAx" not in out and "warning:" not in out, f"inspect {name}")
    # Include the nine original files' own audits, including their private helpers.
    query = "import Recovery\n" + "".join(
        f"#check {n}\n#print axioms {n}\n" for n in sorted(new | names)
    )
    out = run("lake", "env", "lean", "--stdin", stdin=query.encode()).decode()
    pattern = r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])"
    audit = dict(re.findall(pattern, out))
    require(audit.keys() == (new | names), "missing theorem or audit output")
    old = dict(re.findall(pattern, build))
    require(len(old) == 113, "missing round-one axiom output")
    used = {a.strip() for deps in [*old.values(), *audit.values()]
            for a in deps.split(",") if a.strip()}
    require(used <= ALLOWED_AXIOMS, f"unexpected dependencies {used - ALLOWED_AXIOMS}")
    print(f"{len(old)} original and {len(new)} new theorems, axioms {sorted(used)}", file=sys.stderr)
    if statements:
        print(out, end="")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--ledger", action="store_true", help="write enriched claims as JSONL")
    mode.add_argument("--statements", action="store_true", help="print Lean signatures and axioms")
    args = parser.parse_args()
    rows = [json.loads(line) for line in (HERE / "RECOVERY_LEDGER.jsonl").read_bytes().splitlines()]
    items = [r for r in rows if r["type"] == "claim"]
    claims = {r["key"]: r for r in items}
    require(len(claims) == len(items) == 2170, "missing or repeated claim ID")
    for filename in ("RECOVERY_LEDGER.jsonl", "SOURCE_INVENTORY.tsv"):
        require((HERE / filename).read_bytes() == run("git", "show", f"c98b6c54f0:{OLD}/recovered_mathematics/{filename}"),
                f"round-one evidence changed: {filename}")
    sources(rows, claims)
    names = join_reviews(claims)
    audit_lean(names, args.statements)
    if args.ledger:
        for claim in items:
            print(json.dumps(claim, ensure_ascii=False))


if __name__ == "__main__":
    main()
