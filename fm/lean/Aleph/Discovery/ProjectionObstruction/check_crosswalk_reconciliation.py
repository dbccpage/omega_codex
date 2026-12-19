#!/usr/bin/env python3
"""Reconcile the Projection Obstruction crosswalk against its ledger snippets.

Checks (fail-closed, exit 1 on any failure):
  1. Row partition: 1175 = 217 atlas paper claims + 807 current-Discovery
     declarations + 151 extra (113 predecessor/module-registration rows
     + 38 owner/new-theorem rows), pairwise disjoint and exhaustive.
  2. PROMOTED = 26, each naming a declaration present in the staged
     canonical module file (C09 included).
  3. No verified-owner claim (PROMOTED / EXISTING_OWNER / DISCHARGED) on a
     destination marked unfetched / 429 / predecessor in the canonical
     module or declaration fields.
  4. Ledger snippets agree with the TSV on verified_status and disposition
     for every atlas row and every owner/new-theorem row they tabulate,
     and no snippet verified_ref cell claims an unfetched destination
     under a verified-owner disposition.

Usage: check_crosswalk_reconciliation.py [repo_root]
repo_root defaults to the repository root inferred from this file's path
(fm/lean/Aleph/Discovery/ProjectionObstruction/<this file>).
"""
import csv
import pathlib
import re
import sys
from collections import Counter

UNFETCHED = re.compile(r"unfetched|429|predecessor", re.I)
VERIFIED_OWNER = {"PROMOTED", "EXISTING_OWNER", "DISCHARGED"}


def fail(msg, failures):
    failures.append(msg)
    print(f"FAIL: {msg}")


def split_row(line):
    # Split a markdown table row on unescaped pipes.
    cells, cur, i = [], "", 0
    body = line.strip()
    if body.startswith("|"):
        body = body[1:]
    if body.endswith("|") and not body.endswith("\\|"):
        body = body[:-1]
    while i < len(body):
        if body[i] == "\\" and i + 1 < len(body) and body[i + 1] == "|":
            cur += "\\|"
            i += 2
        elif body[i] == "|":
            cells.append(cur.strip())
            cur = ""
            i += 1
        else:
            cur += body[i]
            i += 1
    cells.append(cur.strip())
    return cells


def main():
    if len(sys.argv) > 1:
        root = pathlib.Path(sys.argv[1])
    else:
        root = pathlib.Path(__file__).resolve().parents[5]
    tsv = root / "fm/lean/Aleph/Discovery/projection_obstruction_crosswalk.tsv"
    rows = list(csv.DictReader(tsv.open(newline="", encoding="utf-8"), delimiter="\t"))
    failures = []

    atlas = [r for r in rows if r["source_path"].startswith("atlas/")]
    discovery = [r for r in rows
                 if r["original_status"] == "Discovery declaration at 3deaf5d7"]
    seen = {id(r) for r in atlas} | {id(r) for r in discovery}
    extra = [r for r in rows if id(r) not in seen]
    pred = [r for r in extra if r["source_paper"] == "Discovery"]
    owner = [r for r in extra if r["source_paper"] != "Discovery"]
    print(f"rows={len(rows)} atlas={len(atlas)} discovery={len(discovery)} "
          f"extra={len(extra)} predecessor={len(pred)} owner/new={len(owner)}")
    if (len(rows), len(atlas), len(discovery), len(extra), len(pred), len(owner)) \
            != (1175, 217, 807, 151, 113, 38):
        fail("partition counts differ from 1175=217+807+151 (113+38)", failures)
    if len(atlas) + len(discovery) + len(extra) != len(rows):
        fail("partition is not disjoint/exhaustive", failures)

    promoted = [r for r in rows if r["disposition"] == "PROMOTED"]
    print(f"PROMOTED={len(promoted)} "
          f"by source_paper={dict(Counter(r['source_paper'] for r in promoted))}")
    if len(promoted) != 26:
        fail(f"PROMOTED={len(promoted)}, expected 26", failures)
    if not any(r["claim_id"] == "C09" for r in promoted):
        fail("110 C09 is not among PROMOTED rows", failures)
    for r in promoted:
        mod = r["canonical_module"]
        m = re.search(r"(0\.\d+(?:\.\d+)*\.[A-Za-z]+)\.lean", mod) or \
            re.search(r"«(0\.\d+(?:\.\d+)*\.[A-Za-z]+)»", mod)
        if not m:
            fail(f"PROMOTED {r['claim_id']}: unparseable module {mod!r}", failures)
            continue
        path = root / "fm/lean/Aleph" / (m.group(1) + ".lean")
        if not path.exists():
            fail(f"PROMOTED {r['claim_id']}: module file absent: {path}", failures)
            continue
        text = path.read_text(encoding="utf-8", errors="ignore")
        for decl in r["canonical_declaration"].split(";"):
            name = decl.strip().split(".")[-1].strip()
            if name and not re.search(
                    r"(?:theorem|def|lemma)\s+" + re.escape(name) + r"\b", text):
                fail(f"PROMOTED {r['claim_id']}: decl {name} not in {path.name}",
                     failures)

    dest_unfetched = [r for r in rows if UNFETCHED.search(
        r["canonical_module"] + " " + r["canonical_declaration"])]
    bad = [r for r in dest_unfetched if r["disposition"] in VERIFIED_OWNER]
    print(f"destination-unfetched={len(dest_unfetched)} "
          f"verified-owner-on-unfetched={len(bad)}")
    if bad:
        fail(f"verified-owner claims on unfetched destinations: "
             f"{[r['claim_id'] for r in bad]}", failures)

    by_key = {}
    for r in atlas:
        fam = r["source_path"].split("/")[3][:3]
        by_key[(fam, r["claim_id"])] = r
    for r in owner:
        by_key[("owner", r["claim_id"])] = r
    snip_dir = root / "atlas/papers/003_projection_obstruction"
    checked = 0
    for p in sorted(snip_dir.glob("*/paper_claim_ledger.canonical_refs.md")):
        fam = p.parent.name[:3]
        for line in p.read_text(encoding="utf-8").splitlines():
            if not line.startswith("| "):
                continue
            cells = split_row(line)
            if len(cells) == 9 and cells[0] != "claim_id":
                key, verified, disp, vref = (fam, cells[0]), cells[2], cells[3], cells[5]
            elif len(cells) == 7 and cells[0] != "row_id":
                key, verified, disp, vref = ("owner", cells[0]), cells[2], cells[3], cells[5]
            else:
                continue
            r = by_key.get(key)
            if r is None:
                fail(f"{p.parent.name}: snippet row {cells[0]} has no TSV row",
                     failures)
                continue
            checked += 1
            if verified != r["verified_status"] or disp != r["disposition"]:
                fail(f"{fam} {cells[0]}: snippet {verified}/{disp} != "
                     f"TSV {r['verified_status']}/{r['disposition']}", failures)
            if vref and disp in VERIFIED_OWNER and UNFETCHED.search(vref):
                fail(f"{fam} {cells[0]}: verified_ref claims unfetched "
                     f"destination under {disp}", failures)
    print(f"snippet rows checked={checked}")
    if checked != 255:  # 217 atlas + 38 owner/new-theorem rows
        fail(f"snippet rows checked={checked}, expected 255", failures)

    if failures:
        print(f"{len(failures)} failure(s)")
        return 1
    print("OK: crosswalk reconciliation holds")
    return 0


if __name__ == "__main__":
    sys.exit(main())
