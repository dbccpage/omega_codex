#!/usr/bin/env python3
"""Extract verbatim credit lines from a 006_mub checkout. Read-only.
Emits TSV path/line/text for author/acknowledgement/credit/license lines
and a name-gate list. Asserts nothing: a human reconciles names against
attribution_and_licenses.md before PROVENANCE_AND_CREDITS.md is written."""
import argparse, os, re, sys
PAT = re.compile(r"(Erlwein|Carroll|Cárdenes|Tindall|Jaswal|Grassl|author|acknowledg|thank|credit|contribut|copyright|spdx|license|licence|orcid|zenodo|doi\.org|arxiv)", re.I)
NAMES = ["Noah Erlwein","Jeremy H. Carroll","Mateo Cárdenes Wuttig","Joseph Tindall",
         "Manvir Jaswal","Markus Grassl","OpenAI"]
ap = argparse.ArgumentParser(); ap.add_argument("root"); ap.add_argument("--out", default="provenance_lines.tsv")
a = ap.parse_args(); hits = {n: 0 for n in NAMES}; rows = []
for dp, dns, fns in os.walk(a.root):
    dns[:] = [d for d in dns if d != ".git"]
    for fn in sorted(fns):
        if not fn.lower().endswith((".md",".tex",".txt",".py",".rs",".lean",".bib",".yaml",".yml",".toml")) and "LICENSE" not in fn and "NOTICE" not in fn and "CITATION" not in fn: continue
        p = os.path.join(dp, fn)
        try: lines = open(p, encoding="utf-8", errors="strict").read().splitlines()
        except (UnicodeDecodeError, OSError): continue
        for i, l in enumerate(lines, 1):
            for n in NAMES:
                if n in l: hits[n] += 1
            if PAT.search(l): rows.append((os.path.relpath(p, a.root), i, l.strip()[:300]))
with open(a.out, "w") as f:
    f.write("path\tline\ttext\n")
    for r in rows: f.write("\t".join(map(str, r)) + "\n")
print(f"{len(rows)} credit-bearing lines -> {a.out}")
for n, c in hits.items(): print(f"name-gate {n}: {c} lines" + ("  <-- ZERO: STOP, credit lost or renamed" if c == 0 else ""))
sys.exit(1 if any(c == 0 for c in hits.values()) else 0)
