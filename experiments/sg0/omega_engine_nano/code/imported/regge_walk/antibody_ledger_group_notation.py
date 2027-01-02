"""Antibody ABX-LEDGER-GROUP-NOTATION-001 checker (scan only; AuthorityEffect: None).

Flags compressed ledger lines whose group tokens `Z<digit>` are ambiguous between
Z/n (cyclic) and Z^n (free rank n) when the same round's claims use Z/n or Z^n.
String-level check only; it does not verify any mathematics and does not edit records.
Scope: regge_walk record.json files. Evidence: one observed case (RW-006, Z^3 -> Z3).
"""
import json
import re
import sys
from pathlib import Path

ROUNDS = Path(__file__).resolve().parents[4] / "regge_walk" / "rounds"
BARE = re.compile(r"(?<![A-Za-z^])Z(\d+)(?!\d)")


def check(rec: dict):
    line = rec.get("ledger_line", "")
    claims = " ".join(str(c.get("text", "")) for c in rec.get("claims", []))
    hits = []
    for m in BARE.finditer(line):
        n = m.group(1)
        in_claims = []
        if re.search(rf"Z\s*/\s*{n}(?!\d)", claims):
            in_claims.append(f"Z/{n}")
        if re.search(rf"Z\s*\^\s*\{{?{n}\}}?(?!\d)", claims):
            in_claims.append(f"Z^{n}")
        if in_claims:
            hits.append({"ledger_token": m.group(0), "claims_use": in_claims,
                         "claims_disagree_on_form": len(in_claims) > 1})
    return hits


def main() -> int:
    bad = 0
    for p in sorted(ROUNDS.glob("RW-*/record.json")):
        rec = json.loads(p.read_text(encoding="utf-8"))
        hits = check(rec)
        if hits:
            bad += 1
            print(p.parent.name, json.dumps(hits))
    print(f"flagged rounds: {bad}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
