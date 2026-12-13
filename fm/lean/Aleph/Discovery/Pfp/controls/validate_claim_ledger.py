#!/usr/bin/env python3
"""Validator for CLAIM_LEDGER.tsv (piece 1.1 schema).

Canonical claim identity scheme: `<unit>:<source_claim_id>#<k>`
where unit is the source unit (pfpNNN / nonNNN / operads) and k is
the 1-based occurrence ordinal of that source_claim_id within the
unit, in ledger row order.  source_claim_id is preserved verbatim
from the source and is NOT unique; canonical_claim_id must be.

Checks: exact header, canonical ID uniqueness, source_path /
source_locator / statement presence, relationship and
formalization vocabularies, kernel-checked/owned rows carry a Lean
declaration, module, and receipt pointer.

Usage: validate_claim_ledger.py [path]   (default: ../CLAIM_LEDGER.tsv)
       validate_claim_ledger.py --self-test
Self-test feeds a deliberately duplicated-ID fixture and a
missing-locator fixture; both must FAIL (positive detection).
"""
import csv
import io
import os
import sys
import collections

HEADER = ["canonical_claim_id", "source_claim_id", "source_path",
          "source_locator", "source_commit", "statement", "relationship",
          "source_verification_status", "owner_candidate", "value_status",
          "inventory_depth", "formalization_status",
          "formalization_relationship", "lean_declaration", "lean_module",
          "verification_receipt", "notes"]
RELATIONSHIPS = {"EXACT", "SPECIALIZATION", "GENERALIZATION", "CONDITIONAL",
                 "COUNTEREXAMPLE", "EXTERNAL", "OPEN", "NOT_PORTED"}
FSTAT = {"none", "kernel-checked", "owned-external"}
FREL = {"EXACT", "SPECIALIZATION", "PARTIAL", "NONE"}


def validate(text):
    errors = []
    rows = list(csv.reader(io.StringIO(text), delimiter="\t"))
    if not rows or rows[0] != HEADER:
        return [f"header mismatch: {rows[0] if rows else 'empty file'}"]
    body = [dict(zip(HEADER, r)) for r in rows[1:] if r]
    for i, r in enumerate(body, 2):
        if len(r) != len(HEADER):
            errors.append(f"row {i}: {len(r)} fields, expected {len(HEADER)}")
    ids = collections.Counter(r["canonical_claim_id"] for r in body)
    for cid, n in ids.items():
        if n > 1:
            errors.append(f"duplicate canonical_claim_id {cid!r} x{n}")
        if not cid.strip():
            errors.append("empty canonical_claim_id")
    for i, r in enumerate(body, 2):
        for field in ("source_claim_id", "source_path", "source_locator",
                      "source_commit", "statement"):
            if not r[field].strip():
                errors.append(f"row {i} ({r['canonical_claim_id']}): empty {field}")
        if r["relationship"] not in RELATIONSHIPS:
            errors.append(f"row {i}: relationship {r['relationship']!r} not in vocabulary")
        if r["formalization_status"] not in FSTAT:
            errors.append(f"row {i}: formalization_status {r['formalization_status']!r} not in vocabulary")
        if r["formalization_relationship"] not in FREL:
            errors.append(f"row {i}: formalization_relationship {r['formalization_relationship']!r} not in vocabulary")
        if r["formalization_status"] != "none":
            for field in ("lean_declaration", "lean_module", "verification_receipt"):
                if not r[field].strip() or r[field].strip() == "none":
                    errors.append(f"row {i} ({r['canonical_claim_id']}): "
                                  f"formalized row missing {field}")
            if r["formalization_relationship"] == "NONE":
                errors.append(f"row {i}: formalized row with relationship NONE")
    return errors


def row(**kw):
    base = {h: "x" for h in HEADER}
    base.update(canonical_claim_id="pfp000:C1#1", source_claim_id="C1",
                source_path="atlas/x/paper_claim_ledger.md",
                source_locator="line:1", statement="A claim.",
                relationship="CONDITIONAL", formalization_status="none",
                formalization_relationship="NONE", lean_declaration="",
                lean_module="", verification_receipt="none")
    base.update(kw)
    return "\t".join(base[h] for h in HEADER)


def self_test():
    head = "\t".join(HEADER)
    dup = head + "\n" + row() + "\n" + row() + "\n"
    errs = validate(dup)
    assert any("duplicate canonical_claim_id" in e for e in errs), errs
    print(f"self-test duplicate fixture correctly rejected: {errs}")
    noloc = head + "\n" + row(source_locator="") + "\n"
    errs = validate(noloc)
    assert any("empty source_locator" in e for e in errs), errs
    print(f"self-test missing-locator fixture correctly rejected: {errs}")
    old = "claim_id\tsource_path\tstatement\nC1\tx\tA claim.\n"
    errs = validate(old)
    assert any("header mismatch" in e for e in errs), errs
    print(f"self-test old-schema fixture correctly rejected: {errs}")
    ok = head + "\n" + row() + "\n" + row(canonical_claim_id="pfp000:C1#2") + "\n"
    assert validate(ok) == [], validate(ok)
    print("self-test valid fixture accepted")
    print("SELF-TEST PASS")


if __name__ == "__main__":
    if len(sys.argv) > 1 and sys.argv[1] == "--self-test":
        self_test()
        sys.exit(0)
    path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(
        os.path.dirname(os.path.abspath(__file__)), "..", "CLAIM_LEDGER.tsv")
    text = open(path).read()
    errors = validate(text)
    n = len(text.strip().splitlines()) - 1
    if errors:
        print(f"FAIL {path}: {len(errors)} errors over {n} rows")
        for e in errors[:30]:
            print(" ", e)
        sys.exit(1)
    print(f"PASS {path}: {n} rows, canonical IDs unique, schema valid")
