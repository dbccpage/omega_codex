#!/usr/bin/env python3
"""Validator for CLAIM_LEDGER.tsv (piece 1.1 schema).

Canonical claim identity scheme: `<unit>:<source_claim_id>#<k>`
where unit is the source unit (pfpNNN / nonNNN / operads) and k is
the 1-based occurrence ordinal of that source_claim_id within the
unit, in ledger row order.  source_claim_id is preserved verbatim
from the source and is NOT unique; canonical_claim_id must be.

Checks: exact header, raw row field count BEFORE dictionary
construction (excess/missing columns are controlled errors,
never truncated or KeyError), canonical ID uniqueness and
construction (`<unit>:<source_claim_id>#<k>`, k the 1-based
occurrence ordinal of that source_claim_id within the unit in
ledger row order), source_path / source_locator / statement
presence, relationship and formalization vocabularies, and
formalization field consistency (kernel-checked/owned rows
carry declaration, module, receipt, and non-NONE relationship;
none rows carry NONE relationship, empty declaration/module,
receipt "none" -- the convention in the ledger data).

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
    body = []
    for i, fields in enumerate(rows[1:], 2):
        if not fields:
            continue
        if len(fields) != len(HEADER):
            errors.append(
                f"row {i}: {len(fields)} fields, "
                f"expected {len(HEADER)}")
            continue
        body.append(dict(zip(HEADER, fields)))
    ids = collections.Counter(r["canonical_claim_id"] for r in body)
    for cid, n in ids.items():
        if n > 1:
            errors.append(f"duplicate canonical_claim_id {cid!r} x{n}")
        if not cid.strip():
            errors.append("empty canonical_claim_id")
    # Canonical ID construction: unit:source_claim_id#k with k
    # the occurrence ordinal within (unit, source_claim_id).
    seen = collections.Counter()
    for i, r in enumerate(body, 2):
        cid = r["canonical_claim_id"]
        unit = cid.split(":", 1)[0] if ":" in cid else ""
        seen[(unit, r["source_claim_id"])] += 1
        expected = f"{unit}:{r['source_claim_id']}#{seen[(unit, r['source_claim_id'])]}"
        if cid != expected:
            errors.append(
                f"row {i}: canonical_claim_id {cid!r} != "
                f"constructed {expected!r}")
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
        else:
            if r["formalization_relationship"] != "NONE":
                errors.append(f"row {i}: unformalized row with relationship "
                              f"{r['formalization_relationship']!r}")
            for field in ("lean_declaration", "lean_module"):
                if r[field].strip():
                    errors.append(f"row {i} ({r['canonical_claim_id']}): "
                                  f"unformalized row carries {field}")
            if r["verification_receipt"].strip() != "none":
                errors.append(f"row {i} ({r['canonical_claim_id']}): "
                              f"unformalized row receipt "
                              f"{r['verification_receipt']!r} != 'none'")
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
    excess = head + "\n" + row() + "\textra\n"
    errs = validate(excess)
    assert any("18 fields, expected 17" in e for e in errs), errs
    print(f"self-test excess-column fixture correctly rejected: {errs}")
    missing = head + "\n" + "\t".join(row().split("\t")[:-1]) + "\n"
    errs = validate(missing)
    assert any("16 fields, expected 17" in e for e in errs), errs
    print(f"self-test missing-column fixture correctly rejected: {errs}")
    badord = head + "\n" + row(canonical_claim_id="pfp000:C1#7") + "\n"
    errs = validate(badord)
    assert any("constructed" in e for e in errs), errs
    print(f"self-test incorrect-ordinal fixture correctly rejected: {errs}")
    badform = head + "\n" + row(formalization_status="kernel-checked",
                                formalization_relationship="PARTIAL") + "\n"
    errs = validate(badform)
    assert any("formalized row missing" in e for e in errs), errs
    print(f"self-test inconsistent-formalization fixture correctly rejected: {errs}")
    badnone = head + "\n" + row(lean_declaration="some_decl") + "\n"
    errs = validate(badnone)
    assert any("unformalized row carries" in e for e in errs), errs
    print(f"self-test unformalized-with-declaration fixture correctly rejected: {errs}")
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
