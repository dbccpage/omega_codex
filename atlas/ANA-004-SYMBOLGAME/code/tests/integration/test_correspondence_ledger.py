"""The ledger may only name theorems, functions and tests that exist."""
import json
import re
from pathlib import Path

CODE = Path(__file__).resolve().parents[2]
LEDGER = json.loads((CODE / "correspondence.json").read_text())
ROWS = [row for rows in LEDGER["topics"].values() for row in rows]
LEAN = "".join((CODE.parent / "lean" / f"{name}.lean").read_text()
               for name in ("DiscreteCochainRetractionAndInvolutions", "HostFixtures"))


def test_every_name_in_the_ledger_exists():
    tests = "".join(p.read_text() for p in (CODE / "tests").rglob("*.*") if p.suffix in (".rs", ".py"))
    rust = "".join(p.read_text() for p in (CODE / "src").rglob("*.rs"))
    for row in ROWS:
        for name in row.get("tests", []):
            assert re.search(rf"\b(fn|def) {name}\b", tests), name
        for name in row.get("rust", []):
            assert name == "Cargo.lock" or re.search(rf"\b{name.rsplit('::', 1)[-1]}\b", rust), name
        for name in row.get("lean", []):
            assert re.search(rf"\b(theorem|def|structure|inductive) {name.rsplit('.', 1)[-1]}\b", LEAN), name


def test_only_supported_theorems_are_called_verified():
    supported = {row["theorem"] for row in json.loads((CODE / "axiom_ledger.json").read_text())["supported"]}
    for row in ROWS:
        assert row["evidence"] in LEDGER["evidence_classes"]
        if row["evidence"] in ("LEAN_VERIFIED", "DIFFERENTIALLY_CHECKED"):
            assert row["lean"]
        for name in row.get("lean", []) if row["evidence"] == "LEAN_VERIFIED" else []:
            if re.search(rf"^theorem {name.rsplit('.', 1)[-1]}\b", LEAN, re.M):
                assert name in supported, name
        assert row["evidence"] not in ("DIFFERENTIALLY_CHECKED", "OPEN", "REFUTED") or row["unproved"], row["claim"]
    assert set(LEDGER["claims"].values()) <= set(LEDGER["topics"])
