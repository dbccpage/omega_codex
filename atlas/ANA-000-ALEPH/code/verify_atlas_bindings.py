"""Deterministic cross-artifact binding verifier for Omega Codex Cosmos Atlas.

Checks bidirectional 1-to-1 integrity across:
1. Canonical claims (`GCA-C1-01..06` .. `GCA-C8-01..06`) in `paper.md` and `claim_ledger.md`.
2. Public Lean 4 theorems across `Ch01`–`Ch08` (`251` total), zero `sorry`/custom `axiom`s/`opaque`s,
   and exact ordered parity with `#print axioms` in `Audit_AllAxioms.lean`.
3. Bidirectional theorem coverage between `Ch01`–`Ch08` and `claim_ledger.md` / `paper.md`.
4. `test_chunk*.py` `unittest` method coverage (`16` tests) referenced in `claim_ledger.md`.
5. Mandatory anti-inflation / open-register preservation tokens in `docs/refuted_and_open_register.md`.
"""

from __future__ import annotations

import pathlib
import re
import sys

CHAPTER_MODULES: tuple[tuple[str, str, str], ...] = (
    ("Ch01", "Ch01_GroundAndDiff", "GenesisAtlas.Ch01"),
    ("Ch02", "Ch02_FibersAndU1", "GenesisAtlas.Ch02"),
    ("Ch03", "Ch03_SnMssnCapacity", "GenesisAtlas.Ch03"),
    ("Ch04", "Ch04_HorizonAndEndogenous", "GenesisAtlas.Ch04"),
    ("Ch05", "Ch05_ObstructionAndGluing", "GenesisAtlas.Ch05"),
    ("Ch06", "Ch06_SignedBell", "GenesisAtlas.Ch06"),
    ("Ch07", "Ch07_AuthTriadOpenTerms", "GenesisAtlas.Ch07"),
    ("Ch08", "Ch08_WdpInterface", "GenesisAtlas.Ch08"),
)

EXPECTED_CLAIM_IDS: list[str] = [
    f"GCA-C{chapter}-0{index}" for chapter in range(1, 9) for index in range(1, 7)
]

MANDATORY_REGISTER_TOKENS: tuple[str, ...] = (
    "PGM-031",
    "OWE-05",
    "TFQ-0520",
    "TFQ-0581",
    "TFQ-0570",
    "TFQ-0555",
    "GEN-WDP-O01",
    "GEN-WDP-O05",
    "OWE-4264",
    "TFQ-0330",
    "OWE-350",
    "IMG-10",
    "14/5",
)


def extract_lean_public_theorems(lean_text: str, filename: str) -> list[str]:
    """Scan a chapter Lean file for forbidden primitives and return public theorem names."""
    for lineno, line in enumerate(lean_text.splitlines(), 1):
        stripped = line.strip()
        if stripped.startswith("--"):
            continue
        if re.match(r"^(?:axiom|opaque)\b", stripped):
            raise AssertionError(f"Forbidden declaration in {filename}:{lineno}: {stripped}")
        if re.search(r"\bsorry\b", stripped) and not stripped.startswith(("/-", "*", "-")):
            if "`sorry`" not in stripped:
                raise AssertionError(f"Forbidden sorry in {filename}:{lineno}: {stripped}")
    return [
        m.group(1)
        for m in re.finditer(r"^(?:@\[[^\]]+\]\s*)*theorem\s+([A-Za-z0-9_'.]+)", lean_text, flags=re.M)
    ]


def verify_claim_bijection(paper_text: str, ledger_text: str) -> list[str]:
    """Verify 1-to-1 exact 48 canonical claim IDs across `paper.md` and `claim_ledger.md`."""
    paper_headings = re.findall(r"^###\s+.*?\(`(GCA-C[1-8]-0[1-6])`\)\s*$", paper_text, flags=re.M)
    paper_headers = re.findall(r"^\-\s+\*\*`Claim ID` & `Status`:\*\*\s+`(GCA-C[1-8]-0[1-6])`", paper_text, flags=re.M)
    ledger_rows = re.findall(r"^\|\s+`(GCA-C[1-8]-0[1-6])`", ledger_text, flags=re.M)

    if paper_headings != EXPECTED_CLAIM_IDS:
        raise AssertionError(f"paper.md subsection heading claim IDs mismatch: {paper_headings}")
    if paper_headers != EXPECTED_CLAIM_IDS:
        raise AssertionError(f"paper.md 5-field Claim ID headers mismatch: {paper_headers}")
    if ledger_rows != EXPECTED_CLAIM_IDS:
        raise AssertionError(f"claim_ledger.md claim row IDs mismatch: {ledger_rows}")
    return list(EXPECTED_CLAIM_IDS)


def verify_lean_and_audit_bindings(
    lean_texts: dict[str, str],
    audit_text: str,
    paper_text: str,
    ledger_text: str,
) -> dict[str, list[str]]:
    """Verify all Lean modules compile-clean of forbidden declarations and match `Audit_AllAxioms.lean` + docs."""
    by_short: dict[str, list[str]] = {}
    ordered_fqns: list[str] = []

    for short, mod_name, ns in CHAPTER_MODULES:
        if short not in lean_texts:
            raise AssertionError(f"Missing Lean module text for {short} ({mod_name})")
        thms = extract_lean_public_theorems(lean_texts[short], f"{mod_name}.lean")
        if len(thms) != len(set(thms)):
            raise AssertionError(f"Duplicate theorem name in {mod_name}.lean")
        by_short[short] = thms
        for thm in thms:
            ordered_fqns.append(f"{ns}.{thm}")
            if thm not in paper_text:
                raise AssertionError(f"Public theorem {ns}.{thm} missing from paper.md")
            if thm not in ledger_text:
                raise AssertionError(f"Public theorem {ns}.{thm} missing from claim_ledger.md")

    audit_fqns = re.findall(r"^#print axioms\s+(GenesisAtlas\.Ch0[1-8]\.[A-Za-z0-9_'.]+)", audit_text, flags=re.M)
    if audit_fqns != ordered_fqns:
        missing = sorted(set(ordered_fqns) - set(audit_fqns))
        extra = sorted(set(audit_fqns) - set(ordered_fqns))
        raise AssertionError(f"Audit_AllAxioms.lean mismatch: missing={missing}, extra={extra}, counts=({len(audit_fqns)}, {len(ordered_fqns)})")

    for line in ledger_text.splitlines():
        row_m = re.match(r"^\|\s+`(GCA-C[1-8]-0[1-6])`", line)
        if not row_m:
            continue
        cid = row_m.group(1)
        m = re.search(r"`(Ch0[1-8])`:\s*([^|;]+)", line)
        if not m:
            if cid == "GCA-C1-06" and "test_u0_decision_memory_real_census_and_sensitivity" in line:
                continue
            raise AssertionError(f"Missing Ch0X Lean receipt in claim_ledger.md for {cid}: {line}")
        ch = m.group(1)
        lean_part = re.sub(r"\[[^\]]+\]\([^)]+\)", "", m.group(2))
        toks = re.findall(r"`([A-Za-z_][A-Za-z0-9_.']*)`", lean_part)
        known = set(by_short[ch])
        unknown = [t for t in toks if t not in {"none", "all"} and t not in known]
        if unknown:
            raise AssertionError(f"Unknown Lean theorem citation(s) in {cid} ({ch}): {unknown}")

    return by_short


def verify_test_and_register_bindings(
    test_texts: dict[str, str],
    paper_text: str,
    ledger_text: str,
    register_text: str,
) -> list[str]:
    """Verify cited Python unit tests exist 1-to-1 and register boundary tokens remain intact."""
    actual_tests: set[str] = set()
    for fname, txt in sorted(test_texts.items()):
        found = re.findall(r"^\s*def\s+(test_[A-Za-z0-9_]+)\s*\(", txt, flags=re.M)
        if not found:
            raise AssertionError(f"No unittest methods declared in {fname}")
        actual_tests.update(found)

    cited_ledger = {
        m.group(1)
        for m in re.finditer(r"`?(test_[A-Za-z0-9_]+)(?![A-Za-z0-9_]|`?\.py)", ledger_text)
    }
    cited_paper = {
        m.group(1)
        for m in re.finditer(r"`?(test_[A-Za-z0-9_]+)(?![A-Za-z0-9_]|`?\.py)", paper_text)
    }

    missing_ledger = sorted(cited_ledger - actual_tests)
    missing_paper = sorted(cited_paper - actual_tests)
    uncited = sorted(actual_tests - cited_ledger)
    if missing_ledger:
        raise AssertionError(f"Unknown test method(s) cited in claim_ledger.md: {missing_ledger}")
    if missing_paper:
        raise AssertionError(f"Unknown test method(s) cited in paper.md: {missing_paper}")
    if uncited:
        raise AssertionError(f"Unit test method(s) missing from claim_ledger.md: {uncited}")

    missing_tokens = [tok for tok in MANDATORY_REGISTER_TOKENS if tok not in register_text]
    if missing_tokens:
        raise AssertionError(f"Missing mandatory anti-inflation token(s) in refuted_and_open_register.md: {missing_tokens}")

    return sorted(actual_tests)


def verify_repository_bindings(genesis_dir: pathlib.Path) -> dict[str, int]:
    """Run all cross-artifact binding checks against the live `atlas/papers/000_genesis/` tree."""
    paper_text = (genesis_dir / "paper.md").read_text(encoding="utf-8")
    ledger_text = (genesis_dir / "claim_ledger.md").read_text(encoding="utf-8")
    audit_text = (genesis_dir / "lean4/GenesisAtlas/Audit_AllAxioms.lean").read_text(encoding="utf-8")
    register_text = (genesis_dir / "docs/refuted_and_open_register.md").read_text(encoding="utf-8")

    lean_texts = {
        short: (genesis_dir / f"lean4/GenesisAtlas/{mod_name}.lean").read_text(encoding="utf-8")
        for short, mod_name, _ in CHAPTER_MODULES
    }
    test_texts = {
        p.name: p.read_text(encoding="utf-8")
        for p in sorted((genesis_dir / "code/tests").glob("test_chunk*.py"))
    }

    claims = verify_claim_bijection(paper_text, ledger_text)
    by_short = verify_lean_and_audit_bindings(lean_texts, audit_text, paper_text, ledger_text)
    tests = verify_test_and_register_bindings(test_texts, paper_text, ledger_text, register_text)

    total_theorems = sum(len(v) for v in by_short.values())
    return {
        "claims": len(claims),
        "theorems": total_theorems,
        "audit_directives": total_theorems,
        "chunk_tests": len(tests),
        "register_tokens": len(MANDATORY_REGISTER_TOKENS),
    }


def main() -> int:
    genesis_dir = pathlib.Path(__file__).resolve().parents[1]
    summary = verify_repository_bindings(genesis_dir)
    print(
        "ATLAS_BINDINGS_OK: "
        f"claims={summary['claims']}, "
        f"theorems={summary['theorems']}, "
        f"audit_directives={summary['audit_directives']}, "
        f"chunk_tests={summary['chunk_tests']}, "
        f"register_tokens={summary['register_tokens']}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())

